import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 1103464381473275916) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 765696604954247194) (lf 4362469408) (lf 4362469408)) (lf 1876195)) (node (node (lf 7379382255801213173892) (lf 1144040759390879846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 134702523875376) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 891806190613872682) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194287)) (node (node (lf 14026940557) (lf 116560312827956) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 6493992579054663139336) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 1071971067906162768) (lf 112713566560397) (lf 112713566560397)) (lf 2089087)) (node (node (lf 84122774184073) (lf 8855473093253559795784) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819308695) (lf 6494019602851450667020) (lf 12819308695) (lf 12819308695)) (lf 48933972369429) (lf 3244321))) (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796176) (lf 1103489670777962516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 7453340377673756033056) (lf 1597507) (lf 1597507)) (lf 134155788370084)) (node (node (lf 112711552868493) (lf 8412616103305648078876) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 134705074077790) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 8191291214212866113584) (lf 44535120453641) (lf 44535120453641)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 9372062981116543303732) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 792708308187611144) (lf 1450033) (lf 1450033)) (lf 6375989323) (lf 17249067201)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039993) (lf 909804096448970764) (lf 2039993) (lf 2039993)) (lf 14966907031) (lf 3211569))) (node (node (node (lf 4630683653) (lf 954862087250280500) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 134700510019610) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 855785095276511268) (lf 55530505183301) (lf 55530505183301)) (lf 130857387475110)) (node (node (lf 385035) (lf 9150395803058917769260) (lf 385035) (lf 385035)) (node (lf 10994520702000933650442) (lf 134703462678598) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455614601) (lf 1071965575314260038) (lf 114912455614601) (lf 114912455614601)) (lf 974899)) (node (node (lf 99516339626131) (lf 9372062984415078187066) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 909801897425715208) (lf 132504104607917) (lf 132504104607917)) (lf 62127843434569) (lf 3293449)) (node (node (lf 981886983818403986) (lf 136354743648356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104466155454634) (lf 7231862349700968775702) (lf 104466155454634) (lf 104466155454634)) (lf 122610379350171) (lf 3162439))) (node (node (node (lf 1122439) (lf 13691453516) (lf 1122439) (lf 1122439)) (node (lf 10773132750418740527108) (lf 1103492970386636836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 891813892429758502) (lf 125908377215173) (lf 125908377215173)) (lf 16040681643)) (node (node (lf 1695919) (lf 9372062976718496792620) (lf 1695919) (lf 1695919)) (node (lf 26391299309580) (lf 6051162634893771505672) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698520779) (lf 891820484265033796) (lf 14698520779) (lf 14698520779)) (lf 8121147495)) (node (node (lf 7822230220957683957892) (lf 9150503904843137646664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 7453151215494289850380) (lf 12550824099) (lf 12550824099)) (lf 1080978823360118928) (lf 3277077)) (node (node (lf 121506840682637) (lf 9372063014101892137072) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 101165136805910) (lf 12953575583) (lf 12953575583)) (lf 14832738461) (lf 3211609)))) (node (node (node (node (lf 548869) (lf 1245319) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 134702523580428) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 6272631663363885400096) (lf 106115691323553) (lf 106115691323553)) (lf 15504007363)) (node (node (lf 614411) (lf 9150359765465805717532) (lf 614411) (lf 614411)) (node (lf 1324114368627269638) (lf 1103492971191943216) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13893181639) (lf 1071950177185234986) (lf 13893181639) (lf 13893181639)) (lf 140203907735727)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 7674584199774221926408) (lf 7449468967) (lf 7449468967)) (lf 121509793800333) (lf 69826907979838)) (node (node (lf 101715094462601) (lf 8486457149184428113996) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819161239) (lf 7674638245168773726220) (lf 12819161239) (lf 12819161239)) (lf 46734747664404) (lf 3227941))) (node (node (node (lf 1335443) (lf 1117024657037197319) (lf 1335443) (lf 1335443)) (node (lf 106113677910173) (lf 134700107366420) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 828753601907441700) (lf 13356277955) (lf 13356277955)) (lf 61029942616135)) (node (node (lf 112711552966797) (lf 8855392004271011168284) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416491657) (lf 1103490773108179006) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 104465953521726) (lf 48933703852101) (lf 48933703852101)) (lf 62129386946608)) (node (node (lf 14161240211) (lf 8855337977568157040698) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 101164197281800) (lf 62126769446957) (lf 62126769446957)) (lf 7449862223) (lf 1157564758855909568)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 765693306419363860) (lf 16711622837) (lf 16711622837)) (lf 14899789974) (lf 3326257))) (node (node (node (lf 11074084997) (lf 1144013271600185396) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 1103486373048336416) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1071957877390688292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642343)) (node (node (lf 647199) (lf 7822320301741961707564) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 134703731114058) (lf 11611234467) (lf 11611234467)) (node (lf 936859236700815496) (lf 111063023288394) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007267)) (node (node (lf 99516339658901) (lf 9150503900445091135552) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607889) (lf 74773770731528) (lf 132504104607889) (lf 132504104607889)) (lf 12396716465226540220432) (lf 3244301)) (node (node (lf 18143888236557) (lf 139653412798566) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 828753600967917590) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610245001371) (lf 3293511))) (node (node (node (lf 1122313) (lf 1144030863786229844) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 1103512761596231716) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 999900283486847014) (lf 117111747289221) (lf 117111747289221)) (lf 15973564586)) (node (node (lf 2214731789) (lf 9150449850652492824628) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 6493929528659879837704) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300482) (lf 107759119564868) (lf 981897982156300482) (lf 981897982156300482)) (lf 8121139304)) (node (node (lf 1252017190627065862) (lf 8855392028460266979400) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557179412) (lf 666609717644263436) (lf 3557179412) (lf 3557179412)) (lf 6107586627) (lf 3211543)) (node (node (lf 990879889489084556) (lf 1103469878763061256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325103) (lf 936831191771381782) (lf 12819325103) (lf 12819325103)) (lf 12913288357382577569822) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 1116994970222804999) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 134699570495500) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 7231889376796291186720) (lf 141300197695665) (lf 141300197695665)) (lf 1876069)) (node (node (lf 81000833945388945089052676) (lf 8855247889082935050268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 134701986414640) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 101166881767472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114718415)) (node (node (lf 1204243) (lf 8486529193584326639668) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 7010528434717234380808) (lf 12819243183) (lf 12819243183)) (lf 990904631520952460) (lf 141304358756543)) (node (node (lf 101715631349897) (lf 139651667968076) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954029718) (lf 909828289194442764) (lf 104465954029718) (lf 104465954029718)) (lf 1098999269653364932) (lf 3260711))) (node (node (node (lf 1089541) (lf 1026906487148806172) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 1103475377260806166) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 7453250307880231714852) (lf 13624729795) (lf 13624729795)) (lf 61029808136231)) (node (node (lf 918828892453732493) (lf 131951865233436) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 96768164659336) (lf 1103490773510832196) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 107764488273988) (lf 48933166948361) (lf 48933166948361)) (lf 141303419117745)) (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 7305793433487435923464) (lf 11879702701) (lf 11879702701)) (lf 16040730831) (lf 3252619)) (node (node (lf 120407060603027) (lf 9371972926716181774420) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 7674755343157132083220) (lf 34638576050203) (lf 34638576050203)) (lf 1549304248486494280) (lf 3309887))) (node (node (node (lf 13221601413) (lf 1026926278358106176) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 1103503965234642976) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 7453367401470543560740) (lf 117111478853827) (lf 117111478853827)) (lf 62129454227529)) (node (node (lf 1302673) (lf 8486457131592242069548) (lf 1302673) (lf 1302673)) (node (lf 12550758563) (lf 134704133898320) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 114361558171728) (lf 1663051) (lf 1663051)) (lf 1859763)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 6051198665889813790732) (lf 3557187619) (lf 3557187619)) (lf 132505178595529) (lf 3211535)) (node (node (lf 15944663597068) (lf 9150621013826612281444) (lf 15944663597068) (lf 15944663597068)) (node (lf 96114251527134608856825886) (lf 7231889371298733047830) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 999920078253801626) (lf 3244363))) (node (node (node (lf 1188989884648439812) (lf 16107372656) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11611185285) (lf 1103490771497566246) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 7231916403891613597738) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856897071)) (node (node (lf 3288473609) (lf 8486403092794760036404) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470540) (lf 6493947543058389352456) (lf 96768634470540) (lf 96768634470540)) (node (lf 42336231399437) (lf 936857581124190278) (lf 42336231399437) (lf 42336231399437)) (lf 140754200461496)) (node (node (lf 10268893331) (lf 125357748158536) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 6493929530858903093260) (lf 101716973625493) (lf 101716973625493)) (lf 14295916739) (lf 3326231)) (node (node (lf 2214846491) (lf 1103486371437723656) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866527) (lf 6272613645666841002010) (lf 140200551866527) (lf 140200551866527)) (lf 17114587355) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144024264971190283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1103475377126588436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231119024) (lf 7453277327278972731424) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 55531914428452)) (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879637157) (lf 134703463465030) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 7674728336952530599984) (lf 57729259987013) (lf 57729259987013)) (lf 1974385)) (node (node (lf 10134659219) (lf 8855473082258443518004) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 765686710423339016) (lf 16040452267) (lf 16040452267)) (lf 5436465223) (lf 140754602934462)) (node (node (lf 828746454143238280) (lf 8855473095452583051340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 101164465848332) (lf 12416622745) (lf 12416622745)) (lf 1098999269653250196) (lf 3195179))) (node (node (node (lf 4630585349) (lf 900814493675225132) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745649816) (lf 134700241453078) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15235375299) (lf 7231916400593078714404) (lf 15235375299) (lf 15235375299)) (lf 131407143297191)) (node (node (lf 253969) (lf 9150620974244193681436) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 134703328591940) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 936857586492899398) (lf 57729796874249) (lf 57729796874249)) (lf 1153054011731607728)) (node (node (lf 10182981059645083369476) (lf 136351925076026) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460909) (lf 882780300735184904) (lf 12953460909) (lf 12953460909)) (lf 14966972615) (lf 3178761)) (node (node (lf 120409073868947) (lf 9372062998708729348180) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 6493974572352735019030) (lf 105015911276715) (lf 105015911276715)) (lf 52232909840411) (lf 3195205))) (node (node (node (lf 73735) (lf 1080973871933161544) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 134702523777060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 828755801064947750) (lf 125908377182403) (lf 125908377182403)) (lf 13282196226605860044872)) (node (node (lf 1433735) (lf 139649520484396) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 134706147213400) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 1071978769453793374) (lf 120410416455883) (lf 120410416455883)) (lf 2007269)) (node (node (lf 6641530511650192507012) (lf 8043699260418551283784) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 828743704692031500) (lf 12148170899) (lf 12148170899)) (lf 132505178546321) (lf 3326223)) (node (node (lf 86322065875085) (lf 9372063007504822370404) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 7231916392896497319958) (lf 106115691405487) (lf 106115691405487)) (lf 14832853197) (lf 3260753))) (node (node (node (lf 13490004101) (lf 1117018062114979940) (lf 13490004101) (lf 13490004101)) (node (lf 15369281669) (lf 134702523826218) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 101166479114282) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13503584177088541343790)) (node (node (lf 5436219409) (lf 112162266251316) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 7231844327605877866504) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 936859779073704010) (lf 114912724082885) (lf 114912724082885)) (lf 2105589)) (node (node (lf 10671546515) (lf 139651399532616) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296204436) (lf 828752500785184780) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1728659) (lf 3277083)) (node (node (lf 2080595991) (lf 1103496267042521096) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 7231862351899992031258) (lf 1581121) (lf 1581121)) (lf 1144036915530023070) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 1103472078054785036) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 7674638252865355120666) (lf 106115691389105) (lf 106115691389105)) (lf 15369789635)) (node (node (lf 106507) (lf 1117024659184746608) (lf 106507) (lf 106507)) (node (lf 1324083581831888902) (lf 1103486374122078256) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12027736546106405347334) (lf 909820589123387434) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140203907735783)) (node (node (lf 10805715081) (lf 8486457135990288580660) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 7010501413119470108680) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301381) (lf 130849266532440) (lf 121510062301381) (lf 121510062301381)) (lf 69826438225983)) (node (node (lf 101715094462613) (lf 9150620998433449492552) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416508055) (lf 7010528436916257636364) (lf 12416508055) (lf 12416508055)) (lf 48933972254741) (lf 3277089))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 1297071879269629968) (lf 1103490770289606676) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4765294659) (lf 7453367399271520305184) (lf 4765294659) (lf 4765294659)) (lf 1099004218327990436)) (node (node (lf 95118293049477) (lf 8486403079600620503068) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508041) (lf 16443179112) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 1071953475720118320) (lf 57730333745223) (lf 57730333745223)) (lf 62129789796432)) (node (node (lf 12013723795) (lf 9150449853951027707962) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 882806691161735176) (lf 35737416622125) (lf 35737416622125)) (lf 7449731147) (lf 17249018097)) (node (node (lf 85231410240267290920763402) (lf 126458065109076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 1071933684510818316) (lf 16711622809) (lf 16711622809)) (lf 14899888326) (lf 3244337))) (node (node (node (lf 4630814725) (lf 12080840756) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 1103472079396962336) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 101166076330020) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243941)) (node (node (lf 647179) (lf 7379535393577343860780) (lf 647179) (lf 647179)) (node (lf 102816082665643) (lf 1103503967784779846) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 936859785516154954) (lf 114912455598217) (lf 114912455598217)) (lf 811091)) (node (node (lf 117108525670547) (lf 7822320312737077985344) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 936823495189987336) (lf 12953460881) (lf 12953460881)) (lf 62127843418185) (lf 3326217)) (node (node (lf 981886983952621714) (lf 139653278580836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104466155454618) (lf 7453223278585886048278) (lf 104466155454618) (lf 104466155454618)) (lf 121510733373595) (lf 3211591))) (node (node (node (lf 1237127) (lf 14228324436) (lf 1237127) (lf 1237127)) (node (lf 10773348923200854310916) (lf 134701180977188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 909828290939273254) (lf 117111478853765) (lf 117111478853765)) (lf 15235375275)) (node (node (lf 927837191354318982) (lf 7379535397975390371892) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 24741830492172) (lf 6493884492663606050824) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893198019) (lf 891820485338775620) (lf 13893198019) (lf 13893198019)) (lf 8523800679)) (node (node (lf 7822230220957885309060) (lf 116561655005256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 7674512144379207122956) (lf 12550824083) (lf 12550824083)) (lf 1080978823360086160) (lf 3293461)) (node (node (lf 121506572181645) (lf 1103458883646619656) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 882787996242837526) (lf 17114341567) (lf 17114341567)) (lf 995415378645057692) (lf 3227993)))) (node (node (node (node (lf 155655) (lf 11543085067) (lf 155655) (lf 155655)) (node (lf 14966595743) (lf 1103490769752735756) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744817) (lf 6493992592248802672672) (lf 141300197744817) (lf 141300197744817)) (lf 15504007331)) (node (node (lf 1155085) (lf 9371720694350722990108) (lf 1155085) (lf 1155085)) (node (lf 1368227) (lf 1103496269726875696) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 855785096081817648) (lf 15503794375) (lf 15503794375)) (lf 17114718439)) (node (node (lf 14027071633) (lf 131953475846196) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 828753600028393480) (lf 7449600047) (lf 7449600047)) (lf 990906280989769924) (lf 69826371108926)) (node (node (lf 88520954912905) (lf 8855392030659290234956) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465954128038) (lf 792710506137124876) (lf 104465954128038) (lf 104465954128038)) (lf 48384216432660) (lf 3162407))) (node (node (node (lf 1597587) (lf 774704908015599644) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 1103512760522489876) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624713411) (lf 6494019616045590200356) (lf 13624713411) (lf 13624713411)) (lf 61029942616103)) (node (node (lf 774704907479523460) (lf 9150539909450900865052) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416589961) (lf 134702925807678) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 891820490707484740) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363537)) (node (node (lf 7748434236364146507923) (lf 9150485882748046737466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 999900281473581064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14027448523) (lf 3162371)) (node (node (lf 102815008792731) (lf 8486529211176512684116) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 792714904183635988) (lf 12953526425) (lf 12953526425)) (lf 122059885166742) (lf 3162431))) (node (node (node (lf 13221568645) (lf 864793393237590074) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 1103489671583268896) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 7231979450987862016036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129454243913)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (node (lf 12550774955) (lf 134703731245130) (lf 12550774955) (lf 12550774955)) (node (lf 110514207752328) (lf 1071967774337515594) (lf 110514207752328) (lf 110514207752328)) (lf 2007251)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 5534689831825006821388) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12396716465226540187664) (lf 3260685)) (node (node (lf 15944730714125) (lf 136355548954736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 747680007421476886) (lf 1564735) (lf 1564735)) (lf 120410684874907) (lf 3342663))) (node (node (node (lf 1188959098322862084) (lf 14630977626) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565667) (lf 1103478676869480486) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 101166210678822) (lf 125907840311429) (lf 125907840311429)) (lf 15168258218)) (node (node (lf 3288473613) (lf 7822320306140008218676) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 7453160220494521352200) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1071964470836396100) (lf 1679437) (lf 1679437)) (lf 8121139288)) (node (node (lf 152833659912198) (lf 9150539933640156676168) (lf 152833659912198) (lf 152833659912198)) (node (lf 29140413874196) (lf 8781316788803793485836) (lf 29140413874196) (lf 29140413874196)) (lf 6107586579) (lf 3227927)) (node (node (lf 990878240020267148) (lf 1103472077786349576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325087) (lf 82470352125974) (lf 12819325087) (lf 12819325087)) (lf 1576329145188204574) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 1103464382010146836) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 7453250305681208459296) (lf 141300197695649) (lf 141300197695649)) (lf 57731139018789)) (node (node (lf 81000834017446539126980612) (lf 9150395794262824747036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1892519) (lf 1103512762401538096) (lf 1892519) (lf 1892519)) (node (lf 1646665) (lf 1071957878195994672) (lf 1646665) (lf 1646665)) (lf 17114718383)) (node (node (lf 1543675923) (lf 8855464075059188760628) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 7231889363602151653384) (lf 16040468655) (lf 16040468655)) (lf 990906280989720716) (lf 140203773386943)) (node (node (lf 6789122479188201341064) (lf 8486529206778466173004) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465551376534) (lf 936849886958714892) (lf 104465551376534) (lf 104465551376534)) (lf 1098999269653364884) (lf 3309863))) (node (node (node (lf 872488965) (lf 1116978479696379932) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 1103478675795738646) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161600707) (lf 7674611236765148987428) (lf 14161600707) (lf 14161600707)) (lf 4353927054535982596134)) (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166211170440) (lf 1103496271069052996) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 999906881764573252) (lf 57729259970569) (lf 57729259970569)) (lf 140753663541456)) (node (node (lf 46732801122309) (lf 9150539925943575281722) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460911) (lf 7453367386077380771848) (lf 12953460911) (lf 12953460911)) (lf 13893198023) (lf 3260675)) (node (node (lf 120409073885339) (lf 8855473099850629562452) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293674) (lf 909808494495481876) (lf 34088820293674) (lf 34088820293674)) (lf 189124053770312) (lf 3326271))) (node (node (node (lf 11074183301) (lf 954873082366558280) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 134700912672800) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 891802892078989348) (lf 125907571876035) (lf 125907571876035)) (lf 66527500738633)) (node (node (lf 1433745) (lf 9150539918246993887276) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 1103512764549021776) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99739700883462732043010058) (lf 12348883032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1728691)) (node (node (lf 99516339626117) (lf 9150611986836148224064) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482931) (lf 6124985642184786214924) (lf 1482931) (lf 1482931)) (lf 132505178579145) (lf 3244303)) (node (node (lf 88521223397525) (lf 9371981942711529554020) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719620923834398) (lf 7453250300183650320406) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 990912328639266970) (lf 3178833))) (node (node (node (lf 1188989885118226438) (lf 16644243576) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15369347237) (lf 134701315325990) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 7674638261661448142890) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826572574767)) (node (node (lf 5435957257) (lf 8855337974269622157364) (lf 5435957257) (lf 5435957257)) (node (lf 95119165653132) (lf 7674539163777948139528) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388872717) (lf 999907975236354118) (lf 44535388872717) (lf 44535388872717)) (lf 140754200461496)) (node (node (lf 10671562903) (lf 126457259802696) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 675616915825278988) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14295916691) (lf 3162395)) (node (node (lf 2214846487) (lf 1103489669972656136) (lf 2214846487) (lf 2214846487)) (node (lf 17114325167) (lf 6493974574551758274586) (lf 17114325167) (lf 17114325167)) (lf 14967070879) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 1103478675661520916) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 7674638256163890004000) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 57181383196708)) (node (node (lf 112709673787525) (lf 9150449837458353291292) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508069) (lf 134703731900490) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 891809489148756016) (lf 40136939708425) (lf 40136939708425)) (lf 62129856913489)) (node (node (lf 10403094675) (lf 9150620987438333214772) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 7010555456314998652936) (lf 12819226791) (lf 12819226791)) (lf 6376005711) (lf 140203706269886)) (node (node (lf 828750302635278472) (lf 9150621000632472748108) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581241) (lf 1071957875780075532) (lf 1581241) (lf 1581241)) (lf 14967005383) (lf 3244331))) (node (node (node (lf 1409392645) (lf 954857689203769388) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745649808) (lf 134700241584150) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 7453277329477995986980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857387704518)) (node (node (lf 385041) (lf 9150666010240467468316) (lf 385041) (lf 385041)) (node (lf 25841543503907) (lf 1103512763743715396) (lf 25841543503907) (lf 25841543503907)) (node (lf 57730333745161) (lf 108863999901766) (lf 57730333745161) (lf 57730333745161)) (lf 140753663295664)) (node (node (lf 86321931657363) (lf 9150611983537613340730) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 7674737322161552801800) (lf 11879686289) (lf 11879686289)) (lf 16040714439) (lf 3211529)) (node (node (lf 837756402579759250) (lf 136354072559706) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 6272631657866327261206) (lf 105015911276699) (lf 105015911276699)) (lf 51683154083914) (lf 3227973))) (node (node (node (lf 188423) (lf 1117002668952191048) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 1103486373316771876) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 828759099599880230) (lf 117111747322053) (lf 117111747322053)) (lf 13282196226605860028488)) (node (node (lf 1695879) (lf 9150611975841031946284) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 134705073422430) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 130854232637544) (lf 13893214411) (lf 13893214411)) (lf 2007253)) (node (node (lf 7822122132367603810436) (lf 112163608428616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 7010429357724455305228) (lf 1532083) (lf 1532083)) (lf 1080978823360118984) (lf 3178773)) (node (node (lf 121506572230805) (lf 9150666050922397696102) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405471) (lf 7453277321781414592534) (lf 106115691405471) (lf 106115691405471)) (lf 14832853149) (lf 3293521))) (node (node (node (lf 10268844169) (lf 1144039659879252068) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 1103489672254357546) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 7231979454286396899370) (lf 1630279) (lf 1630279)) (lf 16175194343)) (node (node (lf 9731940489) (lf 8486421107193269551156) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 7453205256490795139080) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301387) (lf 999910174259609674) (lf 121510062301387) (lf 121510062301387)) (lf 2105565)) (node (node (lf 1237139) (lf 8486529204579442917448) (lf 1237139) (lf 1237139)) (node (lf 12416606375) (lf 738667310608580620) (lf 12416606375) (lf 12416606375)) (lf 14698569923) (lf 3326235)) (node (node (lf 4228112411) (lf 134699301928968) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 7453223280784909303834) (lf 35738356162593) (lf 35738356162593)) (lf 1859683) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 1103475376589717516) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 101165405241370) (lf 106115691389089) (lf 106115691389089)) (lf 15369789603)) (node (node (lf 221195) (lf 1144050654995529848) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 1103489672657010736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 8191291210914331230250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192058031)) (node (node (lf 11879456905) (lf 8855392017465150701620) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 7231862342004387381256) (lf 7449468971) (lf 7449468971)) (lf 114912724033677) (lf 69826908110942)) (node (node (lf 88520954929289) (lf 9150666034429723279432) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819259543) (lf 765688908372852748) (lf 12819259543) (lf 12819259543)) (lf 48384216547396) (lf 3326241))) (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (node (lf 1297071879269613584) (lf 1103492969312894996) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5033730115) (lf 909815091565248544) (lf 5033730115) (lf 5033730115)) (lf 134155788124324)) (node (node (lf 112710479093893) (lf 9150485866255372320796) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 134706147819630) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 882809992917844030) (lf 48933166964745) (lf 48933166964745)) (lf 62129789796400)) (node (node (lf 14161207443) (lf 7822320309438543102010) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 891813890416492552) (lf 62126769446959) (lf 62126769446959)) (lf 6375989319) (lf 17249018049)) (node (node (lf 85232590831888008332066826) (lf 131955623329876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 675621313871790100) (lf 12953526453) (lf 12953526453)) (lf 14899888278) (lf 3260721))) (node (node (node (lf 9463472261) (lf 1026919681288339508) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 1103478676466827296) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 999900283352629284) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045)) (node (node (lf 385031) (lf 9150422824656682041388) (lf 385031) (lf 385031)) (node (lf 11745468587) (lf 134703462809670) (lf 11745468587) (lf 11745468587)) (node (lf 114362699792580) (lf 111063023157322) (lf 114362699792580) (lf 114362699792580)) (lf 811059)) (node (node (lf 117110136283283) (lf 109964048269376) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817457) (lf 936823496263729160) (lf 16174817457) (lf 16174817457)) (lf 12396576851988690042896) (lf 3178765)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 7674584207470803320854) (lf 104466155389082) (lf 104466155389082)) (lf 122610245066955) (lf 3227975))) (node (node (node (lf 1368199) (lf 1026937273474383956) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 1103503965503078436) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 936849888703545382) (lf 125907571875973) (lf 125907571875973)) (lf 15973761226)) (node (node (lf 1187857) (lf 102266661453876) (lf 1187857) (lf 1187857)) (node (lf 26391299260428) (lf 6051207670890045292552) (lf 26391299260428) (lf 26391299260428)) (node (lf 14698537163) (lf 936856480538820676) (lf 14698537163) (lf 14698537163)) (lf 2039929)) (node (node (lf 1237015) (lf 8412670170690432434248) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 666609716570521612) (lf 1482805) (lf 1482805)) (lf 1080978823225868432) (lf 3326229)) (node (node (lf 720662262378037388) (lf 1103463281693196296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117039) (lf 891795195497594902) (lf 140200686117039) (lf 140200686117039)) (lf 1826911) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 900818890580885556) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 1103492968776024076) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 7453223284083444187168) (lf 141300197744801) (lf 141300197744801)) (lf 1859779)) (node (node (lf 42334217805837) (lf 7379508363183486566428) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 134701986283568) (lf 15503515811) (lf 15503515811)) (node (lf 13893165251) (lf 101166881636400) (lf 13893165251) (lf 13893165251)) (lf 16040911055)) (node (node (lf 14027202705) (lf 136351522422836) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 747672310840082440) (lf 11879702699) (lf 11879702699)) (lf 936861435992506508) (lf 141304358887647)) (node (node (lf 101715631349909) (lf 9150539935839179931724) (lf 101715631349909) (lf 101715631349909)) (node (lf 104465954128022) (lf 855785093665898508) (lf 104465954128022) (lf 104465954128022)) (lf 117112149942421) (lf 3211559))) (node (node (node (lf 1597603) (lf 954848893110747164) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 1103469879702585366) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 7010528450110397169700) (lf 14161584323) (lf 14161584323)) (lf 57731273252903)) (node (node (lf 918820095555379332) (lf 125354795368476) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 828759099600830600) (lf 1103503967247908926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 909834889216999492) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363505)) (node (node (lf 1220629) (lf 112162668904506) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 101164197412872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027448519) (lf 3187075)) (node (node (lf 120407194837147) (lf 8855464092651374805076) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 101165002588180) (lf 16711688377) (lf 16711688377)) (lf 66526426865737) (lf 3244351))) (node (node (node (lf 10000375941) (lf 12483493946) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 1103490771094913056) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 7453340379872779288612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500755017)) (node (node (lf 81605370723245044590002182) (lf 9150485875051465343020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 1103512764146368586) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362699792520) (lf 114361558040656) (lf 114362699792520) (lf 114362699792520)) (lf 2007219)) (node (node (lf 99516071190661) (lf 9150539929242110165056) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 5682263784414951669772) (lf 1466419) (lf 1466419)) (lf 114912858317001) (lf 3326221)) (node (node (lf 18143888187405) (lf 139654620758136) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 6494019608349008805910) (lf 69823350956091) (lf 69823350956091)) (lf 999920078253867210) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 15302066276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436579) (lf 134702523793446) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 1071957877524906022) (lf 125908377182341) (lf 125908377182341)) (lf 1957999)) (node (node (lf 5435957261) (lf 8043681235024925491252) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 7674521149379438624776) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 909835982286176326) (lf 44535388921925) (lf 44535388921925)) (lf 8121024600)) (node (node (lf 152834129715206) (lf 9371900862525073948744) (lf 152834129715206) (lf 152834129715206)) (node (lf 3557064724) (lf 6051207673089068548108) (lf 3557064724) (lf 3557064724)) (lf 1745107) (lf 3277079)) (node (node (lf 990879889489035404) (lf 1103478674856214536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325179) (lf 1071939182068957206) (lf 17114325179) (lf 17114325179)) (lf 12913288357382577569822) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 954873077803057159) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 1103469879568367636) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 765699904562872352) (lf 141300197630113) (lf 141300197630113)) (lf 57181383442500)) (node (node (lf 81000834017453136398098442) (lf 7379535384781250838556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15503515811) (lf 134702926594110) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 7231979457584931782704) (lf 44535120453701) (lf 44535120453701)) (lf 140203773452495)) (node (node (lf 1812111379) (lf 9150611980239078457396) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 7453250292487068925960) (lf 11745452199) (lf 11745452199)) (lf 1695823) (lf 140754603065566)) (node (node (lf 720660063086346376) (lf 8855464088253328293964) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 101164465717260) (lf 12953526453) (lf 12953526453)) (lf 1098995421161226388) (lf 3326247))) (node (node (node (lf 1409359877) (lf 1144000077460652060) (lf 1409359877) (lf 1409359877)) (node (lf 7084274890716363292816) (lf 1103486372377247766) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235342531) (lf 765702102512386084) (lf 15235342531) (lf 15235342531)) (lf 131407143526599)) (node (node (lf 139275) (lf 9150611967044938924060) (lf 139275) (lf 139275)) (node (lf 101166882275464) (lf 134703328460868) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333810761) (lf 107764488405060) (lf 57730333810761) (lf 57730333810761)) (lf 140753663541424)) (node (node (lf 10182836931262867980292) (lf 125356808634426) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686383) (lf 7674728314962298044424) (lf 16174686383) (lf 16174686383)) (lf 14966972619) (lf 3318163)) (node (node (lf 120407194820755) (lf 9150621005030519259220) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820293658) (lf 1071938082557329428) (lf 34088820293658) (lf 34088820293658)) (lf 1549304248486494280) (lf 3350935))) (node (node (node (lf 13221666949) (lf 13423018056) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 1103475378200330276) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 909817290588504100) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642313)) (node (node (lf 1695889) (lf 9371900847131911159852) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 134705073340504) (lf 1417261) (lf 1417261)) (node (lf 12175202411205714526218) (lf 130854232637528) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 134155586912434)) (node (node (lf 117108525670533) (lf 9150666030031676768320) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 6272559594774731063308) (lf 12550840499) (lf 12550840499)) (lf 114912724066449) (lf 3260687)) (node (node (lf 88521223397517) (lf 9150666049822886068324) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070832476190) (lf 7674611229068567592982) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 999919527894007962) (lf 3211601))) (node (node (node (lf 10268778629) (lf 17046896766) (lf 10268778629) (lf 10268778629)) (node (lf 12148056197) (lf 1103512761730449446) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 792726998811541546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438291503)) (node (node (lf 3288604689) (lf 9150485879449511854132) (lf 3288604689) (lf 3288604689)) (node (lf 96768634421388) (lf 6051252706886319079432) (lf 96768634421388) (lf 96768634421388)) (node (lf 43985633099844) (lf 108858631192646) (lf 43985633099844) (lf 43985633099844)) (lf 16712106168)) (node (node (lf 10671562903) (lf 131954818023496) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 6051225687487578062860) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1794259) (lf 3195163)) (node (node (lf 4228128799) (lf 1103490769484300296) (lf 4228128799) (lf 4228128799)) (node (lf 17114325151) (lf 7453205266386399789082) (lf 17114325151) (lf 17114325151)) (lf 17114587343) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 1144030862041055243) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808796176) (lf 134702523645972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1153027620231053472) (lf 101165807894560) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 125909316706469)) (node (node (lf 95118293082253) (lf 7822320292945868685340) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 134704134553680) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 7674755358550294872112) (lf 48933703852103) (lf 48933703852103)) (lf 62129856913457)) (node (node (lf 12013707411) (lf 9371981916323250487348) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 7231916385199915925512) (lf 16040452263) (lf 16040452263)) (lf 7449747535) (lf 17249067257)) (node (node (lf 828750302635262088) (lf 9150666036628746534988) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 855760900920426508) (lf 12953526425) (lf 12953526425)) (lf 14967005335) (lf 3309867))) (node (node (node (lf 2483134469) (lf 11543969836) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745617040) (lf 1103478676064174106) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 7674638258362913259556) (lf 1613893) (lf 1613893)) (lf 130857387704486)) (node (node (lf 647185) (lf 9372062967922403770396) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1103492972668338246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 999907981276201030) (lf 114912455614661) (lf 114912455614661)) (lf 974947)) (node (node (lf 99516071190675) (lf 9371981919621785370682) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 891787498916200456) (lf 16174686381) (lf 16174686381)) (lf 16040845519) (lf 3227913)) (node (node (lf 981871590655615122) (lf 126459138850916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911211163) (lf 6493992586751244533782) (lf 105015911211163) (lf 105015911211163)) (lf 51683154083866) (lf 3260741))) (node (node (node (lf 319495) (lf 1144024266716463176) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 1103489671851704356) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 855785095410728998) (lf 125907840344261) (lf 125907840344261)) (lf 16040878283)) (node (node (lf 1433759) (lf 9150620983040286703660) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 134706147213416) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 909831584239665214) (lf 120410282221763) (lf 120410282221763)) (lf 2007221)) (node (node (lf 7822230220957885309074) (lf 8486421118188385828936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 7231790286609372577804) (lf 1466531) (lf 1466531)) (lf 941365585509941392) (lf 3195157)) (node (node (lf 88521223348365) (lf 9372026979807314968678) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117051) (lf 792716003695263766) (lf 140200686117051) (lf 140200686117051)) (lf 14832804045) (lf 3342673))) (node (node (node (lf 13490069641) (lf 1080990364607578214) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436549) (lf 134701583630378) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027628456416746422278) (lf 7674701312056231444522) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 17114734831)) (node (node (lf 10805715085) (lf 8855355988668131672116) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 720650714149552136) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 1071967769371279434) (lf 114912724082829) (lf 114912724082829)) (lf 2007261)) (node (node (lf 1302679) (lf 8855464086054305038408) (lf 1302679) (lf 1302679)) (node (lf 12416606359) (lf 828753600296828940) (lf 12416606359) (lf 12416606359)) (lf 14698569875) (lf 3178785)) (node (node (lf 6375596059) (lf 134699302060040) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 7674584209669826576410) (lf 4362584112) (lf 4362584112)) (lf 6913040483) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 109961364430920) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 1103478675124649996) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 909811793030365210) (lf 141300197744825) (lf 141300197744825)) (lf 1892579)) (node (node (lf 352267) (lf 7379472334386467536924) (lf 352267) (lf 352267)) (node (lf 1324114368157466630) (lf 1103490772168654896) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13490512067) (lf 93465468403754) (lf 13490512067) (lf 13490512067)) (lf 140203907735759)) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 7453223270889304653832) (lf 4228243495) (lf 4228243495)) (lf 121510062301325) (lf 69826908110910)) (node (node (lf 101715631349911) (lf 116561923440716) (lf 101715631349911) (lf 101715631349911)) (node (lf 12013854871) (lf 7010555458514021908492) (lf 12013854871) (lf 12013854871)) (lf 48384216547348) (lf 3195173))) (node (node (node (lf 1597575) (lf 16643981323) (lf 1597575) (lf 1597575)) (node (lf 88521357631641) (lf 134700107235348) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 1071944679627096096) (lf 5033746499) (lf 5033746499)) (lf 1892455)) (node (node (lf 112711552835717) (lf 7822338307344378200092) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 1103489673596534846) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 909831590682116158) (lf 57729259986953) (lf 57729259986953)) (lf 62129789599792)) (node (node (lf 12013756563) (lf 109963645616186) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 936849886690279432) (lf 35737416605713) (lf 35737416605713)) (lf 7449731143) (lf 17248952513)) (node (node (lf 85232590957989897410068490) (lf 136353669906516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 828753600833699860) (lf 12416622745) (lf 12416622745)) (lf 14094483606) (lf 3309873))) (node (node (node (lf 10000343173) (lf 1116991673835913268) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 134702523744288) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 101166076461092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731273498697)) (node (node (lf 385055) (lf 9150449846254446313516) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 1103512763877933126) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 999910180299456586) (lf 936859236700815496) (lf 936859236700815496)) (lf 679987)) (node (node (lf 86321931657349) (lf 8412616123096857378880) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 999873890375893000) (lf 16174686353) (lf 16174686353)) (lf 101553901283135817486237712) (lf 3195149)) (node (node (lf 18143888236565) (lf 136354877866086) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 738672808166719510) (lf 102816283967642) (lf 102816283967642)) (lf 122610245066907) (lf 3260743))) (node (node (node (lf 1630343) (lf 1117009266021957716) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 134701181108260) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 101166210547750) (lf 125908377247941) (lf 125908377247941)) (lf 15973761194)) (node (node (lf 1140957193) (lf 9150422829054728552500) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 6272568599774962565128) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 936856481612562500) (lf 14698504387) (lf 14698504387)) (lf 66528373178456)) (node (node (lf 1252017190627065862) (lf 8486457146985404858440) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557179428) (lf 8191020978444014092300) (lf 3557179428) (lf 3557179428)) (lf 6107603027) (lf 3162391)) (node (node (lf 990879889489084564) (lf 1103464381204840456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200686117023) (lf 909809594007109654) (lf 140200686117023) (lf 140200686117023)) (lf 1576312102422429726) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 900822189115768890) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 134699570364428) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 828753601639006240) (lf 106115288670369) (lf 106115288670369)) (lf 1859747)) (node (node (lf 80999653353768227677749252) (lf 7527082315773431414812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 1103503966308384816) (lf 1433767) (lf 1433767)) (node (lf 15503777987) (lf 999900284157935664) (lf 15503777987) (lf 15503777987)) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 6494019600652427411464) (lf 11879702695) (lf 11879702695)) (lf 990906280989769868) (lf 141304358887615)) (node (node (lf 101715094446217) (lf 136353133035596) (lf 101715094446217) (lf 101715094446217)) (node (lf 101167016493206) (lf 882806691430170636) (lf 101167016493206) (lf 101167016493206)) (lf 121510330671253) (lf 3227943))) (node (node (node (lf 873787397950718084) (lf 10470227996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893785) (lf 1103472078725873686) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235326147) (lf 7231889378995314442276) (lf 15235326147) (lf 15235326147)) (lf 65428391780423)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275492) (lf 134702925938750) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745221) (lf 936856486981271620) (lf 57730333745221) (lf 57730333745221)) (lf 132507191877809)) (node (node (lf 46732801122323) (lf 9150503897146556252218) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678096) (lf 1071957875511640072) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14966989007) (lf 3227907)) (node (node (lf 102814874558611) (lf 9150611997831264501844) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 101165002719252) (lf 1531963) (lf 1531963)) (lf 189121973354568) (lf 3277119))) (node (node (node (lf 11074117765) (lf 1026922979823222842) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 134700912541728) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 7674701308757696561188) (lf 112713432342723) (lf 112713432342723)) (lf 66528037642341)) (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 134704133767248) (lf 12550791339) (lf 12550791339)) (node (lf 114362699776136) (lf 999913478834339920) (lf 114362699776136) (lf 114362699776136)) (lf 1859795)) (node (node (lf 117108257235077) (lf 125357211287616) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 5903624713299868942348) (lf 3959857203) (lf 3959857203)) (lf 132505178595533) (lf 3162383)) (node (node (lf 144131132739452940) (lf 8855473108646722584676) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 11732417495893935505438) (lf 7010528442413815775254) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 999920078253867162) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 15436284006) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 1103489671985922086) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 1071947978161979430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 69826572574823)) (node (node (lf 2214731785) (lf 109963242962996) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470564) (lf 6051225685288554807304) (lf 96768634470564) (lf 96768634470564)) (node (lf 44535388921869) (lf 936857580050448454) (lf 44535388921869) (lf 44535388921869)) (lf 17181909236)) (node (node (lf 10268893331) (lf 119860189937736) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 6272568601973985820684) (lf 99517816152213) (lf 99517816152213)) (lf 14698586323) (lf 3293463)) (node (node (lf 1302559) (lf 134702523547656) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 6051252716781923729434) (lf 140200551866543) (lf 140200551866543)) (lf 14967070927) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 13422362631) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 1103472078591655956) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 7231916398394055458848) (lf 869299194036617376) (lf 869299194036617376)) (lf 57181383442468)) (node (node (lf 81000834017453136196747268) (lf 9150422815860589019164) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15503581351) (lf 134703329247300) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 7674701315354766327856) (lf 48933166964805) (lf 48933166964805)) (lf 9372026984762097385646)) (node (node (lf 1812127763) (lf 9371972909123995729972) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 7674611221371986198536) (lf 12819226795) (lf 12819226795)) (lf 5436465227) (lf 140754603065534)) (node (node (lf 828750302635278484) (lf 9150611993433217990732) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515701) (lf 999900281742016524) (lf 1515701) (lf 1515701)) (lf 9003002017000365523092) (lf 3162411))) (node (node (node (lf 2483101701) (lf 810742501127651372) (lf 2483101701) (lf 2483101701)) (node (lf 725166411895472272) (lf 1103489670912180246) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161633475) (lf 7010555471708161441828) (lf 14161633475) (lf 14161633475)) (lf 127008828350631)) (node (node (lf 139271) (lf 9371972895929856196636) (lf 139271) (lf 139271)) (node (lf 101166882259080) (lf 1103503967650562116) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852041) (lf 1071964475802632260) (lf 48933703852041) (lf 48933703852041)) (lf 132507124760752)) (node (node (lf 10182981046450943836164) (lf 131953878499386) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607919) (lf 882780299661443080) (lf 132504104607919) (lf 132504104607919)) (lf 16040714443) (lf 3350935)) (node (node (lf 120409073901723) (lf 9150666041026793046100) (lf 120409073901723) (lf 120409073901723)) (node (lf 32438948806682) (lf 6051252714582900473878) (lf 32438948806682) (lf 32438948806682)) (lf 1794139) (lf 3178821))) (node (node (node (lf 13221798021) (lf 1026930676404617288) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 1103478676735262756) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 1071946878650351652) (lf 125907840311491) (lf 125907840311491)) (lf 13282160193960349040712)) (node (node (lf 1302663) (lf 136350985551916) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 16442523736) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 122058139566174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2040053)) (node (node (lf 117110136283269) (lf 9372062987713613070400) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 6493920523659648335884) (lf 12148170915) (lf 12148170915)) (lf 132505178579089) (lf 3293455)) (node (node (lf 121506840682651) (lf 9372026978707803340900) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 765694405930991638) (lf 12953575611) (lf 12953575611)) (lf 14832853205) (lf 3244369))) (node (node (node (lf 110511187370117) (lf 1080989265095950436) (lf 110511187370117) (lf 110511187370117)) (node (lf 15369412773) (lf 1103478677137915946) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 101166478983210) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13503521126143398363182)) (node (node (lf 5436088337) (lf 9371846808334429126708) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 6272613635771236352008) (lf 1433647) (lf 1433647)) (node (lf 43985633050636) (lf 1071965570348023878) (lf 43985633050636) (lf 43985633050636)) (lf 140754200461496)) (node (node (lf 1253527) (lf 136352864600136) (lf 1253527) (lf 1253527)) (node (lf 9002839869819446395028) (lf 720652912099065868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1728707) (lf 3244315)) (node (node (lf 6375612447) (lf 1103492968507588616) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751483038) (lf 6272631660065350516762) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17114587295) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 1335429) (lf 1335429)) (node (lf 1297054836638056464) (lf 1103486372243030036) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1153027619828400288) (lf 101165808025632) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 134155788370116)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 16443179096) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 909823887658270768) (lf 57729796874311) (lf 57729796874311)) (lf 62129856716849)) (node (node (lf 14161191059) (lf 9150666023434607001652) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 7453277314084833198088) (lf 16040583343) (lf 16040583343)) (lf 5302214727) (lf 17249067249)) (node (node (lf 1269787) (lf 9372062994310682837068) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 891789697939456012) (lf 1515673) (lf 1515673)) (lf 14161600663) (lf 3178801))) (node (node (node (lf 4630618117) (lf 1116987275789402156) (lf 4630618117) (lf 4630618117)) (node (lf 864779649611399312) (lf 1103486372645683226) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 46734412161093) (lf 792723700276658212) (lf 46734412161093) (lf 46734412161093)) (lf 127008761233574)) (node (node (lf 253963) (lf 8855247897879028072492) (lf 253963) (lf 253963)) (node (lf 10994466657705893576714) (lf 1103496271203270726) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 108864000032838) (lf 110514274869385) (lf 110514274869385)) (lf 974931)) (node (node (lf 117108257235091) (lf 9150666026733141884986) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 891787499989942280) (lf 106114751766673) (lf 106114751766673)) (lf 1712209) (lf 3260681)) (node (node (lf 981886983952629915) (lf 131956697071716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 102816351084699) (lf 7010501420816051503126) (lf 102816351084699) (lf 102816351084699)) (lf 50033282596890) (lf 3342661))) (node (node (node (lf 581639) (lf 954875281389813836) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 1103490771363348516) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 882806693175001126) (lf 112713432342661) (lf 112713432342661)) (lf 16040878251)) (node (node (lf 1695903) (lf 9150666019036560490540) (lf 1695903) (lf 1695903)) (node (lf 26391299309604) (lf 5460866824533992112136) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758980291) (lf 7674737355146901635140) (lf 13758980291) (lf 13758980291)) (lf 8523817079)) (node (node (lf 7822230218758660702340) (lf 8855355999663247949896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 7305577262904345001996) (lf 1466515) (lf 1466515)) (lf 8855378520966094717072) (lf 3227925)) (node (node (lf 121506840682645) (lf 9372063008604333998182) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 792716004769005590) (lf 12953575599) (lf 12953575599)) (lf 14832803997) (lf 3178841))) (node (node (node (lf 13490135177) (lf 1117019161626607718) (lf 13490135177) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 134701583761450) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 882798991359115306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319)) (node (node (lf 11879456909) (lf 9150503893848021368884) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 6272631650169745866760) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 114356189331536) (lf 121509793849541) (lf 121509793849541)) (lf 17181868252)) (node (node (lf 88520954929301) (lf 9150611991234194735176) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819308711) (lf 747674509863337996) (lf 12819308711) (lf 12819308711)) (lf 1744981) (lf 3211553)) (node (node (lf 4228112407) (lf 1103463281961631756) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 828753601236353050) (lf 4362584096) (lf 4362584096)) (lf 15504023779) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p30341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174704476783f603c402c83b105fa38243b388030e7201640438dc70fe21e7472482c09b330b046cc879a9cf717e46f2c5750ba536266e387b18fe21ec23d6c6fb08311e3e18381fb076236241ea878f10021eb23b9c8030ee5368e04180eb05ba00f4047474f81ea02246f28da30e9d39e608981669cef00ac23b4e7584223992739c20701c539c6016847682df05bc0954e6f8916169a6d3cda7058134760258d1c850b01741424e6d840e082c2d24e6b82fa08623aac215072503363aa80cc9bcb145c6f2473180ba1cc2734c10d1ccf14b40714e65821a398e29780e29bb7376c0494e618a76038a72fc33301c5397619a80e29cb714ec2d14e59820a038a3b0c7fb0ec1395e1fd821c9cab021c6cd4e538f821ce271ac0591c6939461cf838a9c9f04040554e4d9c02088a725c42709ad3926003806a9c8f0c046c44e458f861f3e40287ce9c870c34071406f80b203343a788030e7201bc0038d8a9c83042411b4e3f838a1f1602880ac8ea703343a787531006200439c87c500da002423e4e3d895a1512039c0731c77379c1114e3983f602146ce4e378066024a6e9c0f10a3e374a71ac32f1aa63622719c51700b2109c250847e9c631f4c2a34e2f8aae038a3acc759019917b638185ec9c5b1c0c1ea4e2b819a1d3c401873900dd38a602880aa82d301640b44e278e7a1f5a6e9c4a700b2374a712c74f0199362e6c582849c33016470c4e23860e1e4a710c73d0f45387e02c806d0e72200c3b381689c3b03bc70dc05900e5386601b806a9c2f03bc17d87929c2b085c1c94d9787f60cba3c9c0591b8e1fc43c982830026001c6cb4dc780b21d043b78dc69c2701640b647af8ff61eba6cfc0cd1b3e088a3ddc8010f751f2e3da87ca9bb7376c06647518ea203326d4c3b1019a36a40d14d29819a152c694874e9c230c4c3594e0f9bce0872706c05901ce023c0368e0b8e7a1d22704c11702cd0af61d882bc9c0f021c15e4e05879a0ff2701c05901de07cc10e81671c031dac3c04dff8fba1ed43a64ddf81fe0bb46ef47578eae03326fec34f06d1354608086ba8f2f1e5c6a8832a876f0d3c1db4dfb873610626fcc29f072537de1cd838c9beb0a6c1c94d8181fa36023aec75d100a1cea6f9c53101c537c619082b49bdf14f42fc478b81f61e2a6d3c0cd1b4e1e626f6c8030f2d37ae10b80e29bd320043c74de78f021cf6400873c9b37016c6cd4de581f203326f1c34f06cd37863cc8dc1065935260238d488e8f20143a3479f8f3e0cb26efc04f01551cc606687530e621e3c1444ddd900a1e626e5c05d1b95376e3a788030e89376608085051baf01440574dbb81d60b74196478b808a02aa39bc045008e07aa39ac7cb019a1cdc3ac472d8f161e4c39687350e721f246dd4dd58ea603326e9c0cd0e9e1d4c39687310e721f146ddcdbb00dd3746066847f0ea6373e40087c49b9b1e4c3f887c89b97091c1424dc9884e12126e3c06b000a059a6e2c08f0656370e3a38dc1900a1e826dfc52b01c536f66de80cc8ed720043b54dbd8ed620043a947a78e6a1e9a6ddc00908fd36060ee8d809b73200c3b34d9d80b636726dbc06b1b0703346c187388ef31fec3bc4db5897a11ca6c9cd930f1536ce0fc81669b630c6c1c74daf90061e2a6d6c39b083d1dd640287748f83200c3e04dab819a36a63ba8da7900a1d426d2c40907ed368e3968da18efa087a6cfcd830ef9367608b8d9b819a1d4c6ccc7310ed605a23b6c76d0ff61e426cbc16700d636563b38d9390061ce26c8c77f1b1f20143ae4d8d8e6a1e4a6c5c793019a1cd43ab4d89848e0a0a6c3c12103853616195879f819a1e7c6c1c8030e9d360602680aa9aff1b7c3834d7d8dc61c1a6bdc6df0dd135e606f83f69aef1c7c34187169aeb1b6c22d85dd0b211bce36d86f29ae701ec0cd4d7182ee0e3a6b7c09f0a2535b636f87089ad31b746b44d6b86420ff26b4c35306e9359e37187088de31b5c39186f08ddf1b5c39186ee87471b5c1d186f49acb34fc0174d638ace16f26b0c6db0ada177c0a585928e4b01fc26643ad8e4a1b5c1d686f28e57049c36a43498dae1bba19bc349066e038a2b5c31705a515962b3856b088e00643db88030e55156e2ad80d50ac9357e38e86f09abb007401584709ab716842cd812a9a4b10c46924d59823205624cccd591332190c327899a9333267432289989ab3265c4ca86491325355e6ab8b43093e2cf26abcd4b168a128c59d4d55865a354e3c58d5190061e7a3d5c8030f55353e39086fe9a9b035406f82369a9712d424e8b3e9a930184081818b0101351e3e38d458ff61db26a1c35506e5350606d802e9a7f093412786d49a7b040c1038185046934ee35986bb062634e629e80e29a6f1b3c2d246f78e4a1bda69ac5170a9134ce0818207030a08da3f4c8030fd108fe0bf811902b508e611f80d1047134c636b86f29a5f14bc2b14d2d81ba08ea695c5450f8234a640187d29a4f0c4c34b4d258a6613a268dc42b1a35348e2968067097a10a4248427d8a5a09f2690c20b0a5e17e268fc0610a5a13042484d1d80c2041c26180809a3713e468cc52b09d109f6260856284db09f4136802e9a2f178437f4d1584a20b4a689c6d3073e3446149838e9a1f04a40de45738ae215cc0174d0d8dd6342e36083669a130ca43544d0786520b7a682c543131d) (ReplayFast.packedGroup 6 0x58c00e815c9f5f1b5c7d74fb3820215827d8c43109213ebe39186fe9f5b097c17144798d8a1862237c46f004211e27d5c101015d3ea602885011f4f10ac2384fa58bae15bc2c94fa38d8a18527d0c56f0b2d3e7e0d981ea9f3b1c9c1a286b49f3715b42ca4f99873e06727cbc56d0b253e560b88d369f2705dc1c64f9185960f1a7c7c6010cc93dc62ec8f709f1b05dc2d24f8b869a0da27c4c25504ae1b527c3c605005d3e1603f84ce9f071b7c3754f818e4e0d1420f4f7f862e0fda7bec6bd0c293dee0aa85969cf3181473c4f798ade17327bbc5750b9d3dd634480e29ee7052c2c94f7189c217327b7c2cb0ccd3db630086209ed70b2c1e04f698cfa1aca7b3c33908313d962b385be9ec701743e48dcf1b1a375400782849ec3022429187f89ebf03f40714f5d8bb2174a7adc10b04753d663a387c2971303cc07380f117113d5e21384a71eab3d1423f4f538416042c7314d4b80b6352c6a381669ea336e43a24f4f839a023a1e7c2fd07f60f3a7a6c03901e212cc0364f4b8c0e19927a4c2fd07f61d5c3d883ce9e8f03ac278803f01253d16729806c9e87011405645ef8bde3d062ba85cc9e7f083409081ba9e7b171c6874f3b824e0d540dd4f398dee08ea79bc3fb1c1f07d47074f3583fe059a799c11b040a074c0dd4f3181da00fc27980929e0306ec0df81290b99378616b82451bc134f67808d3c9e5f00dc0364f2d86262002724c60f1c913cae31a86d49e53177c37f4f27886a10cc36a4f258f9611f26d4c087060636a26d3c08706060ec46d34d939b260a123cec79d0eda0a0a791c4150dfd3c8629684909e3f15b42c84f1d8d0e1c5278dc5670b753c661218ea11c313c5e1a983729e2b146c3fc4f1380c6084c0714f11806612b42798f0f80da3c3670580909e17014c08c837103060562784c18704693c1e34887149b4336e46d04f058c02187a781c67d0cd13c0619c878a9ce7018c73946b18d621bfa77fc5fd0c313bf6073803300d53bee1828dd49df303842ae4ef78e421c5a77ac5dd0dfd3bce1d883030ee637b4778801305813bc61d881fb03453bbe1fb835b078d0f6e1ed80e29ddb0c4410b8e649a73085c69c4eeb8ada35d2774c42308f93b9e33f80e29cff084c0318e7e9dcb189c2484ee3843e0244770c7470efd3b7e01981c91c1d3b76142801708fd3ad629e8eb49db70bec315869d0ced34e618f8d389db318043354ed78ebe1d2276ac76d05113b4e70d8e270a893b4625b8e1b1d9f379c10f4cfb99fa14a467d4eb58e263ad2766c77303493b2e1a783b29d9313cc0484ec78bba164a762cdaf1c8d3b0e0b38d4500313b06296855c9d0b3a1470c41e38202078c28380ac9d7f1dac6d94ebd8976386a75dc00908f9380610f8e0102cd355617d862b0d3a35541424eb98f2a1f2c2404eb78ff23682718c7f91c613ad618f86969d670504133802e9d63160c09b4e3d85aa38f2757c66b0c02183c13f4ead9d0a386a755c3af03453aa669f827e9d4f01b46c98e469d4b1cf40364ea38a7610a42484e8781e212dc7434ea18e7236bc1414e9f884611fa74ec31f1cc13a6e2a986ba9bc30be46f082be8e1f0c7c38783f69d331f4c2a24e979b7236ca74ac1f1038e00d47074e93885211d2748c08705ae09143cb4e8f885e10b436a4e8d83fa1fe2745c06b1d1336546d94e878d3e14742a34e858e723a0e6dc81669b8b03ac01e82dd1b893a06085855c89eb150c27a4e798c0600ba734c76b02cd392e3c88d4502cd38f60e280aa9c7337a41414e378512376e6e6847e80e70164039479785f21e5a6e2c0831b89362e0418dda8ad301746c545658ad215926e9c0891ba538d617d8e348e5b017c396478f80ba1e3a15ec087057938960798e3c9c2f146c2a54d9785fa365a706c0891c9517b629485ec9b930c1c71c4d4b8a423722402c0831c19200e0f98e789003019c734416983e605a23ffc1f31c2d1ff60418e368ff712dc6a5406b80b201aa038c05900e101b602c806c834702140d1428380ba0a0a049c0830125025e0418096857f021c15f41a5810a06920d3c085034d120602f848088ff017c23f408f8106023a26ac08909a911f602f847c890b017c242448380be120a143c05d050d0a2602e828882d7016c0b5416d80b605b20b3c05b02cd134e04484d28123020c048409581060252160c0870581135e04484d68e5f200439747e390021f8a3c4c8010f111d7e400875e8ff3200c71247f790061fe23e6c8030f991ed63da87fe8feb1ed43fb47f38f6a1fca3f3c7b50fcd1f763da87dc8f7f1ed43df47f18fe21ff23f7c7f10fe91f963fd87ee8f731fec3f247838ff61e0a3c3c8050f711cce402878680331ccc00c472f8e5e0062707c0ef00b2383a723c05d1c8d36ce08b805b1b6539f60f88e7c9abf1b5c6af46f78dae1bda13ec10704f934be0858d2e8c431b6431043778dba0dda2c9c6db0b251246033849081030184040461f8db2187a312c6d90c49188e36c86228b331b6c2cc45958db616522c8c6db0b21165e36d859686eb1b741ba43798dba0de21b9c6dd06e51bd636b86f49a871b746a14e7f863e37ca3cbc797057d383e707806a9cfb021408a81c7034501ce25b80729c9318340174e098bc2079a6e0c2fd01ea0fec19547999b821e626ccc08503f60ec408b805d060e091c6cc479d83f6)) (q (ReplayFast.packedGroup 6 0x446e027827ea23318c439651178b9e1b4c1e351158a7a444e18c80e2a06b097c81a511186b60e2a887c64f0dd944362f88714a2170f8c38b51098b0604e23a9c753000600447f34f5588ea424423942879eaa0a1a883c0f10e5944161aa83c2a207108c240510185ae3702396cf550e5943fe3eb90fd8d3e152a87dc53d042e1c4c2fc4f778aea17c42d14d578be23dda678c05302c12746328864b0caa27425a0cb411aad1fee5a08b450ff62d225a0cb4119e143e62d0838ea1ef190c328864f130525f64bf897d12f5439e01990e68b8f04a42e350f58eda05b2879c24321e30c1c1414f4381f63d0a877c56f0b9d058e1088162a1db1b5474790eb8c1600ba874c42509da134a873c0e71fae01aa872c5350b9217e2871c60d09be1992870c2cb05dd437e17e80f921bb1a8469450db85d238a286cc6e10dd14176318905ca1af17840f650c3839a430a86ac5dd0b2d434e0ea80aca1a317240de50cf83e603d46cd50cd8e3e1bfa865c5050ab943260898166a18f13e468d90c59f4a11c2861c2dd011d43061008166a17f177c2cc50bd8652100285dc4b3156142e60ff8e22a16f15fc09b50b58bb2143a859c1cd01d20242858c5df1f2d42be01d81cb026d42b63af8776a15713c40484ed7807603a476b50a985ba024a853c5e70fe61dc2852c4110dfd428e3ac87f30bcd41ee1218282a0eb423c2b14fe58ee21fcc2f54cab9fca2c942588caa9fcb129424b8b2281b7036c2f28fe49c8b03c417d87f91b361ce4002806a99eb128c2578b3099c733d467084bb19c533d62588cf49b97126c25384a519d133ce1238568968f097c1b64b41894a129c2508cfe967f18ac82f4b0d8602372a3d0c7330f41209659f8497167120864108b3c903707cc11140dba0f633cc83a882500c2206c2d690a301b6208659b84991691036e83a8825103616b403090a3168e33cc2498067004e006c23880db1aae1bb206dc4eb00c2036c067856309f22d040328061161a2d24722862d1041428e83a8825103616b467984a70dd933d62598cf4a13f177478f4cf399e641ec29f9075104a019c030881b0b5a427a679d075104a41ec40d85ad092641d4412806719ea33cc3268820a1431b041b4509f967a33c667884b7097233d2678ccef097633c284ec5dd0b31426e2ff8620a1331b3c2d350978dba345a83bc1f30f2533ce06d80cf00ce33cc677856320de41da84ac7270dfd3916213851f01b6035c313906f0bf216dc7228484a1271aac37f50918bba3e5a847c6b105693b5e0e68ed68e0b1b7c382508d89c21992845c3071b7942260548512a0cb090c8324e459c8a134a6b6c3cd1ad9421e21384d29b3b07e46ce50858ace161276bc0911dae04da7aac017000e3d52841c03900da112622487870e7542061a0841ea0ff1ce43e0847ca0fb3884196507781b6035c033806320ed41ee03380630ada169a83cc6e30cde1c1283bc5f90aea169a725ce4b050941d683983a101b2035c032806307220e3c37b835b07ed41ce1d08d5ea0e3044c6cd506f80ce01943418640a0db019c03285ff0c7d41ae39f87c7094211f4004806ca0d31984331863a879f07d41e750679b2a05b2832c2fb0ad11cb63968284a0c71b3c3698258a0c3108c24b847ca0bf090c82ec3090509416e0af81590bbe164282cc5451d4b3a943eb5057808a03ec04047d18a2e13b426984470f761f4282acd410921414e29d84909e3b1c7c78e50518c0e18ea827c501209b10ac274504b822a072c0d245c78b8e070a0d3c5b9034d38b6101830b1c59412607e81d50155411e2bb84390da941162e48d24a0870154266847289b3176426c85ee908b197436a4831908a20c40988864a0831a0c38a503f8dc21b9a81ec56d0da940ee35f8586a0730e646b4501187c6404281bc4410ca6185281ac64f2067185c35e86e8a06308247ea502f8dbe1b9a816c4e10a2140ae2ff861ea05317f430a4fa78c42187c02b8fa6a04f1804162866689ef023427b4fa39f460da2812c0a905e1408e2298465005d39de00e8e76a0430144059501f84b6185a80ec48b0c7d364e6c9806ca03701fc15b501998f22e6416c8c908d47150c3514edf83e23b7a80bc07f033540562228614a027178428750118e421c62807c0331eaf147c7ab500d806601b470587fca01719f435c44d78a3e109c2428e4509ad40260868560a00f148c2138631090940163188482a007022429087f8a0030c1c1018dd49fff03c40798c3c9ffb03fc17480ae9ff7083c1de81ba9ff304247e64ff782123fd610580e29fe70c34173824b05a53fc65cc803b175d3fbe02480809303194c327898092fb1924326864512f93fb6243802e9fcb018c7f24feb89de13b45ae4fe986520ff27f3cf4508f93f9603385a89fc7042c07e8b629fc314642508f4509053f7e34f8de09fbb00cc27780909fb7014c0af4fd99c4e151a7ebce0b011d3ac60208eb09fab0c5c0714fd38b0616ba3aec4b10b061d740364fd18226045c5a6475d8eba04da7e7c12703853f3610480e29f97015c0174fc98c121b523ccc2f906561e647034fc785f2091416b82be9f8b149c314847e9f87370c1964fb18a663ec26dec1f31b7a05b27e0c3bd0ad53efe07f80ae9f7b0f5c1ad83c09f77178405481ec9f7314f46934fb78bfa185a7dac26f06e5058e08d81ba82bb) (ReplayFast.packedGroup 6 0x16a42bb84908eab43ec3aa85f8a4cf05cc0ca526582ee0e424a2c951129616b44a249798b5a25e23a9c05f0ea5498e08e811f0da9498606a80df047945be116916ea4bf08241fb525d8416079a92dc5e10a2148162ed85cca28318048994c03992e0ec46014da7848e369a89bc3cd1af9035e03180d707ee0e4288bc57d0b9d41b60be85aa87b71ba46bd9204804f18041658667004e0f6c0d985db222e0f1418f8713042e3bba1edc3db059602a413982f29a9f37b43be40278c020b2c33386d924b6009c0d985db222e0f1484a8d3920da3ad2013c3db0db20b2c300866b0cce14dc92d80270bc2450481284df247a353c8fc906d1a4d0f6e16586010cd6199c29b913709d10f661ec83da804f0f1c1e081ab03660f64071802709d247a42059024a4b7027419f82f0a4b305dc1cf9016907320ec2d6883892331914327891893b7191c4ed525787da35da92ad24306e549462229250852f0a5c071525391be097c48f525188862582927c3ef0d121c5a926c5df0b2543ae36a860b8c1243aa146c60b0519492e03f82b2a49311542cb52478fba1e12922c39b235f1c9c8d7524384ce09d401752418366468291fc48b098948f63938d16a47737fc2a2523980fe132a341c71f0d06410435a8eed0d6548de26a87cd0e8948d637586bd0c2d48ce07c869f05fe1e7a4afc4450886257a828c0a521ad411e24590509e4f3c9c82385771d1e182421d43a987521bd22aac54d0aa939860338e60a4630ea46af522f8b4a169c29c85f8a45b01340af522b81be1572136c57704d948a62bb84870875489e2bb86d4a44b363c3e1522380a207aa910d0230c3d487e19486a4864f0c9c19180cca43b15d436a521b825a079a90cc48b09990a36146863ea42f0e7c6b85215873a3e4a909c48b0c7548460f381eb01fa02ba907c3d72221483600f802d08e1482e37586bf0b09482613c8624a40f16b442a52058dc22472901c90d11de16b4480480781b6201a900d1f9078135be0858d6ea3ff47d41e191fd8412079a8fdc3c323f30d841b1802e8c0b181412c51f787f630928fac1e703d603f411e51f38782197c36a51f1826e364410f50cd8db243328f7ccc7196613c45cb51ed852617fc31e51eb869a0d9a89ec12d227947a636c8d16a3cf0a7432051e5833e16fa8f1c6c506cd10061948400a3c30d6c1f683c2a3bf0d6c1f683c0a3bb160c37651db87421bd28ecc66d0d49475e2ff8622a3ab097c1b6812d1f2d119e233861ea30b461408d83c6a3a70d6c81e51d1887a165a8e7c5d70ade16447d2842b00aa11ca8e6c60504d218828e5c56f0bae16428e4c60504d618828e3c39f237147161ad83e90781470e2eb856f00ae014c2cb51a5864246928e0c4410c2935be2f08d6ea37f1fc43e4447988f20d9a8dec05708e946ee37086eaa3730a4c88851b784be34328dac553211146161ad9184a3671b2431d51b1868e1aea200c40123620b927c3c6250c4211ac7c34d6b879635aa8d8c1cd06d946be1a284189c23384435d51ad8b5a227a8d5c5cb0da946a606e8234a34f097c89c51a58436100272ec3471cb9468e2a986b2a3430d6c1eb83c2a33f0234171519d809e02b28cdc33d05dd40fe322903ea3330a4c31f518b867a462a8cbc131225146567a182f4a32714ac29b86b8a25344a42c451918d96168a8c7c6d307854636262804b0999462e13982eea26f10ac89b518986b6461e1f583c0a29345240de5185878e460e1e0820f0379460618f86b8a2ff15b42d148f38c9e194c479517d823216927bdc5dd08d23dea8bdc39b072145e610783f6a2ef40fc48e45558aaa038a8bac53f0d5145ce2bb802ea2e30cf417a516f844e038a8b6c7210e2945ae0988dfca2b710e48ad51698af200ba8b3c6491af545962d68974a2c719bc6bf5161871a457e1068121037945760858562a2b710ac30f51598c9e1a928abc1770b51428685086e8a2ab0fb438d515387da1c628a1c5672285454631d914f8d9e168a8a6c5fd0c8618528a5c35b07d60e3241ac13110692d062bc86d48ff72d043fd51498af205ec2d5514781f238c27bbc48b1eed451602b8512a28704c42c3514188d609ec3114d7d8cde35f289fc20501c544f612d836ca27704c41b44dbd80b636f289cc13106d944de1398622901b036c406513584e61892899c2730c41162e098858aa263046c0b0512f840a08ea896c5291b1544ae79f85a4a2531b1c1b4505981e64162759c2751d6538060fb8e009b5307ec6d44ed181e63b426d3c1fb1b4d01ce07980728f2f021c3cb510980824422893c64521b1430e07a90c2a0d703cc83547d1884a1f42892c5751f19400602e9000a24703bc10f50af8a3617aa7f0c0f31fc1352e1008d4a8f3b0c1c3ce4e3581e238d2854c115215d372e01e90a899c7372c67141a783fa069a816c5d9205940f636d903ca00b149c80249818c8a2602764c0ed1d913fe61888ff89e9f00ec7a74f1181da3c4215ec3030579385e07b8e169b2f03d46cb4e0d8a3e38322f6c2030bd920160198804a1d3145c87450e584224392890c21121a1436e07f90daa16700ec85950898bc24222840c7272101447e3218fb69eb7082c7ad480380b6200a3fec0e70ff9442e390910aa0730d541e045c78422171a0a4c1492071410638f9040a23b084479e41e3809a078a68ac3151a29))) (q (q (ReplayFast.packedGroup 6 0x11ca6cccb5b16962d345a98d9916a939360f98e4d02cd4ca62828f42a64f1efc3a6532582064c8e103823ca64303dc10f4d59808e35623fac04702bd195e315905f0f2a1fd432b531f9ec611fc98ec0110ad3005c2b4531b893a15128dfd1bf0ced4c662708f5ca62f0f6481c8e4308314c560bb819aa62703c483e806c9ce3015c738827ea623182406c8d70a61f17fc8cc530d8a2e151a985c5a30b4e0854071855900fa13328ccc48b23314c2602b827ea60f0d5c017813d06e9486603f92188c131824247863ea60b14d427453038da61692980c5e7034a1dd43f55193868a0e6c815c293055d150e2a18cd09bf7181c31e4deb8ae61642458d1930cfe1992457c5571bd522661f084168dbf139c2e64269913209a436f88b1075a22cc6bd91670c9e22bc84d88ac8dbf09a47b688ad068a1c9c35a86df075a22cc322867b115d1b7e6bd86de84d309a445786e3205622c439383450d6a19b438383cb1bf540ae13488af22ce1b7e1d688b284d3006c1d688b31af61b7c45886550c9e227c456902b08a609a413c802f105e05c424592ff8af2169a36fc3ad11661b7c39383450d6a19b438383cb07360a4c1c884171a660ad297ec39d045e105a97dc3951ad14be61ca8f16a5ef1c9c20e52f580ae4a52979c4fd1f652bce07880f915e54bc6318862b197d441e17d9106a5df3d4c976c52d0b454bae102810b1b7d3bc60f086fe9c7b075410281bb00463d7a15ecef11c7a0af2974c425008600626d2c2091b4938ae02c8e2a9a6334c43918562a5cf03e419685470fba1ea2959c035022a071c07781a5256601b2972c20121914b8e2929060a5c3146483041398ed2363c09c52df820e018410b8e62a5bb147c213847ca5b704540f881a49e1f12c42788f0e84af0b4c12b8664a5b307dc89152d78242448296ac207030e08da3aec0350eb94b4e20686fea5a3108c24b92cf8b06111a966c6010ccd4b2e33e86b4a59319f433350ef8bae43ba963c0f100d94b160738f56a51b096c1594ddb8a4e090c6ed4f7389a21992404c5df1ee5009612f911e8037019c03280630036009484c85a70d961b4c946839f10114b0e368838ea583175c2e652bf8e3e1c5a95ec2b905dd4aee39383410d69430e01d90c2a0d71464835524f8e3e493a92dc0a924b5372e0758dca9e9f03a47a751178bb6445a845c05d21153d260fa8f48a51b49ec1c7922725194ae66e682889bb718c46ed905ca56f12b401c806c9fcf001c1424169a0d612846a28169002a00147f34d9d810a367295ac0491ac949de139909aa40b011c0404fa98c3e47348114f75821637ca343c6871ee90f9e1898ff687cb0f9c1f280e2900f01fc13bc177033105e6028805503c9035e06b80db84ee0e5c93b40d781b6035c054827322e1035e06b880701b63ea42f091cd02f240ac30f8603240a42640bd802e9043338c41052059f623c84285417981b63ea48e6845702f217fc367802f23ff05ec2d3928b0b4905e60bc80db1f52115c36c92a09beb05ec1c74c759bea0e320d4c5210b72421a0bcc1a90c4247fc06b8c752512036c8e68fa9240a115c01785e10af24ad408c817923e94ad67d885a68353473406d8fa908ae00bc0948121035248ba955c1771f1a4a66369838ca4df0cd434286b688cf03645a040d781b6180423380d69f5311ac90440d781b647fc90291cd0c02187c310846b25123ea427c84db247a49bc1cf80d6a4df4a5493780e322de0d1c955523d866a1a0435b52058bc21b6484a51ff81b6180430f845708d61b6491e85e1240a201c30091cd0db247e401781af24c647fa902c0db0c02187c2358457239a4814032839f191948168fc802f027606bc2bc816e81b7450406d4cb781f602ba407c5db24092036368838c81b74a6465b86010c3e188422c846d04b609a4935880d01b6378c4075299996e4a62959c7750e754ac61cf9264a55f05dc2d352ad842e0fda902d2050ba617bc10880e2996f18048e986d90c02187c3108279196d4aae03d810ea553041c15a4cb7996e11c2953c20503854a960f681e902363f6a951c05502bd32de1ad9226996708240f24ca5805e06bc8fd443b8aee10ea646c35b1ae131de33d866698eb180433d86671a2a18f261fcc77191a0b645ca4c35994a32cc3818cb69717085c1e14b7b96f631d45c582db187d2dee5bd82d705ba2e125bdcb7b05b230d2950c0d92439445e0d89116a53f0c341898666a5334a647b64c8b81a248aa620cc8b171a0b74620529d80ae187a764c03f1d914a6e1aa8374a53318047d39288a52f083c0e15295885600ba949c9270b5a24c23d9c6790f6a1eca948c167001a1fe28adc6010cce19ac33f915b09d14a3e1a082f4886f10dc274426d8db24a1c36c8b4104d94a36031802ea51714e424852898c023e3c335824b24e54a1e1a986d489bb137428552858af204aa941c1ad0b9d3f8601b8fe0a503036436a527f806a01b293ed2731f1d49ee1c781250da949e606980d107ed310e6468c4305ae31da592c49f09722c9293bc6210da20dca939c66b0d020b4a1acc141005d0d5e1ab8359005d03661ae927281af019406c80d6a4eb15d4902527386be00ba938c52f0ab9391602e8e44a4bb49748fa526f835204ec11381e4a4db15e41af86d4a4d7177c2b9802f0286164a4bcc9cd12f226a2934c1771f1a) (ReplayFast.packedGroup 6 0x11862308f1ea3471c7c8d14ae3867a1ad2570d3d315c20b5c57153d385b20b6c58053d185ae2d5a9e7cb510c262d729e6c1c9043d4dde3039376a7970a4c19e82af05620e7c82b82f4a79304fc0b88198a78f47ec1639200a3f700bc0dc91fa86c7180401582cb06c63dbc76c83c70a6e06e427453c58596438417980ff01594f0e1df86d4923327f448c8ad0a7830ba43c553bf863e199a9dece0b0ff94e7625084ad27394eee29d8e72a76f1be435d539da73a2b1248cc4a11589244e204838a92232464488864912254ebe24485a6951703cc0788a8aa727044c0b551bf8f821f7a42ed1bf090501ee03d9393276a35ec9db93af27264ed42d686d910f621748cc912711014ede9c993b727734dbc43753b7a7264ed436c912710d94ed636b88729ca701c472992dca76713f4080852b0abd4ebe36d939310c54eb61658fbca74f17cc9cc539d9572015c9d55393873e4e4a9cdc4b115714e4e03d8aa2a71f140423b538b899613349c593558a0a1f12976c4bd15714ade36c86d70dba245409888b49f3307fc8644e6d82120bd272dc0f3256d384627790589aa31b2c2d24abf8bea3c72559c8b30262269a418ce6d273a1b2c97780e28d0b1b7436b86db24061b6446b825f138109de2d689a0832b0e7c13b407b825a20c49c78685032a2acc03d810b1f312ace9c78195157e04b455981751cda4ec255fd39d0d964e6c9764ab3a73a1b3437c93a701c5065609686f90d760d1c0ca86f90d6638449ce86cb1a76396c071419582ea065473682ab032d1a16418868510aa1b6436d85ad27251a169c786d71aa2128c25a84bb095e21cc55993550d092ace36c86db156627e455f93a980963a4a342c12d0d0a01d49d493ab275e4eb49d8c39f032d4ebe0c88a96a75b062454b53ab8db21b6c74953a98d96169c0c48a988d0b4e7437c819513e627d42968d2301c61a1419a86b4a6ab1b6436d807b13e627e42ab846e9aa304b436b86db0dba25ac47a8131114a216c9aa86fd0df208b41a38d5103d94d569ce86f90d964d549cd85a30a5a14ec359539b81be1be42978d3aa6ab4e7436686f927364d549d3c3350d6a0c7c18e8e50a7371b2c7c6538f8dae4e3c9cd8976a6ab45bc071821126a94e6e9c786d90dae270436b865113954e3e36c86db27364e3c329865513594e6e36c85ad12e2193c4ba53938ca621929c7c6d90db62594327896890634e948cc927310624e3a985c6d90dae1b6c4da483190621be419a8e158d021ad2418d19924e620c49c793a327264e7436580df26161b349cd85a11c294e6e9d193930d964e660be85a49cdb1b2c7365393a73a4e4c0714831a73a4664939812d0d9a1b2c9cc8489051620c40bd85a50256084407193a3271d49ce36c8e2090ef192443b4e2190de191443649b3908e097c43c4831a73212242439199273a04b437e86d90d921b3437c86db0dba1b2c01780792736038c0be85a50422082c2f98b8b042e079c1c68c75106226cc14f86bb1d361ad425e8d2524e60b549d393a90b0627cc5428aa71496297417e80f107f638829d4c6d70db6219a9d3c64510dd4e6e36c93a310fb4e3c43e886c93671b6436b86db0dba26ca43ec64f0c8a21f29ccc6cb0b46169c10a939d0d924e6403e80e30a7a14d433249b5935e26dc32189b4a71f1b6436b938f1106190c43c53998d96168c2d3821523324e7409686d90dae1b6c36e939f099a038c985810b273226ce41889b3273620ca4d9c645136621f28ccc6c923314e9609688068d131a2435a4807873e201a4d9c6d90c92193c4de49ab8db21b6c4d986490c9e26aa4d9c6d90db626b432289b2832b1b2c0ba85a5041606529d1c6f9274315648d8539f8d9612242d1852f09994e76365806300ce169a9cdc6d70db61b749cd8643136e04c448f539b8dae1b6c36e89b50262246a45dc8b90c8622ea9ccc6fd03da4e2c0715397866a0a3c15a539587ce1aca9c9c6f90d96035424485511a76168a9c8c5590d754e3e36b887ea71b1a147ba538b820203ec26652d180824b429c4c6070ccd39061028e40a70f0efc88e91f2a70b181c3458666a7070b2c8ef536f8c0e0a4c9b74f298db63ca27b3c72107c63d9a9c0c3dd08314dfe0b185cca6fb097c819537b81b24de630386d4a6ef1a2c31d40b3809a02ca9bac68b22154dce081823688cf119c01743e78a7a0f9a9b8c5f70e312e2e1088b8aa6df1a2c31e536d8aea10da60dc0f301de306a9b5c3fb05fa3712710ce211c314da62b692aea6cf1b6c2eb86fea3e3044c0f991f09bd7177c6f54cb7808a32da9b2c04f1f554d8e2b68f8ca6c301542c851aba3560f1a63bc60718ed4d7e27e804d1f554d762ef8596a6b70e5c78b53598cf63d2a9abc3191ee94d5637e81e6a6a735f44425351860e0a226e6cdcd22054d3e316931e9c6f18b41838e368c130a34304802ea233149c88c4449807210942788449269b039c036475983ea03dc3ac53338e420f9438c4ee185424cca112c0e9039a42cc7708224a6971e0c3d253498066023a9a3c11703494d167c482d2a68714d42e4904ca68314d4826533f8b6e06f299ecf890ad53886710832aa6771dac0b6533985fa367a99bc4270a3e11fa995c01d26554cd63d38d96a6670e241c18416a6631dd43bf532f8c3a4c223ccc24505ae1e62996cb5716a23a445aa532b8056)) (q (ReplayFast.packedGroup 6 0x392a5fac7c70f9235146c6816717e7004c1424bf18fae1f4c3b5929097df12845e8828697bf018472c4bdb894a2d925ecc3af038a06ea5eace8f1f952f4e5ac838316952f463168b68979f14745b54bc581e601b25e1c19116b12f060818b8900c2146402f8bc30022109c5b08bc5178214dc5e7862d16a60c7407181ef04122d6c86f8bbe979f2e2428c8482978b2dac5818bbe97872e2428c847d1783373c3eb8b890a322edc5dfcb57177b0aac5ac4bb781f21a842a54bb196062da25c4c49d16c92e1e16b832c97070e0c5ac4b818a4e120a5b8c205169d2db61bf8b589667021c6794b1b963e2c6a590c6310a4e373c6f4847f002e417258fc0f90612128488c4b1d80c2041c69c4b0f8c562c3c9f74b1b95be2c661548b58962f2d2c58ac5a116cd2c4e1c08b5896232d3c08781f51a722d6a587c003001e364a037c0890a2e01ba584c5a116952c1e3c98b4a960b0fec5ad4b038d3e03e4314849f0a32120c6e787d70a952bfe57f8b0185362d6257fcb690c523f845a84afd96ca128c5b44afba0ba2d7a57cc18916b12bde31884230a4e121257ac09d03d92bce38f80e30d0e3c7429786b895df1c7c1f6867d0e2d2bae5758b3709423392575c49509362d0a517c87308bf481c431425384a618e429d8fb1092210d4335425380ca121c12986cf0aea15e43358d2508be0a2c017445f8aa6117c03c84ce90a30dcc6b4805302b5094e12982172731094e12988510df21aac0be86390a7619747d88431145e0dec36a8b4126da019414582a3005e117c2674a2f8c723ec42188a2f00ca01e441b4a2f8c723ec42188065071a20dc267930308be17cc6924a01945e0b6c5004ae981de0872573cae705b60b5c5b84ae796da0b645de4ae593da0fec4f848518c72094c7d8843100ca214410a85f31a4a154c74d829f0542133c22f883690d3253444d813111d120d641a886895c3167c36a485184a610c431c8fb110a234942a98e9b053e0a8403284cf08be05f441bc0d9071920ae41d882b026220da428c5752731213e2ed928290971c7c9b847678bc2142a356c6ad176213c45b146ad89e613b45b042538c720c7429d80650d32212c35686ab0cd61b3c368843504a60f04248817d071a31d415182ef15ea213c570885115ca30c45e18c4d18761694108876717f52b9624981ef006e01b457787391bda36e45728fc702da2f4a572cc19041634da570cb1515d62b9c583484f892610d436886cf03de02245708ae5109e016c5738b19161e2c5c588851721bd2b9e1228ae715d236cc3b48ddd1f8e2c6c1818af187620b02573c2111a6d213e4278ae695cb02240f780d1006e2b94079851700da38ac3a187dd0a8e13ac2778af105f20bf45c18dd718f52bc65788dd718e20c0c64a4af197020c0c5c34ae595ca03c45c48c99183636040288e3d27b92b9601b806d15e237845728303192d2bc63a087a70e7236e40f78af118e631f45ea820b0422365c6d98bf095cb00dc03687391bda07bc1228af31bc20b041088c0295c3124c5708fff15ee2b945e28c33189e30f42d282110ece2ff2572c0890a2e2b9257bcaf718560bf46164af785f20c0c61b4ae580b207bc06880cd1c5638c46a28031000a00cc27580af02ce2db2570c08903de03445808aff15ca2c2458282f900b6145c07c8e310f3e13ac6eb8ae095eb10f42674af380b201b46f087391942325c181900295e302246398c8518fa03c429082fd1c552bb60798ea526192ba65788af31bc1213e574884f15d9214607880f31939213e07c8de0909707bc31c853b0d324dc476c866b0d9e1b4421a849109261bbc0be838d18ea0a7c1cf839b05461aec69185a50bca082c10883c91096213c4288c0d160e00e457a485180862bdc58a8b1f10a22bea57bcaef18262edc6108bf50ece3062577c0ef00da1ce46f68db91c262f6c7e38bd2909f31445998af71845212e425884f15de2bdc60893e7182d2bde01b80ef00da1ce46f68db91c262f647e38bd095df30e46178c4b17821d9c5fc484f8072213c5778af518162fbc5db80f11d152bd6077806d0e721d046dc87a71c262ef46cb8bbe95df30ac6048bbb17ee03d4745484f8072213c57780ef00da1ce43a08db90f4e384c5e68d97179d2bbe6b68c14909f09144278bb716264f9c5f9484f81de378470d884f0e72184c6dc816d17bd212e57b884b15de35b4590885115f92bbe58e885115f1212e5808af515de2c0c1fd83b1109535b6309884e9627022402d81171b663514974485181ea3782427c879109e21446b6887a95ef2c6457f8b1315ee2c44587861307f62142a01ca6300f6285aa00c4231f894ffe0f9816ca7fb146424e854aa7f72b74562863114e54fe602b8476a01b039c80653f7809a05829c7c0510db21b6c9c753f589da4c349f9c7d50f9e13529f8c05502c14e3e215938ea61b13b498653ef861201ba563c0f3096e3a942a54a75958201ec5114a7194e218ac3168ac694e329d43148a70a7db01ec4f24dff9bfe151a882c051275506de0db9104a7d719ec6fd53e9802a11f25dcc2110b8206fa41ac8351091141e080850724e12ede5dc8bb727cf03c46f053e5824e06ea902c10724094f8e2c1849710a54f863098964a7bf4a7c70a53dd825600ba9edcfa708dd4f6614982b4a7af04c42c453d5852649929e9c3971ad1) (q (ReplayFast.packedGroup 6 0x2ef60c48b6312b205d45784b7187f62efa578c3d316a606245b18959018207bc1838730818306245b1895907a62d4c04280c1169a08341078b4b17e62d6a4acc0f301ee308a0bac62705122d7c1e98b5315e22b7c0ba84bf16d22d743158b6b0cae0a245af818916c60f4c5a9805d03de25645b880cd0ff21f943e9854509d634942db85f30bce2d9a5b8c3d3189e2d4a4acc18916c62d84356842508674fcc2a24175970e2d3c1448b5f03122d8c1e98b5301be03442488fb1004210a42198b610a1a02040448feb02ea2d2c8458b5b041e085c5a685d516ce16e44ac4af195e20f4c6198b5295e32d945b48c510006313232bc08701122d543308b608513195c144479d892a3ba2144c18916c60a245a58b65093a05d442a465783122d8c28c8289169608345a6808503de0f4c5a9805d040e2d3c07b821316b60c1c06687e51baa373c10a8b6701be0374249874f0d3242bc24190050e02189c34b8b6a851306245b18657169e03dc28c83d316a601740f7879d16b6083c5a6808515e20a246ea8dcf1712120a144c3d316a60bec5ab818916c6195c5a7851901ee05a41444af187a62f445a9479d83122d8c32b8b4f0a3203dc1e98b53060e2f445f9465783122d8c28c83d316a6195c102820915be2d345ad80f31b9106260c48b570f3a0a265de8ade83132da43ce8adf170e2d3c1e98b5303de0bec07a8189092613042618b5f16ba18b4211931f1d720a220c4c0df01a2158c3ce8adf16d21a6458c8af1031234749e7862510ad06261e98b530f3a2b7c5b48b1916a2090c19082af170e2d3c07a82fb00ba07bc0c48b4b16e21e8c6cb8b5b041e085c5a68b67010a375487a82890a420a145af8b610c4e3ec25b8c3d316a60bec71c4af196d21e7456f8af116e2426c5b28d2309462d7a5b8c04b16ca128c5af84291ea92bc65b48b5d095e2d923cecb6907a62d4c57880ef169e081c102820916962d345ad8b710f3a1dbc6a280071b1a1cfc60d862726a130e6357856295e32bc41e98b5303de30e45af862d094e4c7c619c30716b630cc6ca8e1a987330e45b0808915e22d94628c3d316a630ec5b384bb1c361ce439e8db9200230cc5ad4c3987a62d4c57881ef1872124c25e8b5d0072312c5b58c4d189f0c043308b54989b0f4c5a9805d03de36dc0428b4d041a2c1a625c309161d30e61e98b531f62189c61c8b5d007212cc03687391b5e2c345aa86070cc218f261cc4f919152bc606f80d1017a30e45b58c3b16ce14942908b5f16c22bc424984b31f622d7427c867b0abd2bc661c8b6b017a2bc461ec7391c3530ee1e98b5303de085410b8b4b1c462d6a61cc0bd01960f4c5a981ef0a522d9c10a8b068513032c1e98b530c5a0a22578cdb91bda02f41e98b5303de30cc5ad8af116ce08547118b4a95e302f406583d316a607bc2908b61160e08345a6866116aa091c5784c3781ea03c4611cb4f170e2b7a608c2ff18210f4e58083d2983701ac03880f30966129c5b18b5d1a462d7a1e9cb5107a6308a5b8c207040a306a1e9c73315be00dc078806b0e7236e46198b5907062da45a58e8b07a62dc45a64c338426083c60dcc1b169530c65b68b5a985f1dc43e58482985b1f943e34c2b8e662b7a611cc2116ad0f4e61083d2983736cc5a643d398462dac56f80ef16b607bc06f80dd16ae0bf41fd83d31b8e1c043d887a7079e370419783af05aa1a6468a869716aa18e41d88b5f265a2d3460d821116cd308e56f80ef16b630845ab869d1b2e1e8c580873d1c322d42610c29f16b10f4e07783fb1b120f4a60dc0ef03de129c292875305fa0a645ab4c118d3a0cba3dac06701c63f5417b831b06222d545a98b57048e304414287950f6a3b6a60cc5150a5a2d8c25c80f30a95304e0798e2a850f129c3168286978704247394bc1884a13525d8c2a117622d5a5c3c7330cad1e8618e93ba8e670a8c5ac465796ca195c5a98b690206018460c8b5d095e1e845b185310e662d7c2118b8716aa40c418c8b5b1ea62d9c2928e36970f2d4c5b4873316be18b460c8b5d095e373458647338f422d8c26087328f43306432b8b5316d2040c0308bc116be14ec6098b550f42038c7398209040a36623d0c65716a62da41898b5701f21a8458c824706022d745a893cf00860b5c5c387a104c51cce5a9865718262d541238b691832040c5e18fef01022d449e780210062414c3138b0d0f1a1ccc5ac826305564f4232bc65718332f0c0258b690206020468e84bf16c62f045af465796d22d4c5b58b5d18322d942578b190cad30665b4869d177d195e5a893cf0cad305e76a816c982b124c259849108522d72609c53b02060184818831916b6038c7398307040a2d2c5a68db30ede363483d8bf8982318b43158b5f1d3a2daa5f9c1ff00b630346ea8d9b1bd22fca606c00d001e392a58dc69f01f20bdc18d831716a62d5458d8b51161a354c5c34c0b8d3e451a1c4cb4b07122d6a604c10d16c6146428d8b1516bd300e01b906700d51d3e28d8d288e570ef403382170a723f54072872b16ae04147f98adf16a21d3c78c8b528e9f0cec68a472b877a171c10b89ff0e9e2d842e481c30cc61caa3a7cc03077a171c4ff805b0e9e07147fd801d00564dea601c05b1f624a2c5b0802b1ff607143a74bfba1ea2fec5fec62b16d12fee82f8bf996322d425fbc015002e) (ReplayFast.packedGroup 6 0x256401580070922189c2bc812316960c0408889ff0402146c6cd8085181a2d345a981271845001e249816b1a8a1cfc3568adf000e2d4c0d38b570ad330dc70d41a7818227fc2b4830f10022c140d38b62800f1ab456f816b1a8a1cfc3b78d8d09260c043c6800716ae02f42b446ad82d61dc43ee8493170e130425f8b4f16c62d745b286ad15f22d5c2b48947179d001e2498301000e01b23c6d2c7000f001c141416b82462d2c088816a8ad3048c5a581110ad20c4c1878311061a2dac5a98b5b16aa2da43158f350edb1db4586456982462d2c180811100460304071880117be03940848b6315be2d3c0f981671b363514001873f177a01b21e4cc2116a5069e28b8b6b18362d82091c301022227fc0908123024a2d34042856918fa0f245b58313063e0c6418e8b5716b62d545a98c37076201743c68b5f0b422d9c4228b61034e14846d5478d8ad20f245b5831d16a60c645aa824706021e345e882848f1b15a41e48b6b063a2d4c0908b4d063e2d6c18c8b550762091c1808c70879315a43cc8b57061a0c3c5aa8b5316421e341e4862716190f26590878d0ad21e645ab830f16a60c345aa824715f615a43cc8b57061e2d4c0908b4d06222d6c1868b550762048c1e4866d1ab61c6c5b38b690e0618ac49e4b2182422d342b4879916ae0c445ad830d16aa0ec41878b53048e0c04627479997b62d7c5908b530f322b7c02c8121169a15a461b8c7d01c20214180802b052230ec2488dd509261cf470d4bdb96422d4c3cc8adf00b204845a6856906362d6c18a8b55186e31f406980850602044406085270eae36a43d381c517b60fe41fd8b4f1e122d625edcc3718222da23ccc121169a15a45908b5306362d6c18a8b5507622d6c5c38b4f07f630dc3cc829d16a12c8661b8c7d02422d340428b2116ce14a45ed8adf17fa30dc8328bf897b731f45ed8b69189712ec5b24bdb98962da2590cc3b00ba30dc63e856902422d3404283010eae1e9c6c68c5116b62c8456f8b87169e365c34e8b68964331f402e8121169a02141808dd50b422d7c5ed8b2098a30c5c5aa824720ba314263ec56901a604845a68301004602e40fe81f103f62d9c5a78b5b1a722e1c18d8b6b15be2d4c2d08b5f17b6446263dcb8922322b7a639cdcf25b915a62b48b1396262d6a638c78d189f377416045698ad230b40908b4d17062d4c0918125189e01744ff86d50cbe369c5aa4c4f93fe313c5b385211899313e4ff85a1189d31462d08b5e989f2d7c28f8c4d908a2d82616c023018203944ac80e30a622d8a2b4c121169a2e0c5a9802301822dac2b480e512b2038c5b1852d0a5e14ac5af8b6716c216e48038c2d0bd915a65b58121169a07ec5c18b5300ba02141808c4d187603346ea87e51b9e313c5af86310ad21212627c121169a07ec0158023018216845b387030bda42bc2db85b916c62d8479085551a493136092812313fe4de261dc123024214a42938b671ab62d7a619c62916d1308e31b86d486030c046108b5705fa30c260dc65d24d930661de8b4c97f7008c0838e6696e3059c6a392dc86032d4c1808b5506122dac4ff865f24d92cfe1018b1d87022d6a588c1f70e9d2c263158309050a1e543ee8c18960b14742938b6310022d7a57cc7f30f962d7457c92e116bd2be624989590f4a2d9c28d81f715e31514275850d1a491e962498b69176e14743d28b6a8d5b256429f8b610d5a206e28b85448f4b086c29f806706421e945888af08f4b2da403387a516b601f469c47a58d4225641fd8d970f4a1e0c40d8b0895e3086c29f832115be043c69c8b0500e5251e29d80c10e570c4c5ef450d8b6e179a21acb5304862d7c82e87950f96149c3188afd09050f4e1898df2855703bc0364297860a0afa0bacb6902ea10c42148b5d052e14343568b630956256a14bc1750042041c040829715f22d2a14bc17508522d745b284af020e00840408435170e2d3c0b2819705520aac1d593cf0c462d5c4a383fb16b62c745b58b87169e07cc15182a916a62d4487a8b3e82eb14e45c38b4f00c2030494585a116ca2d2c0ba8b530c722dac5b4872b07a62d8c083829687a714741e9472b81820bdc17f8af087a707cc02d89590d3612d45f8854a82eb0f4c0ba8b630a722e1c5a780c10e560bdc17d8af197be2d5a395d28b0c4e16845a581f305122d6c4ac8b331b3a2d543958b4c87a72e1c5a785a1169607cc94586270196305a144d0f526a105d65c38b4f0a7216845a581f32516189c03080c1020e05d45b580e302da0c643b78b55031336345864175970e2d3c5a581f317f503060c48b6312b2306c56f8b87169e03045b38215042e08445a58b5b1fa205d2060c18916c6306c56f8b87169e146c4ac83d316a601740f780c11696084c1068b5b169a0c1c04280cd0f062dc411140c183122d8c28d8c1b15be2e1c5a780c1092625641448b5f07a62d4c611820f16b60c1c57886271f622d840448dbc9847306c56f83d316a6308c17d8bbe98472d340c48b630a3625646ce4c1b818206245b18bbd89722da2060c18916c62564060851b16ce2ef461d8ade977b06245b180c10a362d9c10b8b5b042a2d2c1058b4f04223f444ac817596e23932060c18916c625641e98b5303de05d40608bbd16b6084c107821716963f445b38b651b36059c18487710fce1fcc2d98d7f215d))))) (q (q (q (ReplayFast.packedGroup 6 0xf240618b6b00ba2b7c060830900de390c0718b5505122c346d78739020e2d7c2938286820f017456f8c1500ba386c56f406f8612017456f80c101c21454083828716be200429c853316c62d9c5b0869b097201bc58481fd0406091c5a68b5b16aa0ef47f9824316a10a1e253872c820f017456f92b907a5030e02e8adf018206241898b6301c6256428a853b0a6e2d7c5b08e330f9236347ab803716a20a645a9805d050e2b7a02ecbbf16320f3c5b5806100ba2d8c08380c1018614b40718b5105222da434e82f7186e2e1c5a7862b04860a146aa8de905ae1e8c5aa8d97062e2d6a1e7c06100ba2d8c08380c1018614b40718c3706422e1c5a78319063e2d6c1fd8b19265905d61e781ba818701745b18107170e2d3c03080c116be030c0ba8b6b0a62038c18e8319063e2d4c5aa8b5b161a37a43d1910117f105d658c8b510e6610d2061c10716d20184060862d0c522d4c5b5831d1be501761488b690d422e1c5a7805d1696030c5af81750f521f745b284b51c2e2c520bacb87169e365c58940c385f6146424f862d176e1f5c6e78de91db9017617d8c3716d22e1c5a781f300ba2d7c28c849f269d01765b280c3170e2d3c0f982fb00ba2da43508c3700c212d43a78b6702ea01f4395851d16d634e43d28b5b266a1f6a395c2fb00ba4372061cb87169e07cc17d805d186e2da40618b65096a2fc45db46ad8a6e1caa32bc519092a3a7a318cb570d4230dc318824904a22d446f08b548c6314cc5b0853916ce14ec5b58c37000e0e2461584b90c610e261008203071118c602c808905fe14546058e2b1fd600c42148d40879f0ebc1e745ed806e0394036456985f61cf46f4878c89af2edc5b44485969607fc583447f969630dc5ab895916c60304034828910022d7c25380bd017202ec2428b671cca01945a9862d17ee2fd423f4485969630dc5ab895916c60304034828910022d7c25380bd090a0f4c24180650c5a2d4a242c4a70f8e1f2c6a2874321820014038428995be30dc5ab8313061e0c345b58b5316aa18ac58687950f960a245af84a720090a2661b8b57061e2d4c1898b6b0c560c345aa8b0d0f221f943d7831116b60a2400380c10b422d9c3818e2d0bda1e3c1d785b709090a265a58c3716ae0c3c5a9831116b60c4c5b5862b01720a221e9c0c101ca25645b18c3716ae0f4c5b5880101c62d7c2958301084e2d82242c1c316990c062538fc4831304341e9412396da2d4a008d36d0b4d001e4ff800716be15a45a6812702520044293851f189a2daa008c569169a048c5a583010222008c060801116ce06242428b6b0cae14f407184d716c63f8c73a8b4f219e2d5a26bc18900222d9c356876d16a6001c5af812316960c0426b8b4f03e61e6226bc00716be1db45a98b89004612145b5801116ce0f9c5ab8b8715be2f448834485831200445b380230ad22d3426b8b571cea2d8c0038b5f0eda2d4c31886ad02462d2c180848503e62d3c5c38c7a89af001c5af876d16a618c40088b6703121ab40918b4b0602008c24281f3169e2e1c7a98adf163e2d8a0c4c76d16a6001c5af812316960c0426b8189127a2dac3188bf316b60c4418b8b5716aa2c6c5868b630f2a1f2c8038af716c2346c5ae41898eda2d4c0038b5f02462d2c08880b9186e2d5c189830d02ce2dac5aa876f0c62062249ec12316960c04088831f06322d6c5aa81ff1ca9135e0088b670ad22d340918b4b060204442e48b61011224f426b8b6b063e2d6c0ff8d9a89af15a45a6801116ce17245b085b70eda2d4c0038b5f0c62135a49ec01116ce048c5a581110172059c3b487cf0ad22d340038b5f0b6e17247068b608edb1db41878b57186e048c5a5831b16b607fc18a8b55010e0c040888d9a8edb00445b3812316960c0408886ad0eda2dac32b8d9b03fe30c23b6c76d127a2b7c0038aff16bd24f60038bb116bd1db60088b670d5a048c5a5802301822d8c7a9852f169e038c0f9810715be00445b38569169a001c5af812316960c040888d9b0ea6022424d8b6116ba172468d46ad80460304072895901c614bc5b140118eda2d4c008831b02462d2c1008569169a04a40938301022227fc3568d9b010e02245aa8b610cc61b52356c00716be30b45b58c330d59004600881230ad22d34093838c8023001c5af811102462d2c86087710f961db45a9820106020a7c49e8b5708fa30dc0088d9a927b0a8c5b484a715bd1db64a38b57000e2d7c57c8b6b0c6224f40918b4b02220c345aa876d218124f6356893c95f3251c5ab8123169608041808111062630b432b8d9a95db18c42424947986e24f60918b4b0402001c5af83010f332f44242cf63263a1212356c00716be048c5a5811100460304072895901c62d8c297852b16ce352c5b04569833e048c1af928485231ccc5a941a780722564576854716c213ac822416b877a2d52003c12316960c0408880070a2a14e4299852d16ce2d845b18201011225646cd400782462d2c180802b0182001c2488627034e2d8c0b58adf170e2fec5a781f30522305c5a9416b8ad22d5c61b8b6502d6351439f8ebd16d115a60d38b630056001c2488023018204341e98e432711069e01580070922189c18089590d5a2d9c5b2817515be15a40b584b716ae1dbc6a281a71b1a1cfc5a98fe700d915a65b2816b1a8a12dc39f85688d5b) (ReplayFast.packedGroup 6 0x2d6400380091696017456f806301ca019c5a88e190e7236e4063816c80cf001c17d82a516ad003e5ab800705fa2d6c17d8122800f001c0078b53019200245a5806301ca01743c98ade801f03240048b4b00c6039402e8adf1602300c5a84007800e2d4c5b6800e800f001c5a882431d42019a003c00f00122d2c03180e500ba2b7c02c800707f2019c39c873f017e1e0c5a781f315d21fe404281d080cf018c072805d15be01ac033800304a102fe2028b58800f05d45ab800f00122d2c03180d300ba2b7c06080bf04a207e410081f3169a2d9c5a78fe300ce1ce43a18daf0fba001c5af8b1f16d61c4c1fb8e4702d5001e0318009169607cc5a78fe304022d9c0fc8b4d019e017456f800713fe166c141828516ba069c3508b68850b015c2148d648507018c0048b4b03e62d3c7f1805d177a2b7a033c06300122d2c0f98b4f00ce3f8a128c17516ae00245a5805d1c8a2b7a05fc0091696018c072805d15be02fc3c9417580122d2c03180e500ba2b7c0849077169d003e0048b4b16b607fc03180e5019e017456f8007001e2d4c1418087011200345aa8b6104a205d45ae92f51d0a2d420bac283001a000c0048b4b03fe018c072805d15be05d45ab810d16c612b470f4175850602145a6800d00122d2c0ff806300ba2b7c00380c1050a3f8c5a783fb02ce380c3b781c50f6205d2142c00916963a0c02e8adf0e72396a141c009169607fc03180e500ba2b7c02c87f91baa1ce43be876b050a0a0c72d8b5c850b00245a581ff00c6039402e8adf00b2001c0608b631fc604345a78b571b660fec7a48b4d17b22ba2141c009169607fc02e8adf00c60394067800713fe2d641bd824716a200dc5de8e2a848f09245ea400f80122d2c5ad81ff00c6039402e8e2315bd002614382471b5e018c004810d16c6039402e8adf13fe2e0c5a983431c8e0a145aa835b001e0c245b5865f0daa2fbc2cf8b5e801f2e0c5a982471b5e391c5aa806300120d0c142828702122d3c072805d15be016478c828316a2003c15287f9222207c460c428780c63024004428597062d4c1238daf1c8e2d543f480630012039402e8adf1fe62d4478c90f31812031c1848b5b16d649e438987010bd62d9a123c73900c600240868b6300cf039402e8adf16ca12dc70d400996ca017456f800909762da2004c00916be16845b3805d15be2d5c5c18b530ad21e043eb806716c6146c26b406780122d7c2d08b6716ae018c072810b169e07dc1118b5907f62c72004cb5717062d4c17d80090e721f046d78afd17a20a1400b84808013017456f8b5717062d4c03180e5019e001c4ff800916ce16745b284a50bda01b45a8803907a634fc5ea8b5c80130bec02e8adf00c6149403381f7169e3f8c5c480c30f1a0024792879480cf018c072879880c7019c5b18389048e2d4c031805d15be2d9425b85690fae135a033c389050e2d7c0338063048e2d4c17d805d15be30dc02c80c10a5a0f3c5b480e306322d5404384351baa2ccc39e86271e9a348c5ae4435879e0a1c5af80670a5a0304071831f08690f3e5b483cf16c202245b5828716be14b41c48063048e2d4c17d8c37018218ac3da8731086b2d6c0ff8203162d0f3e5b58389050e2d7c031824716a60bec02e8adf186e0f3c5ad84351f62124c5b48485161e16841018b66886b189c123828716be018c5b583cf16b60e245a982fb00ba2b7c61b8bf3169616845b28b6704062da425d8b0e87a70df45ac43cf850e2d7c296838901821ed45b44389850e2d7c0338063048e2d4c17d805d15be30dc0608515071212145ad8fd516aa0f3c5b183d3086a2dac6918b5d007201ac39c8b691b5e18ac58643cf879e2d9c031824716a60bec61b805d15be0e242428b5b050e2d7c033851d1a722daa21ac0c1050e2d7c03383d30a2a018c1238b5305f630dc02e8adf071212145ad8fd527110f4e1e78b6700c6091c5a982fb186e017456f8389090a2d6c1438b5f00ce34e21e7c063048e2d4c17d8c3700ba2b7c1c4848516b60a1c5af80670182146c294852116c62dac5b0831f1b7d0e261438b5f00ce017456f8063048e2d4c00380c113fe167c2d08b6516ce146c294852116c62dac5b08b69086236fc25d831916aa391c6d78739258e3d340188b5d01b243b46914287850e03241c4428780ba2b7c0318c37048e2d4c17d8bd1050e2da21c4c063048e2d4c17d8c3707122dac2938aec8713018c1238b5305f6017456f8c3716d218b42538dd316c219845aa8b0d1b5e30f2148c5c103790a2601b806d0e7237b47e34247848e0c545aa831d16d6018c61b8b690d3a2c046f08b50848f0194060828916c636fc5b08291048e2d7a148c28916c601940608e66848f0a245b180650182091c7318b66848f0a245b1806516d2018c02e8adf0182038c2988b6b0c520bfc6e9824716b10a2603280630642017456f80c116d212e4071863116be2c0c5b5853d0a6e2d9c5b0838917a62dc496e80050f961d0c0614247967e08045a5406380c62d5a083c4f90abd030e2508bc480c72da41e48063018218ac3168b6b16be01be1898e6080c7017456f806f00c60194033847f16a62d7c2538b59054a2d44121803700da1ce43e08daf050a032c241406f81862dac02e8adf0182041c5a9806f1c86038c5aa8289161a36bc39c8e1b00ba312c56f41078526)) (q (ReplayFast.packedGroup 6 0xa5431b84668b8b171429a8436985f30bc0b34bb18a3a2ec26b9c5730b2d119e91384669adb017c2938dd09acb160c4be4d5b97f61652225c5830082112a6acc6d51aab15f46aa4d579cde15dc8b44d558af600ba6a9c51d21f9352e0c78cd088130424204834a9a8314243e24d37848614dc7b742c98c1e0b243334407880e49e2694c06d17a200d40034cf385960bc2670c0851d19264e10783bb27c926264ae89890886264a66fc0f120fa3d32659c0e72231328636d8ef49837306c69b4c9d8b5a232a605c25f1bc52eae02584769753017466948e1800e2ea416c8baa91bb237c4708d7d11b927860758e9093bf147460549d993be278432189d89933237446f864311b5325e3678664992b1c5c1f38718991707940f685db252d321601a80ef00d531f604382f91ba931ee0868562872b40441f1839515ed31c638f92ca8b8f171c0b18bb90b2531462878e290a1505be1af816e84b3183c12c4c4f842206fa61dc56d0b224da461d9362989b05dc1cf838c9897372c6e18dba987710a49454c3981b200bc307903c8d8f194c3634c3784364ec2619c69d07f930c60bb8d12985b0fdc188918098570b143344c238da21b3c610c17b0255306e9459098983347249104c179d7e1e0260acd25086e169a41bc0d9106d09961328271005d304607a832b2696088a41bcdb1106d20ce43388330262211a606c37d0b4d30262ba85f12256355a183c30706063162601c25b1bc52ff633e910c95db2bb42e94bfb827e053c0174b5d83e22d72091c10b024518c61af863097f307c4959479387561e4a3e4c0390f912fde0f98e1297eb03dc9fe4bf381e2386a5f8c20b04791a0e3418d7697df147c8434b33821a2cca3cec5190f39019e086806697bf17749244bdb830235625ecc39b1ecd2f4e127932e935726ac9854bd180664d325e7c18526492f361888da4978b14ac9794bc1838e4b6a5dfc5d71ef11db60ee876c8edf074c3b74bbd841a361a5ddc10126a92ec607a90fe9713018495a4b87822639a2407c575101d2e0e1af927a8eab14f43aa4b718a3a48ca341d06f0d052dbe0788f5689bb176426e4b6d8dba4a1a5b5d0a721912da6332866b0a76444a5b3c4bd1d812d9682590ad21512d8e2b68d61258206f25b0c0fd21a52d7e0298d6496bb03a49e64b5b831e481259dc2d926912026029802f02b23f6c13f84591bd5041e295810684e7012c2618d1d265214146ec827308e611bc21688088523083c7ea41db8422046c0ed82908817102c37f4b3181d63f0c0474aeb89325002143c28715d6129424e849716690a1e1438b31096212a459d4b3199be12dc5984287850e33825acc4291b692d5e37486bd0d8218541b4843d025a1652363c6e70d7a40da1dac6c707692d5619286710d492d4e1909174963b0e6c587c721161d0d0695d8b1d06812d460a784630b292d3e2288590969b47841ad83ed22c12d2e0d085bc967f122c8a84b3d852645ea091c53102450a1e1438cee966714c461c4b21901e139407185f3109d2c7e3458f4a963b14c48d78f810216048a58dc60101ae117430f4b198cd6199458bc3190d2d2c569ca86ba95d317742c84ae795d22b9c5b74b13821208f21b5c34f06d50ec662c83b118b92c3e57b8718885f15b47cb859100aa11cc21784290b4e0df481e426d86a609b2584c72127012c1e2f89124960b17c42ba8f70960700fc223932701212c068f186168e63017c3984aff866e4bda4c5ce490cd5257e4af89690882262a41cc839107d05a628c816895fb07cc10f4ae38da20d7c1ae92208e471c8c5714afb88ba189257cc5a50b4605ec7f64af78e42106c20c83e70e2d2bb60dd81c104221732291c52317812ba60458ae717760b745e64adf803e00a40ad49ff81a646a24edc029005a48347c3847493a30dc47ed49cf81fa02c24c0c5af0fbe1f8c3e0878108fa032405e821e92fb149423e8959a37e16ba4a3c7c30e7611f405e806c927b349468c84c68fcb14842f347c989621ed696c8de705551ec69908d911d611ebe08a875c8f5307a402681e68f4b014c02781ea8f473d1496e4799851635c23cac11f22e51e4e1198d728f230e7c14783df24c91e3e9bf8de48f1b046c0de476f823608140de476d81fa1d3e02680ac880b0a4c6b8926502ee323436986cd0da216942d392790a72085c24780e325020c4403a840505591cd633e92be80bb01744e887350ca619344e7473593a2275430889d113b51cce01682d30632438a398d4010a4e1cd2396ce790c451cae16582f28d1309c48b8463187ae46840908df6866b1c7c19a86888bdb3ea48e68e79204648222b4c17322950d0639383410d75157e3408ee689af11a486a44858df6144a1bbd2f900a64bea0a6c353073205341bb448186a60e647c9447f8ada3e5c9b48591029e04fc24780d921d910d632986ec880b014c024819887a70d4c1cc8d7084df09bc9ad43cf805600840ac43c98a6a3fd21c4c30b1b890dee10881c2850f2bac2568b3c848f1834913406580ca091a142c45b21390a0e3af813684a300740a0921084870b2c33541a789c219aa0bac6fb0a16393c288416b8a36080c3fc4123863e3f32067c1cd26d5030637d81ec817f083c659406786261abc1a5406381ee3c5202ec97d130243dc4c2400f8d2e14dc3354009814a3292003c00f0792) (ReplayFast.packedGroup 6 0x15b45ab4151a0e625dc4b88855029205444ba4c098bae30220a8c56d0c9e2d5c37486bd0c2a10f47cd815111dd330e36d8c3b88fe30ea198c3310676038a656c0d31a591c6e345871a846b035406f8234972317d40714b8f99862e4427784ed171d2e4665684f31721330e5c98cc309e232ba6ddcdbb03d52d4e5a990889cbf193c42c4e5d9f7646946d24e5985660abc02581050101395610791fc9c670d0c7194d7381fe02c200dc01b1ae5393e00d91149c9b006c89f454f8036153a6aac01b1aa9119e00d84669ab7006c6ad4d578036355a61cc01b18712d7e00d8b5e992b006c64a4265803609925fdc01b17f520de00d883696d3006c5b44c1980363062590c01b1641048e00d81228523006c1484b0f80362c3a58ac01b16290d0600d83409013006c4044e4b8036397223fc01b08fd1cb600d872c95c7006c57143c980360f224edc01b13b51e5600d87948c17006c3054e49803643aa57cc01b15f1101600d84049c8f006c9884aff80362bfa2afc01b0abd002600d80089b7f006c6df4bd580362f52722c01b25e9062600d818895e7006c5794e4380364f1a71ec01b250138e600d91fa9c6f006c73c4e338036397a717c01b266537ae00d8dea8c13006c3044e2980364e32711c01b26ad387e00d920087cb006c1f24e0d80363dd26e9c01b25d535fe00d92ee9aef006c98b4d3b80364c1a343c01b0d0d0f9e00d83e68bdb006c2f64ca58036329269cc01b22dd203e00d880e9697006c94a4b1d80364a82136c01b04d90f6600d83d8960b006c935435780360d5a06cc01b01b1155600d855495ef006c9214985803647e24bdc01b204525be00d903092d3006c721496580363fda4aec01b1fa9250e00d8ff8924b006c7af48c980363d4a458c01b1d6522be00d8d389143006c73a48578036399219bc01b066d161e00d8d3a81c7006c071402f803600ba2b9c01b0ae50fc692b89728767191434188a28293006c0a483b30cfa0fc21d9c3b320e605244b2896b075e449c1f68924876741cc4bb897512e20524327910f076628bc90183ed090105260a48bfd20e6161a2decf010ba1161e0a48b050b0e052442b89690b7a25aa42bc58710ae26144af91652415215e0a489770b7b443c5838a2e8b0f052458388568293161c3778148876b06848208d770bca0f2c1da85bc8b0f258c0a489270b0e228458e896e914325bc45089770ace250a450c71f114206846b185e50cfa1c522c3c95d02921c7c84b89270b0e22bc9018d7f181625c2457c8af0e3e425c45888f518162332458cdd30e3e425c47748af92fe46ec341897a8b0f249c0a4895d12e22bdc457896f163a161a457c01b0e3e345c19e90250d9219f439a88b1058a1ae445787148b0f159c2c385e11191161e2b390850b0e10f409688c90152496c0f584d123c92bde4b8896f15ee1c7c84b8b1d957e28bc2b3889f16961794820926895ef25dc2b3871f212e250e81f889f16961794820897291d7067c15c83b6919323248a188a51a1a1bb430985849193159c47a888d1696179481f904111e1052683981488c2f097c58041498292185c9ba805c8d4b006c1f18b1c8c2f05244b88617130a0e5447a8bd9119a442c12f911f0d16260a30bc01b029225c430b83e320222bdc1ce88588c2f1c841f1910b0cda1a941908419073a28bc887414992ba05244b4894312ca25ac3278e0d1192487c336861704b64d6c12f88ea8c2f341c30b82b90bf6199a706c01b12d6193c13788eb221e449c8508967025a01ec3038b1f0d1649b426f82c9005e28bc03a81949257160c1b4492981520bca1d9c3b310b73df437443b3a142160c887414992de05249b7805c8293159c4b88929125605244c18607163e1a2c33384d1057216ec2f2871b07960ecc362901f10b505260a491650dd905260a4910f2406428437485831ef905268878a2f12e6052470681a1113d24ae893897690b70d3c47a8f170732216a494c92912564a4c8874df3862e095c6f9933c9b8b3c0c6e292c892bb257470cc67d0e3e31c4359801b0e2e3bb438a439580360e52709c08b03c925768398e0312b9383634586071ee63d92701d3771a4a2c7a6f9c4370b8a3c1a4c5c6fb0691257602e895d00ba262c6f98975088a45344b9495d92c243644ae4df380ba25fc86c897a931725ac86c89668aaf11148a6409b80364c640dc8f7109c20ef44c586691a72155c04d90b49bd325ac928897e97fb1c7c5fe46df8036355436f802e9bc3223412f88a09ba746dc4654dd18daa373600d8e489b9304f46e3c01b24a9356600d8267248618346ac43ef87de1a4c38b4dc58c1a4c126e1c09d19e536f62f885a49b774a9c0f6492590a6259c8e389249aeb1db40ee815902ba047c6ba4db781e23a12659c3bd037d0d6600d815306b10c261848cb29b6b175c7d04db18da6169a6d5c51908f936a62db84e89b4f16dc0d24da581520bd26ccc1f7043d365616883c69b2701549114d918daa0efc9a24d8d8cca19ac18c93449b1305446b4454f8a9e38ba6c3c35f1899212e1fa884a87e3493c38f92bf0d661ad438a83f11cc9008e015802327a63acc9ad47fd89de1ff26c0c6f90d6935fe64e88d68c6f14cc9b64295a2ca2692030c4bf00960184040804b097e0a2c214829320aa15e49458f8c80c310a425f804b2756018406a80d90922))) (q (q (ReplayFast.packedGroup 6 0x4e48644b3989722ce425884a916892ce659c84b719cd330601584749693082c6f74b43832e415a25cc4b9168612ac2568b4896872d0c2598cfe9957177c2f0846e9827107c091841889431284585437586ae0dd25c9c5dd0a212ca66558b288c5b304c71580e7172518ae672862b0c5a3302672cc610c5231b2250cc6109423192007c00f0ccd2cde6e68666897333a467284b9166d3d4e02a84749b3f03a46cf4f4998522df416d8c589e8b00ac010815a997714b463d4cb1806a00cc0034b2781de088a412cce310492c8e5938cb1097212ac5914cb1965a12b465a4b25964a2cb466884a1197d0dd64df837496532ca46584caf998231b43168cda96532ca424d8cba964f334459384b3195d3d062c286c30c293cde71b8f2581b240f247bc15111ed1b9e81d86e69e3b4ee443a4f1980ea35ea6dec5751b793c562a98f849723392c35c4b5396a636922fbc5f7172125b60a8896c9e27391c35d4f0f81ee47c26bfc0e11afd3c0e0738f029dbb0d5476e44058bfe10126a9c0f91aa52cee0738b3a8bd7146c2f54ef589263bd2776c0f71dd93ba607b8ee882d303bc0b447918b1a1e42659c20f19652fc62ed8f9e88130c442044bdf82162fc22b8c57117bd3c261de93869e0f145c9fa49df85fe277a781c03f1e1d3c060fe9300964315d45904ef7806e3cda4edc01f13b51f960fb87e480c707dc03145eb83ee17aa77ac4b927393bb628c931a9dd307dc1104831821620c264ec8d7193a233a59fce8f15ef015423b49dd86a60e5c149838f0dba05ec7938af686f326fc57b8378874f0e9c1ab89dc8d2b122c26584c500fa158434a852f167d17d603a86e887cb3bdc2fa83e49a7701a415944618bbe11824eecd3b0052371a4ebc9d70c8a2772773c2ed1f7d3b761d38dc925353b6e01b862925893b560ce811903352d3e2288f1e803715cc5a78159005e114400d4b4f8b262d3c5fd46098916182275fc4c123cd3af60718f130bee1692343c71f26e21a1c95f437382a609d41338ebc82a70dcc1bc815306ad3af61ac835706e93ae610b82130b5139e63c987ad1cf21aea759c53f24313a9672386b68c07180c1774cb9a19a035a3c7c78f1f492c965928b27094e32e2750c15d000d265621f89948c17182c31e4125824a0e3274fc04f00a607b274ecd3903d93a6e437864910e13a3615b837f05613a2e015857923fd36362f88f409aab35542e6407580ea10b636c86011eda3c1448e9133239a3a0c7228bd5085a0d6c6c64e85a1363a0e8e68279005d39a62bc817b0b4d1e4608f92a28dd71bac7c1879095c7034c07085608c9b3c7c2eb864d0b4925ce03f839f056d247636c860124d91e4636086e106ce2472326c217245d05ce1ce83e102e60e4222ecae308ba2bec2a985ed099e0aa414e8df48c07467417844058c06306a04dc0d501be08ea03ac0751c321e4432684051cd201d44b98971013621b2458c27504ce22c4306846692e71e4432684051cd201d44b8897310d921460bd885092e70e7c03f93971d051e4620287911379101620286450f2221ba2b4c451160910164b98e6900ea3a1404dc35b073e01fc9cb8177080a201c6468f930ad20a2c72387251f0a121c02a84770f2a026c9174e8580ea0e7c4b9807f272e39a4741c07f073e05dc2028807262a497c2408d8725324aac2d388c909123e1469c93f092e71e44322865312e539d61eb92449cd301d473a8e69068a1c9c35d839b068a1c9c73cc123083d39d692280749cd33e7403a425784ae19a23c7c56f0bae1e3a733c0d101aa17e272fc6db0ade1b52723c5510ab2038a5a8c3e907d6038a4e2c35b0b570e2c1c783e91e250e1e36983870b5526fe0ab89be88d3177423485930b2211545fd44698bba15c42b98bfb08d2166231dc6cf0b3618ea42cd3610b251e4e37d86b48f2301d432ac29327d50cce10b80e280eb01d41998654845705dc03f87910f264c5411580e30912455c4648724880b15b41cf807f26d235849b193c916a24c542448487005e32b44b2828b05690cce3278645138901d620286550c9e194c476885907360a4c90b8e470da201d419944058caa194c47681511cbe0e7c20241c182360702732d0110a7a442a731c53d0626038a730c35b07ae45848d049bf828a00ba478c39b0686105a32ac9bf11e21952724cf7b1609387e4a193149c0b0f5c1cd91b8969b35645a6468d82f62bda199c29327b218f419983430d1a38141f080e29c0b0ad41c8834302e6038a0a6c275029937ce06c84668cab25c432a89be96db37345b64d8995ee4be2587c3291c0923c632489bd11db0a4c303901c91c715dc72448cb8236056a461c4df02e922562738242911b0f6470f468f8c0e40f21f8c68d0d1e038a1eec71f0cfa2c3c39a415182a2052438f8348876b0f74808910b270e3ef21d9c8c916290e661d58340829325dc0a4897102a2449c1f8414992e221541cc814902a20ecc4469127124e0ed46f1825f11950ed649381c518120ed2446c895111a378c12f8d61110d22366b0888c912b22542ef88e323aa230a1d9c97110aa0e640a481510e3e4d9c1d99127124e1c7c79483b51bc637f412d812d067a0654848919487671c7c79483b32066096c89393cb11450ed647683b511e10e6642a814907323622587cdf31b890f8e1f1839d161d34b60ab8dcc96af) (ReplayFast.packedGroup 6 0x3d0c3b6819886d71b9464e825f0c363edc1b58583131211044b348bf909201d445b83ab205e48d412f834111b122de01186e510920eac1a2901b2406008c8c9902f22ed21264248075116d21260118075109122de0118d7b116d224634f92e6909335ec42444f7912223f427b88be91174df46bd90a111aa04c444548b7906a428238ac6110e290dde2b783768c9b15b432648b180463aa2398c4990e61221607b8b1090ff109478343b5876a468232ac04d1ae90a260788288872f35ec1cb89b086ab0b2c9e283550caa00740108db510fe1b448c18f9090ff090c69b84e890a30b2c7b7918707e2003a425c8fb088a240a38ac445088225b21cbc8b7072e245a19bc33707b21062373cb4b1aa91a8e0bd8579245d13d635184f50cda3dca348c5d7181217c46c691d30cba45522f1c56d1ab516f60708d7888db0d6c626445988da116479b44dd8bbe00740aa8dba88cb15b40bb922e87eb15b47cb8859079e47fc0ac43f38c02189423684591e490f76232845319490ea61688b04874f041417a439782621b9a1cac4e1211a17641218b190a7a037c2de438fa77a3bf21b9c2fd07f630421aad3c500a21caa166c21101c50b0e270908d163226b42988c5084eb0b34446426f84022daa133ce47099d094686c886e848f1684263411f9c86113c08f41b789b6038a0adc7a52421055e2ed81b104a10536349869101c505160278ee681b7269c222898e8047008c1a986dd072e2be2011c3a90dba036c1aa935b04ce09d42338145004637320a2c0db02ae4d6c13a82670dba0d5423383971ad209bc0a283dd072a3734306838f029a232c0bd883705320f1c1e1865f07960fac428854f0d6d055e9ad8275072e0d541f691e10e2a04841c641418596461208fd0391c8606dc161855509b9036e06d839704de0dcc0a240db81b60d4c1cb8141029a4f4c0ab935b04ea2b7c7a2811f02b5036e0a280db072e0d4c1f9884b157e1c7c33e854f1721036e1cb86dd01b60d4c5fe40db81b60f749ad825b048d0dd607185f707ea39aa123c88310f2447c43f41b9932a0ac20a2c1450dba0d4c9e988b126b505160a28355072e2d346a182750dba099c23382471f6a096c1ee838f029a35643068299037238e41e383cb0572197c3318de50df61e4c1a488dd110a272a123d1db028a0e5c12383551a86099c94d82750dba119c6e6817b071a0fac3068375230a197c1c78299059e05042f18ce30dfe3a943944247872e05146a18267253609d41aa86dd048e0e9c1ba88cb0786178c37f871113b1120614e8390828b05149e98397169a053456f935b04ea12020a2c35327a640f40a28d2c9707265c6f44b6d85160a3c1b7410f80fa043a5a6c3970dba0d4c12393d31b9248c41ee8872936f26dc4ce498d91a6263404688aa95df3464359420f837e083c108871887bb09bc1ee49d9805e1e548be468d8d22199232ad3c5009a1caa061c03701850f764ec865507b91206240815a87bb4d6c1cb83dd071f09d413383530dba119c1c7860d0d190f769ad8299051e09d413389d906a60e5c36e83dd2536119c6e6811b07860f1c1f5865f0d6e391c67143dd8dba4d6c13a835304ce0f7423383971b9a12066b486dd06a6119c3068141023d0f4e2af8666829b0d4c0a0848107a605dc0a6828f005604f42bc812b1dba45e20a6c14d06a61b741e9828b12250f764ec86dd15de0cd433e871f0e6a0fd4359854f07b9055e0a2815716d927661a983970dba276457cc2930c0e2e0c7938dc687e70fcc5a6411f803a047c0bd91ff15f20e3441b92ac93b3339c43786e113b1339e1a983970dba2ff66b4813d048e371a5a6c28f071526fe29e8b188e2b350c1a986dd16990f7638f867d17fa0f7438a439582ae0e544df4ce58cf6411a3c7d1cf0f1d2bb66e68e5e93b33a6c37442e1811a0b824ebc0e70f45274e7d88ea30cc926560258d1d236202024afc1b30bb615ec27385d28e67257c4ca437386e6107e3068733083d26b606980d50d2d09de4b882771381265e4d689af087e110c4cb49ad8882110c4c648c39a0a25da428c88326a621fa1bcc37913b119263218882874b12448298fb101c2095a1cac455118632821bbc02b0bae139c5764141872a05041bb83a51ad204f49ad835300fe21421bcc9d70c92193c4e9436f85a6003a1acc31b0569050697d92f906ee0de41d291af07c23e043938345272208dc1ef826702820dbc36e83591c8e2f5424384c486f34be4133827506f205041b786dd12273734233485184ce0ddc36e8ce4883f137c3354379a5f20dbc1d286f706f221441c7838d05260f2c439887110ea458c4374379a5f209d413383770ada107c6a6891307c20de457c85d70bf1244e1d292f906de244c13387ad06f1244e14c8912883f051413383a5135a107c37d8378935b0ddc13a8267054e00bc22889ac96db15b45b64ce59b122f544d64b4f83ba144245ccd191a4a13122f7c4e50bdd22164428d7d1336467c45c49b7888a26da1bcc3a506ee05145a78378935b121c26547fb9d461fea4cac9951359277646d865111bd0dde4ee83530dba0ddc97c826708ce338e30686cf23fe373259cc7271cf127764ee92f8966b045c7564825806e1e8a25ccb39097212ec25784b5166920864108ce319ea20925a0c60711c72d04471802e968b413458c41398226)) (q (ReplayFast.packedGroup 6 0xe54029804f01be056c06e82cf01be02fc1168d39044e154444440bf82ae03740ca835b059e0e54024805701be498405f83c301c3081413340bf82ae0e54027805301be038405f89430df63c4a0cac0dd059e055c1ca8053009e037c0adc0c103ca06ac7238f13068e222206ec157072a01247f98d15056a2c440ab839500a6092c16980dd01a61c9c02780c1073e08f20abc0df04963c140ad84bd02ae0b3c1ee8eb91c8d055e0ad936501be092c782897b00ae118458892890df61c9c68d869502ae21bc5ef92a482b7037c782824b02b60f747f9890b0d6d056e06f824b1e0a25ec7e0856b032a19fc0ad86fb27422d420adcf0512f6180436c926302b5065635986b70df61c9c0a2815b03d204ec1048b1281c3092c7e0815a81bf092c01180df05a62c4406980dd01c248f419a86fb0aba2c6c1ca93092236007433787a481bf037c06bce1901ad037e167883500461bbc125825b072a4c2446e911b0042012414386fb0bbe06545f88aef1c324d6401186eb01aa037c4448ec10cf51bae5f88aef1c324d6401184910cf7208451786eb170625fc466898315f223d2143c24b0046446c46e8bf1072a012401086ef26120b3c41a825b1d3e1e941028fc1077e1cd45a28b4d0cf619fc8298e9d050e166451786eb12ed2d361258fc1040a1adc7ce82991ca22c4a5a2cd191d02383433286cf1afd20d62f088350a9e32e40d587a5072920d63c7883516360e52577c66115dd2c4612582d31fe638521cac24b004609fa161c5d9072a0b0a583c12d1d392be612f8efe95bf0bd43588c7a8caf13cc6958656957f03ac63e49bf8a2e13b471249b39ac242443e249b181f21e7c71882d509d632da4cac3bb1f9d26466dc87c10a4a4fa4860498989f61bfa4c3c2c505e525b600e8cc092cf034c77c45738ae6165234bc5310d2d247e4d9883e8c0b31842928c68858f0b1c302491b8a622c62092c1250da9229e1af88a6922f391c44444539e0a3db448e84531d05242e32f866124f9241e26f8c388c3f187c310805708cd11ae00f8029015e057c645445788ae11ac06c48d39696143a44ac60d112a0502444c55f0d65164e469813111110f4e369835d06be21642c9856902b109961ad833d19e63dac7c882cb013a0fac13283d287d30d6c7b593831f220fa413288510676370a132c60d035e373413280a30e5524161af8df4821f02840874899879e15c22cbc3e101be03740118697120a0ce43d68899040e4a644068665168a13a41e78596920b037c06e869704ae13a4016860d06dd240e26d876691fb0554231935c84b30d741458d3f1f12096246ac91f0c86246a0b9c07f05264f640b9834311a923ee1ad8f6a91f3183460d48f7933e11144dc48d58c0e2352461c8c3139523ce37292031cde242246ec05304fd235614983f10c7922fe2fb9010890f11a40a4414782ee201c09d8147005e1e5424385a68f330d743cc48b78cda3d2a456c3f10ccd229e2bc8c20911f15dc017488b82ee122c73791570aea4a6487d863a90f700cc98945698ad237aa437c01d036204ec908484b8cc21ada26fc45509be1d9a424c60f0ccd20d638f8f688f1f178405291448e2b09fc1258eae8dbf26fc33246c789be00ba361ce0b17a11aa6596838f17311a562ed91170dbd113e26f844f0c1a48a2348c60f0c1a0024652869100aa435a348c60f0c1a1b442f083c10012198c28841b78cce199416781b68cdf40b40e1461b84be0b7a27bc2b9270913861a6825b0755136627085d90aea13646f28f71042213dc28780a101c6157c61544f78d5630ac2a744f58f9a3a621edc43d1f3505be38f900a8293008c1ed81491eda13d403a90a11af605bc348807510da4da43748d250dc22c7c4de416f825a15b443d817726d24d8c7d28f9b245e10a4105821124ce05bc0258c3889eb05247b6890687b73db40a4807507b6241c850813113410f6e0a48f6d11590526011814907b601d45ab88f887b7008c0a4807510b60f6c47c90a10262261a1edc88f114e477485043ab9ed635ac870414980460f6c1d5807510b611047b686e5029201d4850812d224e13d4701880710dd13d67bb8b0710dd0f6e1ed83aa88cb181c71e43db80ea216c850843d025a3e6c096807510b635ec38a880710690eae7b683ab00ea0f6c42d86e9087a472c70186e112110f6e380885b0dd210f438a86e11096339434a43ab80ea35ec42d844107b623b447b43978b6e34921b5c07508ca35ec43a83ab0c3635ec232887506d63db41cb44659af643644e44397852638140b9878f08c90dae03a836b1eda35ec4e1436b80ea13dc337833910920eac372836b203625e21b5c4f70cde0ce442483ab06d6261c2d6901b12b50dae1b5866f06720e5c42483ab07f21aa44d284f52036258a27ac441238217ec27a46a9888a405413486c327ad19be44583968c370a4c92544f7872e21241d584f706723db48178991203640bc38a920b0d8e25b227bd235205e097c46c439786d621241d580231eda0e5c48888f30c9e406c48288fd0672111475984f6872f008c1b588490756243c81780230dca480c485839706424564354866f0a7e4864484439780461b9480d920286d73db4372884907560d1480d836b04ee01d4011839686d7212403a88b7117e0eac1a2901b00ea3db48c98e7502ee4a4c1b5928f2102) (q (ReplayFast.packedGroup 6 0x2747368af485c3378c12d83fd1d960c8495e42c384f6378a15dc33d276d0a2e3fd84b8827734740cb80511a3a130c2828bbb1bb204ec0a5846f1c6e44ca13cc5c9260909763a58521011203a47a780cd043a097415d832705bd09a6297833284b3235448a42578dc217d2115c0871df5075e23d81d705420a9c3158c4718d6376c66d41d7965e18a459641ab884e1352052c343117e114c05281aa836f04542dc8f00814b02947198489036e0e6c1158339068a002412b81d70672002400f8345229e0dba12bc0a506862c8400486a3038638cc19c83450736008c0af8dcd03ae168c36586d308ce0a2c1c58bcd1c1211aa052c339068a02920dbc6db0ada23f412c856883570e6c1158339068a00240d5856d1dd606dc71984890b46075e7dc853504ad06de2b6839b00124e9c2cb40a587c205f405241ab873608ac19c83ad00460fe443a883d1e3209a448689a7234e2702052c39b001245ec4068b3d16d900260db8e051cea3ef416782d123420f5c1d682790356075c052842d00ba155422780092025029613c81d70bc246840d781c5036e0e6c1ad86a51c0a39d47de82cf05a20f5c1fc80a50832105c37c81d50a1e144434b8bd505c1029613c81d70bc206dc1cd835b00463ef416883d7242a2a8c791869108ce029436a41d79cea4eb41ad8fbd05a20b3c70286a5073606dc13c91a1035e06ac1eb81d711e2105c20d86f907f20eb437d80e3058607141c6920f1dc20a645968ca9183e311c01b8e0e85870b0c34b88a10a5a453c33242c385863c1402e8999171e3ff4022848909910b0e6eb81ed00aa244a0ebd1a104f206bc92081c5036e0e6c1ad86a51c0a39d40118fbd059e0b4415c93ad07ae0eb4117823103a607549078e4d0586075c216837913320174244830926120dac1c485a3231a15dc6524389a31a373436f436b8046347415b883d108e0c8430d887886132e3c34b8d21186a47bc18484f1171a1c0c5cd4309994e1c0c66541d786120e2420c86f903ae019414e8b23171e0dac244896083af2e6464881d7188d0e261508cd11186122426643098d2e156c296849306d60c241508cc917323fc465f89d716590dae14c829d19922e647f88c91197e2cb407587a285873ef41678279045e008c3528e75036e38149d6807505861a5c7c7836a858701d41cd8cd104f208bc1cd81b72342075403a82c286d7210c436937d10790c261fc82e19952336c5cc8c910712311a161c4e310c109e61ad86a51cea06dc1cd8e0500463ef416782d1275a46841eb82c3082e1eb4170830906d601d42308f8f0cca09fc98488dd04f200c40248e61119216dc6648cd1175e32d466984b90b061f42230c39b082e081423044e3999213bc5cc430987ae0e6c1618417234208141ad86a51cea38141848461935a485411b4309875a4eb4352839b07ae0b0c20b87ad05c2273c73a8023036e38147de82cf0cca203413c8d330bca23242718b8f17a60ada170c1b707361a947028e751f7a0b3c9d682e10cca09e473088c9216a03f462842e18d2e26b462842c38d4a0eb473a81b7073638140118fbd059e0b449d682e1061211842b582c31cc115ae6638d73172e138c8f784ef199e1a5c691855b1f1e336465e84c32612335c5958edb1889138e4cd899d20f2267a230c35b073646841eb8b8b22c238cc2e085ee86130b841a181b707360d6c3528e051cea3ef416793ad23420f5c03a846117163ee442b8e330a7245842e08c511ae60dac14c82a718d62c945968cdb197e0c245cc446180ea0e6c66b42e1873611841ad91a107ae0b8490a8e40858706dc1cd86a51c0a39d42ec8279058510562c988c085c317941a18321036e0e6c3528e051cea3ef416782b9275a0f5c1d6841b0df609e4332869718a20dac46b88b305c2263a13cc6cf0b9a39820dbc1b70ad5075e16e88d6836f09e48d086a521ca3ef4330839b275a0f5c0db92fd082e075443a883d1882075c3818c45191e0b745cb41d79892324c16e8b9a836f46840d78fbd05a20d6c0d58e3309c600bc29982cf068636fc73a866103ae198c0db8415248209e437d8e0507ae0eb47b6866f00a2012c82181ec8cdf0e6c90a903d0cdd09e60eb86fb1f7a0b449d691a10ad606bc7228279082a3a7c782839484f33ef416891a10ad606bc722924103ae1be4331839b06b6381473a82cf07ae0eb497e84171ba640f423392270f1e09e4337c8b9145e2ea22b5c35b07360f5c1c681d70df23ef4331835b234248748af44618532483a0ebcfbd0cc20e6c16791a107ae106c20c8dd306860f242b5839b07ae106c8d083af03ae1bfc5528aa1153a2a54551869b08c115ae1eb839b0836468420c82051c6613942998fbd059e0d0c1e4914888c30c2c2948e2d0e061eca22ecaff07bb08c407140bf817e188219ac1131b6d029682880a50f221442143cd0b0dd109ee12d8f6c84d70e848dc426784f609ac01741958da237e4406406b996201aa0adc6d51a7e049c72241578a563c148268f6d00ae10ac30086d91639038608c80dd9d1e2d7a060c1ed03d2046c3fa40bf81be02fc2a9878f08ba0e5205fc157072a014c02780dd0496037c16780bf0e4e03040f28fc103562bfc723867f0d65030639382290462245a05fc157072a014c02780dd059e012402b80df017e1bec06080e10f4902fe06e82cf02ae) (ReplayFast.packedGroup 6 0x367a0b4c1f500e62df404180030bde039402c803305561ce439f8db90ff21e0c1838b5d224605b45ff81c517920efc79f40738836319407d80ff01fa2c2c62d8c0f07f607d40398c6681c338ec15540038836319400180e114da147428c851718da3184631859b108903861ed8b7d18ce0884585841b18ca03fc62d80e1089e2b1a070c49118be0f6c5be80fd181e08845858003083631945368005006a00dc5d38c2909ea31840b48bc90b3a038227ac3db16fa03f460782211616000c2f780e50b422f240f98eac89230f6c5be800321f212421edc57701aa000c06984f5181e259462d82211616319c2f7841b18ca2f44806874305b21f7462c8e8718da19841ed85978a2e318a2bbc0d50006034c27a8c0f12ca316c1108b0b010601642f285ef0836319407284eb09de13cc6318c5f085609e45ff857718da147417f869f17a21ce43fb87f90cf219dc0fd8d668aef13ac001841b18ca13bc63185c514da211227ac221161600cc00185ef08363194155873b0e7e1d0c3a387830fba2d745ff84f518be15dc27584ef0bd115de2f7841b18ca039406890b3012215145d385170aed13d61108b0b006617bc15587430fba1cec3a3841b18ca000c06884f31d9226fc85985968443000c2f7841b18ca039406880fb02062df4607822118be13cc32b81c5039a07245d38bff08d61e3463185b70a2e13d4874465781f62df420d8c650442317c2798103181e17bc0728ec90e961d343c187dd0a8a0324990461b8b422f22110c22118c2041462d80030bde106c6328a6d085212fc945859b18d63cac350861a844303ec5be80830206303c0828c5b18ce000c20d8c6501ca29b432b8c5f009619cc27584ef18c610ac2e2934104f216dc5ff81c903e208840d281111ba1088628c805f0ef61de43b987dd019a1df45fa8325044119ce20d8c650a32040c6078c67000617bc77687d70faa373c3e787471d76143607d8b7d0206303c8598ba701ca0344048850d038a07242db86718f1a2ffa32bc103181e03ec5be841b18ca13cc77687d71b9e4b8230dc6b712e9030e62d8c290186382c6e545eb97fe17a69a18c628a1b039406890b301222fbc2cb449181f62c2c63085ef01ca00e4036873908363194219c7c10f390f6e2f7841b18ca03946358bd10d423f621ebcc730e91000e634800318c20f5c5be83db181e040c0b5866f18c505ae0818b0b006605ac20d8c650a3617bc82c810918b6040c585841b18ca146c2f780d514da13ac27986610cba317c62c842b209a10cc3cd873d0186015c58e443385b20be402f82bf1f8e09046148e450cf62afc0fe820117fe04845e443db8106017c20d8c650a3617bc07281f7086622146ea83db1616041462d844f8d4231aa219c16b0836319428d85ef08662c2c0828c5b05f2316430d87d71b9e198496e8c62886707dc20d8c650a3617bc07280d507b61f5c3f6854509d613bc2798c6318be143482643db806617bc39e82aa82d7106c632851b0bde03940b58c63084e13bc219416b98da05ac62d8109181e017c2f7841b18ca0f6c2488e170fae1f4c22787e90cea17aa248c16b18b6042460781f70836319428d85ef01ca035433886730cae317c22787d70fda15142f484eb0b6e4132227c5ef1b9e2e021edcc0f18da020c20d8c650bde221434d8c6a82d7020c02f841b18ca146c2f780e501aa29b417f869f1aa622143eb87d50fa6303c39e87470ff205ac67081030186080462e8bff161619bc5e4803318c604841ed84eb09e6317c9b68d3f1c890f5e07f80fb0569030e58580c31851000e634800307ae318c2488b7d01fe113a248cc6900060f5c631849116160414227cc5b05fe0be42278c6c8923106c632851b0d22316c08484908d2317bc30d87d70cf71cf45e8449187ae318c063841b18ca146c2f780e509221ce43a187e90fba2bc231ac1c917fd124660780330bde0aaa1ebc41b18ca146c2f7867b0fae1f5439e87cf0e8e0f5c62d80ff021204145be8c0f161600cc15543d78bde106c6328a6d05fa0bfc17c8c5d18da31643488b7d09de372c614824b0c6a317c02b8bd11616040c24883d7181d18d68748ec90b6e16e40e28cb317fd124606a8429097e00bc248863524c51a462f780fb17e62c2a33dc5ef08363194072854509de2df407f867b18b5000e20d8c6518d2146c2f7856b16fa03ec07f80fd18b619ec5858c0f083631942f780e500b21f5c3e9873d00c6000c036461b8bde106c33d8c648ad7106c6328c690a3617bc07280830c362f2402d82010ad5186e20d8c6518d2146c2f780e501aa034c30d8c0f02062f0c5858c5b006601b43a187dd0cf72edc635466f961600cc20d8c650a3617bc708461b98d207dc041841b18ca146c2f780e50c3615ae3fc90a30fa616dc2a284eb09de15aa30dc5ef00b22c2c03e88168bdf106c6328c670b8312d46354597974e15de2358c628ad734946314569839a3684401455598ca318424fc49f18d5138e2538c6a899312ec635446b838a07245ff811b21a1118680682d9089f198462c441b821a4aa21f0c3bd18b10f6e049809105b207147fd8c5887af42cc5d3438994521bfa1bcc07526f907ae47581ea846b05dc479412b846a27fc7268e7302550dbe1b3836d0d8a04b41ed861886d72c6c8ad432787fe0ff410d83211f7644f46d243098df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc43c427d8c8a1922118c001046209f4760927122fd09f613e837318c6124c62f84250afe3c7c0f18b7d007e13c422387b70f7e1f043a192dd17a20e4663084c116150dce6338231000214ac2ae856104fa15fc8e584e9086e349421084390b221bec63084930a5631ac26593df070a25f463492df042a0e4213ec231000216345b3827d0926130c2288c6b06e6346c2958561070a0ee4877820d0b490ee60f78b0b04f22ffc1058215181e2f240778b34870b1a64630800101c6157c17b8c6d0c56149c42e437384fa130c5858493046200045b38c6118ce163c2bf8c6306e631a4297856114da4b743e5874317e61ac462d4373884e25f21abd1bf0b6109f6118800116ce156c2ae853118d61bc4320862b00ea271a118c231194109566d98bfe8463427c6338231027e053c2ee850508b6163427c8c6304aa4abc13e8d230d56182a191c4a318d509565be800114da2c2c12a8c6105a71294126c4270a3e41fc5e842318bba00045368231181e319c84f8d1d0a0a116c27c8b0b16fa318c019824d18c209562969074849b1294213851f20fe0aaa118ceeb0bba08c427c8c63049a16342e68c690ede2ffc2dc886a849b2f7c3938d2e846348145368231211e4572118c52b169e353206fc2d505b20b7462c80df185106ee0a282b282d331ac6078c610a32017c0b4416b80ea19620b4cc5b03aa2ffc04281e10d4205a42068c5d03f60bf44d8416994da1bfa0b0c9430569047618985371ce503fe03a8c6a81f703b46ff809081a712ac63540c78a3a146c63683e718d1030e21987b6812b13cc581409398da1ab463140738046057201ec4ef0a89000e011815e800300045be80fb1616016407f8c5b00e631a40498c0f03ee106c63280c70a36000c2f780e501a2025462c803d05aa38741b987390e7e1d0c62e87830fba26541118e1717fe0c94670409580b207dc28d8c7d0e7a387201ec00116fa03ec585805901fe316c0398c690126303c0fb841b18ca146c00186d10da603940698a6d04aa0b4c6c883b917fe317404283fb267100060398c690126303c20d8c650a3617bc0728083018615143ea87d30fb21d1c3c1811d1dd20244000803d0066018c6148b0b054e316c1918094823b04745d38093181e031c06881c5039219c2061c41b18ca13cc0618c5e823b106c632807318d2024c607851b0bde039401d81cd0442317c06180d5a4760242061c0c70836319406a84eb09de4134631409380e631a400180d501a2034c492810916fa316c08e8ba702c21ddc04982d505b2030c62c8bff03fa095416981cb022a3aaa049c1610e92034406980d5124a2df40818b0b0066031c20d8c6501ca3cc43fe809318be318c275904c82c3034406980d5124a2df40818b0b0bde19ea08ec0c700e631a43b78bff03fa000c08e824d01a2034c06a892516fa020c0818b0b0066042462d841b18ca01cc634851b0bde2f44316873b05fa0bfc17c874718ba31b462c83b905a6198416a87fd18c5047606880d301aa24945be808302062c2c019810918b6106c632807318d2146c2f78c2917a218b416e873b05fe0be43a38c6d18b21ff43308c62818f16dc063816917fe05ac5be81c90396303c5d381030212047402982ac823b000c2db80c702d22ffc0b58b7d03962e9c08e807321de05820b5c07300061b4c2db816921de17545ff80c7038a03f460781c7174e047402693f709ce0d5a0b4c0c7038a000c068812706b606ea063c231181e040c0b48b7d00e631a41c280c70ad619bc630816b18c50e1620d8c650bde01cc634851b02d22df41188c0f02062c2c2f3867b0fd908c620d8c6500e631a428d80e503ee179c3f98785043d0886279923b1d9105a620d8c6500e631a428d800301fe03f462d8c0f03ee05a41c28c5d07f63ba43be87e90bcd05a607e8c0f01f603945e48afd0f021cf4110410597f22ffa061c0030da21b4c0698a6d05aa0b6411840738006106c632807318be030c5858e5b0e721cfc3a187c11b721f343c187dd0f3a31842d08bc902d236cc62e8bff1f3207fc0938ba7020a303c0b1c76f0b6e17248748c62820b448c4df81c52242318a061c07318be000c2f7841b18ca0394068810501f6040c0618c5b16fa303c630808309e616846338bc900b607cc2b489df174e31b402381630e921d2c3b587e30f0636cc2d78afd17fe15fc0e28f3b2261058e20d8c6514da3b2479881c503920b645ff8c591e12058a061c07318be03ec5be803f08363194279879d0f861f3c3a3850c80e7106c63280730a3231842d080c3072108c66c88c5884432c2c2f78e1c8187106c63280730a3231842d08bc918ce31ac2f780c3161605a43b887e702b701d42d9407380e6056c061c0030da6012c06185a7085203620adc07300062c2c0ad8385179105860e2802302c1056e0ad8c0f0bde05a46a2816d8e7e38720b4c15b17ee303a0adc0030bde035406880d3124a2df45e887391b72030c5e48db317fe264c1dd8995046217c48bc40c3870a000a039c0030da21b4c2f7841b18ca03540698a6d18ba01cc5be8169181e040c4b28b0b18b60bf40b681fb03fe2ffc5e485a118c22f4439c87c11b564b742108c6304f2056c27580c282db2c2c01980830bde0394715416998ba086c0b48b0b020a105c0b48b0b020a316c1fd82fd03ea01cc5be80831026) (ReplayFast.packedGroup 6 0xe1207fc52b00021584536908e8023000c62f814b0462001406380730a5600042b080ff022e132c0c08010822f2df40e28493098234946338b0b0b6e2f443e4873918d21dcc8228bff03e24d1c30d40ff8d3201cc00280c70006317c1188a6d03c64d7c0ee81d905aa303c37f86b117fe07c463586ab18b6021463680f505fe337c398839080e7031c002800100e613f43a740738462052c07f8b0b00fe01ca07fc23109262df45e887391b7203fc08c811b06e503fe0a58d3b004633c2063cc6701fe2df40a580c7022e052c0638181000608c426580ff16fa2c2c62f81c503ba303c3e485a118d1045e08c802327ed03fe635814b018e0604001823109962c2c62f8c63084a00142498f0317a2039c27881c50e72403484187cd05aa18443098c2900a608fc1ca8c0f18b2072416c852317fe316c636820d1e59037617b80e2818f318c0018c5f0462124c6358c67018e0134023805316fa2c2c61486130891031e5e48c630006317c00282310926031c2608c6125ba1f0c3e387471a8a36cc5ff80dd038a074c0ec8c0f16fa00fc07490aa81bb08c424980050982318496e87c71a8a36cc5ff814b1196062c9ff8c0e818f2f24631800318be001411884930296000458584cb007214b406380dd0e7236e46d98bff119644c40cd82050ede3ccc8978d770e4e0f642b0811f02e903760388b0a818f000c62f80390462124c0e28f0316fa07740ec8c0f17fe3a241554003800a08c4249814b00aa130c25e8b0b18c2000c5e480c718c6093496e8b7d0f8e2eec6a281d904a9031e5858c6118ce073c0634003800a01540a5800309f2031e215815708ed000e6318231000a130c585814b0006303c07784bd0926318458592dd0f961d0c70d4003823201540bf8002807b14f40714005800a31a408b8c5f18ca08c40a58a6d007a03745e480ff0a32318425f80c70569037602a811902fe057c1a98f170b3a037207fc03d000a31a40008a6d02ce318407f81ff03f231745ff81d3225e076c9694167800a31a4105811718be01546328231000210a425f8539161603cc07182f71b3a2ffc08d81d31e6644bc13a802e81ff319c118849302c61f7c07f85b2807b08c40a58c0f007a06042068bc882c71f046dc847d002a059a01ecc65181e03dc0028c69022e317c02a823109262c2c0b1834d16fa05b45e8822103361d0c10a87dd08d6318c28b803c869b03dc000874f048f13ac2808c630a2e3b4a0b1cb0b18ca303c0028c69022e317c1188493038a08840b18b7c844303dc0198bd10e761cfc3a3878301223f745ae84eb0bd5058e0e28b0b18ce31940ec8bff03e23b42002cc6718ca052c0b181c5000a2f240c08b0b048e088460742478002052c0028bc90232058c08b8c5f00aa29b40ef817f040e057c1a9838b25a608f2110c1f71da100160b181c518ca146c118849304020d3458582211b72091c0b38c0f000a1ed21a6c1650bca045c62f834d0461058e632851b0bca045c62f80550462052c0b18c0f047e2f24123822116160d3625f85a88443124c1104247840236e43f48db30bce2ffc2db876e844303cc61e41638462052c0b180730436405a0b6c14b119618d44174163822e317c0a5811902d9045e6338c650462124c0a5816318d2146c1238c0f022e2f240c08b0b1cb61f243a181c50fba0f6c712411783ee03dc28d822117fe045c6d98e010ee207143ee83db0a89088611083db0a8a4cec3eb4221838a07641108b7c848f31940b18c690a3600041238bc9069a08045ff81d30ede08142db82370bce062c3f68b0b0e7a396a1a6cc6718ca091c5e4843d0462124c6d987711a8a1f9c39f85b31cb62c2c0c58c6b247e3c147104247829600040bf8207030208dc1a68b0a82c710f4632823102960f9c607820b048e2f240b1818b26e607140ee81d316fa2ffc7648f511b65058e0a58231087a0f9c6078247179231945858e5b0e7236e43e6816304a90f9e21e823102960f9c5e48247848e060608c80470302000a1f3c23107ce2c2c206c07f03e631940a5802302ba1fd40e2811b2642305c5ff43e782ca319407b821b029601a472d819b0e7e1e0c57e81c500e50f6e00084eb09e61d3c5be437384aa2f221a6c1c503ba3c445be4231825a052c37a8c670046480c5178369069a35c20e7c50509f22df41698c6282db008c9f8414b825a15fc1188c6518ce0dcc0b68bc90b820f6c58588550296066c44f821b0b5e1f7c3dc8db90e7e36cc5e881ce87b708c46328c6706e617040008047010204fc1ed8c6518d60f9c1538c5b0d4210321f3cc6b18be30a4396861312e10f6e1188c6518ce0dcc1ed8c610b82011c000808114da163c63583e718da1a6c206c9750de201d44bb43e788fe3a8a0b6cc67046231942e0837310aa06045858c670462319425b83730afe21542d7817f0f7205b460743db87b615b423d85a687b7319c1188c65093a0dcc2bf88550b5e06043dc906b16150ee66d98bc886e7124c63382310afe0004635837302963bac37a874f16fa1c942d787b90e7e2f4458584bf23963d0c6928b8f00ea263a1b9c2311dd60dcc2c68c6b18ce15fc1dc83db099a008c5ed85a687b700043e28b7d092612fc5858bd10e7e0efe3dc83bb80ea16c21dcc14304623bac1b9845100aa30e21b9cc6518be472c2628d2518c613b4430427d84fa)) (q (ReplayFast.packedGroup 6 0x23e01f8531002a2c2c2618a6d011e140c849803f0002158a047c531098600042ae4015807e000c5d3803b00d203fc5e8880509d61ce439d82d50f561f046dc87731b1e37c462d801517fe045485481350afe0d945e98e710126000c5d3811500024b347f9830d075e19946df81ef0345005662d805700062e9c047809318da4b345ac8c610602108400a90b727f1024e29886af2011023e62d82d500062e9c7f9824b1f820c341d78c5d114231a49728e2d179231b41068188807f024c15a80931616319401f8093036a0b545858095011e015c0018ba701aa04545ff81131792002c08880fb18ca03b401d800101fe2f4427584ef0e7a318c2158b4b04f2092c6348c590a3607ec607811d081231b462e82030455024e04780fb18ca31ac1538c5b0d42024c4ba84b518cd024e03f86f500ea220a047c003174e03540898bc9022a2ffc1068111012a03ec632808b000230a4159804b011e0b547a482dd18b60c341a583f901261824052409398d6000c5d38e59030a319c60784b512ea089434d84ef0125023e63582b31852000c5d380d50026005404a80fb18ca03b401d808f0e92373c3c487e304c2098c097811718ce12d44ba864f0b69045e24984bf022d06d68738b0a822f36ac63040d5812a31940018ba70076319c08b842b0506035458580ff17a213ac39d8d8f026e15fc0da82b300ae133423841b580062e9c01d8c65012a319c08b828301aa2c2c5e8873b1b1e04d41b281370afe1ce43b9880505aa03fc275842b0a6634941598e710c3a0ad42db8003174e000494f80e303de3a0c82581b517fd0356632809518ce045c14180fb0006012c06a84bf1f6225d40ad90911d26426c63582a70d42316a0adc42b218a349206acc65012a319c08b828300062e9c01d80d5026e1d943f385ae81ab319408b809508560354275857f18d62eac0e78c6518c2146404a8c67022e0a0c076815a81ab31946308519012a319c08b828301da000c5d3803b01a90a0e24e807318c1045e6338c650b82000c5d3803b18ca318c27780ed01221d343ee881a812b319462f80d318ca317c0018ba718ce3b243a4875f01da160c7588015012903ee63280ed00062e9c01d8c6701f6317c25485831d9202543a48015050503ee633869918ca000c5d3803b022e318c27785170b8203ea08bc3b10852319c34c8c6500062e9c01d8073022e31a428d80fb158e13ac5858d25009612fc8624117876201cc632800300020f6c60781171616012c25f808107cf16840cb43db876201cc214800107920ee458584bf24de3ec21dcc003174e00ec5e880ff09d6349413c85b7018e2ffa1d8cc6501da31946338c61093a146434c8c6b02b7152c3eb87e302b5097628080010f8a000c85880010a02375c028842b228211da0fdc003174e073408b41718ed6200a039c00300e607ec6338b0b05221704632407389263ec42158003174e0004634807317fe09741d884eb09f213fc280804b18ca2df4040803b039603b47cb809108ea1d24742876b02e20ee2039c493085614cc00083db1a4a170c039855d18c901ce29f8493000601cc7cb804b08e10f6e2498fb10a6610ac00184eb09f213fc2808c6516fa03b428d83d9179201cc0908f9700963a1423a43d98106000c5d38001022608046cd90c905ee1da472687472166303a1d8cb0b03f6124c12e84f900e509767d886071a4a43bc9ed41fb8926000463384b718ca13e493840c780062e9c0e581150e721cec3b98747034a000c5d381cb000207f40fd8c6918ba14d44b78943018d07ce86b915e803307cc0018ba70226016c0e6803b0112000440187690ed635143a38d8f0f0242cc09b813509d613c42bf8c5f0096130c2389271084231a412e80188723200c5e44373800632145d3427580062e9c0e3811518ce09d47588b0b0522317a1a9c0011b7e14ac0018ba70eee39f41a98c5b12d20c441d8435383e203d410f434d86260c7c62d823f18b90a46215804b0986431a13ac003174e07c49908c65049a03bc96c87af18d2317c2d08d1b18c216dc2528bf8849b07c40018ba7022a2f241268b0b01de2e1c3d7877718be069412ac5b71a35093610d8003032e2f245d381151a3a317c75882479d2e1d6a11fc0f51cad08c60898fe52181088697192251d61077e00088af18d2000c5d381230a62303c14880f503ee2ffc0e385b9043e4cc45e041db97fe04542dc81a483a701d432d41cf8d42316c1538f6c839313ac277847100a22df2037c0010a962edc34d8c5b00de31b20c5c003174e085410582111792303c5ff81c715f905d672d8e27137d05b66338167895e31aa0b1c0390555055e1918c668297124c25f8b0b01e6091a08fc4eb0a02165c2a2411781ce2f44110873f18d21e0c6cc40c798b22cec62d407398ca2c2c01fc4b718cd00460f98afd02c61df2002cc6d05fe316a001ca6d029608c424980050006317c0638073038a004427584fd16fa00fc07f8b0b098206046358c611792108c08b80910e921d146e7876b13223f146d98c6918da2ffc872870d1311045e1188005092601cc0e2801109d6031c27e8b7d0006317c01f80ff161613046308c67029606045e480bd01d2418460787c703a6351412a40ff97a2039c7864011800a031c29580010ac201cc118849318d6004460781df01fe13049b685a30416) (ReplayFast.packedGroup 6 0x3ac470b800b001a025c06e8062816f02d40398b7d09a2025463280c918ce000c5d38f430a02317c84e85830952227403f882c816b01cc5be84d1012a3194064804518ce146c0018ba7000207147a184eb0a02317c0208583095202d42a287d71b9e1dac3dd92e325ca111c6308bc9084214cc79f80d90b5502d604a8c6518ce01cc5be81c509a203247a1850118be12a40018ba7008213ac3c5851b033e02dc05a80f701f2303c62d8d3305d2377c5e48c591852091413785650b7d032658580f300dd02560398b7d09a2000453684fd012a31a406485c301f607147a18b0b00de03c40778c5b181e3c8c89740fb8192172c000807316fa025463484fd18ce03ec42782051e862eec6078b0b0f92317a07dc0c90b86000c7d2800100e62df404a8c6909fa14ac63384d1174e36fc07d8f4317764674585806f18be052407885831156316c7d7900881f70324000807316fa025463484fd18ce13440ea9117181e07dc06a80df161603bc03740df85ee011465b802f05aa0b1412082c918b20afc6a7834c81ab000c5d38421085610c462f8c610b06125c4c040c9800201cc5be809518d213f42958c6700062e9c8278d2509d2317c63084210b06125c4be409589fa172410882790056008430681c3015e3dbc0a68dee80e7319c0018ba70002022c0398c0f039a025401f8c690a5603245ff85c90422346c6df8c5f0b0603545e481131dae13ac60a40d58b9207cc5de82cf21ca371457140c980e6303c04a8c6900062e9c0e6803f18ce04540f8824d042a031c3af8eb104ea317c3bf8d1b0eea369a063c78106a501ce6338003174e032458580e700e631842528bd101aa2ffc0e587af018e00fc12a8c5e81ab03245858c6700e631842528bd10e7e1ee439d87870e721f0426880fb18d2000c5d385c901aa346c62f85830846440c2d891270895035626880c901f631a42e48073041600fc0e28d0f25ae169a039c4d1019203ec634820b00020f2429a8b0b18ce000c218807317fe172406a803f038a343c0de81bf25ae007409382cf0332223409540d5841643942d0814d03320f945ef40738862039c0018ba703961ebc1dc807318bd03266338003174e000453680c9086203fc62f85830222130468f80d501be2f240838bff048e42a2083c607040a374c08388ad059e4a9a088c0c901fe317c299808b00062e9c0008c65007e13cc0e281cb17fe08146998e4d1792044463490450b9212142fc83ef189d0446076851b07b1041e7d88029003a049c5a040ff8862000c5d38a6d052212fc025815b007e3ec484881cb1d262ffc74285ff0052049c47140c998ce000c63080c918be0a44632849d01fd03266308c67020e04445e48497019231aa088cc6700062e9c00081850102012c62f8f9b27c5041e6308c6700062e9c24980ff0522317c635858301922f240838c6925c60efc3e34107830a2f7c69986f7217e041603a8866819331842118003174e160c02f803b01060004089810518d2082c08390612206032431581391d86393c1a88c59048a0d9a083c58312b104169728d4725c503fe6308c6700062e9c632803f01da07140e58bff1a662f2408280ff18d1041688e85a681ff044c28c8201132230bc11887d30fbe152c8b385b281bf06146338003000202042cf804b0dea1654517409589a203ec0018ba70076319c00080e903ee0734771803f043e13ac148878118be373c9718c610982025206ac003174e319c000809509f2317c2c185330aea035406f856281f72c2c073806e81bf000c63390910dde3e3451740d58b6e000c5d385a10b922f245ff81f916c9029600084fd014a130458580f10376316a052c4fd012b14cc2ae406f98ce318c0018ba7161600d404a8c65096e146c0368ac70e721cfc3dc809700de3f4c62f40978f82318c299853718c231b434d8b810c5e1ba42d9406f98ce02546328b0b096e146c0018ba7006a01b43a187dd0a8a13ac39c8db925ca2f2402c8001209a16dc7d2809701c60bdc6708bff024201bc237920d1c8a3db2037cb0b18ce319425b8003174e00d403687391b724b945e480970e861f7428d84cd00de31aa04bc003174e081c1068105181d02562f28c6700062e9c5858035000214ac04a855d0ac2124c03687390f8236e43fb92e51792025c5b38c610c0a31ac1c2848303de084c315875318ba198418340978a5600042b08c6700062e9c62f858325c631846928fa5012e067443140978d32000473982f70d0231b429486790e06058462e40958a56000c5d38035000229b427584fd09f613e45be8c5f096201b407f8739038a07340e587ab1b72303c5ff92e51c9a44bc5e482f707f23c8c9698f3f18b631741d7846104060f443818c6c812712ec633408f98d6000c5d3803b002a30a4636808f18b600fc0458093012a130c15940959e920c3416a8003000229b404a8cbb0ab60d2c320862b0a063c8c0f688a2812b30a4536809500463db46f0409380062e9c01d8015185231b40478c5b012600fc4028b0b0986000c5d3803b002a30a4636808f18b6000465d855b020e318431584eb18c64cdc7ac8096812700fc4028b0b09860cf44438f6d14da024a04acf6d012732ac358408f85ba0bfc34e8b30802b00fc0018ba70076005458584c3054e316c0478c6d05fe1a7459889750f26037c7d780751149))) (q (q (ReplayFast.packedGroup 6 0x3194630850516cd02d60398c5d061607d40068c630112000c5d380b51616016401a80ef016f360c15540b58016317c0398c5d061631a410d80030002025c630805f016a319429785050986157205ac1f5001a318c044800101ee1d6475b87dd0163071408f87c4812f12fc2d08b42801701cc62e830b03ea319c0068c630112000c5d3843d0b060214585809700b6002c02f8bc918c202b45be816d016213ac2768f4318ca42fc260881481630034631842500062e9c02084470f6e1ef43e6876109a604dc2db81c5038e457c5ff40ad89e23b5a04bcc6702ce0034631808918ce01cc62e81f5061602145858003174e160c21e8c69012e03dc07480f518ca2df462d8c6b014a1edc3e08aeb18c213041538507185218942cc93e0814b0034631842500062e9c2c180410896111c30984eb028a30a204bc00d18c602240fa830b010a2c2c2128003174e160c0208dd50ea23d843af87bb1bba1df422384eb09e22df40228f43196e071416a823f1d62316c0098ffd052e3162042c059096203bc6c1816280e731a40008073115e31b2039cc69042e0004039852f12ba00343368668802b0054635407398ce31a40068c6300062e9c0008c6500c603dc5be88af18da01cc585803502ea12dc1558ac718be1ce43a1869f00a237b43ee8c5b023e02bc7fe814505aa31646148245052d01ce0068c6318d2319407b8c6700c62df410d806f00e631842138069000222bc636808503ae31ac99b869b1b9e1f5c5fa40858436018c5be8c6918ca03dc037807318c200044578c6d001a318c62d8c73176101ce00088af18da085c0068c630a72038c17b831118b6354c34f87db10fe1fc462f8677085212fc772406f98ce000c249849d20ae0f9c630406380062e9c0e6803e802f0004350869b18b6398c636400d800601cc5be806f008a018c0068c5f0a0212fc0ad400d810a071403184310a6600345ff801718d207f40018ba7022a01cc5be8c670b063ac43ad87650ee61f9c0d285b709d213f463284a90b5d02160398b7d00de011400b8c69001a2ffc6338003174e000405684fd0a02319462f84a90b0616bc28d84a9008a000405684eb00062e9c08a87e10fbe1f8c6c78db90fae3ac49728545038e2f2407c8c0f1a7a316a031c07316fa01bc0228c6700062e9c0008c61010a02b427584fd0a0231940318c5e810b005c6348c6718c2000c5d3800d17fe04540398b7d038a088412e8c5e80df005c634807316fa319c268800114da2c2c03780c901e203bc6328c5b181e14ac27e80a5028a3184252808503c21ac42b0408580062e9c5dd814918be160c1ab92e2802f000c5d3800d17fe04540398b7d18ce000404284eb09fa14046328c5f002e02a40588b0b1cb603cc39d875d0f0e071c9688c0f18c2082c04b8236816302140398b7d002e02a40018ba718ce140462f8583008213f463284a909d600345ff8115016230a405a8eb10eca1efc6358613089902d60018ba7038e303c1058003174e071c6078c2918ce317c2c1909d000231ac3128f390c2601d44d740b1810a01cc5be80170152000c5d38c670a02317c27e8c65095200345ff80011bbe316c63586a10162071c60783c9041608dc656834100fe25d2058cc5b00e62df404284fd18ca31ac35080170152000c5d38c670a02317c2c1909d000202dc4548c0f068232b41e4401780062e9c633807316fa02142808c5f0b06010427e8c6509524274275800d17fe045400080b10156071475880b70eb61d8c3b28761181e37b43b987a70f7e1cfc1e4844d088e396c17b8611002e2c2c05a82a7072a316c62c8c6b01f20af435083ff065d02d6001807316fa0214280909d18be00045d3800d17fe045427584fd18ca02c405581c518ce3ac402084a90b061d943df844d1852184c63540b180062e9c6338583008212a4022804f161630a472d873b0f0e363c968844d2212318412f883b012f16840cc40858a6a000c5d3800d17fe04540398b7d18ce000404b8c5f010a02c40578cb7038a00845858eb10f5e13a43ad80b90b6e3b32042c003174e025c62f80410a6a00345ff8115010a01cc5be8c6700020b5405a8021008a013c2748b0b185216dc02c84b117f2303c1e482f7058a316412282bf0f361cf43978e5b00da108c63280a518c102d604b8c5f00062e9c0068bff022a01cc5be8c67000202b40e28eb10eb602dc60781e1016902de0018ba718ce00345ff81151d621d7c0f887b118ca031c10a824c816b07145ff80030002079c1e482c518b23bcc62e88af0cce308c59b409780e609745be4095930a0f1a031c0c325a100360398b7d18ce000404a8c65001a31a429a85c90422038c82782f718be12a403181c5224206fc00e8127015a02ac7b584eb05aa22bc1888c6d18b614744484063812a3194633807316fa003463485350b92413c62f84a900062e9c2c180410422000407180631792044c758875b0eca37b43e087bf25c2318469284eb088e005c04b8c4f03aa3c3c607409785ee0ebc16782c118b1018e0068c690b9214d400089c51779003604a8c6500e62df463384d100062e9c06480b5016e075460781f701aa03dc10f87810efa1e143b587e30fba4b945e4820d0242003462f85010506385c04b800101be038a006c0f703ee087c3c287dd0f021f8c3af877d09a2000c5d380010952) (ReplayFast.packedGroup 6 0x2c63280f703ee17940068c6300062e9c00087810fae087c1118d35038a071c19280ab1a822ffc62d82e905da04848af86e720c6173200cc00500c62df400a8c5f0016319407b81f70032316c022876b0f02087c11181c521b60c1c1fe40458006200c5d3403b85ee00140318b7d002a317c028800114da0c2c1828c5d18b23ff4174850908160d2a00cc003174e002c0028c6501ee00346318521003215240b887d68033000c5d381130016001463280f703ee0c9411187810ed6430200ac011000a002c632800d18c614840fb8003174e109427680d30046010407b85450fae1f643dd8783088e087c09888ee8023002c0028c6501ee0034631852100062e9c249801118be010421284ed0a8a1f5c3dd92cf18cd00460088c61092600140318b7d001631940fb8003174e000425f8b0b0076052c71f4011892600140318b7d0016319407b81f7001a318c00084270022317c6d587c71b9e1e0c3eb80b1264100460068c63084e002c0028c6501ee148427685450fae373c6d5400580220034631800518be002c29081f70112000c5d38c670b060214585801517fe00642db804500b6457c5de90bf02ce32344294045801a318c044800518be002c29081f7002202145858003174e160c2128493098225f46304019800a317c6338003174e160c00c87df008a124c2d7404598ce00643ef8003174e0034631800b000a317c2908583084a00043f285af0fd6125c3e78c6109a613ac7604019801a318c00587e90fc9005608a81c70b723ac48568bc0802302ec0028011161600545858c5f0436000c633819d0962215200ac003174e001462f8041092601b439f87b91fa6319a008c00d18c6001462f84250016000c5d38011092613046308d6518cd00460088bc9001617940068003174e005408a8bff041a01bc5de92751e7d00560088bc90002006462c8307060a005200cc0111792006462d82f7000a317c0058003174e2ccc636830b18ba084c4008c61008a0884633404580062e9c0e281cd27822df200cc00105fa0bfc00acc5d1cfe31b2008c0c5001a318c0028c5f084a000c5d38041001614840fb80890226200c76187690f9e0044585801916fa011400a8c5a808b01140068c63054e30a41228c591ffa13ac26a4015801a318c17e82f905fe317462c81df18d900466a2873f06e500160018ba700222f244018d450e7e00146428b0a800b00445e48073002a124c0068c63000200645be85051bb2156c2ae833d0a620012039c00b00222f240018ba702260034631852103ee086c0448d9b01d203bc5be813b161501be00082f701c614c4636830b060a0f8462e4011802a0044585809318d50046008800d18c6002c2908003174e01bc0db8bfe80df347402580150926002c2f2800d14da0834090806f18c210a40178b630b3e2e244ed406f98ce0c8c00ac011001607dc0018ba700762c2c2618015043e03a407a8b7d18b614146ec833d0ab50056008800b03ee00346318003174e1dfc3ba81db0efe1d1c00a80010a0a000c5d3800b03ee004401d8b0b098648ac0258273043634740cb8121055e06247fe8b36802b086c0018ba7001607dc008803b161634740cb8b7d00de0794106801500062e9c0088c29011e430c0c48c5a80df130c44f403b806a0aac6f391228023000c5d381c5039a2eec5be400b843600346318003174e31a4005851f0a2e3184632803b00222c2c01a82ab0e7236e42d083908023086c634800d18c6002c28f8c610a2e319400184c10022317c2d0805b80062e9c6338583043600346318bc9032e044c82b80ad16f900ee633800309922c2c008816718bd00461f38d1c8017319c634821b00161324585801118ca018c0378b7c8023319c00584c9161631a410d80030022317c05c8d1c802305b4005c00b18da01cc62e81f518d20034631808900062e9c0008011161600d407782ab016e1cfc18387830316393a008c00b18da01cc62e8c6718d2086c0068c6300062e9c00080a500b600ec17e830718b6393c1538211042a30a45ff8197022a071c0088d1d18d6317c30984251d62112c3df87648023000c5d38c69001631b4000807318ba029402d803b060e393c1088bff038e045410a8bc903ea319c10d8c6500c61ec45be801118be025c630405b98d2017c630805b0c350296634853d18ce086c0018ba701ee03a407a8c6516fa316c0c486af042a31ac1538197027630a4312905718be402430982850b06219201dcc69001631b429e807318ba07d4633800d18c602240018ba700021d443ab87f90e8e1e9c3be803b16fa011405281c5038e02ac5ff82d50422038c1898dc118b502960fa800d18c602243a887470ff21df401d8b7d1baa1eec11f932118b6319459984c318d6029462f403b83ea000c5d381cd00c63d3c11f821d05aa316c1fc8066801701cc62e81f518d2086c0068c630112000c5d3866d0616002c62f80b516fa00ec07481cd00c6030c05b8b0b1a3a065c2d08c6100be109c6b68f6103ae1df411f8c5a816f016405b40c380062e9c05a8b7d01d201cc62e830b03ea319c634800d18c602240618b0b00b212946ea8c61170e186a061c4930006002c62f8c6718d2086c000804b010202e60cb85a10646318205ac00b18be319c634821b000202d424980b9161601bc632852f219502e600084b7094a)) (q (ReplayFast.packedGroup 6 0x1d3a063c075050d03167cb86fb0de5030e0a7813f06ee036457640c183ea08fa05dc60711f102e62588162816f0e7c3cc40b58df630ea058c98b1f2d02be36c861e815b2d4447d40ab815602b412b8908815b01d49b78d7b121d02ae8ed890c81530fb41ad91f31e7a4782052c12d1f16243204bc25f0801024e88e93c28113025c03a8093025a213440380888127008c85088e48113024c04480a512724a4c0118d0d11c9022612d8f6d011102961d1884c812f476c49c4093909a02247b6825b02ee1014136903d23d62392044c08923b624e44268093252617746614093926a476c49c8435124d023e5a98e5d087a04b47d14089811224e449a8927125a1bbc1d089370ab619442a14089924e24b449a84410ca6216a042c9fd00e72b1424d8ab880df01d413e89c680cb039c7eb8d2880c701d44da405ba53a1882022c6ff0d9a0f02020ca5b142e290c4f58a57006a07d41fd80e0807f11a444c403b90663a8200cd0570181005e2e58d0e802b013408d81d902b100462f080a903d624a2006c6e10c65002e4888258800b0044006801500462404008800b119e1bbc1d089a5000a49dc14989a11602096c157832123b237ea002c0110dde2694011890107f2002c46789a3000a45044d04015802a26a4008871d0692004200ac00b119e005c4a5801507960f3447d8930802f0eb4008401580462404008801507420ff438383210d821b8c1b389a304b640aa00ac0110016233c336872318662692008c9a700ea3c644d4801105724e1486c89a28023269c00889310046240403a86e90dda1b844d18ecb052623b41e592b1145d004600588cf00ea4e0c6bd89a88017002c4a58011134e01d43748d7b0dc226a49ba89a28023002c006c3ad1295002e1fc800b12620d6c00686d7002226941948023074224041fe83cb04d60e2c4d18005134218040928f6d00ca3c12008c6ef001b269c03a8d7b1352008c480937d1342002c49883ed0e6a2694374921f0dc219b48f689a28017002c6f1825b04be3db44d0400b80462402002c94b0c862c0412d825f119e449c4d3800512620d6c1d54005a26e41cc4d4400387ca45b2000c00125e232ba000c00b001a318c0018001002a31946338019009610a425f808118d612d400284ef039226cc5be40058016006425f8429000a303c0258015001a000c0088c692516166c00b8fa508e23a4c7ae85d924ee412428740118016006425f8c67000a303c000804b010206145e48023001a318c00a8c650a2e000c5d392e511de09bc4ad8771212216e43ee87e712c62ffc2a285b3026203b400891ac802f002c00c84bf085200546328005181e082c29c928b0bf21a0c00b89748033319c00a8c65001a318c0018ba718be010421284a909da160c22387bd0f720eec6354015801613042968005181e000c53680151a46012c68e818500323a4c202863d239a238c981820b1c5234ba00cd0911d0100560028c0f002a00646998bc8803300540018ba718ce317c2c1800d18c61094020800b098214b40028c0f000231ac69884af00322df427884470f6e1ef46dc876125ca42a46348bff04163d6c9388d2f0e4e0cdc5dc851080333d0c84e807512d500560018ba718ce317c2c1800d18c61094020800b098200146078001038a00540c28bc91d82044c27581370eca1efc63584af088d005600190bf174e319c62f8583001613040068c630002020482b8fef10a600845be8153095e3c8427888410dea475c42f886710ca496c9be8838801700146078003174e002c00a80190076061468e8c5f18ce42fc2c18c6b0dea041201dcc611616138c0018ba7006a00346318e5318c100662aa8015000a303c0e2803f16fa0784632800b14da006407980f91616316c7918bce803300346318c6125ba1f2c3a18015000a303c0e2803f16fa07840ea8c650016000c5d3800124fe2c2c39b8bcf003213ac057833902d100660028c0f001600346318c6125ba00540e2803f16fa373c3eb87c30f9e07545ff8c65040e147c0d4854718d2005e00b8c6a802b002c6308005181e00346318003174e00546328d331616128401a80f30f4500560028c0f001600346318c61084e000c5d380011a662c2c01a8c6705a612945be92dd128e2eec3e3878718be1ee4968858309d616c48ce8148802307545be400b979200346318c610016055c96e400b80062e9c3e38d4527250016000800b03ee0014632806301ee2df400a8c5f003213ac3e281c5043e1e04037800b03ee001463280f700c62df400a8c5f0002006427587c5038a087c3c0876b00a202bc00885e5043600346318003174e10a40e484730bbe2efc0f38391177a04844c28b0504ce0b1a00cc0050022319400c8c670b82205a00cc00b000a319407b800d18c614840fb808900062e9c00c8dd50ea23adc6ee81c5038e2ffc0378005002a317c63280f7001a318c005852103ee02240018ba7085200ec8388bc880770004002806316fa005462f805101560b54090915f1e7e00bc72183af077a09047038c58803300140318b7d002a317c0058c6501ee0034631852103ee179400082f700322f24022806f00b631b417f830518b6316401d90db0d3207142a49247043d01be0028c6518c2127c0068c63084e373c0028dab18c9016e29d80e30b3e4e62022c00500c62df400a8c5f00a2) (q (ReplayFast.packedGroup 6 0x30a088c5250a42041c33080bd05b2321c32e81111a4a0b64089ca7d018504460458b7b05b200cc27584f9034e31fc7a6873b0e8e02440e2915f1e1630040e588e0820f33b464d8107173e0b643308c80820f0b54058804f0cc2314c16b8c8081f71484292851b17d233bc2cf8cf9199a03ce567837d108903b634c862702d5034e16a83f900ce146c67f82d507f2019c28d8ccd00ea0e7c1d08872818b03a40e681f71d9e3212061c37d243902ee29782cc816b44ec2709138802304b400840958366257c300805b017e0252043c8ff112602344604083816a021c7b6825b010502d604380b5008e207a043c80b010e02d42fa86e1104601d43768f19003a20742d688ed1031021e05a85f50dc24dbc41140838106021c17140b5a3b6209a058c4fd1f5502a66e68242814b3954071407d804602aa023c02306f202aa020cd1504a500fe36d8a2f153d00f607680aa804301840ac401d8ada008c00e835d06be0104010803d169600bc218936920b500f6011801d06ba0d7c0208021008e15b436d802f007a11642c7842908a24abc21786ff0b461b44332870d0bca19b437a80a50e0a21d201ec021003a0d741af86d10cd600bc162866500460104023835b0db610ec914848f091a02a46b09363018602d487d803f05ce44d40bb839f00fa066c740803d0d760a2c0a889ac807f02a400e86d100420d741af802f24521b6c05a834900820d6c6b080c326c610ec24786650046011c1f9814901621b7c733803f22e102c633e81510ab601744618d4b051502a6010801d06be008c020856d20b501f61548480808f1b1c0178469079e115492d402180821b6c02a8053009a008477585dd1726144c26d8ade804301040268689008200741ad81550046015402986d1009a053c8e581c105e60bd44c38047004215b403e83d3127a1bec33280a90916122458b80f306760dd2054c5a7098e05f40c4407d808201540a7804710aa156c25c40419f4a02a400e835b008201f4368856d09ae3494332866d1f36015c231805113a6052417a93590162230c19086a7139502a60208271008202a40288f9a8153010400e898705ea3e6c9b4856d08c6012c42a85a30b4e05f41be8857164901f679480a309ba470c18489871641010600e835f06ba0d6c368856d008200bc05480bb169610a4332866b26d20b14069807d0bbe3ca4184880f1b760ba406281e701f600f42098387055903ee92e906d23e903161af835b06f641b40e1407d803a0d741af8041005e02ec21480c526d215c403e40c58ada303406240d3a0ae0e9c04040bb803a0d742b940a988a23e6a020c01d06ba15cc00e835d06be00bc1ad825b004610a49b480d2803b02a400e903d0c1e15b436d924d1f363b1c7cb86fb008205ec5ea8149069221ca020c01d0ada49347cd903d0db602ec00680408153007481e8177100e02ea020c4631ba1007681e860f0c1a0104017856d00aa014c0a7815515d2007403ec14910e501060bd903d0ada16940a1806125fe14e40118041032a0c44326833b1d7901060bd835f207a02ec1af856d0b2240f457491cb02f64bfc69285a50a723e6c014802b0bc6050402086690152085c4ae807d1d1a096c06940a982f60d7c1c9838d18ea0a8c17a81e3099d010687d865f18ea0bba00ec98b1e3d003600686f902f64bfc25e85791cde169403088a7003a0aec0208dbd2706083a020c6c921ca1b7a00ec91d001a1b6c73b86c90dba05ec00e8029020e15e473781130222018445385a504220d7c98480411f82199c0d387131bdd010637c849307260e34403828f053e038c78980e50dba1b5c11c804100de094448f400d82f615e403088a70b4a08440068fa51f2e171c35186fb07da02a438b400d82f615e403088a7123a007401492ff097a041c08981110b4a08441af843d1cee0034458880704b6008c63a83310472043c4218b5101f5003600e8029005637cc2fd817b0af239bc45381070422179440391db001a01bc439885b10d900367258c710d6e0ac4336828110e601d400687051101044e25f92fe8223044403092fb114e15e40bd85a50422007401492ff020e12f425f8631189e172408983df01c6045408b861d0db249b208bc0291cee4c2405090b4822b38cc746411382f60d7c6fb411180c2229c2bc817b0b4a084436d8fa50b8e0ed435140d3909a378c421406180c20d7c0bd857901a6008c0ae858f0db616948ed8c7510e601d46bd88750e221bfa069c02301a601840ae845b0292476c43940d380c20d7c011815d0b1e1a3c1fa4061805200ac5fd80611aba25b4069909b1d15034e00e8029022101861af9217123a05ec014801d1aae018497f83a3097e12f42bc93af0b4a044c0158bfb027a04b498493f90536361c92c828f05aa13ac10b89250d52045c58a811509b2034a08bc36d001501861cf806082270e7c08941158e26468a089c25b00c30d7c0bd838d120a00ac00e883700524bfc4ec853900c2085c76a80e302120ada088c6d908ae187423340039cca38bc00186930bed041e24492ff111e169a082cec10b5103fe50e86fe807b082c01e40fb9bc6213207ac47500a20bd2064c0c9265503ce4a18c9481db37f404440e1917622d206fc64f138d037602b88b081b3378c04440d5873a05ca069c1990f2a48ba064c02908d225b201fd3f7007e) (ReplayFast.packedGroup 6 0x52e01c803714b9050e0a18dd9010a05160a290bb13e9051624c84a713e5050e5088a0b094e278a0a0c11d0dfa1b6436d8ad113fa125455c846f12da276c02588d2827f097c95b4127824e1b6c8cc811d027e01d40838ad6827f1b340938293242e4ed209cc6d910f904ae03d8ad6824f1b5c023812b0db21b7409f805d001604e4439807f153e01ec093928d06d904e636b8138827f2a8c09ec6d70277011c09cc39f10e504ae36b812b026f011c439413595a227f408e89191d4612b455c412f80aa3a4a095c12b0d9a485a095c2a105320c3c19e829f068e2a7c36686cb14b22a8c03a8685273e038c9cc817d042e0e32093c29f273e1b6436686d7154601bc70f8f92824b134445b411f879a0b8208ec11d07421bd408e409d813a028c47d835b16a23e4469b81af1b9904760238976822f03ac16e832a822b1e9413f409f8bc2027c6b781e882230d846ca410d81563b2c04441078b5a0012024d3750736012207dc93b04be239a024c42d17b2011c6af89c71c32008c1fc80fb020e2c24648810d02220ad465b8049173209fc1ca80eb048231e480c87968223096c1248d152236406446d911f11bd043664882b7055e311c65b8d151732278463c41078686000a07dce191abe01bc119800281eb46f407a40bf817e0daa066c0bb0422161a063c0d90155026e656809b1c9a08ec1f583c2818318041b182cb1db230647d34079808e476c4a6407783ea0bf406087830199011e01180ab00ea04440118047003a15b403a85f50dc235ec06e8f1d1ac202dc243404780ea1bb42fa86bd00ee011c22f8453091621b47348615087a0a4c30480790995011e03b804724ee05dc03b80750dda17d436086bd018e008c372920301f609da03bc077004617d437086c10d7a01d43768909137a03ee086800480ef4504023c107004601d437686e500ee04540238843186203ea08acc9d022a20f203bc10700ee01d43768871052a04560bb80c79a2639ba023c5f50d820da40968047018e17d437080750dda35ec3728f1d02ee04544a28453129d04562fa86e100ea35ec78e8c372179041e01180750bea1b840838909022309ec1434107804617d437080750dda1b0435e89bd1212041c086c92b0c29031e06383e3022201d437685f50dc235ec372897913924c3c0864111818e0e7403a86ed0bea1b846bd86e517b225e444589c8818f01dc03a86ed1af621d4438845f0046114c421886d206a2f6441e40779c3201dc7b6825b0046031c055407780ee007403a8d7b021b270c02388d880ef01d437685f50dc235ec372897910ea27240bb930f091639bc14691571b621b2c2ba863b1bde2d246ab8077231a499c2658553167d041e4de804711a103ee2fa86e100ea1bb411a884281bb1b6c69f80dd11ba1652041c0831d6d03ce0418e2a81a7020c5b840cd81060332065c0830f3d02f60418d8480cf019c54f40b1832621ca035c06b05b60b7453b406b94aa0b6452b406780f62872027c5210a2a0b5403580cb01a603cc0278067021a0c4c6628dbf1786083460e8c051d2a2eb49af8edf1729019e16a839b00cd013e2908525020e02c46628c9f0a2a0b5402780bd17420b7462a824b0186309401180c5176604640c188088187081c71140bd8632197c0808dd916d239cc1068c25180e3a545d98183009a3eac0118119213e057a027c2d51db2320c16c82d71742315402780230e2902c605e82d501862a343308a7d1d220b6453180b1141d030e32e86610a4a148408380fb0cba198416a84fd016234940618c4281f7044461f40f381a614842928529017a179467d8ad919ee33541be817b070631bc2cf86d51ba2181c33180311f6232242498ea681a714a45f6852117ce14945f280cb0a2a0b5406980f3022a2f72079c0670d5e04340018d2681a7032c05e85150bca189c31c80d3006a2fac5e585a501f601b439c8daf01e503ee259863709f22f8a079cb0d01e5034e5f0843105aa28e45d2935f16e6034c5ee82d901e719845eb40d385aa019c0c484110806103c15289890432198427485c305aa2b9c03390a5140228c2065c51b17d21484292851b0a5233346808cf919de167c079406b8a3614a40358d0100d61484292852901a62b6467e8cd519ee032c7d8859f06fa4de2065c5250a5233dc66a852119fa02f406582d5092612f4675803900da1ce46d781170232060c9af8ba3023a315c16e80fb194504761b888090496093c33341178a52148467e8cd507f20b545da811701622e8c0628c270216044a08bc529017a124c2928cf7097a33ac01c806d0e821fbc6818c570c26045c651832903a5045e2948c57017a124c2928cf7097a33ac01c806d0e7236bc66a80cb01f70a7c83d8c6e81a701ac2948bec80d7148416a80d301f601ac5ee8be7022b19845eb82d905ae2dcc0588bc680d703ec069852100d60b546628661187e310c058c04f016101ae07d80d30a4214540358c9f022a320c18c8117021630941fd838119b9045e73f8e7323ee337208ac3f905b22e840808e7f19ba0fec6128113830e4c8a035c06b151a149429081070cba04461be8ae080d714942908107022219841fc80bd022613f45c28b7b00d60e045ce83fb16ee042c99141138cba1984692811305ae045408b406b830601ac39c829b1d8a2dfa08bca0f0185045616a936514c6))))) (q (q (q (ReplayFast.packedGroup 6 0x39401880cf097a02ec07f811714be280c0198106822f02ec09382f50db21b6c73b84930dae1b7401b92c70e761d1c0838a0b05ba368c0e293f102921054511410789261e8a07fc031019e124c09380fe817b01440728031019e12f4249812709d6141405d80bd01ff2a1c4128a56817b02ec05e8a5f01fe280a05ec037258e1ce439d87cd0e8e372c505851f0355014607280cf092600c4093805109d613e42828a61151202f4506405181ca00c402180cf097a124c09386d90db6041c080938f00a22af45308a8908ee00dc96384210e721f041808acd0a621582083c6d90db639dc0728031019e12f4039828f0926049c36b86dd05ea041c9f88149022e050c52b8a0714362634043813f0829050e0188149024e0bd406786d70db61b740a189730075050e02180310292033c249940302571b6436b86db0dba0a2416e8415193241a450c4117824e0bd436b86db0dba29845448a0d144a0b7420a41078176049c0e2806314c22a245068f2f1c16368a031c6fd0db21b6c215806315ee041a072c03100e60a3c37e86d90db603944fb842b271e13e40318af7022e041e6c98dd303d9039608380cf097a03947d98107019e12f44fa803113d6049c4f6849313c6045c0e283d71b45045e4f5812713da278c16e82f50db21b6c73b86d70dba4fc40a4841513c9041e06784bd13ea109c28f803113d6049c4f684eb0a0a278c91b8dca819f010c36c86d7019e0172075c9eb0c2627ca035c12700d6281c50182d71409039e18e8031024e1be434b82b706fe1c62039c03100e50396365852f0b45010e0218031024e3a32021c043019f00c409382930561021608e86db020e1a12032c6fd0df204740a9806500aa015e03d8388808b049c07880bb0eda01ec50d40438df2010c38c8031008a156c57184930d2e0392022c6f900861c640188127008a0bd45e2812a808b13ac37c80430e3200c437e8057010a011458b80cf0926039609389fd1522299c5578adb15ba03c401b82fd040614a407940cf808600c4093856301ca04044fe8a9114ce2abc56d8a1115ba016401b82fd04060b74896408580ae1be402187190d922c6420f84f9019e04741d28084819f1b2437c80430e32015c58c8bc509d600c4093849313fa2a445338a11017b1b0c6e540bb824e03c40738a0680e7049c158405789d6010c01881270a2a14b42a6811d028627f45488a67155e2b6c01980eb05ba016417e82031b15010e2978031024e015c0218ab913fa2a4453380f100e6042c69788c90ac2124c275806d0e761d1c3c38dcb14222f145658425088e049c37e86f90dba2b5c2c1838903ba1954656818d083101ce0938a9113fa00c453380f100ae2ae40218a5301761d043d38073056102ee03680b902a101ce0938a91155e0fec17e86cd2202370408b8a7f05aa284418a8d15020202ec1e1405f94c627ec5558ac1149e03c417e81f500da03cc3a085270a3e1e9c56c8ac92202198453e4043829627cc02189ea80af348c018812713fa2a445338aaf158a03c401b80571a5e23242498ae300da13ac282873b14221d1c6e5405793fa00dc0938a9105fa1bf436c86f90db6294c0fa80570a3e2b2c9c7842b09f2284457b80cf0711015e4fe8127152203c40af4031824e1b6436486f90dae1b74018807300ae0194031829b0c7e011c4e3815b0a621c543358b1905aa0b140b18ac5159627f45488a7300be147c07882fb02ce1c6455788c914a607d41fd80bc82cf00c4039829b0d92015c032863f008e1b5c4e3815b0dba1b6403187150cd60b140b189fd05d628440198a73024e2a4417d80f1158a2b2c28f8eb502462b6c52981f702bf057c079416385d614c421e89ab0dba1b6436b800b138e1bf48cb912904fa2c1c070415f894a2b5a0adca7127f504ae364891b0cc901ce039839f006101ce095807309961b6436b848b00dd055e36b807510e504ae03984930062049c37e86f90db6056c97689fd152200e40958389258e1ce46dc815713a2046408d8a3b1b6629020abc1271522060c51d829b14e606340ab415b899601ce08e807313fa05660a9815082af1ffc529407380e604740a2c4b3095e27ea039c11d13e6054c55a40638db21b6c21584f908ed00c601881270db21b744f78a9700ae018c1248aa32612019454c84a700e618a45528145271e056a0a2c9ef024e2a0407886c9153619ac1758a0901ff00cc3d14073952e015c0328a99094e049c54086d90db601cc9fc842b15364cdc3e5874317e501ce0938a8101e22a5c27c8145201e2a6a032c6d90db612f47494063824e0ad2018c031024e1bf436c86f90dae1b6c36e8a8113de2a9417f8039056a2a8c124869d09664c4c16a88dd01fe2a7c2c193d900c500c609382b502ae1b6436486dd049200c488d82eb0cd610f426593b2806309240ab843d024e1bf436c86f90db61b740ac815f04fe198446e8031150227bc5048a7901fe01cc16c811d00ca071491c882a82c3049c37c8c1282bf049c0adc66105e1056621e86fd0a221b6436b82931546282454d84f11331055e09386fd0db21be436e82b50c7209240ab8a09150227bc5518f4d13561cec3a38a9f0b0603fc46e82d505e23d1c3308a9a82af092436c86dd22361b241758bc50cd5051654b8505141101ce034814500e5054e25d939a82a32ad40a7c4b315ad) (ReplayFast.packedGroup 6 0x1aec35a8559002617cc2af40138016049c37c86b50d9a004c0198755001600dc09386f90d7615643434031824e3602009c00b006e00c42ac80330a5e0a3c0718033042a004c36585a68027049c0198539006e002c36686f90d761ad42ac803f00860e4c00989fd006614e40058037024e1be435d85590d6a010c01f80390db21b3436b831d076627a420e8ae518ea01d40758952807300dc0058127097a4eda009c0330a7200dc249800b0d32049c37c803f0062156425e86b50086004c5538a85146e03c485c8e1b14de1d0418e87a70766365c5254013807e00c401b8127008228cc01985390016156437c86b500862a0c01c849300e21ce46dc8daf008a29ac79a801321e1011601b8031024e00fc519800b0df21ad42ac8033063a03346d98a3c808300e40198539001600dc0188559024e1be435a8043092603c4020806c80870c7c19940418e821e9c39c8db901e200fc0188043008a002c34c80410659011600581270df200dc01886b5063a156401f803305fa28d40668db3147d010600581270df200dc35a831d0ab200cc29c82d501c600cc00586cd17160102021c6cd072500fe2d08032806f002c09393b7006e1b2c019811d007e129402185a709760192021c07b0db61b5c51785a11446060c54c403f806e00fc4f3804500f627940c189ee807f04740b2803f13e605144fe403f806e1b6436d86cb00f6169c09789e4806f27ec09386d90db600dc01f8a8d156a11bc882842909d6283c8de805114c500fe0a7811c806f2b0408e84a715ad00ce36585a3008600cc08e8159007e00dc01980430062002c34c81270db21b6c2378505085213ac7a991bd01ea500c0428a0f144e312c06282f71062293a01fc033023a010c0938a8d09762a4201bcad50066047402184bb15b500ce36585a30d96169400581270df200c435a84bd0ab200fc02186991cfe00cc5478ab715b62ab407882fd1e9a1d043d3832f1b2e0fe40898a508067002c34c8031008600fc2ac81270df21ad401984bd0aa200dc5538a8314922abc0788f4d030e081c96a8741047a11743d383f905ee0cba01bc00b0d3200c4021803f0ab2049c37c86b500660594249820300b200e401b8a8d01e20bf4989804f01e500de00581270df200c435a8559007e010c34c803714a62a440c38207018608f453f83f90f4238d453940378086002c09380310aa6124c01f8037148a061c0ab403782ca1a647a687410fde03b402f807b006d017e36c86d70db6388406d865a80b312f40938a851496061c10380c30f4208f453d8a6f07f238d2019c4bd0926049c0778033150a39fc70d8aa7266a1d02019c12700662a3456b8f4d1cfe1d0499a8aaa8067049c36d86dd01721f2400280ab0e7e071409887830066016450d83fb1cfe287a02cc6db0dba060c0ae403f808600c40058699024e1be46a88a8100b2291c01f8559153e464425e8a970d6a02e43a08e7f0f4e365c54a403f823a016402186d90dae1b6c54f84b1094a00fc54b8a99025e067202cc00b0062354402c8207021608f40bf806680b3049c37c81610d69014616e838e80871b2c2d2804313f6011609389ed0db61b7403d89e5023248b47ed89e305ea27ac16e883c808727bc0c193ed13f500de01b818d030628b201bca15030e284a019c1f7164d00c60058127276d002e093800b027a0ad200ac04712a9002e01882930db21b5c0058ad100a200c454e800b824e00cc14986fd0d9a1be436e800b008600dc16a80451a2a3a341cf8383078604e45488a67155e28ec16e81ff1422005419a8388808b011436c86d700a30e7c0374045824e2a4453382d714fd00de021800b024e00cc14986d90dae0114746839f070601bc0938031151601645488a67155e28ec01b82fd03fe034c56e8661026a2b2c249851701e501160058127006200cc545829305de01145488a6714fe014424981351fbe2b72028c1270526002c1778045152229fc019828914cd011636c86d700ea3262021c00b024e0ada005c033052600c4093829b15020a6c55180751dea0924350804505aa010c00582eb152a282417e887a808b1b5c36c89d50dfa1b6c36e930922362a5c28989b680171b5c36c89d513561b74005825b0dfa378c49f83bd0596237c08a91a701c1010e14d8aa30d421b5c03a86dd0db2002c147825b0d92003c36b91df1bc624fa019c033053627ba019c29313fa01d436b86d9024e27b401889f90d42275441486dd001603e415b89eb01d6494c12f82f5271e27dc74683830a2e27c44f382fd03fe032a018c0cf0066132c2458030806b190c06f4031808600c409386d70db2033c4b9806e8067033c24980430062049c25e8073051e00cc53189fb151a2b0401b92c70e721f040228ac9084e2dbc01a83010c4e232456c8eb500bd01160938a8d14c61b6436d842b271e13e40318af705ea283c0a4812a806b033c249803313f6049c546803114c600dc96387390f8212f456080730086109c5b783010c4e039c56c4033819e12f409380e500a202f401980ff01de01145224033806200cc06784bd271601440728073051e124c0788035006e4b1c083873f0f0629d40e2810103ba293477b92d9155209a4561403581e207140808059097a0a3c2498a5f0a3e041c01a8a1703ba290c5f980770e7e296c3c1826925b22992019c0bd00a2)) (q (ReplayFast.packedGroup 6 0x16c06840338066012c0aa90b08097008c02740338066008c00980e30096013e002800901fe027c075804f0155038e014802d0c1e0342025cb050c1a474a019c0330012012c09387290ada3dec07186ab09be241c0148e4881c73dec8718e4907522122068c02f05a22cdc33585371b51017e088805e814b3db407f409f80ba0332027c04f07960402027c01304be0d6c08083ff06da086c0968137009e0f1c0cf8d631eca1794268866b0d9e3e32027c2b9077a384c7d6403381a2468402e80d1009e012c2f0807d024e1ca401b80ff019a001412f847906da0d6c21e8031025a0f0c04f803301490346025807d00ba004c093819f00121ca401b80ff019a001412f856708f216fc21e803109a2154c3b340c180121ca2009c10500fe010c093804f0026044c08b81150a7a325a027c2cf078e0f1436893be802701fc07e81110026079c3d48985005e0f1c06081150cc6013a009c07f02561ca40098117041639ea009c12b00fe004c084810b01a2038c4258eee81c7212c1e2401381c60f24104918f002504ae11483dc81fb03f40838114824f0fb408040f5817603d48944117820a01fc08b408d811a02b2091c03101fd023604680b880f7024c098807a80e703e403980fe823b150408e41198ca20472009c5cf0025045e2e88012822b174c009411389ca004a087c1ad0025041e2738012820b06cc00940fd8af6004a060c57d002501fe2ed801280ab175c009402180aa0082037c6e301f1000600e800080b346741aa40018596466c00082cb018203fc63b80f90bfa096c06d861880770d9c049402787960d6c1e383fd033e021407781d08003009c0008553067a043c03740278596009c8c580fe804f04741658c7701f2191c2fe861508860012000c33d0076009c0008209020e016403f810b047901fe0b78c2c80b3082438f8407047900ee1cf80018412041c00080270d761c3c35b40278412041c01d823b01fa33ca000c209020e042c11e823b00022f3c0138e470a9e09a40824027862e409403f896680030d64104810b020e08ec00080271c8e153c00e810b1d8204742378b2880030824083810b0476000438f805905e20c5c5794001820e0004104939707ed00061048107021608ec091811307ee3dfc2de831b204a0bbc7408ebf0982000407c41138e3e1ad2083c399026d040e0d88012820311b409b4047808e2aca07fc047138100fe023803e81f7011c07d4087808e021a058c047016103e602389c681eb011c47b40f3808e164a06dc04701b503c6023883281df011c43440ed808e248a075c04712a1039e02388fe81cb011c4a440e1808e263a06fc0471165034e02388e8819f011c47340cd808e235a065c047118d031602389ca8187011c4ab40bf808e267a05ec047139902ee02389b88173011c49740ad808e231204ec0471265025602388108127011c4904085808e226a040c047112d01ee02388bc80ef011c4604075808e224a039c647023901c62f8801280cf15bc009405d84ca0fa2020c0411a6e090c21b824305960172022c04500cd01be1ad82cb015a461c8e2867f1d4901b619e8972806f025401b406b816e051a034c43f023900466f18dfd04b60042003c0070125019e003846480cb001c84a4063800e3c9a02fc00708cd017600391aa80b3001c7784057800e49b2028c007244d013e00392628097001c68b4045800e3f22021c0070dfd010600386d4807f24841a789408077027467940398c96047201bc601017d00ce2a689028063110c08e401984be0dba009c04723b626ea005c60f00520b441b08111034e460a003c6cb0db61b5c37c86fd0016001c01b801300fe00c426091b3003100c600980070d92484c009800b000e049c37c86b900fe00c436c86d700662a4c55d8ad315ba2a943509273055227543098a688067004c0058007024e1be435c807f0db21b5c438806f15221a7c56840318016004c00384bf236600dc37e86f90dae1b6c365807f0033169c03d81811456288c1c492730065004e0188013000e002c36c86c90dae006401d805c8033004c005801916b600dc37e86f900ad0066009800700161b2401c801900770a8c31e4039800e049c37c86b9023a00dc36c86d723660174562849d15a100de00381270df21ad4003800b0db21b2436b803715ae01fc54f82a30c7a01ba01bc00700161b6436486d715ae017431e82a3153d00c60038030806718a44e34019806e047400381270df21ae437e86d90dae1b6c02e8fb115ba2a445688ab90a161a7c39940078dae011c439803300720e7c020811d008e00e400581270dfa1b6437c86d70db61b74154905700320bd4419803f0076285c50d82dd0546001c1c481b913b9010608e80470072002c03481270dfa1b6436486d70db61b74081819105523524040905700960bd4003883f106601ac39b83190cc208145b485110abe0fc4706899700ba05045584007824e0bd437e86d90df21b5c1c48a1714362884003861305ba236a01fc00b0db61b740c7815c8073004c005807f1546002c09386d90dae1b6c36e86cb00ce1fd408c85a71cde13049db806e806701fc005401395460474019811d006e004c54b403780161b6436d93a880672a642518a9e802712bc54f400b802600dc019800b024e1be49db93a30a5e010c35a4013801600dc01981270df2) (ReplayFast.packedGroup 5 0x2c7c1cb937680070094390804900060cfc6d64025805a01f4066842d01fe00949ba80f8805b008c05580cd01d600b407f825f004a00fc683402d8586009e013802b80320222014cf0501fd009e9c18088803f044c3464017845a089c69c814d204d003e0f38af503da040c087814d01463e3c1648107005d0006000800b80ba0d6c7c8800b0e56003c08d8053002d003e0058cf30e560a940058cf30596471439582a706b6003c058810910a20a64961400f80161cac1ad8f9100ba0484138801680170b2c47d805d011604ec0058d69001e029c04c80590c060c84013400f80ba002c09d835b1f220b2c8e2801702520484022800f2586007c0508029013602c2014c2a1053a438200fcf4316c202c200bc35b1f220b2c8e291891b9a02a400780170089002e1ad8f9102362254026802f1b9a002c0204001800223ea00cc01306b601f41b2800d003204b407980f1100e05dc05b839f1a22007c07f80730c2d0066066835b00fa04dc05b8019003f1804057401d8c4a03fa00dc07b017500665a380fe801b10b4011801b0df60d24006801f005200b461c400d803a15b406e801b0bbe015400c803306b604dc9b1800d17164cfa006c01b0bbe00ac2f1800d019100ce2ef856d177244aa00cc01b0bba00742ef8019204202cc7cd40198036177c07f804b0066006403a4033809603fc019825f0155012e00e80cc8067006c2ee801d0bbe03fc02a803306de01da019c03300960d6c1e382b9233e0382025c08d02762de2019c1a116ea378c043401ba3b6007400d80218096033200dc0331f2e15b40288f1f10b2018401080b7003501466618136809703fc0558c0b011100fe27b80f8800f008c055860100761bec161808922a6478400391de8077177c002807f002600ec011804b007e386478d84d1163e03e406380c504b6155c052404f8026022201fc013011201fc2ef804b007e013c0358136807f01fc01d803f079a03aa025c5e101c100fe384806f0e121afc025403b804600fc01d8013011203ac1e680ab021a0ff41708de305ae033201fc6fb0bca1c641e580231c32004c0758089015603147f482e1019900ee2f2807f0bbe178405f8023012604dc01d80ff01ea4e94027403b8bbe01fc009803f026e178405f803b04b6013c2f68f950c41013e05d897900d24212025c5bb024a1c2a01bc0db2051004e009801580ba049c01b80328027049c1ad801307860f2c01991a1002a0ffc10d860106b6004c019805700a23a0c311817900bd005606180151afa03e42ff806300ae3a12009c04b06b60144009404b8c0200ca009c1270066004c8f48b1b0181004e0d780130066))) (q (q (ReplayFast.packedGroup 4 0x4b41d7880701ae0082003c007002a0222003c0010032001c00e809c8003003c000401da32e0202000ce1900020222007c00f1c32047c05e400f801e03b401180d300f2001c09b801d01fe378c12d825f019601b44a293cb00e63d0200ec02301a6001c03c8137003a009c2c5808500d6035a013c0790b0244a200ec00700f204dc2c28589274a2512007ce1900020062003c023001e034c70c801d019600040768007001e00740658079005600b4072401d801e008c069843d004e0054076801d1bc5009e011800f01a60b5400dc079010a45ac00c80ec801f001400d843d004e00a4007802301ce3c5409b40298062035c07f40279c32006c00a8027005600a4016c43d088a44d407f402b887a45048da8122805302fc08f80b8804f006c00a80d9087a096c312802581fe097c066401d84b6097c00e401b8036008c05580471bfa00aa00dce190002008c05580891bfa047c00d401f8a02189200bc0470079003e21e84450051001e0778dfc80073864062802d004602ac01383af1bfa04b400180ff000e1a2c9c482b9021a0f2c038871a800f03e401a8037229a019c02a91d08007008c0558003004e37f4096802d004a1804003801f005e003c00b8136805f009c01180ab1bfa0034023402d804a00b407c914101fe00d40068036805b) (ReplayFast.packedGroup 3 0x2d400b4007803202b2001c001000e000c01d87290085001e0038013009e008c008800f01a6024c5878076801f003c02740159bc6013a008c023009e004405540138026001c0e28023002a033c0768137003a0c9c1e5839f27aa450407f80f9006a447c12d808e803b008c04e8701015a0ca404a80cf09d63fa485e81f5003a096c07d909b15f603e401c8b551a1203dc08e8082803b07d41b682df05ca04cc18180e901220f543d58744802b01f4007cde30022001c01d80eb019a37f4096825b04be42f407f821b03ce07b40cf83b70572007c76c4007818a000601180ab0046001c1d780170046001c00081371bfa)) (q (ReplayFast.packedGroup 2 0xc13d8014800700940028137000603fc88f80f901aa0002002c00301fe0464580400380020e6c0628001068a2ce4032400180020314002800700fa000c00d400780fa0d94001800501de00046fe80ed2706002a002c0050006037a002c07d000a000c1b28131232e37f421e836d04b6189407f8097000e) (q (ReplayFast.packedGroup 1 0x3403e8003011200240004003869e0da4023800300ba0224601800300020ce417782b91d960edc1e5819f000a08bc09b4005883a1bec90d8dfc8007) (ReplayFast.packedGroup 0 0x30dea0002001c3a10003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30341 : (runProg 6 (evenMask 217) (s30341,get4 s30341 0) p30341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h112 h116 h117 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z6034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7339 u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨Z189,(R Z4897 u12 12),Z189,Z189⟩,⟨Z917,(R Z6494 u28 28),Z917,Z917⟩,⟨(R Z1789 u43 43),(R Z7669 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z364 71),(R (R Z5375 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z6795,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R Z7845 u108 108),Z1957,Z1957⟩,Z3211⟩,⟨⟨Z574,Z5699,Z574,Z574⟩,⟨(R u91 Z1373 91),Z6971,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2140,Z3471⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4654 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z782 u48 48),Z6138,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1659,Z7455,Z1659,Z1659⟩,(R (R Z2608 u116 116) u118 118)⟩,⟨⟨Z289,Z4996,Z289,Z289⟩,⟨(R u84 Z1002 84),(R Z6558 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z7724,Z1825,Z1825⟩,Z2897⟩,⟨⟨(R u65 Z424 65),Z5417,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z6837 u116 116),Z1182,Z1182⟩,(R u7 Z1992 7),(R u126 Z3294 126)⟩,⟨⟨Z609,(R (R Z5768 u48 48) u112 112),Z609,Z609⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z7023 u108 108),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R u107 Z2233 107),Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4789 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z6286 u116 116),Z811,Z811⟩,⟨Z1724,(R Z7522 u28 28),Z1724,Z1724⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R u7 Z309 7),Z5206,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1049 u53 53),(R Z6638 u108 108),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1851,(R Z7753 u28 28),Z1851,Z1851⟩,(R u57 Z2941 57)⟩,⟨⟨Z472,Z5586,Z472,Z472⟩,⟨Z1223,(R Z6870 u108 108),Z1223,Z1223⟩,Z2036,Z3357⟩,⟨⟨(R Z650 u69 69),(R (R Z5841 u48 48) u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7207,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2325,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4852 u12 12) u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z885 u20 20),Z6378,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1752,(R Z7590 u28 28),Z1752,Z1752⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z332 71),Z5312,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6717,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1905 117),(R Z7799 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3020 57)⟩,⟨⟨Z491,Z5661,Z491,Z491⟩,⟨(R u121 Z1279 121),Z6895,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2080 u112 112),Z3417⟩,⟨⟨Z693,Z5872,Z693,Z693⟩,⟨(R u91 Z1585 91),(R (R Z7253 u28 28) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u126 Z2394 126),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4022 u12 12) u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z6062 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z7399,Z1640,Z1640⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4935,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z6510,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u107 Z1796 107),(R Z7684 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2860⟩,⟨⟨(R u71 Z368 71),(R (R Z5398 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z6801,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1968,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z580,Z5712,Z580,Z580⟩,⟨(R u91 Z1384 91),Z6987,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,(R Z6162 u116 116),Z787,Z787⟩,⟨(R u65 Z1689 65),(R Z7491 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2619⟩,⟨⟨Z293,Z5018,Z293,Z293⟩,⟨(R u84 Z1010 84),Z6574,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,(R (R Z7739 u28 28) u116 116),Z1829,Z1829⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z5529,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z6844 u28 28) u108 108),Z1197,Z1197⟩,(R u7 Z1997 7),(R Z3315 u112 112)⟩,⟨⟨Z626,(R (R Z5773 u48 48) u112 112),Z626,Z626⟩,⟨(R u84 Z1435 84),(R Z7114 u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4798 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z6314,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z7530 u28 28),Z1735,Z1735⟩,Z2671⟩,⟨⟨(R u7 Z315 7),Z5248,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),(R Z6658 u108 108),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1867 u116 116),(R (R Z7757 u28 28) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2951 121)⟩,⟨⟨Z478,Z5606,Z478,Z478⟩,⟨Z1228,(R (R Z6879 u108 108) u116 116),Z1228,Z1228⟩,(R Z2054 u48 48),Z3375⟩,⟨⟨Z654,(R (R Z5846 u48 48) u112 112),Z654,Z654⟩,⟨(R Z1499 u125 125),(R Z7217 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2336,Z3649⟩⟩,⟨⟨⟨Z141,(R Z4867 u12 12),Z141,Z141⟩,⟨(R u84 Z894 84),Z6398,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,(R Z7594 u28 28),Z1756,Z1756⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z336 7),Z5350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z6753,Z1105,Z1105⟩,⟨(R Z1919 u69 69),(R (R Z7813 u108 108) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5669,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6899 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2100 57),Z3424⟩,⟨⟨(R Z702 u94 94),Z5970,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u91 Z1590 91),(R Z7283 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2425 u48 48),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4413,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z6094 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,Z7426,Z1650,Z1650⟩,Z2560⟩,⟨⟨Z269,Z4949,Z269,Z269⟩,⟨(R u84 Z950 84),(R Z6526 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1814,(R (R Z7695 u28 28) u116 116),Z1814,Z1814⟩,(R u117 Z2865 117)⟩,⟨⟨Z387,Z5403,Z387,Z387⟩,⟨(R u71 Z1163 71),Z6820,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z1975 u118 118),Z3247⟩,⟨⟨Z589,(R (R Z5737 u48 48) u112 112),Z589,Z589⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6995 u28 28),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R Z2183 u108 108),Z3503⟩⟩,⟨⟨⟨Z35,(R Z4745 u12 12),Z35,Z35⟩,⟨Z798,Z6186,Z798,Z798⟩,⟨(R u65 Z1698 65),Z7506,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632⟩,⟨⟨(R Z297 u69 69),(R (R Z5039 u48 48) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6602,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1833,(R (R Z7744 u28 28) u108 108),Z1833,Z1833⟩,Z2924⟩,⟨⟨Z459,(R (R Z5544 u48 48) u112 112),Z459,Z459⟩,⟨(R u84 Z1209 84),Z6856,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u71 Z2013 71),Z3322⟩,⟨⟨Z632,Z5778,Z632,Z632⟩,⟨Z1461,Z7158,Z1461,Z1461⟩,(R (R Z2266 u12 12) u43 43),Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4832 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z6338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z7540,Z1740,Z1740⟩,Z2678⟩,⟨⟨(R u71 Z320 71),Z5272,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),(R Z6682 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R (R Z7761 u28 28) u116 116),Z1871,Z1871⟩,(R u121 Z2962 121)⟩,⟨⟨Z482,(R (R Z5636 u48 48) u112 112),Z482,Z482⟩,⟨(R u57 Z1244 57),Z6887,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2062,Z3384⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5855,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1577,Z7230,Z1577,Z1577⟩,(R Z2345 u125 125),Z3665⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4886 u12 12) u48 48) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z902 84),Z6422,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z7635,Z1760,Z1760⟩,Z2832⟩,⟨⟨(R u7 Z340 7),Z5358,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6768,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1931,(R Z7825 u116 116),Z1931,Z1931⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u107 Z523 107),(R (R Z5687 u48 48) u112 112),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1328,Z6906,Z1328,Z1328⟩,(R u121 Z2117 121),Z3430⟩,⟨⟨(R u7 Z707 7),Z5994,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1595,Z7295,Z1595,Z1595⟩,(R u107 Z2439 107),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4511,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,Z6122,Z754,Z754⟩,⟨(R Z1654 u94 94),Z7438,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z285,(R (R Z4984 u48 48) u112 112),Z285,Z285⟩,⟨(R u84 Z997 84),(R Z6542 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,Z7707,Z1821,Z1821⟩,Z2878⟩,⟨⟨(R u65 Z415 65),Z5409,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z6827 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1984 7),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z596 u108 108),Z5744,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z6999 u28 28) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2188 u108 108),Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4772 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z807 u112 112),(R Z6218 u108 108),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u65 Z1704 65),Z7514,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658⟩,⟨⟨(R u7 Z304 7),Z5049,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z6622 u116 116),Z1023,Z1023⟩,⟨Z1837,(R Z7749 u28 28),Z1837,Z1837⟩,(R Z2928 u118 118)⟩,⟨⟨(R Z464 u12 12),(R (R Z5570 u48 48) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1219 84),(R Z6861 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u71 Z2021 71),Z3351⟩,⟨⟨Z644,Z5788,Z644,Z644⟩,⟨Z1484,Z7191,Z1484,Z1484⟩,Z2310,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4846 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z6362 u28 28),Z859,Z859⟩,⟨Z1746,(R Z7568 u28 28),Z1746,Z1746⟩,(R Z2691 u20 20)⟩,⟨⟨(R u71 Z328 71),(R (R Z5297 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,(R Z6698 u108 108),Z1079,Z1079⟩,⟨Z1899,(R Z7767 u28 28),Z1899,Z1899⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z487,Z5655,Z487,Z487⟩,⟨(R u121 Z1271 121),(R Z6891 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2075,Z3390⟩,⟨⟨Z683,Z5862,Z683,Z683⟩,⟨Z1581,Z7240,Z1581,Z1581⟩,(R u126 Z2382 126),Z3692⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4892 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z906 84),(R Z6454 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,(R (R Z7650 u28 28) u116 116),Z1764,Z1764⟩,(R Z2849 u53 53)⟩,⟨⟨(R u7 Z344 7),(R (R Z5366 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z6785,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z7833 u108 108),Z1951,Z1951⟩,(R u126 Z3200 126)⟩,⟨⟨(R u107 Z532 107),(R (R Z5692 u48 48) u112 112),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1340 u94 94),(R Z6949 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 (R u107 Z2125 107) 121),Z3446⟩,⟨⟨(R u7 Z716 7),Z6010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z7312,Z1606,Z1606⟩,(R Z2451 u112 112),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z6046,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z7348,Z1637,Z1637⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4901 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z6498,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1790 u43 43),(R Z7674 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2856⟩,⟨⟨(R u71 Z365 71),Z5377,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z6797,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1961,(R (R Z7851 u108 108) u116 116),Z1961,Z1961⟩,Z3231⟩,⟨⟨Z575,Z5700,Z575,Z575⟩,⟨(R u91 Z1375 91),Z6973,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2151,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4655 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z6142,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1663 1),Z7462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2611 u118 118)⟩,⟨⟨Z290,Z4997,Z290,Z290⟩,⟨(R u84 Z1004 84),(R (R Z6562 u28 28) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1826,(R Z7729 u108 108),Z1826,Z1826⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),Z5519,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R Z6840 u28 28),Z1184,Z1184⟩,(R u7 Z1993 7),(R u126 Z3301 126)⟩,⟨⟨Z620,(R (R Z5769 u48 48) u112 112),Z620,Z620⟩,⟨(R u91 Z1430 91),(R Z7033 u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4792 u12 12) u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),Z6294,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R (R Z7527 u28 28) u108 108),Z1726,Z1726⟩,Z2667⟩,⟨⟨(R u7 Z310 7),Z5223,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1051,Z6642,Z1051,Z1051⟩,⟨Z1857,(R Z7754 u28 28),Z1857,Z1857⟩,(R u57 Z2945 57)⟩,⟨⟨Z473,Z5588,Z473,Z473⟩,⟨(R u84 Z1225 84),(R Z6874 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2042,Z3359⟩,⟨⟨(R Z651 u69 69),(R (R Z5842 u48 48) u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7209,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2330,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4861 u12 12) u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),(R Z6386 u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,(R Z7591 u28 28),Z1753,Z1753⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5328,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6720,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1909 117),(R Z7801 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3029 57)⟩,⟨⟨Z492,(R (R Z5665 u48 48) u112 112),Z492,Z492⟩,⟨(R u121 Z1280 121),Z6896,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2081 u112 112),Z3418⟩,⟨⟨Z696,Z5954,Z696,Z696⟩,⟨(R u91 Z1586 91),(R Z7268 u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2396 u112 112),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4227 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z740 71),Z6074,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1641,Z7400,Z1641,Z1641⟩,(R u121 Z2548 121)⟩,⟨⟨Z247,Z4936,Z247,Z247⟩,⟨(R u91 (R u84 Z945 84) 91),Z6514,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u107 Z1799 107),(R Z7688 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z369 71),(R (R Z5400 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z6808 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z1971 u118 118),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z583,Z5714,Z583,Z583⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6988 u108 108),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4734 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,Z6166,Z790,Z790⟩,⟨(R u65 Z1692 65),Z7501,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2620⟩,⟨⟨(R Z294 u69 69),Z5019,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1013 84),(R Z6586 u108 108),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1830,(R Z7741 u28 28),Z1830,Z1830⟩,Z2912⟩,⟨⟨Z436,Z5530,Z436,Z436⟩,⟨(R Z1203 u20 20),(R Z6845 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2007 71),Z3317⟩,⟨⟨Z628,Z5774,Z628,Z628⟩,⟨(R u84 Z1437 84),(R Z7124 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R u107 Z2241 107) u123 123),Z3606⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4813 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z6318,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z7531,Z1736,Z1736⟩,Z2672⟩,⟨⟨(R u7 Z316 7),(R (R Z5251 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1058 117),(R Z6666 u116 116),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7758 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2952 121)⟩,⟨⟨Z479,(R (R Z5610 u48 48) u112 112),Z479,Z479⟩,⟨Z1232,Z6884,Z1232,Z1232⟩,(R Z2055 u48 48),Z3376⟩,⟨⟨Z657,(R (R Z5850 u48 48) u112 112),Z657,Z657⟩,⟨Z1553,(R Z7223 u108 108),Z1553,Z1553⟩,Z2339,Z3651⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4876 u12 12) u48 48) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z897,Z6406,Z897,Z897⟩,⟨Z1757,(R (R Z7595 u28 28) u116 116),Z1757,Z1757⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z337 7),Z5353,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z6758,Z1108,Z1108⟩,⟨Z1924,(R Z7814 u108 108),Z1924,Z1924⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),Z5670,(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6900,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u57 Z2102 57),Z3425⟩,⟨⟨(R Z703 u94 94),Z5974,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u91 Z1591 91),(R (R Z7288 u108 108) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2426 u43 43) u48 48),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4441 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z6102,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,Z7428,Z1651,Z1651⟩,Z2576⟩,⟨⟨Z270,Z4950,Z270,Z270⟩,⟨(R u91 (R u84 Z952 84) 91),Z6530,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1818,(R Z7696 u28 28),Z1818,Z1818⟩,(R u117 Z2866 117)⟩,⟨⟨(R u1 Z389 1),Z5405,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z6821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z1976 u118 118),Z3257⟩,⟨⟨Z593,Z5738,Z593,Z593⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6996 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R Z2185 u108 108),Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4749 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,Z6190,Z801,Z801⟩,⟨(R u65 Z1700 65),Z7507,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2635 u179 179)⟩,⟨⟨(R Z298 u69 69),(R (R Z5040 u48 48) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6610,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,(R Z7745 u28 28),Z1834,Z1834⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨Z460,Z5549,Z460,Z460⟩,⟨(R u84 Z1213 84),Z6857,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u71 Z2016 71),Z3323⟩,⟨⟨Z635,Z5780,Z635,Z635⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7159 u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2267 u12 12) u43 43) u48 48),Z3612⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4839 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R Z6342 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,(R Z7548 u108 108),Z1741,Z1741⟩,Z2680⟩,⟨⟨(R u71 Z321 71),Z5275,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),Z6686,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1893,(R (R (R Z7764 u28 28) u108 108) u116 116),Z1893,Z1893⟩,(R u121 Z2963 121)⟩,⟨⟨Z483,Z5641,Z483,Z483⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6888,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2068,Z3385⟩,⟨⟨Z679,Z5856,Z679,Z679⟩,⟨(R Z1578 u27 27),Z7232,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R Z2346 u125 125),Z3689⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4887 u12 12) u48 48) u112 112),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z903 84),(R Z6442 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,Z7638,Z1761,Z1761⟩,Z2834⟩,⟨⟨(R u7 Z341 7),Z5360,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6774,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1937,(R Z7827 u108 108),Z1937,Z1937⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u91 Z525 91),(R (R Z5688 u48 48) u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1336 u94 94),(R Z6913 u108 108),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2119 121),Z3441⟩,⟨⟨(R u7 Z710 7),Z5998,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1597 91),Z7296,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u107 Z2440 107),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4562 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z6126,Z758,Z758⟩,⟨(R Z1655 u94 94),Z7439,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨Z286,Z4989,Z286,Z286⟩,⟨(R u84 Z998 84),(R Z6546 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,(R Z7714 u108 108),Z1822,Z1822⟩,Z2884⟩,⟨⟨(R u65 Z418 65),Z5410,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z6830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1986 7),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z597 u108 108),Z5745,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z7000 u28 28),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u107 Z2226 107),Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4774 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z808 u112 112),(R Z6226 u116 116),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1706,Z7516,Z1706,Z1706⟩,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨(R u7 Z305 7),Z5054,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1024,Z6626,Z1024,Z1024⟩,⟨Z1838,(R (R Z7750 u28 28) u108 108),Z1838,Z1838⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨Z467,Z5575,Z467,Z467⟩,⟨(R u84 Z1220 84),Z6864,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u71 Z2022 71),Z3352⟩,⟨⟨(R Z646 u69 69),(R (R Z5821 u48 48) u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1485,Z7203,Z1485,Z1485⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4847 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z6366,Z864,Z864⟩,⟨Z1749,(R Z7578 u28 28),Z1749,Z1749⟩,(R Z2692 u20 20)⟩,⟨⟨(R u71 Z329 71),Z5301,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z6702 u116 116),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R (R Z7768 u28 28) u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z488,(R (R Z5656 u48 48) u112 112),Z488,Z488⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6892,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2077 u112 112),Z3412⟩,⟨⟨Z685,Z5866,Z685,Z685⟩,⟨Z1582,Z7242,Z1582,Z1582⟩,(R u126 Z2384 126),Z3694⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4893 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z909,Z6462,Z909,Z909⟩,⟨Z1765,Z7652,Z1765,Z1765⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z361 71),Z5368,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z6787,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1952,(R Z7837 u108 108),Z1952,Z1952⟩,(R u126 Z3202 126)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5693,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1369 91),(R Z6955 u108 108),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u121 Z2126 121),Z3449⟩,⟨⟨(R u7 Z719 7),(R Z6014 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z7314,Z1614,Z1614⟩,Z2507,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z6054,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R (R Z7358 u28 28) u108 108),Z1638,Z1638⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4903 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z6502,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1791 u43 43),Z7679,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2858⟩,⟨⟨(R u71 Z366 71),Z5379,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z6798,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1963,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z577,Z5705,Z577,Z577⟩,⟨(R u91 Z1379 91),(R Z6978 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4666 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z784 u12 12) u48 48),Z6146,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),(R Z7475 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2612 u116 116) u118 118)⟩,⟨⟨Z291,Z5000,Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z6566 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,(R Z7733 u28 28),Z1827,Z1827⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z5522,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,(R Z6841 u28 28),Z1191,Z1191⟩,(R u7 Z1995 7),(R u126 Z3303 126)⟩,⟨⟨Z621,(R (R Z5771 u48 48) u112 112),Z621,Z621⟩,⟨(R u84 Z1431 84),(R Z7049 u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3548⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4793 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z6306,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z7528 u28 28),Z1729,Z1729⟩,Z2668⟩,⟨⟨(R u7 Z312 7),Z5233,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u117 Z1053 117),(R Z6646 u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z7755 u28 28) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z2946 57)⟩,⟨⟨Z476,(R (R Z5591 u48 48) u112 112),Z476,Z476⟩,⟨(R u84 Z1226 84),(R Z6876 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2052 u48 48),Z3372⟩,⟨⟨Z652,(R (R Z5844 u48 48) u112 112),Z652,Z652⟩,⟨(R (R Z1497 u94 94) u125 125),Z7210,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2332,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4862 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),Z6390,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,(R Z7592 u28 28),Z1754,Z1754⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨Z334,(R (R Z5333 u48 48) u112 112),Z334,Z334⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6750,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1911 117),(R Z7808 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3071⟩,⟨⟨Z493,Z5666,Z493,Z493⟩,⟨Z1288,(R Z6897 u108 108),Z1288,Z1288⟩,(R Z2082 u112 112),Z3420⟩,⟨⟨(R Z699 u94 94),Z5958,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1588,(R Z7274 u108 108),Z1588,Z1588⟩,Z2401,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z6078,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,Z7405,Z1642,Z1642⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z267,Z4940,Z267,Z267⟩,⟨(R u84 Z947 84),(R Z6518 u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1802 107),(R (R Z7693 u28 28) u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z370 71),(R (R Z5401 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z6814 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z1973 u118 118),Z3245⟩,⟨⟨Z584,Z5715,Z584,Z584⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6992 u28 28),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2171,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4741 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z795,Z6174,Z795,Z795⟩,⟨(R u65 Z1694 65),Z7503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2623⟩,⟨⟨(R Z295 u69 69),(R (R Z5036 u48 48) u112 112),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1017 84),Z6590,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z7742 u28 28),Z1831,Z1831⟩,Z2913⟩,⟨⟨Z440,(R (R Z5535 u48 48) u112 112),Z440,Z440⟩,⟨(R Z1205 u20 20),(R (R Z6846 u28 28) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u71 Z2010 71),Z3318⟩,⟨⟨Z629,Z5776,Z629,Z629⟩,⟨(R u84 Z1438 84),(R (R Z7133 u28 28) u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2256,Z3609⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4819 u12 12) u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z6322,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z7533,Z1738,Z1738⟩,Z2674⟩,⟨⟨(R u7 Z317 7),Z5256,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1060,Z6670,Z1060,Z1060⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7759 u28 28) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2953 121)⟩,⟨⟨Z480,Z5615,Z480,Z480⟩,⟨Z1235,Z6885,Z1235,Z1235⟩,Z2057,Z3380⟩,⟨⟨Z663,(R (R Z5852 u48 48) u112 112),Z663,Z663⟩,⟨Z1557,Z7227,Z1557,Z1557⟩,(R Z2342 u125 125),Z3661⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4883 u12 12) u48 48) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z899,(R Z6410 u28 28),Z899,Z899⟩,⟨Z1758,(R Z7596 u28 28),Z1758,Z1758⟩,Z2825⟩,⟨⟨(R u7 Z338 7),Z5355,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z6759,Z1114,Z1114⟩,⟨Z1925,(R Z7819 u108 108),Z1925,Z1925⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z5671,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6903,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 (R u107 Z2112 107) 121),Z3427⟩,⟨⟨(R Z704 u94 94),Z5986,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u91 Z1592 91),(R Z7289 u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2427 u43 43),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4473,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z6110,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z7432 u116 116),Z1652,Z1652⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨Z271,Z4967,Z271,Z271⟩,⟨(R u91 Z958 91),(R Z6534 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1819,Z7697,Z1819,Z1819⟩,Z2868⟩,⟨⟨(R u1 Z392 1),Z5406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z6823,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1977,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z594 u108 108),Z5740,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u91 Z1421 91),(R (R Z6997 u28 28) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2186 u108 108),Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4750 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z805,Z6198,Z805,Z805⟩,⟨(R u65 Z1701 65),(R Z7508 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651⟩,⟨⟨(R u7 Z302 7),Z5045,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6614 u108 108),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1835,(R (R Z7746 u28 28) u116 116),Z1835,Z1835⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R Z461 u12 12),(R (R Z5566 u48 48) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1215 84),Z6858,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u71 Z2018 71),Z3326⟩,⟨⟨Z638,Z5781,Z638,Z638⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7169 u108 108),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R Z2268 u12 12) u48 48),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4842 u12 12) u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z6354,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R Z7553 u108 108),Z1743,Z1743⟩,Z2683⟩,⟨⟨(R u71 Z322 71),Z5276,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z6690 u108 108),Z1076,Z1076⟩,⟨(R Z1894 u53 53),(R (R Z7765 u28 28) u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z484,Z5650,Z484,Z484⟩,⟨(R u121 Z1268 121),Z6889,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2069,Z3386⟩,⟨⟨Z680,Z5860,Z680,Z680⟩,⟨(R Z1579 u27 27),Z7233,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R Z2347 u125 125),Z3690⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4888 u12 12) u48 48) u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z904 84),Z6446,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,(R Z7639 u108 108),Z1762,Z1762⟩,Z2843⟩,⟨⟨(R u7 Z342 7),Z5361,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6779,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7828 u108 108) u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u107 Z526 107),(R (R Z5690 u48 48) u112 112),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1337 u94 94),Z6918,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 (R u107 Z2121 107) 121),Z3443⟩,⟨⟨(R u7 Z713 7),Z6002,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1598 91),Z7301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u107 Z2444 107),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u12 12),(R Z6130 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1656 u94 94),(R (R Z7449 u28 28) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2596⟩,⟨⟨Z287,Z4992,Z287,Z287⟩,⟨(R u84 Z999 84),(R Z6550 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,Z7718,Z1823,Z1823⟩,Z2885⟩,⟨⟨(R u65 Z421 65),Z5411,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z6831,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u7 Z1987 7),(R u126 Z3291 126)⟩,⟨⟨(R Z598 u108 108),Z5750,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u91 Z1426 91),(R Z7005 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u107 Z2228 107),Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4777 u12 12) u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z809 u112 112),Z6250,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1712,Z7517,Z1712,Z1712⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨(R u7 Z306 7),Z5056,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z6630,Z1044,Z1044⟩,⟨Z1845,(R Z7751 u28 28),Z1845,Z1845⟩,(R u57 Z2939 57)⟩,⟨⟨Z469,Z5580,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z6865 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u71 Z2023 71),Z3353⟩,⟨⟨(R Z647 u69 69),(R (R Z5838 u48 48) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1487,Z7204,Z1487,Z1487⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4848 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z6370,Z869,Z869⟩,⟨Z1750,(R Z7588 u28 28),Z1750,Z1750⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z330 71),Z5305,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z6710 u116 116),Z1088,Z1088⟩,⟨Z1902,(R Z7783 u108 108),Z1902,Z1902⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z489,Z5658,Z489,Z489⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6893,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2078 u112 112),Z3413⟩,⟨⟨Z689,Z5867,Z689,Z689⟩,⟨Z1583,(R Z7244 u108 108),Z1583,Z1583⟩,(R u126 Z2391 126),Z3696⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4895 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z910,(R Z6478 u108 108),Z910,Z910⟩,⟨(R Z1787 u43 43),Z7655,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u117 Z2853 117)⟩,⟨⟨(R u71 Z362 71),Z5370,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z6791 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R Z7839 u108 108),Z1954,Z1954⟩,(R u126 Z3205 126)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5695,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1370 91),(R Z6961 u28 28),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 Z2128 121),Z3469⟩,⟨⟨(R u7 Z720 7),(R Z6022 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7315,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2509 57),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z6058,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,(R Z7384 u108 108),Z1639,Z1639⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4925,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z6506,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u107 Z1793 107),(R (R Z7683 u108 108) u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2859⟩,⟨⟨(R u71 Z367 71),(R (R Z5397 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z6800,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1965,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z578,(R (R Z5710 u48 48) u112 112),Z578,Z578⟩,⟨(R u91 Z1381 91),Z6983,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4667 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z785,(R Z6154 u108 108),Z785,Z785⟩,⟨(R u1 Z1672 1),(R Z7485 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613⟩,⟨⟨Z292,Z5002,Z292,Z292⟩,⟨(R u84 Z1008 84),Z6570,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,(R Z7735 u28 28),Z1828,Z1828⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z430 65),(R (R Z5525 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R Z6843 u28 28),Z1196,Z1196⟩,(R u7 Z1996 7),(R u126 Z3305 126)⟩,⟨⟨Z625,(R (R Z5772 u48 48) u112 112),Z625,Z625⟩,⟨(R u84 Z1434 84),(R Z7097 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4797 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z6310 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R (R Z7529 u28 28) u116 116),Z1734,Z1734⟩,Z2669⟩,⟨⟨(R u7 Z314 7),Z5245,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,Z6650,Z1054,Z1054⟩,⟨(R Z1866 u108 108),(R Z7756 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z477,Z5592,Z477,Z477⟩,⟨(R u84 Z1227 84),(R Z6878 u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2053,Z3373⟩,⟨⟨Z653,(R (R Z5845 u48 48) u112 112),Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7211 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2334,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4866 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),(R Z6394 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,(R (R Z7593 u28 28) u108 108),Z1755,Z1755⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z335 7),Z5338,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z6752,Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z7810 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5667,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6898,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2089 57),Z3422⟩,⟨⟨(R Z701 u94 94),Z5962,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1589,(R Z7279 u108 108),Z1589,Z1589⟩,(R (R Z2423 u43 43) u48 48),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4374,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R Z6086 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z7413 u28 28),Z1649,Z1649⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z268,Z4941,Z268,Z268⟩,⟨(R u91 (R u84 Z948 84) 91),Z6522,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u107 Z1805 107),(R Z7694 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u117 Z2864 117)⟩,⟨⟨Z386,(R (R Z5402 u48 48) u112 112),Z386,Z386⟩,⟨(R u71 Z1161 71),Z6818,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z1974 u118 118),Z3246⟩,⟨⟨Z586,(R (R Z5736 u48 48) u112 112),Z586,Z586⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6993 u28 28),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2180,Z3501⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4744 u12 12) u48 48) u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z796,Z6178,Z796,Z796⟩,⟨(R u65 Z1695 65),Z7504,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2630⟩,⟨⟨(R Z296 u69 69),(R (R Z5037 u48 48) u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6594 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1832,(R Z7743 u28 28),Z1832,Z1832⟩,Z2914⟩,⟨⟨Z450,Z5540,Z450,Z450⟩,⟨(R Z1207 u20 20),(R Z6847 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u71 Z2012 71),Z3321⟩,⟨⟨Z631,Z5777,Z631,Z631⟩,⟨Z1447,(R (R Z7135 u28 28) u116 116),Z1447,Z1447⟩,(R (R (R Z2264 u12 12) u43 43) u48 48),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4820 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),(R Z6334 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,Z7534,Z1739,Z1739⟩,Z2677⟩,⟨⟨(R u71 Z319 71),(R (R Z5270 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),(R Z6674 u108 108),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7760 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨Z481,(R (R Z5632 u48 48) u112 112),Z481,Z481⟩,⟨(R u57 Z1242 57),Z6886,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2059,Z3382⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5854,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1574 u27 27),Z7229,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2344 u125 125),Z3663⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4884 u12 12) u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),Z6418,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,(R Z7629 u108 108),Z1759,Z1759⟩,Z2830⟩,⟨⟨(R u7 Z339 7),(R (R Z5356 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6765,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1928,(R Z7823 u108 108),Z1928,Z1928⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R u91 Z522 91),(R (R Z5680 u48 48) u112 112),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1322,Z6905,Z1322,Z1322⟩,(R u121 Z2115 121),Z3428⟩,⟨⟨Z705,(R Z5990 u28 28),Z705,Z705⟩,⟨Z1594,Z7293,Z1594,Z1594⟩,(R u107 Z2438 107),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4485 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z6114,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),Z7436,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨Z272,Z4977,Z272,Z272⟩,⟨(R u91 Z961 91),(R Z6538 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1820,Z7700,Z1820,Z1820⟩,Z2876⟩,⟨⟨(R u1 Z398 1),Z5407,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z6824,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1981 7),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z595 u108 108),Z5741,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6998 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2187,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4768 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z806 u112 112),Z6202,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1703 65),Z7513,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655⟩,⟨⟨(R u7 Z303 7),Z5046,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6618,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1836,(R Z7747 u28 28),Z1836,Z1836⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z462 u12 12),(R (R Z5569 u48 48) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1217,(R Z6859 u108 108),Z1217,Z1217⟩,(R u71 Z2019 71),Z3328⟩,⟨⟨Z641,Z5786,Z641,Z641⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7188,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2295,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4843 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),Z6358,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R Z7563 u108 108),Z1744,Z1744⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z327 71),(R (R Z5296 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,(R (R Z6694 u108 108) u116 116),Z1077,Z1077⟩,⟨(R Z1897 u53 53),(R (R Z7766 u28 28) u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z486,Z5652,Z486,Z486⟩,⟨(R u121 Z1270 121),Z6890,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2072,Z3388⟩,⟨⟨Z682,Z5861,Z682,Z682⟩,⟨(R u91 Z1580 91),(R Z7234 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u126 Z2380 126),Z3691⟩⟩,⟨⟨⟨Z182,(R Z4891 u12 12),Z182,Z182⟩,⟨(R u84 Z905 84),Z6450,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,(R (R Z7648 u28 28) u108 108),Z1763,Z1763⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z343 7),Z5362,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z6781,Z1129,Z1129⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7829 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5691 u48 48) u112 112),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1338,(R Z6942 u108 108),Z1338,Z1338⟩,(R u121 (R u107 Z2123 107) 121),Z3445⟩,⟨⟨(R u7 Z714 7),Z6006,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1603,Z7308,Z1603,Z1603⟩,(R u107 Z2446 107),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4651 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z780 u12 12) u48 48),Z6134,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1658 u94 94),(R (R Z7451 u28 28) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2607 u116 116) u118 118)⟩,⟨⟨Z288,(R (R Z4995 u48 48) u112 112),Z288,Z288⟩,⟨(R u84 Z1001 84),(R (R Z6554 u28 28) u108 108),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,(R Z7719 u108 108),Z1824,Z1824⟩,Z2888⟩,⟨⟨(R u65 Z422 65),Z5415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z6833,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u7 Z1990 7),(R u126 Z3292 126)⟩,⟨⟨Z599,Z5752,Z599,Z599⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z7018 u108 108),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,(R u107 Z2230 107),Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4782 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u112 112),Z6258,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1723,(R Z7518 u108 108),Z1723,Z1723⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R u7 Z308 7),Z5205,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1046 u53 53),Z6634,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1848,(R (R Z7752 u28 28) u116 116),Z1848,Z1848⟩,(R u57 Z2940 57)⟩,⟨⟨Z470,Z5584,Z470,Z470⟩,⟨Z1222,(R Z6867 u116 116),Z1222,Z1222⟩,Z2030,Z3355⟩,⟨⟨(R Z649 u69 69),(R (R Z5840 u48 48) u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1490,Z7206,Z1490,Z1490⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4849 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z6374,Z882,Z882⟩,⟨Z1751,(R Z7589 u28 28),Z1751,Z1751⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z331 71),Z5310,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6713,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1903 117),Z7798,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3019 57)⟩,⟨⟨Z490,Z5660,Z490,Z490⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6894,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2079,Z3415⟩,⟨⟨Z691,Z5868,Z691,Z691⟩,⟨(R u91 Z1584 91),(R Z7246 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u126 Z2393 126),Z3725⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4896 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z915,(R Z6486 u116 116),Z915,Z915⟩,⟨Z1788,(R Z7663 u108 108),Z1788,Z1788⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z363 71),Z5371,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z6794,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,(R (R Z7844 u108 108) u116 116),Z1955,Z1955⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z573,Z5696,Z573,Z573⟩,⟨(R u91 Z1372 91),(R Z6967 u108 108),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2136,Z3470⟩,⟨⟨(R u7 Z722 7),Z6030,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7322 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2535 121),Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30341 ok30341)
