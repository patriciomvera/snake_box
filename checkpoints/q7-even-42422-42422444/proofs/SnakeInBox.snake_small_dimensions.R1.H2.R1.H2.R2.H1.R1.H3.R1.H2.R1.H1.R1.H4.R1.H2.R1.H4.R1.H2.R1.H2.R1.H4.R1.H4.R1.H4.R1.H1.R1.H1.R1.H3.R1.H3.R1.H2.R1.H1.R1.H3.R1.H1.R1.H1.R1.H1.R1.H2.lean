import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34253 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892087766876188) (lf 882782497476739084) (lf 90117)) (node (lf 55528357404707) (lf 1008923974476496982) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736546106405347394) (lf 7379562420672666271798) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7986798679) (lf 1026943867457142880) (lf 7986798679) (lf 7986798679))) (node (node (lf 614411) (lf 131950724382778) (lf 909828290133966874) (lf 614411)) (node (lf 95669055742090) (lf 9150404801462079504412) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901350691461298454544) (lf 963880277192015930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260687) (lf 1130525562193559572) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 126453166162010) (lf 936849889374634032) (lf 10403111059)) (node (lf 12148170915) (lf 8486313016404165951532) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701911) (lf 105560230543424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375425) (lf 138000118513706) (lf 3375425) (lf 3375425))) (node (node (lf 86871888846986) (lf 94568201404460) (lf 86871888846986) (lf 86871888846986)) (node (lf 1414164371814563866) (lf 98961147248692) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1974503) (lf 123151745499212) (lf 1974503) (lf 1974503)) (node (lf 3187075) (lf 6494001586253917896712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138823) (lf 94567060308012) (lf 7674593213570546450452) (lf 1138823)) (node (lf 15369347237) (lf 1080987066072694880) (lf 15369347237) (lf 15369347237)) (node (lf 12101424440460528091144) (lf 8855337975369133785142) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2105595) (lf 1117019159479009382) (lf 2105595) (lf 2105595))) (node (node (lf 774704907278172292) (lf 105562445430848) (lf 104465953177632) (lf 774704907278172292)) (node (lf 97318390243469) (lf 8265006121918684200988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 123151745499194) (lf 1728707) (lf 1728707)) (node (lf 3277083) (lf 1130494776270176282) (lf 3277083) (lf 3277083))) (node (node (lf 99516071190661) (lf 1117015861950873696) (lf 111063023042630) (lf 99516071190661)) (node (lf 828761849185206420) (lf 94566456180780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510338137) (lf 105561572851776) (lf 6510338137) (lf 6510338137)) (node (lf 3490121) (lf 138001460543550) (lf 3490121) (lf 3490121))) (node (node (lf 103364630364308) (lf 900819991233364022) (lf 103364630364308) (lf 103364630364308)) (node (lf 11732696719620923899934) (lf 8265042163909842763828) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15906676909) (lf 125352782102604) (lf 15906676909) (lf 15906676909)) (node (lf 85772108652572) (lf 909828288926007304) (lf 85772108652572) (lf 85772108652572)))) (node (node (node (lf 1409392645) (lf 1008905281637974068) (lf 82469277925398) (lf 1409392645)) (node (lf 15503646887) (lf 131951596912752) (lf 15503646887) (lf 15503646887)) (node (lf 13826089098) (lf 1035927976699183158) (lf 13826089098) (lf 13826089098)) (node (lf 1157561459784024256) (lf 1130496974085505032) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1695879) (lf 6040420363) (lf 792723699068698660) (lf 1695879)) (node (lf 1450033) (lf 1008892084881031196) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1117019159478976570) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162411) (lf 138001460477984) (lf 3162411) (lf 3162411))) (node (node (lf 118207768879251) (lf 126452293746699) (lf 107758045675588) (lf 118207768879251)) (node (lf 105015642742935) (lf 1116987273641558060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 8855401035659521736776) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 630578716770140168) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 10201415738) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 8412679166894570913844) (lf 106115691421873) (lf 106115691421873)) (node (lf 202317723467824) (lf 1008923971389489238) (lf 202317723467824) (lf 202317723467824)) (node (lf 10201686106) (lf 6272559594774731063308) (lf 10201686106) (lf 10201686106)))) (node (node (node (lf 1122439) (lf 100064887128118) (lf 882787996242837526) (lf 1122439)) (node (lf 1515685) (lf 8264952078723155656732) (lf 1515685) (lf 1515685)) (node (lf 6375989323) (lf 1080963973644107830) (lf 6375989323) (lf 6375989323)) (node (lf 3383707) (lf 1130500272888872972) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 117656804606038) (lf 999900283486847014) (lf 9731940489)) (node (lf 16174686381) (lf 1116978477548650524) (lf 16174686381) (lf 16174686381)) (node (lf 6376087627) (lf 963875879145537600) (lf 6376087627) (lf 6376087627)) (node (lf 3424565) (lf 1130496976098770982) (lf 3424565) (lf 3424565))) (node (node (lf 101165338640532) (lf 85772108136476) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622839) (lf 8855473077860397006892) (lf 16711622839) (lf 16711622839)) (node (lf 125909316706469) (lf 1026930674659786824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309935) (lf 7674521149379438624776) (lf 3309935) (lf 3309935))) (node (node (lf 2617548835) (lf 1026930676404617288) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1035926877456089140) (lf 15235326147) (lf 15235326147)) (node (lf 2023603) (lf 123153758814298) (lf 2023603) (lf 2023603)) (node (lf 810733704162213916) (lf 738667310608580620) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 155659) (lf 85771235967004) (lf 5682272796012252938260) (lf 155659)) (node (lf 55528894275589) (lf 1080981568514555990) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 16577781975) (lf 8855473106447699329120) (lf 16577781975) (lf 16577781975))) (node (node (lf 1663115) (lf 105562176585792) (lf 7453340374375221149722) (lf 1663115)) (node (lf 26941055131685) (lf 85767007715356) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 1080973869248479290) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195157) (lf 1130494776001740822) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 131950724382810) (lf 96762929397808) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 8264961094718503436332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825364418591) (lf 1008911876761583680) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 138000521019440) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 98966247522356) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1116991671687921716) (lf 12953559197) (lf 12953559197)) (node (lf 1974501) (lf 131948912263244) (lf 1974501) (lf 1974501)) (node (lf 3383707) (lf 7674593206973476683784) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 1080958476085461003) (lf 999900282278887444) (lf 1204363)) (node (lf 99517413499013) (lf 125354526982244) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 1008906378532192310) (lf 13490495625) (lf 13490495625)) (node (lf 2105533) (lf 1117019159881777254) (lf 2105533) (lf 2105533))) (node (node (lf 647199) (lf 963880277192015883) (lf 122058139484192) (lf 647199)) (node (lf 8707709976289488486564) (lf 8855301932278463594524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1720516) (lf 131948912263226) (lf 1720516) (lf 1720516)) (node (lf 3277089) (lf 1130507970409906202) (lf 3277089) (lf 3277089))) (node (node (lf 12147990677) (lf 1035953267681312868) (lf 936859785516154954) (lf 12147990677)) (node (lf 30239992635415) (lf 864785694911365164) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690018337) (lf 1008916274136842312) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244369) (lf 1130525565012131902) (lf 3244369) (lf 3244369))) (node (node (lf 1302559) (lf 1026920780799967286) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 900818889976905780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7584178255) (lf 126452293746764) (lf 7584178255) (lf 7584178255)) (node (lf 10201653306) (lf 7231979435594699227144) (lf 10201653306) (lf 10201653306)))) (node (node (node (lf 4630683653) (lf 1035926879402246196) (lf 828759098526138390) (lf 4630683653)) (node (lf 11208532105) (lf 774704902915325980) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 8412724203990356328502) (lf 44535388921869) (lf 44535388921869)) (node (lf 3219847) (lf 137997836664840) (lf 3219847) (lf 3219847))) (node (node (lf 7600842271574581133446) (lf 125351037075467) (lf 101166076330020) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 1080949679992700956) (lf 62126769446929) (lf 62126769446929)) (node (lf 135254830145746) (lf 8456585274) (lf 135254830145746) (lf 135254830145746)) (node (lf 3309867) (lf 138002668584992) (lf 3309867) (lf 3309867))) (node (node (lf 118209782210711) (lf 9060728938) (lf 122052099637318) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 1026915279752085548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 1026930672914874440) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 5534689829625983565832) (lf 3391845) (lf 3391845))) (node (node (lf 14966841503) (lf 105563317436480) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 1026919677798596660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248952529) (lf 8855464093750886432854) (lf 17248952529) (lf 17248952529)) (node (lf 125354526933003) (lf 675616914617319436) (lf 125354526933003) (lf 125354526933003)))) (node (node (node (lf 145136608681988) (lf 100064887291958) (lf 936831191771381782) (lf 145136608681988)) (node (lf 1450121) (lf 810733703289798684) (lf 1450121) (lf 1450121)) (node (lf 778319) (lf 1116992771602710582) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 1130514566540247052) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 1035945568885194763) (lf 91265371258918) (lf 14026940553)) (node (lf 12953460881) (lf 1008892085552283676) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 1035933474257207360) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359031) (lf 137999849930790) (lf 3359031) (lf 3359031))) (node (node (lf 32437673631771) (lf 1026906487148806172) (lf 32437673631771) (lf 32437673631771)) (node (lf 136902151184565) (lf 1080958477025542188) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 1080973869248757832) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 693629114103578632) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 1117002668952191048) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 98964503085108) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859795) (lf 125352782102618) (lf 1859795) (lf 1859795)) (node (lf 85771235573788) (lf 7453250294686092181516) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 548883) (lf 1116978478823964700) (lf 693635711173345300) (lf 548883)) (node (lf 11611185315) (lf 125354526933082) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 9150449851752004452406) (lf 48933703852103) (lf 48933703852103)) (node (lf 2039929) (lf 1035953265735155812) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 105560230330379) (lf 999883785980543002) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 1035913683047759900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080978823360086160) (lf 123151745384506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162391) (lf 1130507970141470742) (lf 3162391) (lf 3162391))) (node (node (lf 1243008891726479364) (lf 9060728922) (lf 104465953243198) (lf 1243008891726479364)) (node (lf 169328347856916) (lf 864785690750566444) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025162911) (lf 8855464081656258527296) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162439) (lf 1130525564072607792) (lf 3162439) (lf 3162439))) (node (node (lf 1946378261) (lf 98966247784500) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 8412580087702768582708) (lf 1564735) (lf 1564735)) (node (lf 2040049) (lf 1035951066443415628) (lf 2040049) (lf 2040049)) (node (lf 10201653259) (lf 7231916385199915925512) (lf 10201653259) (lf 10201653259)))) (node (node (node (lf 1597587) (lf 94567329153068) (lf 936830091722801172) (lf 1597587)) (node (lf 8412526040113556504708) (lf 126454038610022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 1080963973643862070) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523604031) (lf 1117024657439916144) (lf 8523604031) (lf 8523604031))) (node (node (lf 1302673) (lf 1026930675532202056) (lf 107756837699616) (lf 1302673)) (node (lf 8707709976289488437388) (lf 8265042150715703230492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 123152416636986) (lf 1761367) (lf 1761367)) (node (lf 3260709) (lf 1130517866014703642) (lf 3260709) (lf 3260709))) (node (node (lf 47832446984211) (lf 125353386295396) (lf 882809985267433534) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 8412616112101741101100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287299617) (lf 1080973869248512072) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277139) (lf 138002265882694) (lf 3277139) (lf 3277139))) (node (node (lf 6375612447) (lf 1116992773347541046) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 1026919677798481972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8523702375) (lf 1117024657037197388) (lf 8523702375) (lf 8523702375)) (node (lf 105563317338123) (lf 882780298453483528) (lf 105563317338123) (lf 105563317338123)))) (node (node (node (lf 11074084997) (lf 864791188308672523) (lf 101165136658454) (lf 11074084997)) (node (lf 1450151) (lf 774704904928591900) (lf 1450151) (lf 1450151)) (node (lf 44535388872717) (lf 1008906380545622070) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293443) (lf 1130525561388253192) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 9329000524) (lf 828755801064947750) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 8412679153700431380508) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135254830145686) (lf 7896107289032050409536) (lf 135254830145686) (lf 135254830145686)) (node (lf 3457325) (lf 1130500274499485732) (lf 3457325) (lf 3457325))) (node (node (lf 7896026205551489900678) (lf 1117024658312331376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 1116987273641672748) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 109959619231816) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 666607517547266056) (lf 3539301) (lf 3539301))) (node (node (lf 53330676293661) (lf 1035933477612863552) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096901296) (lf 1116991671688183860) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 974947) (lf 1080981565830152278) (lf 974947) (lf 974947)) (node (lf 131951596797963) (lf 693631313126834188) (lf 131951596797963) (lf 131951596797963)))) (node (node (node (lf 9731907717) (lf 109960491499578) (lf 855768595756744730) (lf 9731907717)) (node (lf 58827831877675) (lf 819740899189112860) (lf 58827831877675) (lf 58827831877675)) (node (lf 122059751022794) (lf 1008911876090232890) (lf 122059751022794) (lf 122059751022794)) (node (lf 3195149) (lf 1130488178797658132) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 117656200593419) (lf 828759099868315690) (lf 1812111379)) (node (lf 1466419) (lf 1035913683316555804) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 105561572606016) (lf 745501) (lf 745501)) (node (lf 3391803) (lf 1130525563401519142) (lf 3391803) (lf 3391803))) (node (node (lf 50031738740763) (lf 85772108546076) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 7896026217641687826484) (lf 16711688377) (lf 16711688377)) (node (lf 6912794663) (lf 117653784674380) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 936823494652723208) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 123155503644748) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 900819985864540214) (lf 15369576645) (lf 15369576645)) (node (lf 2023543) (lf 126452293746778) (lf 2023543) (lf 2023543)) (node (lf 900805696709787676) (lf 855785093665898508) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1138821) (lf 819749693805658123) (lf 855765297221861396) (lf 1138821)) (node (lf 125905692565667) (lf 10201579610) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 25233924184) (lf 125352782151780) (lf 25233924184) (lf 25233924184))) (node (node (lf 6346382602072256233604) (lf 1080969473014235200) (lf 909820588183601184) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 7379562406379015110684) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 131948912148538) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 1130517865746268182) (lf 3293463) (lf 3293463))) (node (node (lf 12147925139) (lf 123154631311456) (lf 999903583229689918) (lf 12147925139)) (node (lf 103916265447573) (lf 1008900880973905964) (lf 103916265447573) (lf 103916265447573)) (node (lf 123160269275294) (lf 9150620994035402981440) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293511) (lf 138002669437008) (lf 3293511) (lf 3293511))) (node (node (lf 1946329101) (lf 1080962876816883764) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956063) (lf 864790092957876276) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181262891) (lf 123153758814284) (lf 7181262891) (lf 7181262891)) (node (lf 131950455947275) (lf 792708307113869320) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 872488965) (lf 98965106819124) (lf 8191264177221939052564) (lf 872488965)) (node (lf 161635054829607) (lf 131951596798058) (lf 161635054829607) (lf 161635054829607)) (node (lf 99740291233317385855918090) (lf 8486466144289054965814) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17249018049) (lf 1130488177992351752) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433739) (lf 1080973870792310856) (lf 828753601907441700) (lf 1433739)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 1080989262411497530) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 137999849668640) (lf 3227943) (lf 3227943))) (node (node (lf 1252047979033059346) (lf 126450951569419) (lf 999903577189695550) (lf 1252047979033059346)) (node (lf 135802505339063) (lf 1008900880974053420) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101313232) (lf 8265105225299742343240) (lf 15101313232) (lf 15101313232)) (node (lf 3277145) (lf 138002265997386) (lf 3277145) (lf 3277145))) (node (node (lf 4228112407) (lf 10201169978) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1116991671688069172) (lf 175926223028272) (lf 175926223028272)) (node (lf 1648379043383132238) (lf 1080981565830021206) (lf 1648379043383132238) (lf 1648379043383132238)) (node (lf 10201686092) (lf 999873890375745544) (lf 10201686092) (lf 10201686092)))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 855766397270605846) (lf 13221601413)) (node (lf 12416589989) (lf 810733698726395932) (lf 12416589989) (lf 12416589989)) (node (lf 5436465223) (lf 1026920779055136822) (lf 5436465223) (lf 5436465223)) (node (lf 3416479) (lf 137998104789004) (lf 3416479) (lf 3416479))) (node (node (lf 5435957257) (lf 136347495530507) (lf 101166210400294) (lf 5435957257)) (node (lf 12953460911) (lf 1026906483659063324) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 8486403099391829803072) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260721) (lf 137999715713060) (lf 3260721) (lf 3260721))) (node (node (lf 101715094462601) (lf 810733705034629148) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 1008900882987483180) (lf 12953526455) (lf 12953526455)) (node (lf 195719848542276) (lf 9150593976835685220424) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441003) (lf 6493929528659879837704) (lf 3441003) (lf 3441003))) (node (node (lf 87046201075363972919820304) (lf 109961363947592) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570601027) (lf 9150593965840568942644) (lf 5570601027) (lf 5570601027)) (node (lf 1666396739890462770) (lf 1035951066443415642) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 10201579531) (lf 855760899175350284) (lf 10201579531) (lf 10201579531)))) (node (node (node (lf 1138699) (lf 126452897726522) (lf 828755800259641370) (lf 1138699)) (node (lf 10994736881380184383498) (lf 8412535038512355262492) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62127843418185) (lf 1080969471201902650) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326221) (lf 1130496974890811412) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 125351037190155) (lf 101166478983210) (lf 10134659219)) (node (lf 3557187603) (lf 85770363551772) (lf 3557187603) (lf 3557187603)) (node (lf 1567305452923486236) (lf 963875881829974080) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244351) (lf 1130511270018580522) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897410068490) (lf 963864888458526764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 819754095341912116) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023753) (lf 117654858416204) (lf 15504023753) (lf 15504023753)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 131951596798028) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 1026920777309962294) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147447) (lf 1117024657037197402) (lf 8121147447) (lf 8121147447)) (node (lf 85770967400476) (lf 101164465717260) (lf 85770967400476) (lf 85770967400476)))))) (node (node (node (node (node (lf 155653) (lf 1026906483658555403) (lf 76971720097804) (lf 155653)) (node (lf 55528894275619) (lf 1026938372986011734) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504451858498) (lf 864791189114060854) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798647) (lf 8855464099248444571744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 136348770959418) (lf 936849887898239002) (lf 1155211)) (node (lf 94569476931722) (lf 819740902544556060) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573321) (lf 1008916274136809530) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293455) (lf 1130488178931875862) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 7114276875) (lf 101166881636400) (lf 12013723795)) (node (lf 12148170899) (lf 810742499382820908) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 1080969471202115648) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 1130525563669954602) (lf 3408193) (lf 3408193))) (node (node (lf 85772310036618) (lf 1116987275789402156) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414162721943142426) (lf 98962086772788) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2040039) (lf 125351037190220) (lf 2040039) (lf 2040039)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 94567328743468) (lf 7453250299084138692628) (lf 1204359)) (node (lf 12148056197) (lf 1117015863091724384) (lf 12148056197) (lf 12148056197)) (node (lf 12101460473106039095304) (lf 900819989488533558) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056429) (lf 126452293779558) (lf 2056429) (lf 2056429))) (node (node (lf 139275) (lf 109960223096904) (lf 12348604448) (lf 139275)) (node (lf 130304007577741) (lf 8412580074508629049372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 125351037190202) (lf 1728659) (lf 1728659)) (node (lf 3178785) (lf 1130496975293464602) (lf 3178785) (lf 3178785))) (node (node (lf 10268876933) (lf 123154363039840) (lf 114361557975110) (lf 10268876933)) (node (lf 846776247694688404) (lf 864785691555921964) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510338129) (lf 1080969472141819968) (lf 6510338129) (lf 6510338129)) (node (lf 3195211) (lf 1130514569895690302) (lf 3195211) (lf 3195211))) (node (node (lf 103364630364300) (lf 100065759297590) (lf 103364630364300) (lf 103364630364300)) (node (lf 11732696719070832541726) (lf 8412616116499787612212) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 131957302001836) (lf 126450951569484) (lf 131957302001836) (lf 131957302001836)) (node (lf 94568201642028) (lf 936849886690279432) (lf 94568201642028) (lf 94568201642028)))) (node (node (node (lf 2483134469) (lf 1026919680147488820) (lf 738672808166719510) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 136349643423864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624688778) (lf 1080963973643976758) (lf 13624688778) (lf 13624688778)) (node (lf 3162371) (lf 1130500272620437512) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 9328869452) (lf 792723700276658212) (lf 1433759)) (node (lf 35737416605713) (lf 1026906483658948636) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 126452293746746) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195179) (lf 138001863180320) (lf 3195179) (lf 3195179))) (node (node (lf 100615985504407) (lf 131950724382826) (lf 936856480538820676) (lf 100615985504407)) (node (lf 135802505322647) (lf 94566456328236) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 9150548940839411433544) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 7231754255613330292744) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 136349643374650) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 8855401024664405458996) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175177937) (lf 8855446079352376918102) (lf 16175177937) (lf 16175177937)) (node (lf 123155503964256) (lf 7010429357724455305228) (lf 123155503964256) (lf 123155503964256)))) (node (node (node (lf 1237127) (lf 1080963973643681803) (lf 936831191234428950) (lf 1237127)) (node (lf 1351817) (lf 8412526031313100505116) (lf 1351817) (lf 1351817)) (node (lf 647243) (lf 1116992771199942710) (lf 647243) (lf 647243)) (node (lf 3178761) (lf 138001058463756) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 882796791127900198) (lf 11879456909)) (node (lf 106114751766673) (lf 85770363420700) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 105559156686912) (lf 6376087579) (lf 6376087579)) (node (lf 3473717) (lf 1130500274633703462) (lf 3473717) (lf 3473717))) (node (node (lf 101165338640520) (lf 963856092365504540) (lf 101165338640520) (lf 101165338640520)) (node (lf 136901614297241) (lf 1035922480751755308) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906676933) (lf 1035937872572366920) (lf 15906676933) (lf 15906676933)) (node (lf 3408241) (lf 675614716802023432) (lf 3408241) (lf 3408241))) (node (node (lf 2885984291) (lf 1035937875659374664) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8855473082258443518004) (lf 14161633475) (lf 14161633475)) (node (lf 2056419) (lf 125351439925338) (lf 2056419) (lf 2056419)) (node (lf 819740903148535836) (lf 828753600296828940) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 286731) (lf 1080949679992307723) (lf 8191029990041315360788) (lf 286731)) (node (lf 10773132750418740527108) (lf 1117010365533585494) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 8486367065097252634678) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781943) (lf 1035951068054077536) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 105562445021248) (lf 855768597501820954) (lf 1155085)) (node (lf 26941055131661) (lf 85767947239452) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 1117002666804314170) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227925) (lf 1130496975025029142) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 136348502523994) (lf 999895880608301104) (lf 1220629)) (node (lf 1482805) (lf 819749697295401004) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664121374) (lf 8855446067257749012544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178821) (lf 1130514568956166192) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 864790094702706740) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 98964502691892) (lf 12685058221) (lf 12685058221)) (node (lf 2040037) (lf 136347495645260) (lf 2040037) (lf 2040037)) (node (lf 3408255) (lf 747672310840082440) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335435) (lf 1080958477897957420) (lf 855765298966937620) (lf 1335435)) (node (lf 125906229502117) (lf 1080989265095950436) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 1026920777310109750) (lf 14027399305) (lf 14027399305)) (node (lf 1941693) (lf 1117024657037197418) (lf 1941693) (lf 1941693))) (node (node (lf 1216014782356914186) (lf 109960223211592) (lf 936853181466918944) (lf 1216014782356914186)) (node (lf 8707655931444491223180) (lf 864776898818342940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1720468) (lf 136347495645242) (lf 1720468) (lf 1720468)) (node (lf 3293473) (lf 1130511268944838682) (lf 3293473) (lf 3293473))) (node (node (lf 12147925125) (lf 125351439925259) (lf 111063023157322) (lf 12147925125)) (node (lf 34638307581975) (lf 900814488574951468) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 1026930672914759752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260753) (lf 138001863196740) (lf 3260753) (lf 3260753))) (node (node (lf 2214846491) (lf 1035927980054724662) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550638) (lf 963869282075770932) (lf 105565935550638) (lf 105565935550638)) (node (lf 8523751527) (lf 131948912394316) (lf 8523751527) (lf 8523751527)) (node (lf 10201022475) (lf 855758700689211400) (lf 10201022475) (lf 10201022475)))) (node (node (node (lf 4630814725) (lf 1080962874132037643) (lf 792716002487304214) (lf 4630814725)) (node (lf 1368229) (lf 774704903854850076) (lf 1368229) (lf 1368229)) (node (lf 5167996997) (lf 8486511180285328752694) (lf 5167996997) (lf 5167996997)) (node (lf 3227907) (lf 1130514566271811592) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 125353654517836) (lf 936838887815823396) (lf 1187857)) (node (lf 1369129474381414416) (lf 1116978477548535836) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 122060220809366) (lf 131949851967546) (lf 122060220809366) (lf 122060220809366)) (node (lf 3375405) (lf 138003608223776) (lf 3375405) (lf 3375405))) (node (node (lf 6715326495144419672198) (lf 8456585227) (lf 999913472794493008) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1035922479141044268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181459523) (lf 109958277054536) (lf 7181459523) (lf 7181459523)) (node (lf 3424613) (lf 5682263782215928414216) (lf 3424613) (lf 3424613))) (node (node (lf 999903581552459926) (lf 963875883574804544) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1035926877187555380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16174948529) (lf 1026938371241181270) (lf 16174948529) (lf 16174948529)) (node (lf 126454038847590) (lf 675616915825278988) (lf 126454038847590) (lf 126454038847590)))) (node (node (node (lf 1188989885118226436) (lf 105557411708939) (lf 8191291199919214952470) (lf 1188989885118226436)) (node (lf 1515657) (lf 819740897981153308) (lf 1515657) (lf 1515657)) (node (lf 14027448523) (lf 900825483422728250) (lf 14027448523) (lf 14027448523)) (node (lf 3293449) (lf 1130517865075179532) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 1080981567373705302) (lf 999890383050162214) (lf 14027202705)) (node (lf 16174817457) (lf 8855446047466539712540) (lf 16174817457) (lf 16174817457)) (node (lf 12765570287405265141786) (lf 105560230428736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424567) (lf 1130514568285077542) (lf 3424567) (lf 3424567))) (node (node (lf 50029859676187) (lf 1035913686403563548) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 1116987274044571692) (lf 12416622745) (lf 12416622745)) (node (lf 6913024071) (lf 109959619362888) (lf 6913024071) (lf 6913024071)) (node (lf 3359091) (lf 101164196823048) (lf 3359091) (lf 3359091))) (node (node (lf 6644097059) (lf 109961364357192) (lf 6644097059) (lf 6644097059)) (node (lf 11953832472922519257092) (lf 1080962875072053300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859763) (lf 126450951569498) (lf 1859763) (lf 1859763)) (node (lf 864776899422322716) (lf 765688908372852748) (lf 864776899422322716) (lf 864776899422322716))))) (node (node (node (node (lf 548899) (lf 85770362912779) (lf 693635712381304852) (lf 548899)) (node (lf 12148056227) (lf 10201415770) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 864791192469504054) (lf 44535120453641) (lf 44535120453641)) (node (lf 206716307161176) (lf 8855473108646722584676) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000834017446539126980612) (lf 105562445267008) (lf 90165859352608) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 85769020981276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898670224) (lf 125351037075514) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211543) (lf 1130511268676403222) (lf 3211543) (lf 3211543))) (node (node (lf 10268876947) (lf 8456454155) (lf 909831590682116158) (lf 10268876947)) (node (lf 1387137825643986964) (lf 900814488306401324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269340878) (lf 1026926276613275712) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211591) (lf 138001461477438) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 1026919681288339508) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 8486367063997741006900) (lf 35738356244535) (lf 35738356244535)) (node (lf 1974473) (lf 123152416637004) (lf 1974473) (lf 1974473)) (node (lf 105562176487435) (lf 792708305905909768) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1597603) (lf 819754097556504628) (lf 81369766608916) (lf 1597603)) (node (lf 1368103) (lf 1080990364607578214) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 100064014467126) (lf 58829979623499) (lf 58829979623499)) (node (lf 1720444884563509310) (lf 1130480481410842632) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 107758045659168) (lf 1433745)) (node (lf 11879702699) (lf 8412616103305648078876) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 1080987063388209210) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309861) (lf 137999044771866) (lf 3309861) (lf 3309861))) (node (node (lf 47832447049751) (lf 125352782102539) (lf 882809986475393086) (lf 47832447049751)) (node (lf 101717107957911) (lf 900814490588217388) (lf 101717107957911) (lf 101717107957911)) (node (lf 12986944728738332016672) (lf 1117002666804346952) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359063) (lf 138002668585030) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 100065759707190) (lf 2080595991) (lf 2080595991)) (node (lf 105015575691422) (lf 1035926877187440692) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492303) (lf 131949851967564) (lf 7181492303) (lf 7181492303)) (node (lf 109961364430920) (lf 882780299661443080) (lf 109961364430920) (lf 109961364430920)))) (node (node (node (lf 13221568645) (lf 864791193341919286) (lf 936849887629803542) (lf 13221568645)) (node (lf 12416508041) (lf 8855211860285916020764) (lf 12416508041) (lf 12416508041)) (node (lf 5436448781) (lf 8486529194683838267446) (lf 5436448781) (lf 5436448781)) (node (lf 3318163) (lf 1130484879725854732) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 131950455947340) (lf 828759099599880230) (lf 5435957261)) (node (lf 1369155863667154960) (lf 8486466129995403804700) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1108007568553951382) (lf 900825484630753344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178801) (lf 138001058660388) (lf 3178801) (lf 3178801))) (node (node (lf 7896026205551422750854) (lf 131949851967499) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 94566456442924) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 8412724213885960978504) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 5682272789415183171592) (lf 3359079) (lf 3359079))) (node (node (lf 10625612834976808796176) (lf 105563317682240) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 98964502954036) (lf 1597507) (lf 1597507)) (node (lf 974899) (lf 117656200757334) (lf 974899) (lf 974899)) (node (lf 136349643497592) (lf 7453178237092054122508) (lf 136349643497592) (lf 136349643497592)))) (node (node (node (lf 10268844169) (lf 9328869434) (lf 84667093221402) (lf 10268844169)) (node (lf 58827831861283) (lf 7896026204447548293148) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 1026926274868150330) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 137998641659924) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 117657073336406) (lf 792726998811541546) (lf 5570207763)) (node (lf 3691421747) (lf 8855473069064303984668) (lf 3691421747) (lf 3691421747)) (node (lf 794701) (lf 8486466149786613104704) (lf 794701) (lf 794701)) (node (lf 3440955) (lf 1130500274902138922) (lf 3440955) (lf 3440955))) (node (node (lf 50031738707987) (lf 810742501127651372) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184537) (lf 819754094268170292) (lf 136902151184537) (lf 136902151184537)) (node (lf 13208400238163494748198) (lf 1008923970718318668) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375481) (lf 74772696530952) (lf 3375481) (lf 3375481))) (node (node (lf 15235063971) (lf 125354526933068) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 100060658876470) (lf 13490495621) (lf 13490495621)) (node (lf 8523817079) (lf 131948912394330) (lf 8523817079) (lf 8523817079)) (node (lf 85771235721244) (lf 101164465569804) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 1204357) (lf 94561892663307) (lf 81368558338068) (lf 1204357)) (node (lf 125906229436579) (lf 1026943870544150624) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 8412616117599299239990) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130745) (lf 1080989263351119972) (lf 16712130745) (lf 16712130745))) (node (node (lf 702640716170477700) (lf 1116998269764829248) (lf 101166881308704) (lf 702640716170477700)) (node (lf 95119232770189) (lf 864776895462899740) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 136347495530554) (lf 6107619411) (lf 6107619411)) (node (lf 3162395) (lf 1130525562327777302) (lf 3162395) (lf 3162395))) (node (node (lf 86321931657349) (lf 1080987064931844192) (lf 107764488126532) (lf 86321931657349)) (node (lf 103915996881045) (lf 1035922479140782124) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008928926440472734) (lf 1035933475868033088) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342663) (lf 16845832280) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 98966248079412) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 900818886621462580) (lf 69823216705591) (lf 69823216705591)) (node (lf 1630361895557480490) (lf 125351439925324) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 136348502523915) (lf 855785093397463048) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1409359877) (lf 98961147199499) (lf 999880487445659668) (lf 1409359877)) (node (lf 1324114369164140578) (lf 136349643374698) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 99740291233317385788735498) (lf 8855401025763917086774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952545) (lf 137997836353544) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 828755800930730020) (lf 1695883)) (node (lf 12819226795) (lf 900805695837372444) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 125352782102586) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260711) (lf 138000118136864) (lf 3260711) (lf 3260711))) (node (node (lf 1252047979033116695) (lf 1117019160485757030) (lf 936853182003937342) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 1026915279751970860) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181712606) (lf 8412679177889687191624) (lf 17181712606) (lf 17181712606)) (node (lf 3490139) (lf 1130525565817438282) (lf 3490139) (lf 3490139))) (node (node (lf 6375596055) (lf 10201284666) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 98964502839348) (lf 175926223028256) (lf 175926223028256)) (node (lf 1648386740367212622) (lf 1117010363385856086) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 117657945825366) (lf 936823495189987336) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 11074183301) (lf 1008906381418037302) (lf 855766398478565398) (lf 11074183301)) (node (lf 11879620745) (lf 7084360458003596869660) (lf 11879620745) (lf 11879620745)) (node (lf 6376005711) (lf 1035927976967716918) (lf 6376005711) (lf 6376005711)) (node (lf 3449251) (lf 1130493675819008012) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 136348770959436) (lf 909828290939273254) (lf 3288604689)) (node (lf 132504104607919) (lf 1035913683048022044) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 900825485704495168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 1130514568150859812) (lf 3309873) (lf 3309873))) (node (node (lf 101715094446217) (lf 85772107989020) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 8855464070661142249516) (lf 106115288719513) (lf 106115288719513)) (node (lf 195719848542244) (lf 1008916276150272072) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457387) (lf 828744803935240200) (lf 3457387) (lf 3457387))) (node (node (lf 10625756967207516225552) (lf 963880281621315656) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 1008905281033994292) (lf 5033746499) (lf 5033746499)) (node (lf 2056439) (lf 123152416637018) (lf 2056439) (lf 2056439)) (node (lf 774704900767711243) (lf 76970511826956) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 106507) (lf 7114014731) (lf 7010528444612839030810) (lf 106507)) (node (lf 10994736881380117200906) (lf 8486322014807327686684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192777) (lf 1116998268757737530) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162383) (lf 1130500273425743892) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 125353654517850) (lf 7453367404769078444074) (lf 10403094675)) (node (lf 3959873587) (lf 1080949680932519964) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1008911876090445888) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 138000118366250) (lf 3277119) (lf 3277119))) (node (node (lf 87421711769747) (lf 94568201273388) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 8855256909476329340980) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 1080981565829988428) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 738665110377365512) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 136349643374668) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 100062672142390) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523800679) (lf 131949851967578) (lf 8523800679) (lf 8523800679)) (node (lf 85767946993675) (lf 855760899712466956) (lf 85767946993675) (lf 85767946993675)))))) (node (node (node (node (node (lf 286725) (lf 1026906486276390940) (lf 999876089399001100) (lf 286725)) (node (lf 55528894341157) (lf 1035945572240769110) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854519879) (lf 864791190053584950) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16712130775) (lf 9150612004428334268512) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269899) (lf 8456192011) (lf 101165405241370) (lf 1269899)) (node (lf 95668988559498) (lf 864776894657544220) (lf 95668988559498) (lf 95668988559498)) (node (lf 132506252353743) (lf 1026930672914726970) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326223) (lf 137998775877654) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 9329000538) (lf 882802289893998640) (lf 14161207443)) (node (lf 12282388643) (lf 7379517379178834346028) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451407) (lf 105561572720704) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440961) (lf 138001058758704) (lf 3440961) (lf 3440961))) (node (node (lf 86871821664394) (lf 94568201568300) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953559221) (lf 1008905279020417076) (lf 12953559221) (lf 12953559221)) (node (lf 1892553) (lf 126450683035724) (lf 1892553) (lf 1892553)) (node (lf 3416479) (lf 7231871349203642138632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 1035922481624170540) (lf 7674638249566820237332) (lf 1335431)) (node (lf 15369412773) (lf 123155503890528) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 963870381587398710) (lf 14027399365) (lf 14027399365)) (node (lf 2056381) (lf 9150666050922397696102) (lf 2056381) (lf 2056381))) (node (node (lf 253969) (lf 109960491532360) (lf 114361557975072) (lf 253969)) (node (lf 130303739076749) (lf 8486367050803601473564) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 126450683035706) (lf 14430134467) (lf 14430134467)) (node (lf 3211553) (lf 1130500273828397082) (lf 3211553) (lf 3211553))) (node (node (lf 12147957909) (lf 123153758814219) (lf 12348751942) (lf 12147957909)) (node (lf 846777897163456660) (lf 864785692495446060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6510338081) (lf 1116998269160849472) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 1130517868430622782) (lf 3178833) (lf 3178833))) (node (node (lf 846763051944411276) (lf 100065759412278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372719) (lf 8486403092794760036404) (lf 106115691372719) (lf 106115691372719)) (node (lf 7584178279) (lf 1080990361923141708) (lf 7584178279) (lf 7584178279)) (node (lf 94568200896523) (lf 101164197281800) (lf 94568200896523) (lf 94568200896523)))) (node (node (node (lf 4630618117) (lf 1026919677798285323) (lf 828753600967917590) (lf 4630618117)) (node (lf 11879637157) (lf 6715389547731715719196) (lf 11879637157) (lf 11879637157)) (node (lf 113263322349706) (lf 1116992771199811638) (lf 113263322349706) (lf 113263322349706)) (node (lf 3187075) (lf 138001058430984) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 123151745384459) (lf 101166076182564) (lf 1695903)) (node (lf 62126769446957) (lf 1035913683047907356) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 131948912394298) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244331) (lf 16844898336) (lf 3244331) (lf 3244331))) (node (node (lf 118209782161559) (lf 136348502524010) (lf 114355115524166) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 963864885371519020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 963880279876485192) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 630578719320277000) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 10201579578) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 963869284760207412) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177905) (lf 1008923972731666518) (lf 16175177905) (lf 16175177905)) (node (lf 123155503997024) (lf 666609715362562060) (lf 123155503997024) (lf 123155503997024)))) (node (node (node (lf 1368199) (lf 1080963975456096310) (lf 82469278236694) (lf 1368199)) (node (lf 12416589961) (lf 8855247889082935050268) (lf 12416589961) (lf 12416589961)) (node (lf 6375989319) (lf 100064014712886) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 1130507969470382092) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 1008923970718318603) (lf 882796792335859750) (lf 14026940557)) (node (lf 132504104607917) (lf 8412724189696705167388) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107521051) (lf 1008911876090331200) (lf 6107521051) (lf 6107521051)) (node (lf 3506485) (lf 138001058676774) (lf 3506485) (lf 3506485))) (node (node (lf 101165338624136) (lf 85772108251164) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 1080958476085968940) (lf 12953526453) (lf 12953526453)) (node (lf 15369543845) (lf 8855473093253559795784) (lf 15369543845) (lf 15369543845)) (node (lf 3441009) (lf 8191029983444245594120) (lf 3441009) (lf 3441009))) (node (node (lf 3422855203) (lf 109961364193352) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 1035926878798266420) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 1080989262411497562) (lf 2056403) (lf 2056403)) (node (lf 819740903416971292) (lf 747674508655378444) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548875) (lf 1080949681804935196) (lf 6272586620770541846548) (lf 548875)) (node (lf 10773348923200854310916) (lf 117657945751638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 864791191127326774) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577650871) (lf 1080987063388291168) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 105562445135936) (lf 8191210137324945391642) (lf 42334217805837)) (node (lf 24741897609229) (lf 1008892084880883740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670280) (lf 109959619084346) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3277077) (lf 1130500273559961622) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465171) (lf 136347495645195) (lf 936845485422542896) (lf 29139004465171)) (node (lf 29140480991253) (lf 8855256905078282829868) (lf 29140480991253) (lf 29140480991253)) (node (lf 105785658223678075989245982) (lf 1008911878103760960) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 1130517867491098672) (lf 3227973) (lf 3227973))) (node (node (lf 2214830107) (lf 900818891721736244) (lf 2214830107) (lf 2214830107)) (node (lf 12685058205) (lf 864790089602433076) (lf 12685058205) (lf 12685058205)) (node (lf 1876169) (lf 8456454220) (lf 1876169) (lf 1876169)) (node (lf 3441023) (lf 6494019600652427411464) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 7674728321559367811092) (lf 1597579)) (node (lf 125905692565637) (lf 1117018062114979940) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 1035927976699068470) (lf 114362699776136) (lf 114362699776136)) (node (lf 140754267504828) (lf 131949851967594) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1187979) (lf 109960491647048) (lf 104459510726688) (lf 1187979)) (node (lf 8707709976289488486540) (lf 900805692481929244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14094467220) (lf 8456454202) (lf 14094467220) (lf 14094467220)) (node (lf 3195173) (lf 137999044624410) (lf 3195173) (lf 3195173))) (node (node (lf 6641530511650192507012) (lf 1080989263955099748) (lf 114361558040656) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 7896107278036934131756) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288929) (lf 1035937872303718472) (lf 6510288929) (lf 6510288929)) (node (lf 3293521) (lf 138001863344196) (lf 3293521) (lf 3293521))) (node (node (lf 2214846487) (lf 100065759543350) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550622) (lf 98962086920244) (lf 105565935550622) (lf 105565935550622)) (node (lf 7584145487) (lf 136347495776332) (lf 7584145487) (lf 7584145487)) (node (lf 10201686074) (lf 7674701293364533772296) (lf 10201686074) (lf 10201686074)))) (node (node (node (lf 9463472261) (lf 98964502642699) (lf 792716003695263766) (lf 9463472261)) (node (lf 12416589991) (lf 8412490002516081475612) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 1008906379203444790) (lf 42336231399437) (lf 42336231399437)) (node (lf 3252619) (lf 1130517864806744072) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 126450682920971) (lf 90165859631140) (lf 1140957193)) (node (lf 1369155863667154988) (lf 85770363306012) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1108007568553951382) (lf 136347898544186) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391789) (lf 1130494776941264932) (lf 3391789) (lf 3391789))) (node (node (lf 7895918115861830975622) (lf 9329164394) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 94565114265644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 1080973869248626760) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 666607516339306504) (lf 3457381) (lf 3457381))) (node (node (lf 35736342749213) (lf 1008911879848591424) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231151792) (lf 98963160776756) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141303419117745) (lf 1035945569153761366) (lf 141303419117745) (lf 141303419117745)) (node (lf 10201686122) (lf 6272586616372495335436) (lf 10201686122) (lf 10201686122)))) (node (node (node (lf 1188989885118226436) (lf 105562444922938) (lf 999881586957287446) (lf 1188989885118226436)) (node (lf 828759099600830600) (lf 7084369465202851627036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966989007) (lf 105558217064506) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 1130525561656688652) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 1117010364392734806) (lf 936839987864404006) (lf 1204243)) (node (lf 132504104607889) (lf 9150593952646429409308) (lf 132504104607889) (lf 132504104607889)) (node (lf 794715) (lf 1080969471202000960) (lf 794715) (lf 794715)) (node (lf 3522871) (lf 1130517866820010022) (lf 3522871) (lf 3522871))) (node (node (lf 50029725442067) (lf 85772108382236) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 7379517383576880857140) (lf 16711622837) (lf 16711622837)) (node (lf 6913024039) (lf 1080973870188331080) (lf 6913024039) (lf 6913024039)) (node (lf 3391859) (lf 882780298318970888) (lf 3391859) (lf 3391859))) (node (node (lf 6644129827) (lf 117657945423948) (lf 6644129827) (lf 6644129827)) (node (lf 13490495683) (lf 1116991672091082804) (lf 13490495683) (lf 13490495683)) (node (lf 1728691) (lf 1080990361923141722) (lf 1728691) (lf 1728691)) (node (lf 864776894657298443) (lf 7453277316283856453644) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 9518817198302440800260) (lf 85771236130844) (lf 8191048004439824875540) (lf 9518817198302440800260)) (node (lf 15369281699) (lf 131951596798042) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 900819986133090358) (lf 48933166964745) (lf 48933166964745)) (node (lf 25233924214) (lf 1035953267077333092) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293082253) (lf 1080969472745799744) (lf 101166210138144) (lf 95118293082253)) (node (lf 97318390292645) (lf 1080949679992553500) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906933904) (lf 126450682921018) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227927) (lf 137998776188950) (lf 3227927) (lf 3227927))) (node (node (lf 99516339626131) (lf 9329164378) (lf 936853188446388286) (lf 99516339626131)) (node (lf 169328347742228) (lf 94563100737580) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008928926440472734) (lf 1035933474525855808) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227975) (lf 16845832262) (lf 3227975) (lf 3227975))) (node (node (lf 2214830101) (lf 1035926880543096884) (lf 2214830101) (lf 2214830101)) (node (lf 69823350956091) (lf 864790091615698996) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040009) (lf 1080987063388209228) (lf 2040009) (lf 2040009)) (node (lf 117656804573195) (lf 7453277314084833198088) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 7158066364012550996100) (lf 864790088797028363) (lf 999880487445512212) (lf 7158066364012550996100)) (node (lf 161631833481250) (lf 1117019161626607718) (lf 161631833481250) (lf 161631833481250)) (node (lf 58829979639883) (lf 8265105215404137693238) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249018097) (lf 1130484879457419272) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695889) (lf 109960223342664) (lf 5906153504) (lf 1695889)) (node (lf 11879702695) (lf 900805694495195164) (lf 11879702695) (lf 11879702695)) (node (lf 65427317923927) (lf 123153758814266) (lf 65427317923927) (lf 65427317923927)) (node (lf 3162407) (lf 1130525562596212762) (lf 3162407) (lf 3162407))) (node (node (lf 1252030385236402194) (lf 125353654730852) (lf 936853181466984510) (lf 1252030385236402194)) (node (lf 105015777091751) (lf 900814491930394668) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490641) (lf 109959619117128) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178841) (lf 138003608223814) (lf 3178841) (lf 3178841))) (node (node (lf 4228112411) (lf 105563317338170) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 98963160662068) (lf 1581121) (lf 1581121)) (node (lf 8523702351) (lf 136347898544204) (lf 8523702351) (lf 8523702351)) (node (lf 109961364463688) (lf 936823494653034504) (lf 109961364463688) (lf 109961364463688)))) (node (node (node (lf 10000375941) (lf 100064618446902) (lf 101165136805910) (lf 10000375941)) (node (lf 1515687) (lf 774704906270769180) (lf 1515687) (lf 1515687)) (node (lf 1695823) (lf 1026920777712959542) (lf 1695823) (lf 1695823)) (node (lf 3326211) (lf 1130485979237498892) (lf 3326211) (lf 3326211))) (node (node (lf 2214731785) (lf 131950724382796) (lf 855785095410728998) (lf 2214731785)) (node (lf 11879702701) (lf 963856090620674076) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 8265042170506912530496) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 1130507971080994852) (lf 3211569) (lf 3211569))) (node (node (lf 84122774184073) (lf 136348771008632) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8412724198492798189612) (lf 101717107974297) (lf 101717107974297)) (node (lf 1035953273856082082) (lf 8486511190180933402696) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 675614713043927048) (lf 3457383) (lf 3457383))) (node (node (lf 10625756950164884652048) (lf 1080969473886650432) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 8412724202890844700724) (lf 4765294659) (lf 4765294659)) (node (lf 811059) (lf 1080981566769725526) (lf 811059) (lf 811059)) (node (lf 136349643374603) (lf 693631314334793740) (lf 136349643374603) (lf 136349643374603)))) (node (node (node (lf 13490135177) (lf 125351036928011) (lf 84668301180954) (lf 13490135177)) (node (lf 10994520700901422022666) (lf 819740900128636956) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434569) (lf 1035933474257109050) (lf 62127843434569) (lf 62127843434569)) (node (lf 3260685) (lf 1130493676355878932) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 123151745499147) (lf 855785095679164458) (lf 1812127763)) (node (lf 3959857203) (lf 1035913684658733084) (lf 3959857203) (lf 3959857203)) (node (lf 794653) (lf 963875880487796800) (lf 794653) (lf 794653)) (node (lf 3473723) (lf 138001058709546) (lf 3473723) (lf 3473723))) (node (node (lf 85231410240267290920763402) (lf 819749700382408748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 8264961099116549947444) (lf 16711622809) (lf 16711622809)) (node (lf 135255434215590) (lf 1026938369496236108) (lf 135255434215590) (lf 135255434215590)) (node (lf 3408249) (lf 6125057697579801018376) (lf 3408249) (lf 3408249))) (node (node (lf 11476983971) (lf 126454038577228) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 100061598400566) (lf 15369543813) (lf 15369543813)) (node (lf 8121147495) (lf 136347495776346) (lf 8121147495) (lf 8121147495)) (node (lf 963856087935844363) (lf 909828289194442764) (lf 963856087935844363) (lf 963856087935844363))))) (node (node (node (node (lf 1335429) (lf 864785695783780396) (lf 7674584206371291693076) (lf 1335429)) (node (lf 12148121765) (lf 1035951069798908000) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 8486403093894271664182) (lf 48933703852041) (lf 48933703852041)) (node (lf 17249018041) (lf 1117018060370149476) (lf 17249018041) (lf 17249018041))) (node (node (lf 774698310208405636) (lf 105562176995392) (lf 96761721258016) (lf 774698310208405636)) (node (lf 130303739125925) (lf 7896071240443822080028) (lf 130303739125925) (lf 130303739125925)) (node (lf 12470404365078690807826) (lf 8456339514) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195163) (lf 137999044313114) (lf 3195163) (lf 3195163))) (node (node (lf 99516339658901) (lf 1080987063388209163) (lf 936856486981271620) (lf 99516339658901)) (node (lf 846777897163571364) (lf 94565114003500) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609909481630) (lf 1080969471202246720) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408201) (lf 138003608961118) (lf 3408201) (lf 3408201))) (node (node (lf 103914386137229) (lf 100065759150134) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732417495893935570974) (lf 7896107282434980642868) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16175177957) (lf 1080989262411497548) (lf 16175177957) (lf 16175177957)) (node (lf 9060728843) (lf 882806691161735176) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 2483101701) (lf 98965375254580) (lf 828747003898052630) (lf 2483101701)) (node (lf 12282290339) (lf 10201579626) (lf 12282290339) (lf 12282290339)) (node (lf 13826089154) (lf 963870384271835190) (lf 13826089154) (lf 13826089154)) (node (lf 17248952513) (lf 1130493675550572552) (lf 17248952513) (lf 17248952513))) (node (node (lf 1302663) (lf 109960223506504) (lf 765702101304426532) (lf 1302663)) (node (lf 12819226791) (lf 963856087936237596) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 126450951569466) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 138000520839200) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044239291965458) (lf 1117019160754192486) (lf 8191291221909447508030) (lf 10256777044239291965458)) (node (lf 105015642841239) (lf 1035922479140929580) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589668560) (lf 8486466154184659615816) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178845) (lf 1130525566220091472) (lf 3178845) (lf 3178845))) (node (node (lf 6375858207) (lf 123155503644730) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 963869282344288308) (lf 175926222913568) (lf 175926222913568)) (node (lf 1974385) (lf 117656200626262) (lf 1974385) (lf 1974385)) (node (lf 117657945858134) (lf 8191291192222633558024) (lf 117657945858134) (lf 117657945858134)))) (node (node (node (lf 13221666949) (lf 1026920779659116598) (lf 8191210135125922136086) (lf 13221666949)) (node (lf 1450149) (lf 810733699934355484) (lf 1450149) (lf 1450149)) (node (lf 663631) (lf 8855473083357955145782) (lf 663631) (lf 663631)) (node (lf 3482023) (lf 1130494775330652172) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 9060728908) (lf 936849888703545382) (lf 5436088337)) (node (lf 12953460909) (lf 85769021243420) (lf 12953460909) (lf 12953460909)) (node (lf 1549291054346977352) (lf 8855337980866691924032) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3375413) (lf 1130517866685792292) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 864776900563173404) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184567) (lf 1026915281496997932) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848296484) (lf 8855464086054305038408) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244399) (lf 7231799291609604079624) (lf 3244399) (lf 3244399))) (node (node (lf 10625756967207516209168) (lf 109961364062280) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624713411) (lf 8855464075059188760628) (lf 13624713411) (lf 13624713411)) (node (lf 2023651) (lf 1080987063388209242) (lf 2023651) (lf 2023651)) (node (lf 810733703893778460) (lf 909804095509102604) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 221195) (lf 9329000506) (lf 7453250302382673575962) (lf 221195)) (node (lf 783720904639398026) (lf 819740901202378780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 105561572507706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 1130507970007253012) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 126452897726554) (lf 855785096081817648) (lf 12013707411)) (node (lf 3959840787) (lf 1116978477951549468) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034775) (lf 1026926274868363328) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 1130514568553513002) (lf 3309887) (lf 3309887))) (node (node (lf 711654513434574986) (lf 1008900884732313644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629418) (lf 819754096684089396) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16712081639) (lf 1117010363385823308) (lf 16712081639) (lf 16712081639)) (node (lf 3506553) (lf 7453223270889304653832) (lf 3506553) (lf 3506553))) (node (node (lf 8338730055520019054755) (lf 10201579596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1116992771199549494) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800663) (lf 136347898544218) (lf 8523800663) (lf 8523800663)) (node (lf 85771235835932) (lf 7453340366678639755276) (lf 85771235835932) (lf 85771235835932)))))) (node (node (node (node (node (lf 548869) (lf 1035913685531148316) (lf 999876089399148556) (lf 548869)) (node (lf 55528357404677) (lf 117657945587798) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736550504854511682) (lf 8265006136212335362102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712130743) (lf 1026943868799320160) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 9329164346) (lf 999900282681540634) (lf 1400971)) (node (lf 1417261) (lf 900805692213379100) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 109958276907066) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178773) (lf 1130493676490096662) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 131950455947354) (lf 936845484885590064) (lf 14161240211)) (node (lf 12282388627) (lf 819749695282135084) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418639) (lf 8486511185782886891584) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522881) (lf 1130507971886301232) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 819754098428919860) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1026919677798334516) (lf 12953559213) (lf 12953559213)) (node (lf 16712081637) (lf 7114276940) (lf 16712081637) (lf 16712081637)) (node (lf 3359103) (lf 747672309632122888) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597575) (lf 94567328989228) (lf 101165002588180) (lf 1597575)) (node (lf 15369281669) (lf 1035953268822163556) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 100061598548022) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105581) (lf 1080990362862747750) (lf 2105581) (lf 2105581))) (node (node (lf 253963) (lf 963880280480464968) (lf 12348751904) (lf 253963)) (node (lf 6936768500368374268044) (lf 864776897476165660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14161584277) (lf 7114276922) (lf 14161584277) (lf 14161584277)) (node (lf 3244321) (lf 138001058578458) (lf 3244321) (lf 3244321))) (node (node (lf 10537312389) (lf 123154631475296) (lf 122058139484230) (lf 10537312389)) (node (lf 1499191) (lf 864785693569187884) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 109957203198024) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211601) (lf 138001460691006) (lf 3211601) (lf 3211601))) (node (node (lf 103364630315148) (lf 1008906382290452534) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115691372703) (lf 8855337974269622157364) (lf 106115691372703) (lf 106115691372703)) (node (lf 8523751531) (lf 1117019159478976588) (lf 8523751531) (lf 8523751531)) (node (lf 100065759780918) (lf 999900281473581064) (lf 100065759780918) (lf 100065759780918)))) (node (node (node (lf 2483200005) (lf 1026919680415924276) (lf 747680007421476886) (lf 2483200005)) (node (lf 12416508069) (lf 7379472334386467536924) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 100064014581814) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195139) (lf 1130507969201946632) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 123154631229516) (lf 936849888569327652) (lf 1695919)) (node (lf 62125695672337) (lf 85769021128732) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068439) (lf 136347495776314) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260715) (lf 138002265882656) (lf 3260715) (lf 3260715))) (node (node (lf 118209782145171) (lf 136348770959466) (lf 999913472794427462) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1008900880974168108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806339) (lf 1008916274136957000) (lf 6778806339) (lf 6778806339)) (node (lf 3375461) (lf 630578720528236552) (lf 3375461) (lf 3375461))) (node (node (lf 14966579351) (lf 900825488791502912) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 1008905279020679220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507057660081) (lf 1026938369899003990) (lf 132507057660081) (lf 132507057660081)) (node (lf 125354527219812) (lf 7674512144379207122956) (lf 125354527219812) (lf 125354527219812)))) (node (node (node (lf 1122313) (lf 100064014286859) (lf 999881586957139990) (lf 1122313)) (node (lf 1515697) (lf 9150395794262824747036) (lf 1515697) (lf 1515697)) (node (lf 647239) (lf 1080963974583681078) (lf 647239) (lf 647239)) (node (lf 3227913) (lf 137998105100300) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 1035945571099918422) (lf 936839987327451174) (lf 11879456905)) (node (lf 132503030833297) (lf 8486511165991677591580) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 1026926274868248640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 1130507971215212582) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 1008892088639291420) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 94566456573996) (lf 106115288703129) (lf 106115288703129)) (node (lf 1062975421309026468) (lf 1035937873914544200) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457393) (lf 6493947543058389352456) (lf 3457393) (lf 3457393))) (node (node (lf 2886000675) (lf 1080973871933161544) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 1080962874132480052) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056371) (lf 1117018059967332442) (lf 2056371) (lf 2056371)) (node (lf 85765799510027) (lf 828755799320117260) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 286739) (lf 1116978478555529244) (lf 7010456383720266088468) (lf 286739)) (node (lf 10773348927598900822020) (lf 123155503644762) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 8855301946572114755638) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117028512710705334) (lf 1080987064327864416) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 80999653353768227677749252) (lf 1008911878976176192) (lf 84668301492250) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1026906483658801180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 6040420410) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293461) (lf 138001058545686) (lf 3293461) (lf 3293461))) (node (node (lf 10182836931262867980292) (lf 136348770959450) (lf 999895880608448560) (lf 10182836931262867980292)) (node (lf 169328347856932) (lf 819749698637578284) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025162959) (lf 1026926275271098432) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342661) (lf 138000521166896) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 98966247669812) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 864790090541957172) (lf 12684992669) (lf 12684992669)) (node (lf 16712081609) (lf 1026943867054456908) (lf 16712081609) (lf 16712081609)) (node (lf 3539327) (lf 7453250292487068925960) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335443) (lf 94566456066059) (lf 909808493555925012) (lf 1335443)) (node (lf 125906229436549) (lf 125354527146084) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 100062672289846) (lf 1663051) (lf 1663051)) (node (lf 8523800639) (lf 136347898544234) (lf 8523800639) (lf 8523800639))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 999903577189629984) (lf 1187975)) (node (lf 8707709974640019669132) (lf 900805693421453340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1605780) (lf 1026943867054456890) (lf 1605780) (lf 1605780)) (node (lf 3227941) (lf 1130514567479771162) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 1080989262411497483) (lf 122058139484248) (lf 1237015)) (node (lf 11437512784544503578662) (lf 900814489514475564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223393) (lf 109958276939848) (lf 6510223393) (lf 6510223393)) (node (lf 3342673) (lf 1130525565414785092) (lf 3342673) (lf 3342673))) (node (node (lf 4228128799) (lf 1080963976328511542) (lf 4228128799) (lf 4228128799)) (node (lf 105565935485086) (lf 1008905279020564532) (lf 105565935485086) (lf 105565935485086)) (node (lf 8523751503) (lf 8456585292) (lf 8523751503) (lf 8523751503)) (node (lf 105563317919808) (lf 855758701897170952) (lf 105563317919808) (lf 105563317919808)))) (node (node (node (lf 10000343173) (lf 98965375664180) (lf 855785094336987158) (lf 10000343173)) (node (lf 11879637129) (lf 8486276978811053899804) (lf 11879637129) (lf 11879637129)) (node (lf 5167996941) (lf 8855446061760190873654) (lf 5167996941) (lf 5167996941)) (node (lf 3260675) (lf 137997836812296) (lf 3260675) (lf 3260675))) (node (node (lf 2214731789) (lf 7114162187) (lf 936838888352776228) (lf 2214731789)) (node (lf 1369155862660481040) (lf 963856088204754972) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 135254360342678) (lf 900825483691229248) (lf 135254360342678) (lf 135254360342678)) (node (lf 3440941) (lf 1130496975964553252) (lf 3440941) (lf 3440941))) (node (node (lf 7896026202252887867526) (lf 1117024658043895920) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 1080958476085837868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 1117002666804461640) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 7674512142180183867400) (lf 3506533) (lf 3506533))) (node (node (lf 53330676293663) (lf 1026926278358106176) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231119024) (lf 1080962874132348980) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153054011597390000) (lf 1035945570495938646) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 131951596986480) (lf 7010456379322219577356) (lf 131951596986480) (lf 131951596986480)))) (node (node (node (lf 145140366835721) (lf 109955995090955) (lf 765696601867157530) (lf 145140366835721)) (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 105559156588602) (lf 14966972619) (lf 14966972619)) (node (lf 3178765) (lf 1130485979774369812) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 117656804900950) (lf 999890383050309670) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 1008892086894460956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745549) (lf 1116998268757835840) (lf 745549) (lf 745549)) (node (lf 3359035) (lf 137999850078246) (lf 3359035) (lf 3359035))) (node (node (lf 50031738724379) (lf 1116978479696379932) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 819754093328646196) (lf 12953526425) (lf 12953526425)) (node (lf 7986798631) (lf 1117002667207360584) (lf 7986798631) (lf 7986798631)) (node (lf 3424627) (lf 74771488571400) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 10201284684) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 864791188308705334) (lf 15369543875) (lf 15369543875)) (node (lf 1126035161941164210) (lf 1117019159478976602) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 864776899690758172) (lf 792710506137124876) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1106053) (lf 810742494416699403) (lf 765693303332274196) (lf 1106053)) (node (lf 99517413499043) (lf 136349643374682) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 7896107283534492270646) (lf 48933703852101) (lf 48933703852101)) (node (lf 206716307161176) (lf 1080989262411546724) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 1080969471201902603) (lf 91265370996768) (lf 95118293049477)) (node (lf 97318390292621) (lf 85770363158556) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898621072) (lf 7114162234) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3277079) (lf 1130514567211335702) (lf 3277079) (lf 3277079))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 104465953390654) (lf 10537312403)) (node (lf 99517816152213) (lf 94564040261676) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269340830) (lf 8855473088855513284672) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260743) (lf 138002266783818) (lf 3260743) (lf 3260743))) (node (node (lf 2214830093) (lf 98966247915572) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956087) (lf 8855301945472603127860) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117024664420122824) (lf 1117015860944044108) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 123154362793995) (lf 7674638242969750470664) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1089541) (lf 900818886352863243) (lf 909808494495481876) (lf 1089541)) (node (lf 161635054706722) (lf 126454038773862) (lf 161635054706722) (lf 161635054706722)) (node (lf 99739700883462732043010058) (lf 8412679167994082541622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018081) (lf 1130485978969063432) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302667) (lf 109960491778120) (lf 114355115524128) (lf 1302667)) (node (lf 12819243183) (lf 8855337961075482624028) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 125351439925306) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 137999715434528) (lf 3211559) (lf 3211559))) (node (node (lf 1252047977422446610) (lf 126452897759334) (lf 104459510792254) (lf 1252047977422446610)) (node (lf 105015777091735) (lf 94564040409132) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589668560) (lf 963880277460566088) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227993) (lf 1130517869235929162) (lf 3227993) (lf 3227993))) (node (node (lf 6375596059) (lf 109961363914810) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1080962874132234292) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523669583) (lf 1035945568885227606) (lf 8523669583) (lf 8523669583)) (node (lf 10201653324) (lf 74772696842248) (lf 10201653324) (lf 10201653324)))) (node (node (node (lf 11074117765) (lf 100064886997046) (lf 999900282413105174) (lf 11074117765)) (node (lf 1368201) (lf 6715425576528734748700) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 8855464076158700388406) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 1130488178260787212) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 136348502523980) (lf 882806693175001126) (lf 3288473609)) (node (lf 132503030849709) (lf 1008892084881145884) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 8412616123096857378880) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244337) (lf 1130511269615927332) (lf 3244337) (lf 3244337))) (node (node (lf 101715094462613) (lf 774704908015599644) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297269) (lf 8855446056262632734764) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 1008916274808094792) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 6051207670890045292552) (lf 3391851) (lf 3391851))) (node (node (lf 10625756967207516225564) (lf 105563317846080) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033730115) (lf 8855446060660679245876) (lf 5033730115) (lf 5033730115)) (node (lf 679987) (lf 1026943867054456922) (lf 679987) (lf 679987)) (node (lf 10201653374) (lf 765688905285763084) (lf 10201653374) (lf 10201653374)))) (node (node (node (lf 7379382255801213173892) (lf 125353654517818) (lf 828753601236353050) (lf 7379382255801213173892)) (node (lf 10994736873683535806474) (lf 8264961085922410414108) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 105560230330426) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293453) (lf 1130494775867523092) (lf 3293453) (lf 3293453))) (node (node (lf 3422740499) (lf 123154631229530) (lf 936849888971980842) (lf 3422740499)) (node (lf 3557187619) (lf 1080949679992946716) (lf 3557187619) (lf 3557187619)) (node (lf 630813) (lf 8855401031261475225664) (lf 630813) (lf 630813)) (node (lf 3506491) (lf 1130507971483648042) (lf 3506491) (lf 3506491))) (node (node (lf 85232590831888008332066826) (lf 900814493675225132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405433594008) (lf 8412535051706494795828) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16175128805) (lf 1035945568885194828) (lf 16175128805) (lf 16175128805)) (node (lf 3424633) (lf 6272631650169745866760) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 10201415756) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 1008906378532044854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147479) (lf 8456585306) (lf 8121147479) (lf 8121147479)) (node (lf 963856091493089308) (lf 936849886958714892) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 828753600833699860) (lf 1597573)) (node (lf 11611185285) (lf 123155503726688) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039095364) (lf 900819988146356278) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140754200477880) (lf 1080990361923174502) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 774704907479523466) (lf 105561572507659) (lf 96762929217568) (lf 774704907479523466)) (node (lf 130303739125901) (lf 864776896402423836) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761491) (lf 1080981565829988410) (lf 1761491) (lf 1761491)) (node (lf 3244315) (lf 1130493676758532122) (lf 3244315) (lf 3244315))) (node (node (lf 10537345173) (lf 1080987065200279648) (lf 107764488273988) (lf 10537345173)) (node (lf 846777897163571348) (lf 1080958476085575724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1843297) (lf 1116998268758081600) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 1130511271360757822) (lf 3457353) (lf 3457353))) (node (node (lf 86321998758028) (lf 864791194214334518) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732696719620923932702) (lf 900818887560986676) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 16175177901) (lf 1117018059967332428) (lf 16175177901) (lf 16175177901)) (node (lf 85772108619804) (lf 101164197134344) (lf 85772108619804) (lf 85772108619804)))) (node (node (node (lf 4630585349) (lf 98965375369268) (lf 82468069965846) (lf 4630585349)) (node (lf 12282355879) (lf 1117024659184746608) (lf 12282355879) (lf 12282355879)) (node (lf 113263322349706) (lf 1008906378532306998) (lf 113263322349706) (lf 113263322349706)) (node (lf 17248821441) (lf 1130494775062216712) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433735) (lf 117656804573260) (lf 765702102512386084) (lf 1433735)) (node (lf 855780697969082534) (lf 85767947386908) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 103367511432038939215151174) (lf 1080990361923141690) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326247) (lf 16845832224) (lf 3326247) (lf 3326247))) (node (node (lf 100615582834835) (lf 126452897923174) (lf 999903577189843006) (lf 100615582834835)) (node (lf 100617327796375) (lf 94565114150956) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181712592) (lf 963880278534307912) (lf 17181712592) (lf 17181712592)) (node (lf 3277151) (lf 5534653800828964536328) (lf 3277151) (lf 3277151))) (node (node (lf 10671579287) (lf 125354526933050) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 8265105214304626065460) (lf 106115691421881) (lf 106115691421881)) (node (lf 7583965233) (lf 8486511197877514797142) (lf 7583965233) (lf 7583965233)) (node (lf 10201653338) (lf 999873890375893000) (lf 10201653338) (lf 10201653338)))) (node (node (node (lf 13221798021) (lf 1035927978913873974) (lf 882787995034877974) (lf 13221798021)) (node (lf 12416491657) (lf 810733700873879580) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 1035927978309894198) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 1130496974353940492) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 8456339467) (lf 101166210547750) (lf 5436219409)) (node (lf 11879686289) (lf 1080949679992815644) (lf 11879686289) (lf 11879686289)) (node (lf 1549304248486510664) (lf 900825487046672448) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3391797) (lf 1130525563267301412) (lf 3391797) (lf 3391797))) (node (node (lf 84122707067016) (lf 900805697582202908) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416639129) (lf 1035922479409578028) (lf 12416639129) (lf 12416639129)) (node (lf 15369789637) (lf 9150611991234194735176) (lf 15369789637) (lf 15369789637)) (node (lf 3285391) (lf 675614715594063880) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 1008916277895102536) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1026919679543509044) (lf 14161584323) (lf 14161584323)) (node (lf 2023635) (lf 1117015860944044122) (lf 2023635) (lf 2023635)) (node (lf 810733698323546123) (lf 76971719786508) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 352267) (lf 131948912001035) (lf 855785094605422618) (lf 352267)) (node (lf 783720904639398026) (lf 8855256896282189807644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901283135817486237712) (lf 109956263641146) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244303) (lf 1130514567077117972) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 126450683035659) (lf 101166881488944) (lf 14161191059)) (node (lf 12282405043) (lf 8412526040109193527340) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701915) (lf 1035933474257322048) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 1130517867088445482) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 1035922482496585772) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 900818886352912436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16175128777) (lf 117656200593484) (lf 16175128777) (lf 16175128777)) (node (lf 3539321) (lf 738665111585325064) (lf 3539321) (lf 3539321))) (node (node (lf 1351717) (lf 117657945456726) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419458) (lf 100064014319670) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523800631) (lf 8486529217773582450784) (lf 8523800631) (lf 8523800631)) (node (lf 1008892084880637963) (lf 855760900920426508) (lf 1008892084880637963) (lf 1008892084880637963)))))))
set_option maxRecDepth 524288 in
private def p34253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1924329922d0e323c4493fc46d24c649dc785927d8a3a12c4784927b8ae20f6c20351ff838a499c19391fea45b020c3618723245a49dc785859904ee49e6143809ca4ef020c22052759c8649ce06a8ebca4d7013404186250c46097c935527184e232fa934d1d3014a028c931883124d249b631286210bce176c1a583d1075549ae154809ca3a7498c8e981a903823a9403e926aa3a7489404188311dc649c48f08ef303ce49b493186b90c9a19fc8e980aaa3c3189431082bb23c149c603e807f1d4a3bcc1d682bb24df00bc142526b9e0a49a6130826b24d5499e11a91d503be3bcc15d8284a44b498c4188ee3242239848ec807b1de64894933926f24d202ac1d980b923a73af40d581ad1d4a474c746526f83ce19fc32686b924db08dc2b88f08a4cf499c730522590623b8c90891d91de6079c7309263064e08d435c864d0cfe4894934c07b035249a2912cee32422476477981e7064e08d435c864d0cfe398403d9263244a49a60559267819e3af2931c4671e1148b6234846b1e163c242cc83db09ce10ea912d22523ae3a940d58ebca44b3a340d68ebc90630af441881a924292d865b0926716c920c693192252459209641888270b622092933c5b116d148b615e86250c42499c1e883ab075e0c9c1a081c903823c1403f8e8f04ae48b2933c07f057a091c19a825307560ecc1da81c924ce49ac9348e591cb648cc719526b9d7a3b449198e42a4d301fc14580d123a1499e234926588ce3cd2931d2252422476491352618d2a04d292fc069000604d2923d24701554926924845d1c99497604782cb0ce2496e3c186d4a4b3022423580c8a4af4944055524da49a02aa92ac7710d29494e6918d1d0b62345a928c695249f1dc433f522d9c8a035c753922d01ea4936340924ba31204d2912c24b2449492691f8e4d015616fc923c68305a21b6e32986daa48b001c20052438b323a5a920c07d00fe3a8a91fc0df01ae393291ec0830139489615e86250c4248941d783b3066a0f42580c5b1160148ee75181b31d1548e676982891de948de3c08690a44b189431182bd0106488c15480b1035207240e281c1244e01fc9128ed11d0e3a7c75b8edf01b611a48fc92358106061c0c4809900aa39d2912c2bd0106488c913807f039206a49128ebd1e2211a49198e4304a63c12919c03d01aa48c6034922f815647368e68662a44b0af40419223244e078c0e081c903520314312862305520a2412a9224a45b3c74915c4690155489604192252453110478b522784aa3bd2912c07f08c616645a682770d86192433e80ab01b63a742738eca9daf3b5c71e840f1db1488e0fa8284a4430f0c19a83aaa43f02ac8e8867f076a19341d586b9064e08d290ed1d5076a0c9c1d5521b8106026a8f4d1e90d6948660d98134a42f1e0435a52158c4a18848f0c3b323c20eba909c7830d3948463128623055a0ac404382bb2419483e158920d83de0a12905c7810e2148263c1867ca40f1a8c0ea51f781ea47da8e2c6250c424712902c3af01920ed422a81d3240702ac8e686a2a40302140c051ff8c4a18841d583b3056e0f428e4c5e70bb6018c032834b239147f6322866300d147ee0f391f0a3f303d405591f78cf619f433f86450c921934351869d0d2a07540bb84fd026d47d60e083aca3e7000c03451f1826a08d48f7c6970ebe1aea8f6c13500d247ae34891e98f02198a8f3c6a523cb1e0c34451e38f121daa8f0c35907a1476604391d8a30702248c151df8ca61af28eec46b0a791d5e3c28756a3b71af405586530d05476615d8280a3af02148e951d583ce08d28e9c1010309474616591cf81561b4c8e6c7810cf5472e02a8098a39302f405f83b2a38f02c43b3c0b30765197632e8766a38b02cc07386ed87a20eba1d6c08503090eae1d680c30755197e32f86eca33b46743774661a35619843c351c3828a0d2a8e0c5f30c6546668cc86eea37f0bd48dec61723770c448dcc7750dbf1e1436f465b8eee196c38283b88cc319843b98616897f18041fe84bea36f0bfc18f51b583920ebc063851aa367042c188435d8c0e18e41ae861ea36317cc30b51afa30a00d2380c6610e0146b624f91a8a35717fc31951a9825212aa8d3c3bb06621c04374c7890dd1469608f81a0a347127c8d0c11f0955467e3c3919d8f121b728cdc2f306212cee5aa84f31675293627a8a4c8edf1dbc2ec51998f121dca8cbc48b0a7d1cce32d86eb06611b863c4873285db1de437042db85da0b6c0644497805e00c42aa427d857609f2246c48d016a125a8cac36523270e1418e519181f204b28c7c2cf231b1ad43c086d2a3170e1c31651898ebe1a5a8c3c0bb018200d28c2c1f103e617ba8c1c46f088940d681d900b097240d28c0c46d092945fe38884d18f021c92265c4d10bbe132a8bec6210a7d45ee29a862c8a2f392c2738e50887f02241ee843e8a27145c0628512a2f311b428c517780c203a42138076887f11ac21f5175845e086c01a5173871e18b28b8c3890c5945be0fa827ca2db18542ad916b8eea45a63c28748a2cf17b42ef835f04820d2a8b2c5ed0bbe06fc0e08348a2c7120c24480c8a2c31dcc8afc7890f0d457631b915b86c6187a0bfc10702fd45662fc8616a2af12842518034a2ab16a40555153858a17028a8c2fb07260df28a7c1f50572090a8a6c3fd083d) (ReplayFast.packedGroup 6 0x37cc2c885891bea378c2ad91c122be1d1a1bdc56d0ade079c2cc86250c4609dc36086c30c8a192436986b723aa0c9c1d583b5059a16ac5b38df719920aa411084e906f607fc70c855b0ddb17648f187468cb305a42b8856d0ade463c2cc8463038a475c92091d30c4a188c31081b709ce37dc2d58df30b9e16442c4859308e637d46f18d4b249e035c32c8b4d05521bb41308e448cb31794144855b0e92196438e842124d30f94254524f83ce487c144916ca31f05a44188ee116c315c477d4b4b80ae0262578c08705760a0457886ed838a1894311862104c609ac15482bb0dd9209603f81e723c209dc342c6b70f061b0a329d24f0d710b1e041805704e7039404e4169838a475c8e988310c4618842f185db0aea05a4412808304e60a1c14482c70ca6173c07292770d0a16645a58eda8d0b48b46f585b90eba193435c91e11d42139477542c785120a1c03f86250c4216fc66182c5058e09c468a8e231bd61a142d780e516c202ac0b88e9f04c20f425b0c0830cfe193435c91e11d9a2d2e02b809c8d0b01fc7768f331d62478423386850d71194e9388e1e84e720940b4807f1062176c2f18575038a475c8e986230c4209cc75081e723c21ad435b86450c921b4c36182770b323abc93b85cf1d62037c2df927484e71894311816904de09cc154882500fe194c41885db0bc615d48e986211696173c5b0918f24d216fc6618eed1e66079c8f0846704c61adc91f8649243e1b0c0b88277250f169c6f85269810607148eb928b1c3e37b465f8e27012a4a1c2da923f0882031c934518f80fe3cdc9168eeb01be16fc0f3921f1bda05c465f4b4b8c4a188c0b4826f04e60aa4412807f0ca620c42ed85e30aea07148eb91d301ca49dc916918f16c23bac0f391e10d6e1924361827704ea4a5c945928716954a5e2d38df104c605c472580d7243d463e312862304de0aa42de826316962d862cc84e51bd52d2e7758e4b23c2035c8c74273904a05a403f88310bb6178c2ba81c523ae474c311862116962c6c5af8b6316c209cc2cc85b50b9e49dc7758eaf02e2487c06d8ec6904b05a403f88310bb6178c2ba81c523ae474c312921103464aa4955828b01a24a5c0638824a55701fc72e8e571cb2478406d81ab23b520964128b4b16362d7c527859902de110475752a988aa48b4953c08908812d865af8b630b4e2d8294bcb4b16362d7c5b185a724d105a641891d302d22bc47708efb1c82119c06b92971cbe4a1493552a18356062c0558091253319ec3c0866ea52f4a5c0b4883115e2390477d80832532104c2078eff1df2039402c809ca52f05a44188af11c823bec9089299250b10547804af1810e0aec1409297242105a60e286250c4205a415d83af07660cdc1e841698ca620c42ed85e30aea07148eb91d30c4a188c9208ee11d463bec233928501d24a1c0b4826305523b3c0f082370d6a19143698af11cbe034414782ce95e3020c026809882d31894311826305523b3c0f082370d72193433f8cc302d22bc42d38af482d305a40b780ab058e2d2a661ccc30b4e32f2945cded197e05bc579528780c61894943807702aa0682943c625009a013c0d252859df6194c41885db0bc615d48e986230c42173c77f85bf1aca104478046539062176c2f18575038a475c8e986250c461884204928b242247643298e5f1dc23a8c77d80d108ce49ac72092870b9e3bfc2df8ded197e05bc0d18af2a4d700e494e806d046e198c00986450e221002329c1c523ae4a2c90891d92482102441885db0bc615d48e9926b25424a1432992a581124a8e2358440a543036c0688e58a4d749ac06f80d11cd54a2e20488310bb6178c2ba81c523ae474c945929724824a64950923f24d54a86329927788d649da329d22d0ca64a7e06d80d71c7548b623184671e61194e3298ee91d5a3cc48f085990d7232f46f586858c9a05c494d46538d0a478435e929d0ca6392c38c922c8d0b3a84775859907b632f46f5840102e2195e38d80ab0cae1a1294ec6b50d7a191432986630e32491294cc831252e020c2ed85e30aea07148eb91d31dc23bec720846701ae4a64072929d018e49dc77e83db08021c4438c86450ca6198c35e806d000a08da94ec1c523ae3a8c920806307660324193846d04723c0c35c81b70c9a4a6e33f80aaa533188c31085cf25294a5e04181c505760a041d9829b066e09b294ad23f24823a8c77d8eff1c82119c2df8ded197e05c4949c0ab0cf619fc322864d0cc61c54922d24500d94a4605584010cfe4a3e3b88714a51b0aec77a5269838a475c1d783b3076a0c9c16986d30c8a19ec35a80ab047249a2945c5e5251310a42545287884e1794254528588121794935842709514a0e35e87410e3149ae03f85db0bc615d431186210b9e489493591e10d6a1ae4322864d0da619fc93a85bf1e663ac479e8467036e02aa93ace1f197e09c4167526b80fe3bb47508ef108ba16fc0db8e1f197e02ac13886830db60b3a912c07f244a11742df8e1f1bda32fc13882cf0da6191433d86b501564784934c1711d4148967768f3323c2119c35e86530e32100420283db09623cdc237851ca3ff077c14251e183ce08da8e9c8311dc648948e980a3019649a40e291e11de649d493591ff1e1a4a0606e8ebca45b0f6c20051ff809a079c0e291d71d4a020c8ff86b70d7a)) (q (ReplayFast.packedGroup 6 0x2f9c5f092bd075e03140d481c503923a0c75a8e9d01aa04d434b875f0d0202ac23092a71d5d4af675392bb86b20d945bc4be197ce070493a8be1075d2f9e15b816897c307048eb928d0c4a179c2ed91d305d60b641e183b3063e0d2c1208be70b562f8295cc2fb07360dfa3c3c7890f0e470295bc6890f06199295ac2f506fe4ace37787890ee61852958cea30b323aba8e2c0b12389145e28b8e38a55f3b8411a81e104c63b3a956c4651dd14a3607d91f4a39702c405b91ca9ce34a347388e530312395a738c193031639c2946ce731d3a063c72c526d80c607149365275858205a2938cec7035a3a5a936c3370295473e17a91cea49f493c74181ab1d09492e0d48ebb035606b475191d71d1548fe92586810d7602ac2db823aa41309dc05592090d851b063c086c096c347545b08238a4771dc435c521f826a3a2a76ec6a70adb1dc4333437b8b323baa09ec0ab24a204f2196c4b1097a14747784169865a20c42b68eeb02d249b476e8ee100fe0dea196c16910620cb4936521181be02aa196c2610659473e187919d06fd463e3c486ee9dbb022415d828500661114062864d875e0d641d945b98dae15be326866700d10cb6135856d02d2474c41886230c42178c2ed85750b7215bc76d8ed91c7a24e42338571231e173c76e85bf0826359494e858d0b2a08dc11c8e131c4a07ac196916ca31f38f476c9277087e396c76b926a8adf474c2b6883103c215bc72582cd245a3cc406b8237253a191620a8f388adf4a5c2b786230c4219142d285b11482373695285ce8c8b474c49c81e11062176c2f185750c8a08da49cc0d701a248fc93b8e328c8b1ad432286d3011224e495191d30c4618842e78e4d0b7e0b3c93a828723b2390249cc6b50c8a198c3aec03d00d116e674b8e871c6e3a540f080d708ce15c411b929d0826103c74c843f1d2515be41885db23a615b48c783ab0bce05a41a5856f239e16e477e8eeb010e0aec1408285075e0a1c0ef8ec7035207240e080db1e763abc234807d243d16e61d583270bc6176c04485751b9a031c15d84451dc23bec01884670ae247d468a8939047248ec35c864d0cfe1d7405582c90b71373604485e50bb60ebc06281c9088a134c01982851b9a3b828e7ce971d16022415d8285075e00cc0628444a31f15b40b48831231e473c74b8e8b011249c28e7d18f0ada05a48e988310bc6176c8e780890aea4844770927185760a14019926d088a0d6490ec0c5076548462f385db243a0d2c9469210a43b4a5c1ac921105763bec2b88a30a42302242f285db076603140e4844509a600cc1428dcd9df63c0c2b884bd1b99473e77e8eeb010e0aec1408285050e00bc0ef926d1d8e47d41ac80db035a3abc1d9807d0392487c2348f3aa31f20c40b4926d0adf01fc0b488310ade0dee7448eb906f619262338ee88adf474c135929f04c201fc0b4864905123a1c90e81ad1db2119c2b7456da3a6463c93892110b32473c8c7856d08c602048e9856f035a1924144921ca557345492985ab1a4148761308eb68c93079c13b86c10d86191432486d30d6e4874165529786de0d7c1d5456f83ce487c05582890cf619fc322864d0da61ae48f091d50ade0c9c19483ab076a0dc41b282d30b562fa4717830f251746e430a5211a39e463c23180812422476475d928b04d63902945c1ad246609847675211a31e1894311921104c20aa2908d21101060a1c8e7918f0ada118c04091d305760a1401781df23ea493c90f927181b6035c92dc26b1c75493e0d681b31d39473e8c7856d08c602040b491d3239e3a2c04382bb05020a14143802f03be3a148fa80db1d0606ac90f51cf81021894311826f0b32079c13582611c6e3a1c15480d70512209413b8b670b5646ee361925b059d463e418816924d915b6418856d1dc92bc601d80688adb20c42b68eb88cb346ec30a456d906205a4744846301020dee0d6826b04c238fc9198ecc82d320c45788168859b3bac2b88f3082d305a40e291d723a620c431186212482463c1bd856b059a3bac0448ee908ce19642b685a50b62473c95185cea3c71e0c33851cf9bf6332c13881710b67473c167456d9062474c32c85b30ad9196606f80d11dda49dc72e456d90623ba423391d30c46188432c82cf0da619142b68b4d1be648443a4d2770b9d19661448ecd04c23b922d9c5bf0b563bb493b92111cba0a2c5b342cd906207148eb816906f615ac8c792410ae2079c8e98f310cb216cc13b86c10d86191432486d30d6e475419383ab076a0b3416585bf01a23ccc93b8e668b6715c48e985b30b4a16c48f192772422399c5a98b2101a21d228f1d1d30c4618842e78f331bf6332c06f874982e2487a32cc57123a6188c310828905163b64733826324ee173c799923f08ba16fc32c85b104e2332a32cc1e71be633143a481710c8a02ac369867f05a619341da86b907560c9c8ea437b838a475c0b4883106f615ae75084e98ae23ab2139c08304e50dee8c781c502d2474c418839106f6475c92085990cb23ba42b5859909ca189431184e903fe0a241548b4c8cb3118c0db84e71dd20f6c21d87230c9219f405580db1d7115b633d86c104ee09e40f181711d9a02ac13180d71c7d0dee8c78599038a475c920816923a60e442b6865906f60a2427284e88e9319ec36080ab02e209ea274cdf70b56) (ReplayFast.packedGroup 6 0x18942f385db0c460d3c1a4823f2446091c1ac82a9132d1c0641386250bce176c31183b5132e27041a78349047e488c38045b7929a3aa42db921513830ed44e08be11991485631086250c9a253475485b711230f345bc45b78b6e1934752894d1d5202642f385db047e0d1c1ac8e9d035e0edc06d889123a2119c75651d386222c9e08584aa932f2c745b38395164d16de4a6864d0132265c2db8ea0932f3aa441386250c42488c4cb91d3163a2d9c1ca8b2706b20f228e9c6250c46474a4cbcea90c4a188c4cb91d38552091c7534b79938231da4cbcb79163916de326894d0c4a188411983cd0b6d209e3128623010e020c15688268b6f3a744a68ea10c9a3a947548099035e0edc06d8c771122348416591d107361b5c3b886b90b6e08e24a6c64d129a49d47524701848e0aa2326c0990bce176c3808be7132e474c96392c5038219341d7834b05ba0bac1208b650b562d7a8e9c0990e02474c1d583c31d4d474e04c89970e02474c16e82eb23b22d9475182511d4216ac41251d381321c045f385e70bb60ebc0e291d304ce0d2a8e9cbe7075e072475a81a9016e3a74122824f24463a7c71c924108d248ca4cbc70117ce179c2ed8b6705ba0eac1d781c504ce09441a54701932e179c2ed87011d52474c16e89c104ce4b4a8e9c7011d52265c2f385db16ce0e541cd8b2716160d649694b7996ce0e6c58549c193820e4c1cd8d20938331941ca8c0c8e03099c4e046ef87721c0437749c1a58e265c2f385db0692270416e8b6716f22c2a4e0c5e70bb60d244cb89c1181a34845bcc39b1e2527062f385db0692265c7898395072631924cbc5e70bb6332458e82dd05aa31dc4cb92cb258e099c1a491d2932f0ebc0e089968133179c2ed8099199227045bc8be7242a4b1c96281c10c9a0ebc1a582eb048233142d58cbca42b2de404c899696f3270404c8b7925952f861cb8bfa96f333242f385db258e099c1a48bfb259e2f8463b49c1813233242f385db13822de49639215256e3c1c96492bd18ed4b26312862107994ade3128621256e0f3463b52bfa3720c3a95bd215258e33242f385db256e4af61cb92bd17f54ade1618287259a21ec77b92d705123b9c76a81e704be09ec72386c5258615ba90ad2c7199218942f385db0c420f241a48c7723a72fec5f0c3971e252de67538ea5013221f41438b7901662f8474f8289051e3a8c72b8283003a02725f0c09913823a945bc887d050e091c95b82be96f3026443e828705023a8c14482611d3d27064a689979d4e4a5c4e0494d97ce070490a40998bce176c4a68099132e4b1c9629275069609448e9499781323a9a282c5fd0a0218ca04cc94d17ce0a1c8ec809916f21bbc3c486dd0c9a4a5c0d481c103923a7475192411d6a4b2471c8a3d135a284c1a98505132e48cc631494d929a2f847838267129a3c4a5f0c099129a3aa49638e91050e4b3477b92bf16f21bbc3c486dd05120a2c73292c11cfa03bc5f08c6385ea0c3a04cc94d16f21bbc3c486dd05f6026463152db9e264b5e123824d1daa0a247834099864e4b1414392cd1dee01fc789809905123c1c1328e4725ae03140d481c31e523b04919846125b34a9c79152d7a58e3a44042818500623b040d6923325a3115422284631e454b3604292cc81333c4c04282871daa0c3c12f82591c8e3c1c04c8e6505163bdc95bc1ef0505026606b92c3258e3a449608e7d01de2bc495b8098a58b2f9c95dc1c10765318e17d8327129a2de437787890dba0a1c75491d907563a8c753929706ca0f0c7528289061e265a4a6c2870c4a18841c892c518c60c9c1cd8393129a252469092bb1d460a0c140802f03ea030c1598ea107920cac1b7814b1d054aee4a68287258e4aec966c283050200bc06183aca5773a2c19592271dc1318e962839116f21bbc3c48773050e18942f385db0c424aec1ca8c6325a202149638349181a0f2416c82811de94aee9628391257e4b1c9684c6398c60d641b08d2117d2347a631cc65181a0dc46318be98be618525bcc5e70bb62fa41c892c507060bec17a92d1258e4afc1ca8b79259a091c95d834f18192de62f385db25ae4aec8ca834916f14b5e31285e7172a30341a9831ca5a30a1c751808705060a0400e81ef01660acc74f8ea5051e027472b52c5a58a4b4496ac2611d4d4b4e1288346a5a33a7c1448ea52597099c75352c587224b141cd83931a424b3c312862125954b3e312862107954b169638391257e0e5496252cda58e18942f385db0c424b32962d2c70c4a179c2ed8621258a4b361a483cb18194b1696386250c424b1460692cb84ce0f32962c5e70bb64af295fc5e70bb631941a492bd84aa0d3a5f4c6250bce176c1bf838105fa0bec17a8be118ca2fa41a9831f063a4af494692c706914af62f385db1d522f9c95e83af038a0d2c122883097c34afc9628be11c723a9c964c26504be3a941448e9ea58b0a1c7548e47258a39949638e911d8206b49608e7d026a1a4434b87810ebe1a1c35d809923aa011c77382491da94b16146828b1daa096c78352bfa57e3aa476080d525894b1e0df91d6a58b4b0c14380690cc619943c087830d6a1a248ea8ee701323994146828b1daa09147834099810a4b0473e810f030e06040c180b100360262960c08525814b0e04280390076399473e92c181f6066c0c152bf80fe))) (q (q (ReplayFast.packedGroup 6 0x60c22281871dd6020491883b7262a3b8c98992f30ebe397433a808ea4634c4497781d325a61aa4976875f1cee19d4960808f1cb93a4e1d081c3258e031405b92e91d262394985923091cb176c31085e500fe01ec0408ebb1cbe3bf477d9277097a134c29e8eff0a562392918d2e908060e840d492311d760354055867f255a1dc40019260a55b4ba475d80d523f948c69568403074206a4918800324994ab6066931aa46306a495692312637059c04c80d501b23b2472c9277260b166476352ad835203349184e93a5d2100c1d081c3038206a47948ecb1e06035403f8e93015619ec33f87810ee21a8c34a9305076e3c741268f109d27070c9324403874221440e181a9018a030c05e80b7064e3a4c7788ecb25d203547818f1d00fe091c76f803d03c648cc03486630f021c4432192ad1e76111479a803307a60f7412180151e5e15a4098840f08054ab622f8f349d2721440e081a9018a030c05b8e9325de3b9c75c92ad26224c6477092cd050a0a1c0178033030611140c38eeb01024bc43c18671011e39749798ee3076e474298cc85126224ab497781a900fe48c2988c039007639749608e769d27031405b8e932617118423284411e613a4e985803d1d261c443c0866325d24c4475d931781aa01a2988ce930e2a1dc433f81a900ce01fc98b80ab01aa4a7c1268ebca6173a4c38a87710cfe06a498c824726163adc03f9310a6333a4c38a87710cfe4ba40d48ef500fe4c5e75f931181aa02aa980c3b705a53b5e06280b708813a4e1d08e932602092c06280b700ce3b6c2228ed907a60f7425e8ed707fd4c2e9748ef5048e3b3a980d2e9244e01fc0d4923304aa3afa749d2e902ce02640d480810b323aec77a824724663b3a1d0c85102ce02640e192c703523a247428e9b25d203549838e8b00fe02ac33f87710e2a0e841939243018a030c05e80b7088a3a5401983d307ba090c74985690df7103c20043a1a58e070c74d930703823a444288e8925d23a2c74280d5035201fc05586810ebe1bec31883a1076e3a3c1268e8ca3f714ac240485183864b1c0d480c3260247ec7428e9b01aa4c1c428930b015619fc3b886b9259f030c05b91d5046a47fc7454851a58e07048fd8e911d0a035498085e70bb608cc1a781670132189431083cd1d1a0edc42892cea3f7019c8fd931101aa4a7c75e5311a602497e0d491eca457030c05b91d5046a47fc75d51eda4be1d0435e8235001e00148f651fba602070c0d480c3016e47ec915925f0e821af48ea823523fe3c0a92fc66b0d32497a8fdd3010352030c06a80cd1cb24b049798e731d7603bc8fd522ba60206a4988875f0d021aec11a800b24554c469889301258e07042f385db04660d3c0b3809903524c5c989863110ce4c641708c670b4a4554329c65304714c665ff92cd161e09c475d5317a6224c0496381c10bce176c119834f0c62311a988d301258e07042f385db04660d3c0e181a9016e4b0c7608f2901aa01a433186670cd21e043b8875f0d221a9c98981350276311c076850126214c56623839517e94c4e3548697035202dc09a813b01da13f4988c183030e0752987c75f0df54c3675d82951d6d4c160d480b7026a074c0769304a6034c040b3809903824b1c31286211d0a3a4406a930d079a4bfc1db92cf10d60e6c44f52cfa58e3a140e08e91076e070c74d93070352474414392cd1d1609c49678c7ca61b4b1c9868e550072070c74d93071d0a03540d480c3261648c28fed1fd0cf54c3696381c31d364c1c74280d50352030c98580ab0cf61e0433192c115e239ba985c07f00f63a2c984d2f31ca94c1e2328e94a603070419592c31d82035403486630f0219ec3489300a60b061c0c153018382070c79481a9260239f40778137097a3c82981c46101554c060e08ec101aa070c79481a9018a02dc9608e6500f602ac23084411e454bfe783832b1d194bf615b92baa41b3b44779808724194bee19b8826852b07bc14a470d8ee21c3297cc1ef05594bde1598ee0a5eb03e4936471b8dfe1c6a979c083052e0a0294cd29901554bc633e80aa89a302ac24084d10cf54bbe06a8eb8a5db03c40778ea1258e3a22975cef306f23c1a974c08703e9398e0c3818b1696398a14ac087052a0a0a73dcedd03a539d606692e89ca700e401d8e751ca62d2c73d52e9811e01ac2b68672a5cf03d409a52e583824b8e15b83aea5c301fc13a494d929a02aa96fc3ad01f6069a96ec39507714b5e15982848de31e1437852d381aa06b40e9813524aa1a9a363c75f0d8d2d2e04180e305422d2a968c7770e0907d60fa82b905091b2636480150ca31d0432852cfa58e070c964c6311d354af605591cda39a01aa95bd20303b125363af8680904f0f0c1d547778ef21dda380c6830155193675492c71d2116de9638ea683030bd41884099813219344a688270b6e4b1c3808f071d223b040d68181018603140e18f29257a3bdc142803303de111476a8f230102118495b52bd88d24b220c0d2c70e023a4476081ad1e0e209c3128185030200bc01880fb034e4af477b92d1259301fc06d80ab0cfa3c4c3c186c304aa09dc0f38ee6a58b095478952bda58e3a440d692cd050a0a6c0638ed508823c8c0408463256f48cc911cf1304d6391a90aced517c3091c7894891850a3bda380d2c70c4a18843808891104e) (ReplayFast.packedGroup 6 0x3a940f383b7180913a62348e81074206a406280b71d26026475084e924824ac405584450cfe15ac75683d307ba1dc475587150df513a61d081a9018602dc14292f303be395c03d84e91d653a4e2348e81035201f4055867b0f02198c4138e930eba4c32749c4691d0206a403e80ab0cfe1dc438a88271dae1a043af873f0cf61e04331866f006e071406180b7234a18c477c84e71dfa0a0497982871d2639a28d2c07d018602dc77b828125e60a1c7498e649df33a040d4850b0a523c041d080c30c4a4bcc14a81a315c6062c3ae8e5a9daf031406180b7088a00cc1e983dd050a3be47708ed71df5209e2348e81035201f4055867d0f061c8c34e8037038a031405b8441104d45562b891e09daf15c437d482780fa11a40d486f91dae3c8c2738599104d3b5e318837909c632b237cc6f91d813a0601b81c5073e0e8406180d501ae033406c8e9d1d823b2c75e8e591d924bcc93b8ebb0df33b1c2dcc3790b32139c6534037873e00dc1d081a901863a0c7448e9b00fa16e49838e811d161be475980d7019a4c247464eb3a3b608da740c037073e3a6c98383a11d0601f40d48ed71d2e139c2cc8e8501aa02ac33e87830d3a1c8c413c43b002206340bb439f806e071c0e48e911d0a0e7c74783b704ce3a321cfc037038e3a242dc839f046e1be62b88e948b73030c05b81df03ce0a14745439f806e071c0e48e9107423a0c7448e8501aa16e403e85e70bb60d3c0d486250c421af435a87410f021a0c369839f25fe0f34169915516f10e7e0e380371d0a03541d08e8300fa3a240e48e9103521af43a0868301561ae43b886f90d8a19dc4138e8b03ce0de41cf85b504f5209e1d081c71d0601f474280d5018602dc14092f3050e3a4c72a45b980fa06a406280c3016e4b3c35e86b90e821dc434186f901560e741bc8e8b050a00cc22284631d2d16b62338ec4806f00dc2d688270b7139de14382808b7316e401b8ec09cc7166477b4c0581ae02ac33d867f0f021dc436986b905a608dc2de85a50ad24aaa2dcc03707423a742dc8ebf078605a23b6c7850eda17622dcc5ad006e0eac19385b8904f0e8474e832b0b7306a42dc92e68ceb079c1bc828704e916e634b875f0d7648aa2d6c0371d71096698a8393072e32b20e5cc051a0a0e6c6374037a34a072c01b825924620c9c4138ee488071a04055425982d2072a01bc1c901aa096401b86a70d521dc43af86670d2a1ae434086d900d206a4001813708063c4425e8f088807001400080d50b5900de12c80d50352074c0c384030d221a5c3c0875f0cc61b4c34086bb00d200dc0008005007216e42d6c1a905a602ac2d682368b7302c405b809b1cc1100e0d480d503a6061c0ed86750c42100c19383ab0c4a09641e881c9074202c405b8e6301ea062c09b85b91cda3b7c02b809a9cc73ad42948eb28ceb188420183270756189412c83d101aa0e840d480c3016e1d7433186670f021dc434886a70dae076c0e986751d4a0b2c143828905023a8a33ac187039206a407a8189031604dc2dc8f111cda3a041658287239516e627e8501252e286212cc403064e072406a83a10352209c7538f1d01ea0964769875d0cc61e043488137096e3c6a12cc3a11d4e01f406a81a9018a02dc73191f70156118491441cb835209644288259025e0e840e591a501aa06a40618ea11dce03d4973867525a61a5472e818703121dc473b86f9239616e477083790739096609783a10396469406a81a9018609647508ee700fa03d433a8e5d24be061c0c48e7723960a1c2dc8ee106f24bb45a58ecd007a078c77782750d8a1b0c3b887830cce1a54352806b026e13540ed52ed87423a84143807d03523b8c32491d08b730a1c979829b1dc63b3401e85b90595497e33a8e5d07423a848d280d50352030c05b81d30d3e1aa41bc875f1dc21b6414092f3050e0b2c771467587423a8403e91a501aa06a406180b70316074c34f86a906f21d7c770867505020a1c01c808e8d3f03d403e869f02e909661d080d503521894310832b1d523c4c03e80f524be061c97681d3079a1a9c35487710ebe199c34a8681026e02ac12c806b07f23c8212cc03d04b23b5292fc32b24bd46961da9231064e0eac8d2832b25da497e97783a11d5203d409781cb01aa06a4989806b0cc61e0434881370962144c28f925ea62702c405b80370072026c732525f87423aa406a81a900d6199c3b886a724be0752448c0c3016e077c0f38890a5df102498992ef1e494c4e20e8f26a5df0e8475480f501aa06a406280b125de04dc34887810d46497c0ea851f091d497e05880b70312062c73e925f1cc94bb61d0832707560cac75480f501aa06a40c392ed03aa1a9c3b88695026e4bbe79384b91e414bb61d0832707560cac75480f5025e072c0d4851f0a2612c409b86910f02198c9568f270812147c06280b10a62123c79252ad81aa01ba34fc69f0d3a1dc43c186950d4a04dc0ea92618962147c28951a5876a48c419383ab074218947738393072e27148d283a11d4202c405b8a970312062c73b8e5d24bf015404d523181aa0e840d484031d4201f497386970ebe1a0432480aa9d2700e40c5808e90a303548f6440381aa497a1d0c1a9018a030c05b85e70bb64b1c0e081c310a20e842018e93069e4bbc7738ef11d724c4498c8ee1259a0a14143802f0066)) (q (ReplayFast.packedGroup 6 0xacc14a92c905020a1414381df02da3cc433e87830c8e19ec3c0866f00fa3b64733803d086105b603e80ab0cfa1e0c323867b0f0219bc72d803d248a3bac72e83db02d9396e33e87830c8e19ec3c0866f00fa3b6c72d83db007205b60b6808ea52701f40da80ab0cfe1dc438a8efd1dc23bec906c03707b615c42038ed709623bfc8fbc46d0a3947b6258813c9e3f0cac8f646c989c63c7c79a920d0d923cbc79491f70ccf199c233807d03ce49162b88eb29e5f1b2403e81b506f23cba364c0cd01b21b22797cf2f1e6a119c04492451e224a4c66592a31e79332e310862308e616fc2e78ccb0b623312922cf2f1e6a119c055867b0f02198c33f87710e2a094479a84671de215c4922522b800e01aa906c4e31e3e3cd4233808900fa3c0c0fa8ef10ae248349158f29036a4bb2906c4e31e063c7c06b920d05663c42976cf2f25263cd2797cf35081e104c797843f1e794b6e2ba92cf8ae232f2964c2b325e5199e7788667106148ae03e8037010e07d415d8ef1050a0ecc0ef8327046a1af43a08683015647de0d58eca886347dc047843102db05b400a45bba45616fc2dd92ab8112104c91385a52555489e0449226a557120427e9228a44f489c75b526587423b2292fcf211e2b0ebc1e18f14a46b00dc90acee7242a0eba918c32707650e86044846b01d60e84222522b88260224281922987fe489e1e98442a42b0f0c772520d811200dc06580d7019a03641228285004a03242358f0d25e639aa8fbc039012547362b89292a34b03547634f1f89c6139479d4ef985a646348ea4ed788ae0f6c75bc413080107b614281ef03da3b7a740ce69055a209e14588268743009c06441ed815600f48e64037874207b406680d9006e395c75892771d011be62f285db09a63bdc7458f03097a18c46de46c99cda49dc79e42459e06397c77f84e724ee3bf201bc1ed01ae035401b8ebd048a488475f424583da03540668e5901b23b2493b8ec7006e4ba475d85991d8209141bc8ca70862325a122c1ed01aa033472c80d91d9249dc763803725d23aec2cc80d71d7a0e849208ec10df20de476581c71d0a03d436482451d6d1b2601e81e30d9209ea76ac37902f13b3e9108ef49653111459483dd1e3d3b0e9208ec3195a05e407a92c89d870de47458f030c6212f42864e939d76062473c4e91882601aa0f6c03704a207b2740c03725d20e8465bd2b1013130162cc843a97c318c42738ae2965319ec3c08663132f00fc207806c89a314ac2684667a4423c72123c56d0e5107b60f6803704aa3c120f6c667006e20c476081ed006e4ba44188667074249040d486250c4216b4055867f1d3a3aec1e6877106f231f463b87150b32265a0f6c3a1006e199c41892e91d8249040d481ed1d7616642d680ab0cfe1dc438a8997048e3a724cbc5ad018a02dc2d88ec7088a3b141e983dd0802103c761424786f2199c12380368c5f13c40ba4247a5d218943118ebf048e3adc1548289164107b692080991d7606a41bc8cc90c5e07b436187830cfa16b405541ed84f609e40f681e3058a33142c88589198e45b465b46fb89ca329a34fc4bd0279199e01b88310cce0edc96246678cce00dc41886210c4a0f3434f86fb074200dc974924103524744448c5a90b5e348237dc03725d21bec77b828924291bee16280370df62de412092aa8df70b1437d85a718f91bee01b92e904e2489a34fc6210c4a00dc3338831079a4ba41d0869f0df6348c6818c791a3a09c47518ef70c6205cc0b7839b1e06071c9698e8a8df74ba41db92db1ded1a7e01b92e90cce20c43108625079a0e840d4869f2482491c69185b51a391a7e06283b70d3e118c96c469f874200dc9749241035216ca333c03725d2189431086230df620c41e6866704960aa2333c5bd074200dc974924103521894333889117c2071c045803903461a7c14589971d523a44977818b1ce9265e1db8997248e16d4594469f8c4a0e8404581a3038e00dc97481a91d463bdc745818b076e03d434f92d307362aaa333c03d00d2199c3b886d7059e4c041448ef697c300dc97483a1035202c444881c717c23a1c76a8e9f1cb648d476783790d3d2f861258036962319ec05548919dbe091c78e4827876e0de458846fb818a02dc98585bd074200dc9749241035220c405586fb0cf61e04369930117c11bee05585b30cf61e0436993011dee0a2476a44e983ce3aca1cfc2e1050100de7408037038a0e7c1d084e91de23ca475a88271e060de493288271e06079c1d08eb500fa06a406280b7015619f433f87830ee21b0c38a827b0b323cec2228f3507a60f742b886fb1e5d209e1d08eb500fa06a406280c3016e0a1401981df088a3cec2318eb30ae23cd2274ce81006e07140d486250c4211a427483cd104e3a4c03e80ab0cfe1dc438a8ed711223ae47738eeb1dc618c477c4891980a188431281c5079a030c05b81df03c22244142920d0c623aec77e8ef9876e139c6824c0588d206a403e80ab0cfe1dc435c86210c4a07141e68eb3046a15c41938f210c623be46028ec709ce096277cc631180a0edc77c8258980b01f42348d05180a3be62738f0a9d2718843128037038a0f3423483a10352030c05b8ea11d523a747528ea30c620edc142889f03be3012413c6210c4a00dc0e284e9079a11a41d081a900fe209c7508ea91d3a) (q (ReplayFast.packedGroup 6 0x176c22c841302da15d421d8f291dce06dc2b880ab1be237ac33d867f0b4e1e043b887250e2a120428081ec887705b422c807d036a10ec055443d980a112477092c91cb910ee33f87710e2a19f43c187230cf61e043928663254e104c22c816b00fa48ac75b82cd0ae210ec7788eb90b4a47ea0f6c3ff080a0f4c1ed843c82db104c22c816b00fa178c2ed816d1e523b9c0db85750ae202ac6f88deb0cf619fc2d387810ee21c9438a84810a0210120b6c41308b211cc160807d036a11c4055867b0cfa1e043c186630d3a1b24258816d03d9394e018844282db03040b58167006e18942f385db02da054c0a6834702ae01ac0d0803d1ca507b603e81b501561a043af873f0cfa1e0c34e80c7017605ac0b38ec303da0a1425e81df248a3a22364c67f0ee21c5405d841308b248a2220c4b31ddd05b60da80c7017601f401780ed01f20a140bc817706f23a4a0b5c0370d9211040b580cb01aa035c06680d91d823af472c82b7075e020c76483c308da48c20b5c16b02da20c4985416d82d61b2401b816d0a32059c0338625056a4c2c91083b3068245f40758163262a020c3d681a302de1e820b5d30b02d24c2c0b586c9006e05b428e81670c4a179c2ed9313056e03ac1d783b3078647241a580c9028a020c7628e670346062c3d05313a2fa1462985c16b08823c82793c0ab24a204da0b5c6c9006e05b428e84b1088201f40b593131062119c7938ec1082a06ac985531382d605b422086c900fa119c90a87150ee219fc05581ab02d23b02985c0ab0cf619fc3c087710cc61c5494ad22b07fd05ae128816aa4cb059c0d5924f1d8245fe1a083b2999715a48bf416b82da1104364807d006e119c66592150e2a1dc433f80ab035605ac7638ec124bf0adc932416b82da119c03e86c9242a1c543b8867f015605ac0b881ab0e221e0433781670c4a10bc989930d011600e4048843303462a4a90ac467006e1474258921507a60f6c91a82cd0c8a101291ac089088948c68e480c8a42b119c01b851d09620ffc20384150ae23bba665c16d08ce1b2401b851d096201f42098ccb246248542b880ab03563ae290ac16d0d9200dc28e84b10a32147c2098ccb2462119c2ed85e30aea01f490a8467198645fe202917f090148c6233867f0ee21c541ff840507a610f621e82cc9997104c0b684670bb6178c2ba86c9006e146428f851d096201f41ed83ff0e221c543c087710e4a19fc240847d0866332c90ac1710155332e2de8cc90b563b3a0b6c44102da3c840b48037018e110492f816d88821b24236816d1e4a05a401b80c708821b24236816d1e4a0ebc1e18f1882db1104364846f199605b441884e51e4505b6364846d0c42188c66585cf02da104c237845500fa059c2f185db0aea48542cc920d015605c4912cecf199216ac6625215806e3c2c1669224a41b19fc3b887150cf61e04392841307b63b5c1ff857109623b8c28985bf2615332e12884410d9205b423780c7006e332c9068f23075e0f0c78b520d8bb6178c2ba8441018e00dc2cc8cbd0ae24852665c4410d9205b42378455018e01f401b8171015619fc3b887150d7248d40f385711dae08ec9188f2282db11040b68ccb25d220c477b4ccb8d9211b4310862302da173c209846f08aa031c05d81670bc6176c2ba862f05020a1c21881711d9e15c46658ee29d9f330c65f443180fa10c478586718b7e16ca317c0671de63b842b8929482db11040b692e91d9e3bda0b6c4410d9211bc22a80c7017601f401b85e30bb615d4317931b0ce205b49648ee1241a492c32b416d82da06ac72c4671889219c298dcefd059a3c8c1408cc3075e0b9465f4671992e32742d88c948c5f11043648455018e01f401b817102de19c4317816d25923bdc1d783c31de905b6364846f08aa05b472f46718d9211bc22a816d1df918be01c83db0892024433986710ee21e0c38a872724c1110631780d508823b1298cc32b0b322fea984c46d1e65110631780d5019a396404180d71d7a4c341bc80cb006e4c2498a844126254c5603282b501914c26364846f26114c4e2f185db0aea3b1c75c8599259d4b6e79b859925b54c3675d92c91cb139ae73592c91dfd4c2631780d90d9211b42728f36a5b7178c2ed92db1dd918be36492f30c5d3cb620a840f1e594bb620c847c8c5f48b43174e5b9d2e3c7c775462fa5da396c03e81b5015619fc3b887150cfa1e0c1bc86c9006e1394984851d096219141ff869d00fa0044317530980fa06d405584e5261219ec3c087250d9211b479b841304a23c2c2df84ef08fd4c2e28f8480a613396c03e81b509ca3bac983c2cd09d1498620983ff24c211f272dc6c91cb64bce04492ef88de110272dd22d036a1b2403e80ab0cf619fc3c087710e4a1c5472d92e91dfa3bec942d2e907b64a1423682511dfe3bcc2df8413090249841ff5285806e1474258928507fd396e36492931cb64bb62728f30a547021c33d87810da6198c78492a3050e0a0c0f7875d1db14a8e16583b71d89396e03e81b5015619fc3b886b90cf61e0433184311dd60b3411b800500d110c603e80ab0cfe1dc438a803707b610c476680c70a3a12c472d83fe9d9b021c33d87810cc60a140f78ecd007a01b472dc4151ddd10c61ed8087015619fc3b88715006e15c420384b10a3a031c14281df1d6505b6043807d0156) (ReplayFast.packedGroup 6 0x9bc0b592eb000510c6239809d02d61884311843125d220c42e78c051cc606d42208ef708de16fc79185991be5398e0b5809d08624ba4418847f88e6188431185cf180a104c03e80ab0cf61e0439285bf090213cc23f4c05a5d6329c6568b4b8b4e32a2317cf11097a3a3204dc187013510c62098473013a05ac2f185db0c42188c2e78575086206d447e85bf0c5e3c1a47ecdfb0ccf37cc329c5b11bd918be77186530ae24a72218c09d02d20274218807d0156176c2f1857508e6188431185cf0826199c3178ef11dce11bc1bc920d059a3b3a333c16b0c5e19d4773462f80fa4732218c09d018e02ec0b38473082618bc1408285050e00cc221843108e118be2ed85e30aea188431185cf0c5d194e01b80c707660c9c05d92671dc50276954809c82db4a9c79b409d813a0ad401b8c05013a0ad401b866702da0ecc193834100fa02ac33f87710d2a398a0b6c6670ca6027415a92e900ca05ac01b869f1db23c9407583a102da032234fd3091df63c8433a8f348ccf027415a92e900fa00dc47e83b3064e2d2c74980f50d3e199c8f6851c969723f404e8037056a0ecc193865325d205ac03e8e930d3e199c236846f1dfe2d2c79b4e9391fa027401b82b507660d0432992e902d601f474c8e8b07423a5c5a5c0ab0e2210ec33e469f80fa03d434f48fd8ca6027415a92e902d601f401b8b4b015619f43c187231e023bbc7498b29254e23f438886449697194c03e8f1501562d2c792846d1e512d2e33e87830e46194c04e92e902d601f45a58b2908da11bc3888f369e2b194c04e82b525d205ac03e8037015619f43c187231dde3c0677b8f2507421c447914eef80fa02ac0b586750d021d7c39f867d0f061c8c329809d056a4ba40b5807d006e3bfc31883a10a163bf41ed84f3086d194e04e82b5006e194c602c1b524c91b26267851c8ca7194c04e8037056a0ecc1a0832724423012329c653013a1b2476c8f2082db05b47914ed9a5d205ac9538efb06f2329c76ac5991e611b26329809d25d205ac03e84130d9202ac33e87830e463a4c77b871125b13a4e33f87710e2a19f43c187230d3a0274974816b00fa00dc594851d09624a9c1ff88fd00223b52594c16b00fa3c0c79787111e751b26329809d25d205ac03e80ab0cfa1e0c39186c91dee1c44791808916511b26340875f0e7e0274974816b0d91194e04e82b5006e194c1c883b32442499419383411809398e9738e94980b01f4055867f0ee21a549738e8e8e230f6c60246678cce3c0a329c6530e2206d479047118ca63c8404e92e900fa02ac340875f0e7e194c0b587111df60de465385991e6a11bc7984711a5d21b263188cad0a160de42938f008ca7027432981b50e21194e0b5807d0156194c33e87830e46398c794846f1e460f6c3644e63813a01f4055867d0f061a7433d87810cc6194c209816b1dde2d2e9748f0308de23f633f87710e2a19ec3c0872525d24a1477e4653813a194c388c24d1e25194e03e8653015519d61bc86311959194e340875f0e7e05ac31885238a46142a220c1b5036e3ca204ec037013a110432982b708ce3ccc1d0922c8ca71154239845926263b0a220c441013a0adc01b8f148a1b00dc15b83af07863afa220c09d006e0adc1d783c3088206ac75f4441813a0adc01b83af07863b9401b809d056e0ecc193807d0ae20b9e32980aa82db021c7318904813b02740b68f251dce05ac2f185db1e4215d42b88deb1be2169c2e58dec82db4aa40b6809d05ce06d403e8037015619fc3b88715242a19ec3c086a30cc6146428f8ec503aa1d740c3818b1db22d2c73342e782d6178c2ed80bb018e11b423793091dda3cdc2ba85711bd632946f88599072a169c9498cff1bda0b94140416d813a05ac01b816d05ce3bc4776863101d632b4488891501920de497b42e782da0b9a1cfc18b17c10b9e0b580370bc6176c2ba8e930ae223f46f58ca51be20de431885a71e060b9c6f6416d873e06d403e80ab0d021d7c39f816b0bc6176c2ba816d087b3bc4220850c82db06d403e80ab0cfe1dc435c80c7017605ac2b88ca51be20de41cd86311e0647fc11d409d88ba0274773816d02d600dc21e851d0a3212c428f8f210bc6176c20981ed0ae215d43888df11bd61e042d38725090110f60b5807d08de3c84791857107b63b5c364871308771e0c391409d88ba05b423980370c42027429f85188873021c15980c883db104c0f6409d836a05b40b5807d08de02ac33d867d0cfe1e043c187710e4a1c8c38a809d1dd23bac1ed843d24c1027603e81b5015619f43c187230d8619ec3c0866f08de031c05d816b0cea104c798809d087210dc2cc8007087519d603e81b5015619f43c187230d8619ec3c0866308de05ac33a8f31013a48ac21b4eef86f2000e0bc800300d519d603e81b5239905b60b686751e413b0e22d8f348ceb19d40b6816b006e3a4e2f185db1e6a15d43188df1195a37dc48885a506f237ec77d82e785660b9a036c0ab0cf61e04331806d000a3aca173c08705020b9c064467582da19d479046c9980a10dc77b84492592399233ac16d073d1436318850c873f031c05d816b0bc6176c79a85750c6232b46fb8df106f2169477d839f1bf510ee77d92c90502399c1438092813b02d405d807d088e11247958e672592016477d8675013905b60b5807d0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x133a0f6d22d00063a84757847f0ae20f6c14a84071d3e1c640f087410d7a08da0b5c5db0bc615d41d08003006e05b40b58089088a00c41e983dd075a3aac75a856b081e119c318840112821c543b8867f0156033421892771cad05ae2ed85e30aea0e840018099006e179c2f2816b03da4b1c32b834f09a60acc3918599059a3cec74b86310e7d07b62ed85e30aea000c01b8eb11d423ad423f80eb0c6215c404382b3127e03220b5d22d000605b41d08099006e179c2ed80d902d6021496381850cae0d3c07682b30e462d2c03f80ab0cfe1dc438a81ed097a490a0b5c0d9245a000c7508eaf0ae205aa32bc6250cad11fe0018cb6874309441d044719d164b4c75d43a1800611c46f680c70176026401b847f1d5a061401782851df6166479883a11e6537b606380bb0006026401b846d08de3ac479b81850b3200bc1428efe88ff176c2f1857508e2031c00180370bca11fc1d08eb11dda3cf42b892c70c623a64269873f897a373a23fc00302da031c05d8099006e179c2ed847f258e06141a7802f01da0a1421e80d5260a1c8e2ed85e30aea3c0c39f872288ff115406380bb000602647508eaf2562020496482851cae077c066924488e30944001847108fe05b46f6447f818e02ec001809908de3b5423f4ded81b2115406380bb006e148c9638185005e03b41428efb1dd23a5403f832b249910f622a8003013210f403f80ab0cfe1dc434a85991dd6329474b443d88aa031c05d843d1dc23a2c040832b0156494490f452380063ab2238c52304a20dee06380bb006e0614017828501da4b1c00180990bce176c1a7847108de0dec665c1b91d2e2ca62cc8e8a86f7000c04c8b290e7e15c41bd4ca5865604d2594c5db0bc615d406c8455018e02ec0b58eeb087a3a5c0f3807f165111c605d8037030a00c4239844308e12d2e001816d0bb6178c2ba8f031de23a6c03f857103ce2ca6195923f18bd1cfe2b88ee08e473b8474586310656317a291c0d908aa000c04c872325d24904958846f02da3ad405586310cf619fc34087810ee21d7c39287150e7e4aac29147238006104c06c845501323a842b88723256211bc388472380064b249358e568e23000c75085710bb6178c2ba80d908e611540b684711d6a18c44a080ab0cfe1dc438a92268caf02149008185004603ec32b80c88d3f12f409b465781c6069a286c06b07fe142e9058662837b000c01b8ea91dee02140de447f800600dc75681bd1df510f600180371d5e3bf40ded26f030905b60dc81bd1d364b1c75a416b8102195c76b40038006035406b8ebd02d6000c06a850c82d7000c06b80d51d7a094423f816b0006035c06680d902da10f473292771e46166477385e30bb615d479085711bd510f60b5847f06f232b465385e30bb615d421e447f8006035c9398003019a0354986416d9e1a3c9473583790cea329c79e85991e6e11bc0b6444181ae49ca218c0d901ae3c341338f1886770edc63741cb84b2072a001d2a9000502761db81ca800702740b4843102d6000c974833b08823c8434f8379194e4a9c76a4441867610c423f807d015619f43c1872302d611047928711254a3c8a220c33b08fe01f404e800325d202ac33f87710e2a19f43c187230d3a05ac01b8379194e32b40bc80110882142c33a85b116521be620384b10a39142e0b58379195a11b43188b28888332b465386210c46173c5a5433b80064ba477a8efb0882000c9748ef708fe02740b580370c4a188419d8259079a072a19dd2e900fa0c9c19d86f91d16147407a91ec8883000c97484311dfe3bdc23f807d01561a043af873f0cfa1e0c391816b08da11ac5948efd0c620f6c21b84f30a15000e23f807d015619ec33e87810f06198c34e800308823c8423f807d02d60de48f981788883000c2208f2091fb16f42484441800611fc03e80ab013a4a8c77d800388fe01f4055867f0ee21ae4001844106f2455477344418bb6178c2ba816b194e32b421ec5b11949000e2ed85e30aea11fc001816b00fa10f47738ef7010e15c46f58eb31be2077c2d38283050e16ca21ec16b08fe01f405586810ebe1cfc33f87710e2a110477088fd242a10f247ec0c71d9911060b585db0bc615d423f807d015619fc3b886b90cf61e04369800311fa021c22085bd0b660b4c143825905060c9c0ef82348883176c2f1857502d611025b0c425092123f65b08571194a0e6c6f844418ae211046f6447f836a06ac7604003813a05a404e8f09013a3c1c0da807d015619fc3b88715086205ac23f92e9000511fe7868ecf08da4852001cef30006105478744318862116422b8ec325e63cc2218c09d02d211fc21888fd1e424ba4239809d0c42188c2e7843102d63bec2df8379195123f623f8473013a188431185cf02d623f2602c5bf0c6237ea47ec5e30bb615d476c447f813a3c24218c473013a05ac2f185db0c42188c2e78431106215d476c88fd1dc615c4220d2871bd510c6239809d0c42188c2e78431082605ac01b8e6325d2301423f84410a3a14642df8ed90962147c665447f9cc64ba40b5809d08fd398e239809d0c42188c2e7816b00fa178c2ed85751cc602ac0da8ed91e0d398e2098e629db316fc47e4ecf8bb6178c2ba8f071dc63c44749c6310ae237c2731c67b0f02198c037400380fa0274055867d0f061a7433d87810cc6) (ReplayFast.packedGroup 6 0xc7268e3d1c66010c22480d3056b4a6404942598bb6179436441ed94d60e5c542416b800638fc98c8e3681db10cc5f9406d80da03b465b413985b20322076c2690006178c2ed8e3f1c8e392c1bc85990aea4b3c724406d800639041328ef4806f09a4723400b84ea003c0f381791dd6139c7784003806e002c0b5806d057a0ebc1d983b5064e0d040018139249e03b423786568007002c0368037057a0ecc1a092e9000506163af868c800705ac00180992496166493840ed810a00dc0c280ed2402061c963816b03da4b4c0dd8eca83db3a140d88e9a82d7002c036883102d60ad4036825903d90ad6005803701aa036492f844082d7002c0018099006e01b497482bd075e0ecc1da832706820ad48d2816b010a48040c2818701da166423842b5801601b401b82bd07660cd41d786250c4207b41e88259810a00dc0c280ed2402061c005928d057a0ecc1a08327075e0ed497480650cae11c405a845500fe48140558e73007647f20f6c00b00da00dc15e83b3066a000c75341bda5ca4bf41e1834a82d703540018e9c80db01b409cc169001501b60058003006e179c2ed82b7075e0ecc1e185b70695002e001803700163aa40428185006201b42218f2280db000c005864d00da06b4760406d8272002c001864d1d52021401b818501f639f42208af10cc61e04348867b010203b4055813708aa1184258851d1e51002e09c800302d6022400592e900da4bbc0b6406d8112000c01b806d03da3ab2036c089006e06f403681ed9ca60612036c003006e3a94741924101ae119c055867b0cfe1a0c3c087710e821c9438a876100da48d41e983dd1d56103c1ff84b1097a147475a41bd80064b1c752924101ae119c055867b0cfe1a0c3c087710e82198c39287150ec201b491a83dd132e3aaa036c00308ce3a9406b86210c4611ac2378eb10b9e3ad42dd8c04801705ac001803700160294054816d08de147491a82d709620f4c1ee92c71d563ab4796803f0a19002e09c800300163c247568ee901ae4b1c218400b827205ac04480370bce176c2f2800b258e06141a78031088a0dec235846f1d323bb479e84d3065618c425e8c3c8017000c7528ea10ad6119c06b81bd246a0f74755840f00da4a740058236837b000c235846f0e223ac20b5c003013205ac974847f258e332c0b592e908fe021401b818501f604e422092c70006026416680670c4a18840de8e7f1dfa00ec03f91fd015616d41e685ad076e057c4eb41bd82d64ba423f8085006e061407d8139088202040de8463015506f6001809925d219ec3c086630b3206f20b5c16b0a464b1c34b813902d6148c22092c71cb604e40b58523258e179c2ed834f03da118c9668081010a00dc0c280ed08824b1c055867b0cfe1e043b886630d2a0ad412c931100d1096604080ab0cfe1dc435c867b0f021b4c33782870006026416791d10b4a09647598239086600140f0832b01263a1c14d8e54856b3a346528ee282d704e40018099056a4ba423f92c70882332c23f8085006e061407d922d065a05ac77e8e7f00fe00ec055867b0f02198c322806a82d700dc96385db0bca1b2404080ab0cf61e0433180030132021401b818501f611b42cc816a887b0edc0e9432d88fe021401b818501da4b1c916800301320cb404080ab0cfe1dc434a8b290b321a7c781432d9dfa3a5c79d807f097a3c9a166cf0b0b323bca15ac13900061cfc96382b502da0b5c1bd8dec856b04e439f8085006e0614076802f0bb64b1c22085e5087a1b2409c873f010a4b1c2208037030a00bc076843d245a0b34055867f0ee21a5419681390e7e4b1c1668085006e061407685e70bb60d3c220922d056a18bc96682870e450b362f285db09a6178c2ba80811d2e3cec16684bd11d11c8e2ed85e30aea47442d9857119860e4c173462f9e164bfc746862f010204f215ac73f010a4b1c2208037030a00bc076843d245a0ad4391807f260d10f6063828508791cfe91680031d5e3a8439f81af1d391cfe2b8808100063a9406b8eb303c24b5474f4697837206bc74244319e3e3a521d0c1b91e3d0b5e00180370bb61794364816c856b0f6c22f8081010a00dc0c280ed258e02ac33d867d0cfe1e043c187710cc6191c34a86b9056a0b5c196ce89065a04da16bc085006e061407d80ed258e079c00a803b1cde0cac8ea42b5810a00dc0c280fb037b2bc473c416b886239e477f803b1d2104e60018099006e04e4754864d010a0614961803102d601fc2cc8f23088a3c8422a846b08de10c47928f29082606ec95e416b827206f41598ef6827300dc1d0813925d20ad432b92a708fd04e61d08003006e05ac09c8089088a3ab40188184827305ac1d08003013200dc2f385db0a4602149639201030a195c1a7818701da03ec15982d70a3a12c434b85991dd63a5c73f832b007604e434887810d0e044234bd2c71dfa3a2c0dc81ec85af0acc0428037030a03b49638003013205b40f68efb1e6a3bac74b81e70c620cac5ff813504e21a5c587875f05ae1aec63385a5047507b60428037030a03b496380030132020423185991dc23a2c19581350d2e1d7c34080ab01aa3aea0b5c3a1000600dc0b5851d096207b40448445006600c41e983ad1d4215ac23384070e321d0435e92d70006478475141ed874200dc0b5851d0962176c2f281ed258e)) (q (ReplayFast.packedGroup 6 0x4b0407d8e33055a0eb41458b25038613847284037800600dc126824f1c8903b60018e44806f000c076803680db01b40e540ed80164b1c2f385db069e03b413286250c420f2c00592c70bce176c1a78f1703964b1c0b3809900db10cc747806d06563b92036c06d180503b60b38099258e02140018e3f1c9638ec71b8081035e0cac23185991c824b3414a92c905660a141438e3d1c6600bc0678043056a0eb421981c3188e18c4728400b8006002c0768e3904a63a9a076c0ed258a002a076c6210c4a03b41e6800b25d205647858ec71dfa0edc1bc8c7d18ee169c2d88c790b0231d20acc00b01da188431283cd04ae4ba40018e4102d6390a076c00b00060564005800301da002c12792e9000639042cc83790df505661278e4681db093c725400b80163a9c001826b1c71026e02991768017002c001922280db03b41ca8c32801701b40da807d0c4a179c2ed8621079a002c05b80c301363bac7858ec7076e036c1228f3b038e0d3c74b8b7906562fbc60983790b6a169c77e8e77248d026e005806d0136071c2f385db069e188431283cd0659026e310862500da0f3400181591c8605e4788400b8c42189403683cd036a01f4001800b1c963c2c76383b701b6077c04382451e7609d413d851901361aa43af86810db202ac448930084f7115416642759e163b1c06d807d0c4a39a40d182750316031c5558aa70a3216d428f92b6848b3b1c0da807d08d218c40558d0518fa19ec0b787810d4607642948f3883bf3c2c76383b70006392c03086210c4a0f3431182bf1dfa148c1bc808301c231dc63e856b0192169c23685cf18f1002e310862500da0f3400581df02b2091413d8ebf0006496a196c4e5039509ee04381b500fa000c1db80db04f638fc324832d0a32480c04d432d8bc6176c310862308da173c7768575088909ee06d83b7010e06d403e8463015619ec3c086a304f60b3404d8518859b021c0638281050e474213dc1b500fa036c23180ab0cfe1dc438a83b7000609ec28e84b124f6392213dc0870006031c2368281050e492204dc51f01c2013404d81d8848b06d403e8625034609d406385190a3a147c25882451d7216b472c80d1015619fc3b8871524f63b12122c1b500fa0edc06d827b1cba062c122427b836a01f4122818b08c602ac33f8e670ee20f6c2b88715080d0566310862500da0f3413d82cd02b211fc765415981c2013403086210c4a0f342f385db076e13941cf809d1a0234141a785a70b6205646818cff0afe01da166c0031c76145c72883b70c62341213dc6210c4a0f340d1827b059a18940d1827b0c420f342f385db1d96139c5f0839f039639c41a7804f02b603e41a9812c859b0edc0bc8e6d0316139454f427b800638ec1968e5083bf188431283cd036a01f40018e431dc63af493181791e2209ec16685190a7e077c784857124fe4a0c11b41df810e077c0f0828305363b42166cebd010e031c23682851e1a3c240ef80dd248909ee0da807d1cc2033c055867f0ee21c5413a80c724f909d604386250c46483c14041798bce176c2738631073e072c1a781591431002e310862500da0f340da807d0bc6176c31182bf059a002c13a80610676020c07080c908da173c2ba847106f21104218867d0f061a74361827b001e13940bc427b8b3209ea238cebb1dfe0edc222c5bf24a50cee03686210c4a0f3416681a306760de431182ad09ca11c2220d2db1e650cee75d8e5f076e062c22284ed153d09d60018e4102d7143471d400b80da188431283cd02d6002c220833b04ea16e477842cd859a4bac37d416b8c42189403683cd001605aa2b5cc6f18fa188479d84ff0a7631c2291cefd1e1618943118e808a1b0de41db8c7718de10cc6364445836a01f47798e5f1d76062c06883b7048b07645538a9f0d5210d44a6400b8c42189403683cd036a01f419d8441048a0de4286844509ce3b2c1db80db18ee10d4055867d0f061a74361800b05123b7c12f8f1c8a1b3c4423fc4e7088b09ac1cf42458116188431283cd08e606d403e8ef31d763c0c12280db013a118405583270cfe1dc435c92ae8883189431182ad034611041bc844508e2139c76588271cd911c66378b17076e0a2c72c44459d7a3984788818b09ce2a2a220cef31cbe3aec781818b076e139c54f433b800639047218e3b0a2e0de419d443188ae48421cfc6250bce176c31083470792072a13ac1b500fa05ac1bc81e7073e19f43c186c304ea0a1c16b439f873e3c347648f3d01b64c0a1cfc4570156037c94042d7809a038491e416b8c4214f47798ebb1e063bfc1db84e70a5633ea036c06d016e030c05880c5035205ac7578081196e0a54964828108c63a7c72b828700860b5c15a80cf1d390b5e0018e39089a11247558eb1084e0b84248416b85ae05ac0018e4b04ca3c5a0b5c6250bce176c1cf834f02d60a5496481a304d201f40018e3f1c6e38ec71e8e330656118c021818b019e29f4950843314e905ae2f385db073e0d3c0b5439f80da071c13480030c4a145c7288e3b0cea390496481a3065b0e7c71940ed97f603b45fa42d7800600da0b5c269000639041bc816a80db4b2c001803700da021c1598285004a0a549648281050e01f40da8269245a000c72582d7065a0dee075833588da0322196c5db0bc615d40018e3f1c92145c7498e5085af) (ReplayFast.packedGroup 6 0x395602481109ca7021c15d80c89ca3017c01a4e4f8aa2182c2f74e4d83c60a2413b4e4b837e04040a9413b835a495c09d4e4985fe0e3418f470583820aec1d443578c0e0d5c30f42ed85da1c12330c39b0cc1391e1e8873f0a7d39162a1855a9c870b741e84e41843a0c721b3c12506ce0c7a71fc6390c5938f607d817c9c7718e41b9861e9c7314fc29d83d10e7e0f2a71bc6350c5938d633f876291ff195418744eb8a0613aa466c8ff11990e061ca838091ff13bc47f4e3384560c8a6f6c49f0959332e1f884ae998718fc29b4cb78c7618b2243c63b090e14fa652c2f3072e0cc263ec49f095531e61c2862c98eb0bfc1904c6f870a0c7a609c6f305da0602602c63d05d60f425f7c7750c2d2f8609384ac96f3153c2a6803496974b441dd4b2982520c8a148c2c505212c46112831c95e30bd41c14a8583de09fa4e0c08100fe25024cbc2dd079125363bb8616928315142cd48e985764aea472c08108c619ba448c0e510a3016490d4831a4024232413c193011d1e26200850b00d51e16207841522091e0e0df810102f91cde047873703a91e060ab814a8ef30edc0d7827a8ee305940a546d38512078c369476f80b248f23b5c5550bdd1da61c6831c8ec30d7c1d4475f893e12a2151c2a324790de698783788eb707843ae91e904691d5617f831c8ea7116c337474d80aa48f23a5c15702591d160e3814a8b9b005c90d45c78b9a171c3164743818e123a3a0c0e300ae0a8491e473f856e07241bd473d8a6211f239dc3d507fd1ce607c81528e6f478c35247319dba0752397c03900d11c8e17a837c8e431144048471f831e044238ac30f0dbe1c0c1dc47118a620752387d1ef047517262e485c30c591c2605980b1075d1c1e01983f6821f473c08746ff8cde481a37ec1850ad504f6193813c8df715b403546eb830e0442373c57f0db90aae1ec8558854f0aac31582a68da746ec13b46d1805e040c18f82308d9b0ed41d446c9811e15bc33946c78356062401d827a8d87015405046bd81ca124235cc67502210f7e1f083df0bdd1ad603491eb09cd1ace37486dc8d530344021828f0d511abe0a6834d8c1a0d1a1a2c3450bc20d32356c1b723f11aa603d925c8d4317e495a469d835a48ca34dc0d925d91a5e27d88e48d2b01ec73a4691835a04da346c1ad10a11a2e22c8eb68a2f000c28b417580fa05d2049c07b012509de03f827682ef01f40bb408f80f6023a21bc081086d024603d809084f301fc13c46898ef21dba341c7790dd51a063bc874a8cff1e1436645238ee2148a33ec7710e6d19ee3b886ae8ceb1dc4345466f8f022c421cec7810739195e38487068cab1c2437346518e8a1d0a327c7450e7519363a287208c971da43ad46498ed21d52323c7690e3d19163b4874c8aff1e242bf46438f121d4a317c6ff0e5d176637f870e8b771d04359449d8ebe12722dcc75f0e7116de3af86a88a1b1e0c28645ad8f061ab22bfc76b0bb113e639e84f8893b1cc424e40158caa00522b5c64f0029148e32580148a1b191c00a439d8c86005213dc0d504f50de61bc81b50739139e07a921889c327045bc447f8c0a187a13ec08704f9028604180a088870224221424380ca090a142c087050909fe043827e8503021c1404471810e45ba141c0870505052e031814a82a3018c0a8415380c6054a03bc06100ed027e041809e829f018c0a7414d80c605320bfc08502fd05f6042817c830702140c14037885e00da0b6c1b502d911160ab92f4888301948a7443580063942218c0031c9d0f3e0018e4c878f000c725439f800639221a7c0031c850d260018e3a8677000c71b432d800638d2166c0031c650ad60018e38852b000c723427b9cf601a213ac03b01ae2bc433287830d120442132c2930dc6097e3b486d084a7015490d424d81ae2bc2122c387055107d607c81050955077e06d83b70595072e02680e1243506f6041927882f31b1c35040ab8e821bf204ec3cf0c520f1a01bc00b0bce176c01b92c7037901b62d58dea806f09a40768265006e002c15b83c3075e07240018517252e284a01bc03700160adc1e183af03924bec927808100da0a5496491d9050e09940018e391c76145c71e8e3301ea010c0c580cf011e05dc33780998f021a6a036c26500061664720403780164bec00182651c6d002e04e8f17013a3c4c0058037013a03b404081670bce176c96383490132188431283c9039610d403692e9049202ac7828ebf0372036c1db923923a102ae04080aa80db002c0b385e70bb64b1c04e83490132188401b8625079201b20b5c07b01a20a3c021808e813b002c01b809d0006392c1298eeb04be3b6c0f08f23258e3a5c19582350d6a1e0436985e70bb60d3c78581670132189431083cd1d8e036c1db8bef059609c414392cd1df90276135809c82b3005432886bc81574b1c7428e8d1d0e06bc06d83b723a20a1c14492cd1d150276040816701324b1c04280030c4a179c2ed86211c8e390c71b81b9079a4a7c71d80ab076e4b340fa8287069e474421a809c8157020496380031c864a7c71b8e3b03720edc0ac8e3501de05ac0e18e5108c202ac33d867f0f021dc4351869503b604d409b832709fa072a0b5c003258e38dc0409201030e074c35386a90ee21d7c34a8681026e02ac258845508c2147472841598006390472186250c46))) (q (q (ReplayFast.packedGroup 6 0x35c0319065017e02f40d6868d0fa63c7c193836f1e430ea489b427b80ca43a48a285cb2212035c0319065017e02f430c877b0efa191c328841f0a6600fc0d6868d09ea3c7c193827b0d9a44da78ec6091dc13c6636f831490433bc420480c1015e2084247903090433c2c7788409004e005c2078ed7205a0fdc03290210aae159480e803d03c22084143820d0b5a1994133902501ae01a2410c0af002e48f47e38821051e099c812482189e62082785cef1081203040578f191de2102406080af082a3c2a78cc48f22593c568918f11881e4472787c4091dad3c2e24791228b9b02bc2e6418f9e1641cc0c78fda9e17064c0c48fd09de33c2c20c841d1de211dc23d84092282009c00b88d31e1b16241fb413b865604ea785cef100c23c2c2988f6e9e173bc40308fb69e130784759459d804e005c2ce83f69e0f0e548e04e6f836639ba782c0bd00460eb2780c0bf017a3c02778c4111db23bc2780c3bf07613bfe36f830e9df7150c2ac4927924e18623c4c2050ab9158e2b183f68d731ae404840139dea3e7a002c013000a1e2277bc38705ca0f42475c59111d53bd6209841922353bce2d0862c9de301847df841322913bbe3e1847b0f9d1c5617987149ddb01940308411083a3e1a775c9050ab13ba603085711f6d3b9e2b891449db73b6476d4ee180c6396276dcedb06e2019477090ef00c641b476d80bf017a3b9c1b087a706560ec489f4ee19dc23b6c77483751dc6018c83384150b2a1eca774cedb06e23b8425c8edb1dce0d8405e806521d602fc3d3832b076244e2773c3751db53b8e03180611f7e3d9425c8fb89dc3018c2658edb06ea1eea76dc0611db23e9c76c8eda9dbf018c26580c1015e12548a5906b228e105425c88a69db7018c265912f224e415c20a84b90b2a229a76cc0c1017a146276bc0c1015e123a76ac571224d3b4627687be8f1f195c3c74ecf8cd21c5c20992949d9b4a7411b41b5836606d48d34ecb87aa10341ff4ad195a2135c5724ec983c208da37dc6fb0e513b1e02680e100ed3b1600f8027005a00cc761d15709593b0615e917e9d7f0f7491a4ebd81a24a6a75dc1bb0e013ae60cd8e3c9d6f2d2c30c4eb58a6e397c8b14eb1871e3abe96f81a29d57009c00b848707ed3aa6031806102bd3a9e3ba91690ab13a962fa86129d3f127c74ec60d0bdd3a6e31f918a9d3312ac74bc4af09420fda74ac60706c2187a749c5450ab1133630684cc9d230fa42ac474d8c56068c3a681a09d1f18342644e8d860604641914e899f06435c20790d89d0b43442cc90da91ff23fc3a84e838106021c2d0822b055d39fe10e82a69cfb087419244c18dc2130273dc28f1fcd39e62ef861e8ffb139448f87f38ffa13bc3f94e7780ea058a493c7750dbe060248fc4f709e2230a48cc49924d1241632286e291430dbc1b2812c90d3020c04281a490af182426747b989e61ee2400c7750dbe318a3f4c271010e21a43f4818b031e405a3f4c8690106021c7e081891fad1f962a282710866166a272c38910e50dce3f480b9016e3a0c27287e5076600a405b814b02a60dcc73f88110106021473d907e86e70dcc40088108fd31f942728e830fd200a405b814b02a602e41d4885710020dd4408485790ae223e40884f1121d216e0b7907e90af02ec05b847f0c6e18d428c888f10b605bc42b488f8112021c042907b2112422c84690710a52166448c4857922a24242d389049003055c400484f86ea11fa3f2c7e910ae3a0c278884f0fc921a60418087010a3f3483781932019214e4478869072a214a447c3930736228242bc9150736215a419c5450ab52006041808510662002272c0b70052054c2728c7c8cbf17e432f4861a056063c7ff48339cf240640c78fd890631ccc3c648019cfa41c232fc3310c2e197c3bf47e1a0ea064c7ea44e5816e02e41d9810b0fd204bc40084e510ae20c41c28e89107d13967418833100200a405b814b02ae3a0c3f4812f09e2042c27287ef070a1f84742884f87362052272c089010a0e4c83f84e5222520064008e83005202dc0a5815702161fa409783cb1062049441984f10fc21fbc1c98e84906713c43f24831805202dc0a581571d06215c41987fc900320c440048339cee2232400c029016e052c0ab8e831066213c400863b10b7205440685a71011213e73b884f0c7a18fc48f89270b4e2462427c88f0c76228444c85a7112520ce42d863b10d221942d38860906300a405b814b024a147c05b8e830fd202ec7468833107e1f840b7884f0a320e6c27f88309d1b042c3f4812f09da215c744ce8507362452741c029016e3a0c0a54e878712068a742c5f905f60c44359833090e7020c04281a28fd300a405b814b10e61fa4741d1a302a51a26344878c9c870e1c7214e8187e21d7a439c4f110e539fe30286390c3d39f680781931f9d39e60c4818b1f8539de0418e791cee39ee7f8818b214139e6042907f1cef0e4c1cb888683f7051472c41f983f207ec2f74e7584e60e3c90d4e738a3602c42494e7183c20e72231c46324f539be07a8f269cdb034406d8f4084170784105429781c60a5c91e4e6b838205f2734d1571c9d399e02880768f0f1e1c3b94e658a8a45b2731c55d1cc345ac30a4e5f80c6132a72ec65d0ef5396e5a591589cb3127c26746d38b321b4a72bc0390892024235cc6b90ce5) (ReplayFast.packedGroup 6 0x49d41a747938c5214ea3b0c409018202bc24a88e30b7a136c47588ec8eb718fc29d471d8a523dc2203c0a909f6397c031806104ce101c7cf8f5b1f4a058c194440789f6397c03180610e3a449482884b7080d1c7627d8e5f00c6018420a9055097a101e0b187ba84f7101c13d84150d6b104c896427ba24a083e20e912283d713ec72f806300c23dcc7dd8f630a5612f4471413b84ce447a054c13b03d602a429f81eb0276083c13d8415081e01940318f312166447c83090e501aa06b43468f1f064e3c048994563840a0c5429ac9050ab909ee054827b0006102420fc0c1015e3b9a13dc415081e104c0018409004e005c2b19142841f07ac09d80a90a7e04ec29a90b501aa449413d820f228200fc034806320ca42d40d680d500ca43a405f80bd0cd216dc0ed83b504ce442434683b7064e3c82107c0630a6a419409d90b500ca43a4892847307ca098420f90cd0e3a45a436f820e8a6b04ec204841b0a6a3ba488d459d818202bc2ce84908a6b04ec20d81eb074214d435a41fb8c1a07ea35ac00300ca018c858905f21c61a3419585c9064e3c0489845358b123aaa1d0c0af08120304248425980721ad2054c0a9074209643ad853504ce442a3adc267220e107488443a1882610541d085351e5244b21d0d12f04ce443a054c63b0812030405780650152104c20a83a108ea12448a544758c7e02fc05e80630a6a42dc834868d064e0cac1d8913a874343bc29a90ec8153019412c80a921d614d47764259a24a449c20e8535224502a6054825901ae0e8413090cc874310741d086370c7e02fc05e847507621d6c37c835f0fa51d6e1af87d68153096406b86370c7e02fc05e80a90ec242d420e875b064e0cac1d884748ec3078406b868d0f261a743cd879d17d245848d5425980c64194833841d0a6a418a054c0d70c7618fc054845d0ec21e6412c47618c7e02fc05e88211e3e1d82410c063207d1e6606b863f017e02f41db876188ea0ec4193875a88eb44d429a913884b322542d7889c827707ac031806104b2101c09d8eed1f6a3d7c1308f7b03c214fc31f863b0c6e099c7b78f9301ba20843b083b70f2611d444a476180c202fc05e87611f5504ee203806102763eec22c82611efe14fc03280611f1607840318f63017e02f431f863b04ce3dcc7cc81ad01ba1e4c7d783b1064e08d491d929b0b7e1e623c9c1ad06560edc11a879323b504ee2038061017e02f4032806308223e247b084b90a7e18fc31b82671ee23e5c4108f2f02763c3444d4f2f817e02f4030889d1e1b0edc1af83b11f5904ee06d85f317d21dcc8af863308ce0edc3c9813a90431ebc3eb87d3076e1be63c38be88ac7158c316440780c23e7c7d284111f450966032806300c209647cf8f831eb63e940b183291e3a15c43e5425983d6208413d86f9015e102406084910a6a096403084071dd23cb47a2840d1e85101e37c80af08120304248806500c2009c00b84071f0e10347868f84880f1be405784090182124479884068dab0b3c2d686d49dd302bc7974e6d851e16ca203c0610b96101c73685711f6139b6030840d1dd23e4a203c0610b96101c7c8840d1f25101e045807b00c601847368ee91f623d747b684b9035a119c79385330022101a774c061011639b4031840d008a3d7c7b781ad1dd21cdc14782611ef53ba605e8061030e062c7b4817f09511be605784090182124429a8259017a019403180611f6e3d8c7c58f73035a3cb47a3807b019e3cc47d983d51dd2119c94d928f0df13cc605784091e5f03042488027002e3c32796c0af002e39d41398f2b8b3e18b212cc0c1017a018c12c47c380c21f0c1a74ee18bf23b7e945919a90b30a2c1478f7690830a347c648218812030405780611f7e3ee42088fbd0a7618ec24847c3818201940308027246a1df601b83c686330c6431641eb8efa09ec20480c1017a07ac20984151042245c78e851b0b023b7a0f5c77d04f6030405e806500c207ac7df8f8b0ae2245c78e851a8efb1df406080bd03d64524254849f0a291df613d877c83d709ec76d892103d613643e188e3024a3b8442089230c1a2fa442c8f258eea1b7c8cd477d8812009c00b877d07ed3bb603290e91dda439a791d0cd083a432a3bec5890af6246c48b832d8b56248a0f5c1eb00c23d341969031083a40ca196c06103d6018c1968409018202bc00b815f1e0a1df473a8ee68efb404480d819f0efa3f120f5c1eb082a31f481d8f0b818202f428e4ee78b9212423bec18b0f3d07ae63e8ea900c2018c7a483291ea107a60f581e90afd19462bf8772865312e43dd427b8812030405780610a3e3bc413d8329091e3d3a299c717251e462494d8009026d0ca628f827b1db63bc4791840900c23b5c7dd427b9e163bc4204827b082a3c9430c877d0ca214cc13080c1015e123c773420f83c200f406a868d00d20ca433186650622485c2d6820f1df608da773c0d500ca43b4867803d03c201a433192171dcd3ca6133910c9dcf01948768ee7046d3c9613d84151e163bc420480c1015e0194792849521da0984867803d03c2099c88680d700d2198c7739217046d3c9613d8ef11db6160449d84151043102406080af00ca15c424790ec84f7208476d827b1e47136c3e9811f09ea203a13dcf0b1de2102476d80c1015e451424a85cb221209ec85a806521d2)) (q (ReplayFast.packedGroup 6 0x1bae340855a8d9b170472e86188d9317b41a542d182a21ce40b241cf81ca027a002c0051d9906f639485bf253612040e781bd05a108ee0f3823a8d3b218484546018c0217dc2fe8e288d1f39142ad85451b4516b62ce8d670b4a35aa2cec5ab0b4e358a23ac03908e9161e0e18e3c8a2f154c01a45158c7a173a23ac0cd0d91041e08383ac87f70e3c1fcc63b1e550efe07c83330f010ca60e283b0846f16b435b405380a610a403b42358bea150c7538614831f194430a40a98ae208da001c0c1015e018c20480a9031e0ca400183bf082a104c834848f00c60194001818f01520ca41df8415208e1024030833b082641a4207906104ce41342c38fcb019a167401d810b07f241b48bd815f208209840c9877920861bac82d823506c2145a1fcc40900c60efc20a840f20c2018419d841320d2161c7e5810b09f6057c820853b032618a449043bf80c6018419d810b08123d8c208840d1ec23d742ce858704ce3cfc7ac83bf07f2397c7b284b30d1d0fe603180610676042c8bd815f1eaa09840c98f570f3e0a3c1c787a2877f31f43b084b30d3909360c983be82771adc11b4133835a036c79340038152042c7548515031e0fec20984150006019487686cd229614fc0c78413082a11d2001c0a90216018c030815f0e6202a41fd818f00c2042c031815f0f22103c20a83f9000604ec859878501aa06b44754003831e0fe41fe80a907f60184085806302be1e44204841500060ca403285870e3a3f7c84b80cd04ce427c1268663242e19bc09982388e3b3c14030810b00c6057c0cf879f032606247ea46eb80c2042c031815f017a008c1c4817d0f521e7c3df816f0fc11b3627d84bd1cbe1eea28ac409018202bc247851500c61a4676c84ca8a2b063c1fd8413082a030405e8691097a14548a546918d2202a21fdc18f07f602a425c87968d23042c347c06300c2057c3dd43fb8152063c085806300c2057c34783fb07f21f2c78e87ba8d1f0184054810b00c6057c3c88f7300ca3e2c194818f0d1e0c9c1958faf035a018407780c1017a099c7cc80db08063c9c2db84b1097a3b8c28d80bf017a147c36681da8d1f1e440d6806101de493406d82671f3114de08584ae865302a40858c7d00c2018c29b8f5b031e02a4085815d06523e922c3c59d018202bc00b848f092239d465b45378b0e035406b909b0812030405785370b96124229bc409031e104c78a8587019a3fdc054806320a603bc03290dd0076097486381e1015e009c00b83f7247a14dc2ab82870d1e16ec1064587815200ec03485870cc602a40c784150216018c030815d0f221a448539055087e06b4895869f88be19ba348c0610152042c031815d0f22198c91b818f0826429482981ad01de04dc1fc866e8cf706ec34f4587831e103c20a911e8a6f02bc00b86eb243508d614781e10d520efc1da86730cf648ec105823506160c9c1bb43bf851e023a13ac2c50779063e0c790a304ea099c84e42758152063c2c380bd004609d40c388e30152161c0c7889d04eb018c81f80ef04e9063e2c38063077e063c44d8537035a418c20e90648a6f161c05480d50076018c44a9063220e03bc12686630a6e48dc28f86910e3a451244ac5870152035401d88950a6d226e0c7858701aa02a401d80631cd62254133889b20a1225628f88949cd70efc1339122831f02a40c98187015e018c00b818f24363f222e6c1cd0595063e0c380a9032602bc0328017031e486c7f2418f835a02a40c380230b0e063c0c980d50b9a3c7c7358ffa831f061c0578017031d23ae917824c831f486c0c7489b835a14da28bc0bf017a0ea21dfc0bf017a018c47581ad035e414482c8517077e0eba28bc8eb035a018c0d89067015201841cf810b08123c3c8bd889b02be145c490c1a70f3d23ae20480c1015e123c2c380a901aa00ec475856f8ade1a9a475c51f0b0e02a406a80bd004607540c3889d11c705f40c7489b8152161c44e81930216102444d859d2002106c801489b80c63f24030839f22f640140af90031cbe226a44ec1870b99226e25b87ba8b0f02a42c38796912b14ac778479d83261e72410c07f03ce14323cec0cf01211e5e03080630216057c398cc7d0f75161e05480611f3e042c39885871f6e13643cb853e8e3f010438f479780c6018430e815f0fa5161e20480c1015e1244054810b00c2018c20480171f6e057c26c87d30b0e3a623cac5e909591cc603080631ebe3edc38ec4b70d3b135426c8edb1241145e31380c1015e3cb424844d389f6030405e806300c2009c01185e50bb60cec91a83ad09a612f428b88e08a6f1cc40344093851e024a203c77b0c310e860f0823484f709c48a841eb8bee185a054c0a909f6397c032806300c2101c1d0827b0d3a1e5c232871d1f323eec7b18f8b01be12f43ca82611d763dfc8ef81e1046a0c9c1958faf03d6208429b471d8f2e13ec72f8061082212cc29c871d11c51e5e03084fb1cbe018c7da8fb71ebe149c25b853911c51a7613d84fb1cbe018c3ce869d083a418c25b87bb06ea23b429c84db11c51a7627d8063228a419422d82611e4614e485a852b0f2e1a723cec4fb1cbe018c20a841320d21e748864821817e02f431f83b08f3b11940dd84bd0f2a035c3378f270cc647ca1d0cf0f0152101c27d87930182018401383a10b9248d43cdc00b0f33) (q (ReplayFast.packedGroup 6 0x2712507cfbd141e140c5005069943213f45065067872e0e545fe40fd81fa03fc2f7506585ea0bcc5fb480190022fa2831c063017a0ebc1a250618bea373a82fc37108e133e666f84d919f139de0a2835f1ced411e239853ea0873ce4257503f8bda12a2819ce4b02bd14d629a830ea06313bc6994b2f899e1d142644b2b965613bc5974d4b9a5e13bc6a5502d973e13bc5cd502b8a8a3a42812cdb3204313bc6fd4c678be617e46334bcd979e13bc5db4bb5976a13bc5e6501d851e11d280dcbd309de2eea80cc0e50edd3a5631b8e94942f285c27789faa02f02cc05883b09b5b37d42778daca01f08f41a548ab89de22aa806c3651809401631f85a318f1400627d833a9fff3f4418e4ffb872e0ee27f8c3e504693f961b084709fbf09cc29f4fdb816a14727ecc4f317613f162768fc49faf48f40d145d38ba6156a78ac6090bde145e2a885169b3313bc6cc47878be61e1a203c4070ab5253631e8f148f1b14144a6878c898313043b9452f858a454c29783bc9fab0f94257426585e609927e8c213044600d27e7c36f1809129625285511e613f2e2528e4e9b3f13bc6cf44078c8a101a338c0df0ce11b9e2fc86e69f93184c8b588329ae713bc6b94fb18a060cea704ce091f62383a7e3c167034138ee71d85df23413f162798b369f8713fc2808db89f830cec8cf8f0084cb08141324fbd89fe14044ff4fbb85da0c427dcc3df07ed3ede05a851a9f6b03142474fb3820a053a389d1e50e25069602c81a48bf717ec69e4fb18b4a382a3c7c1b10f1d1b1631383d08a47078c29186c525c13a961b7816484cb099418746518bea15243288ea49f5b0bcc2fc832e9f33000c3d94f978be617e42fa8c5e9f23153c10a85669f1b000c45184f3115d3e2e2378ebe9f13135c5ce4b718bf217dc5b84f85825212ba5e2cf8517a613f45e24f858a0213fc5de4baf9f0a2eba7c3d23d034d3e1627984ed17593dfe26b84db13b53dde4ef84d914013dc67b8913d0a6242ba7b8c5290a4e42aa7b7d0ad227614ac89f4f6d8a9e07f27b4c4f309da309a7b2c2c507713d8e2778ddc9ec3283c27789f09ebf047c0d345d78932175c8d984ac968f047c6654b39968e13bc59c4c3f987e13bc6144eff840a17cc77f4f5d87ba110a77fcbe911ff45b43ba85d51dfd174e2e988fe9bb7376c27984ed1b0d376e6ed84ef1b253d5e08f84ae97df2fbc7ab4f5b89e634ba5f7c4f517dd3d5e6c984f715d13d3e26b84db1a7d3d1e27984ed1b053d161cb85049bbf2f442778bb89b2f377c27784ed1b2d377e6ef84f31b1538166f384ed1c092ebe5d784ef178d3d0e67d84ed09e636327a0c2f323793cfe2798c3299f736642778de099cb3cfc67284ef19f53cfe27684f319c5375e6c784ef1bad3cf68ab84a89e7712a479cc3e51cc13cde8b586129e6b01741fb4f338216466a798c6090bdd3cbe08584ac9e133c2456584f315d93c2627b84f51b2d1e3e06d8f088a5b0e5c797852d0a420eec3c791aa9e5f0e5c8ac8ea10ee614948af91aa9e573cac27984f515852a867968ce509ee2a82796c4f309ea2a6a795cd8f09ee2b92794cf291b3213dc5774f2989e613d45664f259c0e13cc6d04a619e4a2ebc27b8a609e4b13cc27a8a5c94c72ec427b8a629e47017c02d84ac91c7167c471465b8cb6185238ac3970e2939867308e929e4347749534bef89da2b72373c2f30eda2fba301c6030dcd3c7e2a185f522d93c6617986030afd3c5617583c89e1f182c1a54ee3840a3b8c8ac4eed8b262ea25ccceed17312c065808b029e1b17d430a4f05840a3c06179830e9df311a42d94ef7920a0c4a778c2c105513bb62d88b929dd3039490d4ee784420aa2771c2f3257d3b660e88a1a9d9f18242ba4beb870e2faa559c16f15653b366df86169d83286c26d89e09d7b03141d84ebb83a225b24a6c5f312993ab61ac83449c7f0e1c71f4dc189b613646e04eab8726396a45ec00311793a9e00188ba9d470744750c3971cb53a6600188b48f0b00bc018878505091de606180c50ef13a0e01783ac9ceb18dc316418f8a9217d40c74e73872a2fa48cc87229cd706048dc8be88ef31de414246e785e61b9c8cd4d658b4e16c46b24e098b4e16c47044dbf9e321dd26b4c5031b7d359e168816285c70b8c1584d6395e2467463147878f0e185a5f5c2dd056116762ce8d6892433c948ac48eb845a159a471c2e50a29227632a8180913701d40af489597c616c45f546618bfe198239bc0cf0e6d1dc60e387708da303e4368424d81b60932430c0d91d9d209e03d8ebc8fc303540ea47c388da39ca3dfc0d71df11c7e078871e8127010c049420b807a082a390c0d30e411e76020882689d7126c2754697825e1a5a34ac0390d291d860e1817c89a701043ce44358c7a3bda1cfc1c51d810d9e1c2836686770e5c8d542a381ca39d20c1c0e5054504f603e8ead00fe3a8c9748ea10bc6176c3b04027830600c490080c5246a07040054025804a02fc1428023017a0eb4920806300c20cec15a80f5073e009c0609235078e117c3e184d3086a147425881b300164a7c09e83b28f53070c08347a387163a0a238c63708fd05fe0e1817e85730ae4238479789da13cc46047918f0221d23c2c0c7246900162b880048f0301f403f8af08ef300cc91a47618ae215d44664731840a0a4a38ece790951) (ReplayFast.packedGroup 6 0x6c40d6900aa39f0a2c16551cd87c20fda572c56515c947260fc827ca37f07241a184c71acd05fe29d817f09550ad601382b4a373171c0758490a35712e426e474b81f21d2a200c3db08be10028d3c03900d5464605880c50921462e63e863f02ca14ec0af84ab06b6071c082c10502a5462600d918886ff0bec1bf46ab8c7e1aac074853e8ac31584572503d81de40f28c4c03107ed43be1fb903b806600c481d503d835a064c02090c303b540ee18483de9c7329d42778a708d57018431f90ef0a760dbc35580851c720e243c1858720751aae31f90ef076a147c81e81ab03b61aac36d853f0a76462463e81552316109c1b7846d076a12442de82eb05a6412281ec63f21de462463e815523160dbc81e51898c7e43bc29f853b23120dbc8c8809ca31318fc29f91890a75462e0d683b50a3e076c35386a324aa462a8c8c1c923ed462e31f90ef025e14fc81d811f06de14ec2369189013a07242c3843f0a3a12c409b80f511ca42028c4c46d084e45e61758490a20f43641959110a1df026c29f503b86de058233cc5d90cf140d655d8ab109fe2aba7e7c6370a7d3dc60e391788e2303743884f6f9ee23dba76dc101220d013e02791909043275c51281d112e11cf6208873c8277208409d4ed19d8e09b2122c59f04893b360ab8ecb81f2053a576c14502c523fe09283248ba723fc2e885d291ff23fc30a4ae987123f3a572c05f0461246e0858c7c8f1b135c3c6491782523922344c6890c6523b63ba8be891c30e9c04e4693870a1a4a387c70f15ca162457585ab0af62b9a387c70f15d6169c57448bf86b20272387c70f0eea45a42c9858115622b9c2a18e9115811c3e3878aeb17d22bb42c185ab15cd1c3e2c8870e906318e41e8470f97d22bb2359c35b01391a661a891b68d270d443aa44e7870e0b9431e83cc898317fc35944058bfe20c48d5433588ca3b2a12cc45909723b2a0f5c0e900c2072419a41e988be0f6c1ff41b98a5206c43f0417587aa10341f5413582ea030405e851b065a019403181eb04b217cc26091b10ee6457c20285010a0a4524877906d206a469c25d857101de06e409a81e90e1d101612c81eb098205d406080bd0a362384001806500c64524877906d20761e1c2b88467080a03bc0dc8717231204da260d1b904b307ac12c88ed11c23b6a12cc32d0a023b6c48d41eb89820cb20bac32d02ea13020bec0cd04b105d619688bf11c23b6c06080bd0a36462c48b85fd065a042c05e806500c6008c26b914921de41b425d81eb02ea061c0be909109ce1a648ef83a11d9905d62fe832d09ae0194877806320da452425d81eb122e042c05e80231da205f484881b301ea139c3499213237e05d2768c32d023e3b428e1c12d18f946f61cb86f8a33f467c0c051bb872623728dcc32d09ae22fa8d3c06500c643bc195906c8ff313b427a87f8a34b047c0af47c7846a1f1a46ec2f506fd22fe27988be898313cc46e41eb8f0e0cac26081eaa33b03540e988ef9dba01aa470c32d11de140427f88e0a3170cb448dc4f311ad245e19684f3107122be1b78162865b462c48b88af065a246a457c0030b2622ba72ece5d0c29462e0018585115d45fe2f585dd069545f617a857ea2ef1b7c17a85d70afd45be17d8393065d45b690d82b08f2b16843ca8566a2d707e4142415983c205641d0424d80820932430c45910c141c61c69070a01b0e14806409381a2024a3cec0cf0f394576303915c837b1b5c0de4e69806639a20dac1ab036938e631f8e388d5b01f43564419883200fc0354e6f80fa39ba8b0c04f00ed39061c58e40a2ab03a403a849096972d2c30a514f94fa452e27b8c2e9f773eec83342e3812a0b8a354d10321921aa47fc5147828e133a09fc13f069504262ef85e10211450e1c48c04a28313bc48751358712069a889c4fb0a7543ce1ca899c98f70fd463d50aba1563492830d2a7001518063009060a177047c29d819f0f5212aa08ac38d034e068c08a90baa1e30bfc72750c3a3ce044285fc28907713b161f78ec4992342fc65084ef192142fe27684f3191d42ee04280349fdf18a40d34e7ba1e239ec85d4feba1f2440c1458ff89fc33f848798fef051a430a7f0cfe105120a3c7f54fe19fc20a2c85f510f872a0dfa886c46d0a35442e1598280a2130acc13f4fb581623ed2883c1bf02991c860228720a20b058c0a281c5076543b60df8101029543ae01281a3034e021486780fb251a017400583dd006943a6221854d07ba159a873c2e50561439615d8284a1c7166413b50cf806600bc1d691f5018a433691a800aa1970f8c91a50b386960d1c0e2814c9fb702c47ed50b183360592856d183099105ee0bd81a0994b17fc65250ab999a0e4c6345067872a0eea74ec2ff1d391abe3578344826703d409946b39e021acc652468da0aa3e9486f868d214d2e668338b989eff0e545f84cc9872633227bbcf7f1eed42761a5909b820a17ba844c301060600d263dc38d07de31ea663c305198d418e03280bf20c541fe0e38162998f0c1c01a4cc188da123a63dc129172930468708fa720ae1a348544b9998f60e6c6084b959d1a0c8c180803492472e645ca4911998e16c466048ef9246244427e88eea0f7126c28184bea0eb455c01a8117095541ce30691c2a0e30474192506f88f24532835d11722060edc8534fbd8726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc400f812ca0d313f46ea504d9b6e14046ec504b9bba3f0c6fd503d89da40e6278870ea06f18fc1c483caa05f167c2484be797ce0eba80ac5a10acd404e1f784a896530e34594501181b616ca0bcc6a5257209dc0bc8176982b09c435249b58392146a2eec5eb0bba0d1a47dc8fb182a0e5c1cd89b49e630e241e6475381ba1d4a584c3850d3116ee14382ce8a67104c798403d83c200f4798820d0b7619aa006c459035a104425c8533001a2c22299c411035a12e429944d183621342805c0d500d514ce29983fea01318ec29f473b88161cea7e6c1c502a53ef6081909a89a3116c2684fbb839214727cac1af0cdd3e4e03f929a9ca30f7c7284f7f838e0532798c0d900d53cb623790ca89d301fc2744289a31a08e20efc289104907660ef83b7035e0762150c2a12031360e2788d829e4f167c1708f4a98e731646898393197530267938c09073631ca793c397072a2fe260ac8fb1f7a275a47dc8fb13652e665cc90aa92fb301c1cd8c7092f725ec276897c899b05242664bf7942213bc4f946b1830a1ac237dc0d9083a1bec2404b099e4e14cc4cfc01107fd23ee879899e91ef2dd458482051891224e1ca839717ed2236074916090db0e5c7bf45fb8bfa17ea41fcfd10641207660a84f714dd1fce7968cd48fdf127c798408d811a207208ad15923324542046c7ef11262234445886d004309c40448083010e02140468fe91f9a10cc0b7887c80330084041802d003200ac48f883f022a1fca465c8cb09de23ea463c8f7118e13b446148f789de13cc47b483f907e13bc41e49098bda12aa434c38d025221a2402c8fb09e22012406c90909e220327c0c3e50ebd3df604180870c4e18a41574f7b85ea3eea1d4c0b9016e1ff41d44f798c7a31e27bac0b9016e0eba73dc2711cf53d9e0c581d4932f00b400c83f692870e1c4cb482b9056250c13888809eb300cc01883089ea708748384e378b3e38da79bc5f719433cdc7494a8d951a328427a8a8a951b13c42768a8c9ea32b8c27a8de091d716841fa88ea9e9b0abc071921a9e970e2c10e82a8821b0be408683109e9317e49458f00861f17541874f2fa4161cd2285c50b03d12bbe23584908ddb1bb42ac470f8e1e2bba778d20b0e153ad6121826c8833036420c4e718a2214ea3fbc91f0fed2d2e2fc8b4a8a1f057c135816082eb143c75a4049809205d2507ca0f20d2289272ec2f504e20e0a55ec39322a20ee41378ef09497151430a87750ee623be730885987ca45da3cdc4f713e11d7610285d28e0f0074383475581ae1d723a5cf2f0625100e06b84028e5f13bc55e471fa19a0f7400546ef893e31f4254805d0e951b6663e86ab80ba12a2352c39b05f60df2049c4f70125170e1a98754889f067c15181a0888b0c7c31285ee873f16ac521400588ce001219cd15107261bba141ce5d0b8109f601e806a83b307640cbc5b70db105fe06786ab089e1a7c2b7879b019e1aac0cb817f073e0ed428f81dd0d4e1a948f1844f0d3e1cbc38f83390c7e14fc29d846d0d4615b42c384450ade017463c8e9b04fa22bc0968957005e2b940458fe105063de420a90c085070a2c42c8415217909f619c8e9b0c7e31e406786ab02fe0e7c34f871f0ade017413e836f025a00bc141427d82c60274096802f04f915be31f853f01d614ec2369178888b11140759178888b010c047828702d601ec2e184450ade3d9c7ca8f93057203d41ed8e711f010ce634f839f067205fa2e1d04d1eb2105482543398c7e14ec315853f08da188c8dc83cd07a2129c2e18338908300e4047433988da0ce4248477d89de292a19cc0b303923f6c1d98339099d1c7e31f853b01161c7a3a2c0f5026d1cbe06781970d3e0e7c355808b0c7e14ec457895f0e3f0e2474381c31d5d1a7e31f8463884a14fa227c63f087e14fa222c04300d10e7e31f817f0a7614fc0cb80cf0d56022c1da851f03ba1a9c352928f0ada478c222843f073d11160e380f900ba055c3a28351025a475c743439f8c7e14fc29d80f900ba0e7c1e58389070a04b404e81c700c611b428e814506e60b641bd439f8c7e14fc1cf853b038e03e403184a700ba11141c48385070e0f0409691bf23921ff422783a5057a1ce481d84b1006a4614397856f08c63df22b7c04302d6210404744639eea118c7bd444f8c7e14ec0e380630a7e11b406491051fb5111631f853f0a7611b41e8842523710e7e312843f00160e7c222877d07a105fe06786ab032e022c89a844f0a3e0ed481e856f231618fc0ee86a70cea1c7c29d817f20263d4a2b7c51f076a033c2278041032e15bc0ee444f8c7e14fc06786ab2316022c89a8c7d032e18fc227869f00723d2447781ab0362402c76d901491df18fc06786ab032e022c89a918b089e1a7c01c83b50a3e23bc0ec4f49876a3d2431f901302fe40240d5919c9e9306b48ce469f98fa14ec8098f491e99113e04591350c7e05fc06786ab032e0ed428f8f4b0356076435291e30d3e3d3401c8091087e113c817469f876a033c0cb851f0d5631f48c58f4b03560764351808b226a01ec808843f1e92105434f90369e933d447a484b912c5404606786ab23163d2c808901398fa071c25584a3029940461da80cf032e147c0d581d90d4601ec21f90110d3e40e2808c3b5019e06ac0ec86a300f611943374f4b9e96404420a9012a017) (ReplayFast.packedGroup 6 0x1f8e3f184f710a9242e0d881d49113235c277890a817f1ebc05f80bd064e0e5c1d88888917b04a41c684ad0bda0c7a45cc06300c2058c7cc488980c6222482784b9222d22d62c88595117a000c45c85a7116922260328063111122f62ca88bc9113441c82c47eba272416a3d7c7af0fd613dc44447af80c601848d287ae834b01740d24367824a24241b351bd89e631fa0abce4b02ad456e303915a978f03f42538f66978b2f148de8bc69fa701ec0408fd2a427459471e41bd88ba06f2901c5f724053fa603f807b01023fa289cd139097a12dc89b5139a27212e489f51f988ce4a42824d04f076e41228ecc4b320a143c62df910287c70f8c878448188ba16fc240470f89e613dc3874e7d89b22822245c48b0b9d38267018dc90a02386a13bc1e704ed30d61c58e7c95d7382470642b9857247641a34a9795d62b2427a8d9494db306462583fd1869031605880c5092907b60f68a6d152d46f65ed8503177d432627f84fd1a8940e625c81e8a00300ec98b4ebb81d61252714cf7713d114ce864912d224a14cc86f4e219c4238a2652c3531c9131162f684a109463f4459445878f52161c2554bf5896612dc82c4ae1838611bc1d680312469087e2778ae082670e3c099821f1e120e3c314838b093e3aea5c4c60523f12a062c18f08843f0e3c10f8a6789ea299a10fca81043e0bd448d8133071e196481c814496e713c46a34afd90da323254fc1f9054d2a06099838f07162982534c3952429299e27684f3157d1bbe2798ac4843f0e3c54681339236087c54f8a8107260bec37784b1071e0e2c5348a6706221b7436f915f0dd2463c381837f0f022bf47bd833b194a4b74234813294d3087c54f8a810c520e3c1c58b730bf20e4c30a87750ee614ec378915f09f60dfc7838a6902de2f4a5b9c5f9243d2a0610f86290dde2a7c1c7838b12362a045fa853b09f646f2540cccd171229ae8cd87938dba14ec8af9000843f2a7c1c59213071e1bbc535821f0f2613ec5b9891b233e2a042788c448ddf11c4302838f0716127c3774b7396e613c452b521f85f61962266c5110999486604182a6a42707ec909521587764b445f45213871e0e2c9084a6797a213c453352118c1a1b6463e812d01f239624b8d21112e148362778acc97eb32b42788a96953f0e1c1c78a9b97ea2a7c2778a9a97eb13c427b8ce294d72fd42788a6a843f311c2788a8283db29b40f641db8422087c01a419781b60b2c0cb81da94db4834555839b14d948462788a1895d713cc27b8aeaa41f0e4c1bf520d872a0e4c541520983a2419a87ed1150b7e43f2773cee723613aee302847f0ddf1bbc2674a1f9d76287a8cfd19f1e0d31ce0c49066981330246395207872a2372902c5e10bce17b48b5410382063f32282c39b0a09480e2fc85f31879473e2fb85f31b7946be0898123006921060d58840801b037400640d181a2473a201c07f08050b8e1c482e28e77116439d4f5386d63d4a027c155009d15860f98560a34f03348d3424585ca091219ac4b3066923861ad88e08c03184430050e78b3e439a36cc49f0db106f606d81bc9cd300b4734509d860e4272338c45d0ce143ae31290ea8da3006c36846018be61802873c38721cd34de69b8d510a02351a7b3c05b235d21060678f668e8b0dd4238471b83661d120adc15b111916ee14588408a6714cc2dd8ff88a67078405492170cc6010c2998fa501261a2e13491028b770784054923b0dae07fc119868b220609b406f85bf0b760b5a35fc05907ba0fda345c5711d92485c331868b000e14cc901468b8ae23b2435f871b0d16480e1348fa49cdb034473651ff8382394a1e2c3c1078a18b2364c5df0d91004e0099122a3fb049c08b85169d773aec4e951fb824a31f28fcc14b08fd47ce2cf91728a37460423680b10a3538de1c78e36a3df048c1f984aca3db18dc30f41f5820a45740fa814c820b041439c84aa9c8f18fc1c48e47206d47ae1f684a8a29b042c7e34ead84823ab2786c5431d213b9e96890669c6316841c382dd1dcd38962fa8e25046938ae23d914c9c4b0f94786877522ee1dca15ec55b120a0af257ecdfd02de2bf2710ce211c4a16c47154e218b4e16ac7104e299c5238c42d28e2e81271adc8f1809302d5154e2a98284a3d318fc63c51e780fe4822189c4cf01f22cba15ec2f50625090e13682bd0485478631c91e08277079c09d51e1870a0da41dfc31d0633178430f415d8bbe179418c861e82af0b5c0ae414b893e31f4254805d07ee00c41f083dd0992133c0e3815724da052c1df800b1d3d43ce1c890f2a3bb0bec3b64679808a0fac33c8090861f08148b486df061e156a8edc39523621e1c3bf85250cae419a8ebd1a106ea39e28e8c3950a0935be6b78d5b09ae35120cfc107033d0b6e16d863d1e61472617483d0a37f277427789d8a33b06b40ea5199a0e2155424b801d025914d617a8534a31b119429484b307fe3cbc26e517987260e6c66f5167834601540d0483f86d6049425585ed0942128c41f510596f208ac80a4ee9871608ac5ca46cd80aa3ba234cc4790d990d561c2869300b61a62090c2ff06aa048419050f384de0df2860c38f034105162fb85f50bf217cc2f88dbd188e37c450c814522ce133a85ec2ff06aa41ca855c5811be138ce1c58e32a1370e2c10e85c295af2b5c27b8d80a0e3)) (q (ReplayFast.packedGroup 6 0x17e45d486590eba042c8608b3490df30043ba86f118462db477f8e6b11ba2c14085816721811e3e60087730dd221b4644886f17e22dfc6468c6b0bf2174c7d686f90b562d2c32d85af0f1d0c8e6998929190a0c8c523839b1161291e4588aaf1072291a5b9d1130df12abe2fc86130f0e1dd4378837f09c604d455748b1957613c46a843239a6624a4642886d116238944368323024a2fa437c87750de20dfc27189dc864721b41914a478df214845b99034864712ac25785ed07ca17e45f48e630eea1dfc0ff86f11532195c191837f16961f8c1c5818d148d38967128d4d8eea3002458c8b1107e278255bcab702de3532712c6f106fe2aec66f818d169534ce494881c990b31fc5f885f91a6632126afc63f1e61321e2d38c86986b0d9461a4d3382521f4c25781ff1a6535264128fac89d30e6c17d85f322b23aac3ba87730efe19840d886f10dd2195c23486a5065e4b7406d84e8914f1394453875a907320e437c4ab395663522600c61517d217e46114afd858a3fea436c86d180221b48bc8c6a90db2bf41c9886d18452ab609a8aac9abb150c7124d5989ea277a699c3e51cc5217e24f885e9a6306d42554aad955e13bc5564d2b950e13d46414d2784e2250266bcab109e62ab2114c38b095a02bc25184a10452085c01a4c7f950e13dc63f4ccf85aa0b7c0644ab99a6613dc55c4a99953213dc6674cc7895612bc25083f7194b01640d34c7ba3ea3cc2622c3ad1d0d2f1e69984ef1a9d2e6e6a684ef1a612e561f285d70dcd057e0af8d2a96f346f46414b318a6e060249bc12909561f4c25784a1126d253e87784a892933e245d040c1818235524a2cd3309e6356249fcba109e62e6a196cc851abe357466b8c1b065a2e8a49dc0e700ed24de02f83f6926304a4652492d8bd215d2494c8690252234c2554907a176468408f84af0a7e14ec02c87a9089d04e61748138813f038c04f400380062f1a473c0031d85235e0018f6691a7000c62241db8006076a45ec003235d22ee00191fc9173000c8ff48a78006391a41fc003107d228e0018ee89113000c88245178006145a42fc0031e290b6e00182da90bb000c92c485580063942421c00316f104e600181388ff3000c79e47d7800641d23e7c00321111f2e0018c7a8f67000c5ca479f8006331a3b2c0031fa110e600184388e7f000c73446918006394a29ec0030e7d0dee001837a89f3000c8ba40c98006032220fc00322c500d60018034836b000c8ab4177a32214f204cc2fb241e0e4c32f81b5077603d40c68177013213e2196c3930bf20bd432c86a10cb6042c0b382c521822cc20afc4ef1a9104d627b84f11a4d03062798d2c817b000c7ff406386de0272012c0f90299005e7de814c80070094001801720be3c2c012875b0005009600b85951f19005e001841f018202f4012875f002e22f409a851d0eb5005e1338016804b005c13380250006018c21288a10d21018e00b8003083e0e24094815e804b000c20f80630c7e0e2400b8025018246e429f4063865a3a9c00b800305d6018c16087cf0f663bbc26d85c10eca1ddc8d887d6883f018c3cf415f84ba0c92030c3d507d5005e0308017084a164c0af8003018202f43ad80238ebe147200bc003002e0e240308025083d005e3e580610046005c3fc812d18fa04d4453880f884a12ba3fccea91112217a3e5c7cb00060e141b287dd8c7e0f423e5c00306ca01841968ed7084a22f43fc406584560ac2030c0611146000c2c9858506ce1f3c3e585ab0fad018640788a300ca018421683e50b1a161442a884280cb203c45188b900060194030885d06b209b42c9858d0b0a07fc2e987dc90bb018421683e50b1a161442e48b9901e228c2c680610b0a164c21683e50bf218543ba91690fba3a4c77d89368fbb24b43ee8928916b44942b890de901f203c45148b39e3222ae08584990955203e2c98585101e24ea453c0610006462c7cc48a39f1a000c450c63f0a7d22260018023002e228243cc909063d212631f838907a120e627d875a815f02bc19140bf825202fa3e9c12912122ca20eec501225d075e4848322814b077405281d680c7000c0318061115d1ebe22c83fe817f2ca4057c5ed0959000e00180c1015e1f4c41c80bf1166212424887ae817f1f4c05f85850f9521262c1858511751ebe00187d3111221243d78f1d0b0a229a3d7c7af11ce397c27d893f0df20e5443c48898af61634459484990923a643e98585126d21262fb87d3017e3e64030842d07ca39842c2892890731f4c00185810b2622ca407c94f0b4a25123eec5ab12611f4e3e987dc8fc70e4c85f91508fbb000c3ee87e30b2622aa3f1c4ef120d1f7600188a30b26234a3e9c5ab0b4a25220afc0c1015e124a05fc0bf06be057a3e3c38f05511eee593919a82bf000c0af88ab11451e9e89c905c82bf1eec3d380bf06d60dd4031806102be042c3e3880f09ee235a3e3c5f90c2a1dd436f919b0fba13dc41c47bb817e0dac3dd80bf06ea22223ddc7a70b0a16343e388490f76210a3e3c5f90c2a1dd436f80632336042c28747bb846a0f947ab469180c61a4409a47b7a12e0cac82047a78fc6018403191a4817f217c45c88b50fa61f1c3dd87d7017e418c3d3479f8f6e13dc3cf47c78ebe3c7474083e50f8e1f2a42fc06300c2058a42ec85d046a217a42ac2351091) (ReplayFast.packedGroup 6 0x2a9c57e8af89e6733ac6d78b3f15fa30ba798c9451d263c767558add09de2b1a755c4f109ee361a4abc3f307da25dc698418d9a6a483c755818d12ad154601485509e2f02cc05883b31e613a1e89a80fb1d0d3c5608f90c094373d1c6eb481d903a286a657ca1b09ea25a2547ca8f09ea32ba227c44f1ead3c2e51485a7145d398e5da85a717c9226e31386290551113e1f9889b1c96041422781c70a7108be09480bf095a08bc7314895912a2ed2765c14f1d96128c2554ee782c63b9c7e64eef94fe2bdc5298aa904f62a524a2c9451b0713dc6c14ac189da2b026a7cd4f17613ba61c382dd06f938562d38e149dcf059407c816297f306d45fc47b384520fcc1f6821d0f653b8e76187d69daf06d45fc812d006a0fb44734bf997f212aa761c3ed0ff12fe68f588bc8c2f2fe432a877f0c2e3aa62fc85f518a52fe66318f0117f1084600e821122d930e62fa8c389ad3413427f8d689a27344c62c4ea787e60fb43e74ea5823e0592751cb4309e62d62614ccb509e63272181c5ed06062cba16dc0b3016202d41d982da94ef30a453884f314ed30e62fb85f91871321e27784f31bb125ae643896a9d4329ec27b8c2c9d3313d46254e698b1204d2731c21b0369391e0598e469cbf1a947a144f982523b143e984ab094613e20abc36f02ad394e2fc8b271e81394663e907113413446308813483133aac0c491ba9593344456484ef15bd344627b84f11b1132e667684f715512d6e70b8c5716b632e469a8d109c8f0ecc6af4e25986213dc53f4a65976e13dc5324db787de0c044bb41578712468c08f81a702ae06826bbd0cd196d35be52e84ef14bd358627b84f1184d30a627a84f71851355e304849f1aa70c4c63e4d4d9a9a25a26a7c4ef17912e865d08cae9a9b13dc4f94d4794f213dc6154d33872e34cc3c34d398756302488b4d139a2638645ae8cbb1a6b09c408a4d33a2b21dfc32b84691d423fec0d890109a5f03e47bf4d2b87de1f5a66ec05700b6069a66bc79f1d3e127c5cf884299ab35dc2778db699a735dc27b8ad2990f13dc4fa4c858c7e45c2641c2250b8531fe16e884898d7089c10a8034956706d45594c1b879614ec29e853e80cb16840324c1992ee228a60bc4f109ee3612600c49f099905f650790071f7e41b40be9090806f00dc78b41e783ce2aea5cfc60d228d07464b581d114391bbe3778b9e97c313d46834bdb89de37c25d1c63b120d281626b8a04974313cc6494b9f95ce13dc6c846ef89ea1bba5b9c01b24792db61c48f5e9697459c91e8e86960b3d3c6ab4ad581623eda561cbbb09e62f6a2a9c2bb0aa52ae609982ae8e7f007c39f4ab785fe0cdc0a680f9063d15462f48551095625de0958976956722f425546ab8d5612aa292d1b10efe195c1dd85250f0d2abe25584a920e23cd2551ca0d09ae2892543c4f515a9291e7ec8bd4883f107c29f49e98a063c1a4f0c4f1142927761a8891693b70fcc5f049a18db20fdc3af4977823200d24a2cad909de2b0a458caa310df13c467e413f860e04fa176cc6305da4b72436c075023e3a9241cc4f31b39207627989f28fe742748594121844604823eed0f122591e3e69784f715691ab67ad8d56898324642bf437f85ba357c1c8883886fb0dbc3ee432d8c12052a0d9cf3318f906460ff8b2882f304d44a28135157204d40bc863b120e27a209ac13502f206440d9832d06fa2a1c66b839b0c7a2dca1bec19111610cb60c8881c836706440bc886d103a22c419681b31a561fcc1be921503a20dfc95c86f11a990dfe0b78d4686fb2ac490a85290df106ce8d8878703661dd43bf86f10cae0dfc81a816f19a648246a3432d90da18ec5b941e789ea356a0d9cc6b150e3a8c641419183220e240bc81b303ce0cb408f8cc6865b13b44ee41e79906354c0f38ba11aba16046aa41e786ce277a0d9c19102f2079c0d9883886471c1c25441e78c7a0c8a0d9c39105d6357a0c8c86d02f20644196837d0366079c66a878d19a2468c4e341e783ce13048d186f90d4334dc27f85031a71197e43488d2898338a463e810b0252277c4c6919f0a523dea0f3c18703cd06ce0c8837d02f221b419683ab0c76241c4e3863b13c206cc49483771e2647cc2608c7d021614ec27d919f131913064c6897713b6081426084b71f810df60bc886d03220cb41be8c830f1a32048d189b686fb18ec48389b6865b32346b0832d06fa35bc8d189ea86fb45643ba86f113d60dfc08f8167034243041c68b351dc62ea2196c63b0647241c4f541e785f645643308ee70cbe1dd43bf84690de2195c88786ad25b906ce31d91130cc1064643681791846064460c878d1342468c60b41918c76241c4d0417982f2353c818817983660c8c63f81e7103a22c41cd8c010eea1bc41bf8ab7073630043ba86f106fe1b7c17d817909e206441888b9e83cf358460d8ba307362acc35041b3830e0c8c0d9832d06fa1e3c4378b9b02f30e6c17d85f918021be43ba87730de21ba435292b906620cbc0db80f503ce05e2437cd3509de35423c7cc211846169c60f437d8712358460d8ba307361a848a68e6a865b32246438c8c8367061c191886d065a30043ba87730de21ba43c7886f0bf20bec1bf837d06620cbc0b381b301ea079c52386f908d205e466e8b4b0cb61ab606d86ac82f31be41bf85a709c62e7c77f8178948f))) (q (q (ReplayFast.packedGroup 6 0xea453741d184aa138410e838b1d1a053c1868c390c263c9c170830b088210c430781d08dab16c4410460f8b623ca20e8c77322be183c5f081d10f6e3ada307cae715ea2b4c7a28aa489c3167c10e82e107160ac431d8cb707561d2400544318b3e0ac476385bd050e10c450f9093213e425c7b9820b01ae1b52218c59f196e13841d5829484ab09544c08221061a10c43078ea10b4a26ba307c60f13c20a1c554880b1a662bea307c5a512d510c661c8613176a26b4490810b140e28c43ca83e513ee28e43bd864720de1e3a12ac981061a1844218403da12642dc853825504d6425c7b9803d082642d2218c2210f460e2c30780af07de0fd42af88a30f9e129c18e85ef04d610c2057c38b1d1a21f409580ae9303184418685968f9725a476c89ce89173c344fb44818c76122a06fc0df090116ee06685ba8e7b037439e422f8f9621a411744f990d213e24b8c07d1fa5040e19e810292af189431182d482c30dd40b048a38f46228a493c0db1f291d4e0d8875283b3036c0ec488989b23cda39ec4590e7921f63d18888861b1614186480d8eba26022eac97304f62622186c5810af617543088179101a21f41868f0b14550c3630c87750dbe45a43b985451d2620cc815889907ca0c342eb857f0bee309243ec80d0c2205e42ea8921135218643ba8927124245a48158bf2901b18440bc85d5101a04d4432480d8c321dd48b485d5205604d440685d58af628a409a887d0c2205e42ea8bb50eba2604085838f198d24b62778df691ff13bc50945d5976a18643ba86df22d224841888c550baa3a44617487d8b0a21f2479c47922a5234e5bb902b16dd226630c87750dbe45a42a28b951d2522067ea8e9290fb1604274887d0af618440bc8881145e169c515487d826a15ec308817910fa2ed2443c3e50fed22062a286190eea45a436f902b1d260f942eb86e71ac229c243ecb710c261dd48b48a6310a740ac429486597be169c5ee485394ba20ae2788bac901b2edc2d38bba8f9721a43e5430389b2281a09ac13506061b161b5838b043a23fa274c9f709ee25b2181c13506061614196c2dd186a0d941c5812b101a4ba43628f4a85ab0ac415782d505090c0e09a832d1c82426c27485e106052036720821d04da3b1c03b8e7f01664812196c57b0b0a0cb427447f79bb63a4c50d47d39d562b1a274c135043a15ec2c0909b0b0a18440bc8569240618543ba91690fa63cc44a283e909d213644f644e99592480c30a877522d23cc44a283e909d2169c4fe44e99b5e325c2748c2e826b15ec09a47658bda128c250876506411b464ab84a88a0b33ac27b8aa6877313644e5434b9a8e0d2c1d4ca7314fa29c41f48f36869713dc4d1413f80f639b209ac581026a0d9c1a5813f02690d2e09a8367026a0ee41b5883f010e2264432888110560ea41c990f4826b0ee409a860b05fe09041a9834b0a0a0e1434986d105fe182c1a98241068e0d2c0e28385156e24c440688528a0b04d417f860b06a609041a3834b038a2f9c2828551829a15443f945058b0a141209acd5710fa0ee463381350c261dd437887f711a604a44f0888691a70d946068c6e8fef1ff457e87f709ea46a4443ca9515ee29fc5298c1515f504d63088e7d0b0a04d243ec3b918ce184430a877522d215a46ab858502f239f45ad888710d204a446984ad07ca3a4c43e8c60910f319c30a87750de22784777487d9c5a13a466247f796ae38346278e0f182a32ca3c3c869017e3a9c59443b987721e1c1b3813f86a6182c12082ff068e3dd41a9860b048204fc09087cd8a2e15d23c3c3b905fe182c1a98241069616143fb8787070a1a4c36882ff0c160d4c1208347069607141c28ab710a6169c3e6485386aa090428b8ece8a0b0bfc305835304820d1c1a581c517ce4b8c38483af0a0a02e434e47f785fe182c1a98241068e0d2c0e28787070a1fdc55b481589e248323fbd1ad12e11e1e17f860b06a609041a3834b038a2f9c9718709075e02e4282869d156e24b418d84aa8d3b0bfc305835304820d2c0a38fcb0ec914161a98c7522c209b21dcc5850c2205e45fd83b906ce14143c385a70756049441f8085010621a443e88530d3a20223c3c4d9107e21a43fb450586ce14141d58125107e02140418869102a221c429869c8a0b1364479883e87732fec2c2856907721412296cf3322a626021dcc61102f2480c29686130eea1bc458c83b906ca229c2d38a930f0e453a549ca9309ee325a3c3c39b25721e1c2718a128773480c309877f0cae169c58592030c261dfc32b84e918ee0ee458e44e989d2274a58cd2030a5a2c6451e8a2f1f9207fc8ca8c0d8bce401258cd2031366184c4c28d2113ae34d44e2452d89b228342d38a068a0b15a42c28bfb1eee303428287fd15fa12ac0948f5e8a0b480c309877f0cae1dcc8af85a7135a14b46848cf50a0a31da296c4e90a5a0ee458c4c0d981a1ff457e84ab02523ca2606d2030c26344c6068c651a4334843bf865707722612606cfc903fe1f4c7a04bfba3f6355a585cbfb181a2c2a7afcbef1eb7169c7944a519e52169c5284551805e15427a7c22300ba0c927a0caa1151a2fbc30c87750de2063453b4f3d92ee1d941924c0d981a332616292dc87730b141dc8ffb19913cce2df8ffa95fb0d941c285ed09462be625080bc94a33ccc27b8a7d14a2) (ReplayFast.packedGroup 6 0x16c4377422fa35a00f20a7c169001504c6098803d045e17e430987750de21b7c0a781b315fe09ec5c3422f8bf2184c3ba86df029e06cc5c84131807a08bc0a7861106ee355c30885970266167c09881ff1e922ec42798bd51e3632da0a7c5f9029e184a117c03d0b2608ba11bd2691d2508be2fc86130eea1b7c8b48c7d0ebe042c1f2919b1d2621920a7c77522d23e04749413185c2167c0a740f798621694616403d807a163409889ad01ee04c40f2cd611c7103de494861106ee04c401e830d1872184c3ba8ecb20aa164c07b8c530b4a315a07bc4090eae45a441985451d26270402583e50952126425084430eda44ac0f280f707ae0e74385844b07d504c601e858d0261082e5c284f3170104c6098830d0c2224a41bb8c390c261dcc3ba86df22d2082c7659055045e08dc1f28e93224a289c4c984bb0a923c6211bc4a9095e12840858443233644ac4c78433132108be11783e51d26280a117c4a9095e12840858443233644ac5d584331779082e5da919b021612bc51883e5046a28a2098c03d0b1a04c20e8ca9d09ee33820c2c18509ee13c44f7418592ca13bc4b0415182a213dc2788d7082a31cbc5674131861a04c40c281508377256427b898e830b353461c86130eea45a474983e50a9212a424c91dd137613c44ad4151945204c42a1830d1872184c3ba823507ca12a424c91dd152504c6186896a807b0c3401e8131183a307c68885890b4a3082098c03d02a204c4186861104160ddc0c285890b4a063461d41858c220ddc61c86130eea45a40c281bb07ca3a4c0c68c36837715243b986e10ef619243ba86df0bae1db417c82f703a20ff425f8573098606ec8f841d1a2d230dc8158c24830b45a4469413182a200f41868131030a162463041858b563192098cc390262184a0a8c03d061a30e4309877522d2054462d858918ba169c62f415198b6314c8158c2c82631dd48b483a918a900f6186803d026224a461c861313c6279468885890a921dd436f877302f616945d34131807a0c34098892913a2274c49185491872184c3b98f190932394a098c1310b12082c0a881d10a920c3461c86130ee61dd436f817b0b4a2252098c20b02a207442a48131061a30e430987730eea1b7c0c2817b1325061630987750de20612105c929007907460a88131007a0c3461c892903a21624309877b0cba28cc4bf915308f227d20e8c6130eea1bc45138185913217520a8c131007a0c3461c86130c2224a41bb8bb5101a05440c28589145106163bd865d030a06361fe9124830b2d146e888f31af10546708858903a2387c34c8da2826304c4186861113ca39a44f185a513cd04c601e830d1872184c098892902a206142a4818d0b62266a0c6c7750dbe05ec3b94189978240ac5d541858b1208da0a8c30d1872184c3ba8773007a04c449486df02a21524218817b9166466a0a8c30d026228cc2d38a36826300f41c7830d1872184c3ba86df0c2204c42cf82e112520ddc5da8f0103fe053e15482b108823b42098c03d071e061c1868c390c261dec32e86470eea1b7c308818906ee2ed4780919b0216011c518818d07fa053c098811113ee28e40c284790cd217043aa8422829f41440a7817b02a106366e885ab1ba506263bd8647061a197c094821d095a08bc1f28a31046a366c6e3906f1c2d00f6186803d031206341058255135225d43ae89868417291452b8a7d09161d742c48a78831b063427b820b13910d2e5c985a5172d082e105818d031200f41868c3909d2162430984f70efe195c36a834a886316944cc434b932a28cc4bf8921032b065413a4237932a2264513418d92ba257c0c6830d1872184c4b681890ef6162432e82370b4a2b2211bc749149d063601e823712d900f6186834b007a063412ad14b09ee30b42d285891c49063601e830d14f629f42d88a82807b0d2c0c4830d1872184c01e8255031a10c212ac95d04aa00f41a58189061a30e4309878f0b4a162454b4255807a0d2c0c4830d1872184c12a818d061a10c62c484f719721694674418d8b121dd427b86f1031a10c44fa46d58b4a27e2218c5a5193100f61a582250aae0c3461c86130efe195c36a8a1f0b12123401e8aa104ea2a5a12ac6d5061a09542188aa484ab06241a586d5061a30e4309878f0b1209523c7c7750de2293c13d8a908e932bcc4798ac48dab274c4b6851f061a30e4309877f0cae1dd437884f709e2026464b461789ea1e6a307cac1157d0d2e105834b1a21122e53f85a514f50ea67868c2e84170624186820b1a22122c1d4886f1872184c3ba916920562722245cc390c261dd41d484f70de206344dc44318b622aaa1d4cc391a22184c3ba916912d240ac4b042558b4a184c3ba86f11ddd082e1868c390c261dd48b48a3113ca122c51441d19c3e0b145af418984aa16240e8830d1872184c3ba91690c2205e40c489ad11a626744d48d5d13550626308825502f207441bb830d1872082c11b818903fe3f2430b89928313184c3ba86f10752248444c89bf0312273a1d4c61309ee0b843bd8649132a15241d4823304da3b1c153826f171a04544c443a98ae60ff45d5423792b222644b4420b8c261dd48b48a29091628c20e8c25505c2167c143830d06160874793838b08820ac4763843109c207441d48e990daa424c84b8f73041608dc1d043a994f2)) (q (ReplayFast.packedGroup 6 0x1dd436f8065002a127c3dd8a6080cb00f48d1801580ca026401e801501ea02bc0928ccb155a13640a840af802a17e4057803c81eb04741c681a701ea0682057c1252086044204cc03d002a026409280ae813300541c585f9007a04940eb811103fe3992046c9c10a462502032c015011a00f403285f9024a12bc1f28e61022202bc05f80990bf218543b986e905f60e4c198812f0a1d026604c84f709e2323a04cc189013104464a2812510d20e3449b81a703421ecc07ac2d7206502665448d351491019601e85f90c2a005403284f9024a02bc3bf86570b12294454b4065811a005401e812500ca02643628a8f1a6a29345aa40998bf218543ba854519420f942568a8d09324772032c5f9011a0054032839d007a3d4c00a4065994201947e4401581ea026400a803d022202fc1064111822225245a38a608223136c26c8bbe81eb005404c80f50bf218543ba86df2336042c17984ab0932063c6658aad09b215ec66940f5811a00f405f85f90c2a1dd436f919b1e92011c17987730dd21bc48d084991922063c3b6920f22a245bc2a580f10275026601e809901ea02fc088849c841b113c6b741118b12005207acbaf013300542ab85f9011a18543bf86570eea1bc401e81110a3e02fc2c48ac901ea13dc2788099191d03d62d380f5159a06262778a8a822304440c481d19eb62a5a0c4c111002a15dc12a4111802a02342ab8187192203d67a485f90c2a1dd436f919b008e0bcc3b986e90de234d41c9920f022a0cc407a81e3041a1ac40884015807a06241a581d107b2251401e8189069607441ec85f90c2a1dd48b48773002a108c17d822e889f13dc41543d98bf2047c22784af1a220f9426c8e611b92169c6e541d187b217e40e8434b89160d2c0c4808d0976169c68944bb8bf218543b9915f1b9237947d88e1a8697122c1a5803d128a047c22780f2891700f40c485f90c2a1dd436f85451942122c1f284af023e127656485a720350d2e1a58a1a845f29642788b82831308bc24e89450bf218543ba9169002a164c81684d9031112764a285f90c2a1dd48b488990b26214c816448ba33622ac37343d987b2005453043d995a213dc6c784d71ae908be2fc822e873b2e8469a8b3a869722645d7422f807a2e8c0e8c6150eea45a44438f56811b08bc1ce808d045e0e742c6848b0af617e430a877515320d2c0e882f309b2127427b83d919d21264328449d95521694552408d807a0494057808d107d122e2c4839c87b31b7c25583d9021613dc8cd8a5a87b312ac085919b17190e761ec822f007a049425785f907390f6611783d888471514260855887b317e4115810b095e0e761f28e61116108ae2fc86150eea1b7c8cd8a5b09e22e3a057c7a3045602bc7198ec507ea1f3a117cce5037700f405fc0bf026318a448340f3871e069c04b8e97234102fe08f81a11c96143a032c1ff07ca02fa01ec03d11fe27da01ec03d134613bc4d2403d830a03cc03285f9007a13e409886150eea1dec36f865d0376084463e810b0b12466c4cc8973131e23cc4c64211a37e13644f684ef13fd06ee27c8ccb0216466c218413189f217e44c582f30262271c11783b8826306cc66540f3830a00f44948bf7002a10c2032c0f307160e742fc81bb0262168411587a303ae02bc6db831d04ce185403282a90eea1dcc366826f0de2457c29c88fb09f618cc4eb9151138904c610884f713e617e409882fb09e226ea108c39d0bf225a409882fb12b506ee079838b073a18440dd85a104561e8c05783ef07ea30643e7831d0b12099c32082110c5a05a405a871e83770e742fc803d0376127c79d8cae8377185c4b384d712c5043669484f7156103ce1ce81bb007900562fc86150eea1b7c8cd8f49008e0bcc3ab85451382398410180f30eda043427b84f107b215ac00a849d0bb213641f541bb837617e430a877522d20bcc32c810b18fa12bc1f28e931a9a332c21184f7088327b426c89d88847258c26c895e873b24a4211839c81e7011c30a87750eae15144e08e6104061db407983d90dfa3952211c5f90c2a1dfc32b87750de21b7c8b4842308632644277898e88470e3c780919b03fe042c25783e51d262fdc2d08abd075326e427789ba873b00f430883770bf20e741d489d50b4e275a1d4c3fb075623ec789439d939a136c26b89c713963a043af8f39139d08be63e81b382161962098c6150eea151473089190ed903de0938117108500f609889ad0262079401e91ad026208bc3088377007a06cc2bd80f709de310c2d28c4085ef3da461f422f807a04c430c877522d21d7c2c483e50b023a4c62985b118b106ce30c877522d21d7c1f28e931a7104c609882f7045e06cc2fc86130efe195c3bd865d147214b451e41b38366087409a803d026608bc09882f70bf2184c3bf86570eea1bc43af83e5073a168455e9224873b28c411a8e171c220c362d58e1885ef04c411785f90c261dcc8af82f70c7614ec27d833b14790bde0988bef007a46b40d9422f826214140d98131026a345427c8f851fe2343a0d9c5f90262184c3ba86df007a06cc5da4131845e0bdc09a81311592169c40a830c826304c427c82f6861b16946f842f7845e04c401e857b0bf2184c3ba86df18fa042c8cd88950b4a398a117c589026304c401e91590eea45a4117875f07ca3a4c4a242559e52) (q (ReplayFast.packedGroup 6 0x1f8c78f43498f96171c60489a91cb622c2190c3ed12ed0b366cf8de684f70d94050836d06d6183a0f6cc2909e633c41c98c32814302840f6827a8143028413d81250b120b3409284ae859b265c1c642b590aa0c8213dc0a10b220ad20f6c075024a0592050c1ed06ca02842ca821c841f00545b580151c5e3334692827b18d107b62c280a0822304ac3fc40a182220894050831b069218a42cb815d9cf212aa088c50103da0efc1a4815d0b160d94050838b07ca18a4092861f0be223ec088820f0a7e14ec23984fb059904460888a28841f3a4c77d8a3082bb0efc0508629041e02840ae83be8a4741fc6b3415d8c5218ac0ae84a8877f0d241b2821c86930efc050831b06ca160c1c68015069112fe0748490877f02840f6858306ca12fc2808629024a0efa25fc015097e059450b44bf824a148a1c6c76509550c6618c839b072e31b218ccbf3072a300a107c319064107b625f8583055e07b42ce8365097e160c24683ab0a263dbc575820f04d243f20f6c0a106ca0e340f6459d814212fc314847e83db07b45508f2909ea224a280c909064112fe1b280a1071a12fa261c4c3034d13f60d686fe898748f405883ac877f223429f439f818e3af21a4c94712aa169c4a8431f9222333218eccb51a1a0e4c62840a19252028218bc4fd09850c067a682a8814302840928878848728fc1cf8a3481430284121821304460c0418f830b00323b0c4bb43018bda0c5c255424381420c7474685ed0bc20c041df82430da202dc05d8f7d069214ea1dfc31d060217b40508365048612a436880ad0172121c2c284290b39090e050831d207e231c75340a18486028428080e90a7202d40588263063a3a342f685e106932cbc28e42cd8e8e45a48af87630c66275c4c291531481028605083650756021447d87ad0f42216c3e040138922004a10ec0151c41028612180a1043a0ad431b83be856b0d9429140a1814221e2107c20f22763ebc20991368143090c08c82cd095204ac1a483650142164429140a181420ad429185a31ce9148e00a8a16869336dc58842cd8bda2be2121c2430f721f12121c3650486164425f42b587560a5415a8349059a062c0f644bf802a3c22121c5d50426088c25f80310426088c0da8365075623ec121860f0c0a148c2898a0f091a17122eac365063a3a342f685e1048723ec1d58523091a090c59785130ba9183e00a8a3b147e169c52145d5941e44f22e3cec114591716121913c8b5b030c05882ee8b3b0bbc75a45998b32002a1c2cacb09e2362a1b4c96f09ee27ea1b2c36506d20e1443c459984ba05a2287c5a51c290da63fe836904260d94038838515fa04648f58f3c89fb35a46f884fd1b9d130e6b48e0a86d30d948c987fd00e23a9c81f41d183a22fba19dd16b054d0cb63af83df13410cae8299115065643720bfc53f0a7603ac2e380bd88da1242038c92906ca0d9c1c2817f0a0202b457e84ab023201c40198301017901c61b3838502fe140405882e9015a027403880b3097e0ecc1c2836702fe140417483d1015a2bf41b484a907de188480682ff0e7e165a192cf4f01120f7425f4273841e1672121c5ad144211e44f8417f870a0cb4139863f02fe1a4c8c983250ffa179c18091e9067636dc12185a2867705fc19d421b8b323e0a0bfd00d070a130c02f87fd04360cb413984c300be0e141ec921b0b4647a4166817f0691130e25487fd15f909ce1c282732326179c2618f790c7a17141e844c3870a09cc8c983250ffa130c6db91e10a1e3c22261c33b04e740342618273044a165a261c13515010f262618e288437086c1f784be865b0d9c19642af87920aba25fc7cf097d16b623b847b13f1130e7bb84c28b3b449435a8fa48b33436420990dc86d30e141b4883084870bac2c082428ad722dc4528871103e1fc401088ac851b42e47f1828d21a1152e88c905706564382296c7670921148e6ac895e8a1f184409a859683d707ac29d44bb8d4234dc8648d5a879316b425d424384860f22282c46d0a751406733807702560c921ecc63f2391004e00983d91e223e8a261ca2309aa282a245d1290b3243da107c20f1f4610447cf420f882a083a139c36706d218e4139861e889f113c24544c18a02449a25fc977063d12ee6b28d6c893b1234896448b9b86383c281904a889f3f0c834904a87b33bd42058f9c873b031c90e434b839226d406383b284e7176c139433ba07e464a157c59d1ad509ce1b486390c3e177c8f084a918f2159419685a284ab210c3cf8e9e83af1ef426c87b48313075c0dd81890b6213c4566422f8ede09cc7ed85388457321c6c284ed1b21075e27784f715c616c456d41bb982e2b120c7c70f0c1e13d42788d80831336342d88d84827704ec27b877c827729242788b36825f04bc27b8188825f323c2788a88823b17dc0a284f10e5d03ce08f80f2822328ac2d28a26817f17dc6b981448133481c6398180807b07fc1494015802a00f404c81e5234602fa07ac1ff0ba5026617b8015802a026478e40af89de2b7204cc03d0132468c0dd4099802a376a032c08701060aba00ac015007a47ec00a809900ca02ba04cc015013218ec07a85f90c2a1dcc8af87750dbe31f429d810b09f6466c19d901a81eb00540328c7d021608aa057c5f90c2a1dd436f8c7d0216466c24e4099802a00f48fd85f90c2a) (ReplayFast.packedGroup 6 0x33ca192ca0d09b227aa07bc5e901ee12b20e8c58d03a10b0e1fa83ef04a90ad615a84d709b6351215ac2b51ab507460e8857b0649083e09381a683a30744161817f041e0d64174903706620e9c19cd1f505732dcc15c433187122d2a196c75b114203ac05e41d1858615bc0e882eb058715ec0dd817f05860c966ed8f430b6208aa0ddc58903762b22190c63f0a7e1214109431d8eb60c6e8fb88a08633127c5cf812c85c70d6413642c386b2212215cce8718890ad626c8dc483fb144c8979125225a3e9420984ba82ff07f40bf82f684f72dbc2798b7483fb05fc0fe80151c6209bc2fc86150eea1bc472f8c9083fb05fc0fe80150712004c2fc8baf0c2a3b7c3ba8ddb1922042c378821f1f8e397210fcfc5167105fe0fe858902fe168400a8e9b05c61d6c45085e308da2d8480a417f83fa00543ad88a108da087c311863f071216242c6817f2322391c248427785ba05a2112c92d1b5d088e80a80f70f29087e64285e321d2159c00590eb238e1dba073c0e70561084e31f853b1f760272107c2dd0b423a6c874814e83fb16240fe40af89ee02ba0fecac90af606ee0fe87d30b4a06ea0fec4f709de2b6c2d28adc83db39f44f34197876e065a0e7d04722a507160f08093015104d630685ef099e0cdc005412b8602094c0598284824336a42d28dae82330f7c05b402d805600b42aa4115a3aa1a1413b40b7a30a1daa04fc3e70119008604f81cf0b9d004e0108583022a0d4c17f80210482004c05b8609068e0d947ba802105fe0d94304835304820d1c787814917ce051c095885e80270d9401080b70c12045417f835304820d1c787814917ce426c0098e4918ea1a74408882d11061fa44a34111834e07b40d040b78042160c08a8931002602dc447883e816f04541b280210c160bfc1078241068e3c3c0e28be70aa10286124813500ed0086494820f0232004c0108595111e1d7c2c680a1093e12ac2ca909b0642084c2c981108043046424f820f01420bfc010858b08fe18843558e9f239a1d7a010c20f014204641b2909b05fe004c01080b70b2e07f478440b7893e320c05b86251d39046610780a1043e181c09082ff02320494859824b041e028410f85c30c520d5a10fc0130242049450b4121841e028417f8365236e31d43128213044a088c090860704960d1c7ba82b48243083c0508013213600841c640b7844a15342a7897718e900864a38811110620b446d8021121d00661c284f7043d004e009909b0229004e05b857b016e0454112835318ea049405b8225022a0d4c641862b00323e442b3858d0b1231d417f87690a9a04ac08c8012803302dc112811506a631d409280b7044a04541a98c7500ba320c312862905fe1da41b2830b02320fc400c85891d3e04847bb8318824314ec7ed80bd0a7d004e4bb9187015a15ac03b80128033006442140b7816e160409041358e120d1a090c115041e04d409041fd8c1a1d7c60085931eba0cb40c2cbe7001504d68fd8917030904860fe80b7022a048409a8487042104d610780b7022a07f4090891715460cc42d88bee8243048409284ab094204d425741fd841e045430081fd122e062427441fd822a083c0928c7503fe245c309877522d20c7441f417d8a2605f209ac59307ed02de09a811505fe02dc308820f0222084c0fe802d011215542cc8e9e83fb127c255831b0426046430682ff0ebe0c942cc88548223127c17f83650b86189474f84a907c2155411e81fd0b2e10a413640b78572045417f820f06ca044413d8029016e3dd412586ae84f70444111821304f60ae40da84ab09520c84108411186ca0ae408a820f0c220bfc63a85c3023218a419c8111016e02ec28e82c2867308f40fe90b30b2e09b42ef928882231844107811518ea044419085968663281450e42c38a76231a15cc115041e245c09284ab0eca0b0c48f8ac90b4a20220fec5ad22164b8c2ee81fc84f704d4107811505720d940ff891704f6251218cc31915410c764028e4505850ae608a820f122e0d9417f8c750b8618a431282b886331804309877322be3ca45f78a8d1e0e169c22742b98d860c643068e9f057204ec0e8875f18020f7c7f0855525c608f41a343198c02184c3bd8ac9153604ec32e9153208e074215ac76511ce111424b82b48587201c278890084f709ec3098fc90eea1dfc8b486571c8a388c70f8cbd16be332468a427b8ba2101a107c353022907b602c84c2822b09ec2c48365022a02841b680151731045608a836504f613840f6836501420db41618ccd1c3a2dac1078e2f1b6a1bd432587e51bf90b0e18c81ed022a147c050836b06da270c4c187d513620bec2ff831d030e28ec60a82710b6a1bcc37883390d061c0c161833109fa0eea18ec0a106d60db40f6836886330d94050836d03da349413d8d1f0b62160468c41ed86ca005208ac36503da02841b6836b022a288c08a80a106d628941b280a106d609ec1a48f2704de045418c831d0be6269c9599150863b02841b589bc863334346388c070be64acc352411581420db41c5834904f63c9c13780a106da0d941b5811509b605e42c9827a822b33942928f3f022a27120f6c1ed063a224c4be41ed83da13cc18c438b89e613b46c54349925202841b6836504f60dac2c985811e123e5c1a486150eea1dfc550812f14ee08ac09d86f10cae))))) (q (q (q (ReplayFast.packedGroup 6 0x8e41d3817d21f2154c00b868c82fb08e41d383590482437c7d2832723aa485c33190a72002409c10580251c7a04b402a817c84730d6412090df0c1606cc2b483b5064e445c756809d04723b6c16e91090d7642141bc90f8865f144c5078fa72152421c363902885f73b6c17d432d89520fbc45e43258bd223ac0da432183b60a9a0bacab3036a404a064c17501910c7606484850a290c0e30391ec860311dc6ce42fb804a06820cfc131033d041e8b2810685b73bdc72242b98c4e18ac1e8428987120b741748289020e47d407d89db1f0d069609381a509590a2616e82e90e9a0f1213dc389074e0f2a112c5e90bda1fca111c6ab1dc5082e18380f90415087e59a8205175108460fc8300841f04c4439420b84823c3a0f6c05b046107967788060812f025c10741d1a1ca4ba41a341bb85120b2a043c087243106ce0178305047a42ca0cfcf57023e468c1f9838a82c71b7c37881428047004c01140b98eb6228423684890662070c05c816282ef18f48f9416382720f320a7c38906de0f420a1c181229a2372011c0231e86058c143812b0aae050c0bb84db1a2221b4279898f1346053c4dc417782c605dc143814309e613b4613814f191d05de0a184f316de2e040bb8660829f2fa43b986e90eea1bc42f9839b149606ca0a1c14f0046058c0a1819f0b4e2fa43b986e90eea1bc41438c4d19620e6c0d9cd5d1a921c8a0cfcf631b29050e011814f02c60a1c5eb85a717ae2dd45f487730dd21dd437885f3170a0e6c17d814282ef13fc2798bac82c7008c5d7875d043d008e095863f02ee0b746af8163004614ea0b1c17705ba053c0958d5f073a058c0e483b3016612444504177825605dc174833102fe070c3ad417782ee04ac31f8d5f0a7622840e48489017105de0a7832d02ed05fe19882b9075905de095814f1abe058c0e483b3016602e20b1c39d0c7e330c0bb852c829f04ac31e82eb02c6167c8f98dcd029d058e0cf81b302c617e4561817f0eba292c590416382c62df20d9c5930aae067c68881bb036616045f487750de217cc0e88eff149635745af41d1976a305458041b397d21dd436f827b0366318a0ddcbe90eea45a41058eff163a40ac58a41b38aae09ec47b84f31dfe2c1a0cfc12b05d618f46af819f02d247ca0cfc12b05d6357c27282db0662070405c417f8eba2d9a0b1c75d161d050e35285ab104a0cba095c013041a03d607a809980da02644a2411d82560b5204cc013023a026456684f11b19026608e801f17d21dfc32b87750de21b7c3b985f3028613c404c4143958e2974544854511dd026654d820d0132323a08ec0130239023617c808c823b0834277812f023a3c740a28e60823b0f9417a875f023a06cc257401f803e063a031c16302860c7200fc06d128a007c1ac863f1c8605fc031875d168613dc52a4063803e1a4c031417f803e1a4c106401f803e01b40bf836f11421d6c23691552316148c085875f07ca251477481bb0ac604ea0bfc19f00da06ec6ab920302fd06ee009820c833f004c0368f97041a05fe30a87750ee645a44a281e51e3a0bcc211406397d21dd409d830f0419008e31f81c90a7e118c2418022803f160403190e7070e167c17588e30902486c00f817f02d232da0bfc485070e167c6bb40af81ba1342031c06d00c6004c0e8406380c60e44175863d002601b4057836f06fa18ac1ce8021090214ec19084fb03921be43488c7d0ebe042c1f2820d02fe38645ae8e7b197505fe0cf85630ea2227459040af8b263e5c009806d015e184c3ba91691a2205fc51781bb061e2d8c7868b428377004c0dd8be482ff04ec4a28eff041902be728821080c707b4175817f00c618f42c980af0a76144410840af8b2601b46888f970026184c3ba91691ce204ec0578a2f033e0c3c1f48bba82ff0bac031817f03db004c03681d19e523cac09d8eff14c106ee0098bbb1e1a3bb20cfce931df6388a0bfc2eb0b2618f4009806d079a18ac2e7848502fe394428e417f8c7a14ea090c9050f1102e619c833080db15ec03685891bb60e342d38f4280db16340bf81bb0b12067c0e880b90b420e3c032822307ca089430086150ef61dcc323915f0dc207b403683250242374c6b58e2320de36ba036c01303a2180430a877322be1b840f681bb0b420e3c032822307ea05fc1f7879f00da0d243eb823d1eda09bc2d38bb5060639cc4db41ed83da0db4810836b06a613bc32943539ba237cc4f48d1c844b0fbc1fa849f0c1a30048568b9f070902e60dd8589033e074405c86010c2a1dec32e8353071a0894036c6010c2a1dcc37085a700d908961128121824216945ed406d9a960d94277806c871b40941b684ef0ccd0d4e1a982ae817305fc0dd8589033e0744306875f180231f436c8f5d022e0e1405680b9075e01dc1778e5900160e342af8e9e871b0ccc19f826c870b0fbc0c28254833f2d1c8d1811f2342128c25783f5033e08bc1c28f14833f067c7f791910a7d0e2e11781a6870b0eb48c881c30a710db66d98dab0b62369208dc11b19490dae64f8cbf191241ec6544353877213641a943698a0a14fa1a4ccf90692336c2d88cd88257015409541899b822c12057c6010c261dcc37080af03120d9455640af831202ba1b2cda31b0e41ec6bc435783f648421a4c4d906910d4e504897911e627b21a4ccf70b56) (ReplayFast.packedGroup 6 0x19e201cc4a90ebe041c7d94007a306436a001d22f2015000686f80071f0600e47f190950006437429880e321a607b406580b121b211642df80df0df61c94000803b0cde407c0d58eb920ed00e684a80071f0600e405781ed00064374805866523c6018486b82d1012101860038f83007207b4805866523c6000c86e80b108a21c8426980fa800f43640708fe321be02bc00190dd00c2435c00382d188920932003c00321ba116484a80e11fc6437c0f680b10e7a1ca4393928f23c6134c80f82d1000e0ffc25884b9208a055401242d181c23f8c048909480c342540708fe303da000c86e8451008a1cf4394870d00c109367c590da8123032c05884d301f6024205ac4b103d102be00190dd21c202bc29390de815f43840578fe3212a01ec00190dd08b607b406580b50ea61c9423e8449254e436a057d0e103da000c86e80e321a6425412690db010216fc05742cb8966437a126c0b5254d07b600190dd039b437c0b2c41121b103ee07d901e820707bc8684101882a436207dc1870316039671e9076815b1d8483b4003a1be032c07580e901ca3f8c84a800321ae3e0c01c841b201602b433291e321a602cc07d9077031616ec04790d1050e2a1207dc66301ca3f8c03d9095019603ec33781ad258e411207dc46721b102b633586db0cca478c2b690d3217209340b5828f203e061c0c582cb20ee073407d88270ec20082001c0eb21a603a47c180e51fc600e403d909501963b9486c846721be105480586630cca19ac90589270cde478c36d90d5036206ac0d690e120ee411400190b902d60a3c2e64003820203a4056800302ca1dc476d860d067a07b442a4003820202b400184b1098e13141ff83d311ad000e08080e9016202b41688103068621541ef81f300050b663cf834c85ab088416a42d78ef20eb2114c12904510b1e1ac8e42849f37bc2778da683a7035437f417d82fa1faa0e1c013176904e604d811f112102262cf87c680df2ee42798bd8800b001416e806e800b0dbc1758005081209cc2368089206e3aea002c36f05d20bac002846d011240dc249408989ca14f2002c089000a0dbc1348f6a811300141b7808904d23e7a044c00506de0224052c2690ae209447c1408986de02240028187076a100438b87190b6e477c05281390a623e94298824f04b614ca09ccfa3049e096c86e8ec9218d0226002808906de0b747d0806f85ae2db2002c08906de061c1da813900de19a42db8005014a070c89485312255070e1b7813900de19a42db83b5030e0014052851f03a606ac33291e30cc6482c0e181e90962144a0e1c36f2246019c0c38e570a62400c858908e800b0dbc09c90a306de001412890948273035406c90a481130e2416e82e9011211bc09c81c316950a9601a879f201d0a060e4869082f305e4140428984fe3d220bcc1791a761624144424b844201b20bcc24b1a7a35142d58d411152092c69e8d450bf632040bc82450b22350a122c39514d21d7437c865b01b606c42d58ef882f3320417a824b0aae35142fd8d3d19a20a946a181790c2a200477f877503fe2cb41ac86f1070e16ac6a0894d21e60912152c5910513350469f85a71a890a060098b9c84ff07fc036424b9a7e35142c085a71a8108b61168219006908fe2b884671d6508ee040845f2535044625584af0946044211cc8bb09590896011801483df07bc009823084170dbc72141a7823e04c40d341ed898a131c8c2405780ae0a8c16382a522f507ae22b84470d3506ee91b920b097a11944cf867a82fb2fd43d340d181661d0a02dc9eb146e0ff4506401f897606ea00bc35900b618fc00b88a701a2007c08386ab025a03e41a283a502f9007e02d8017047e18fc00f817d874e107a00fc359114e034431f8943047a07b42ca801f0031034625584af0bbe128c1f981b31dad016e1ac801700b60344083928881a3095c02dc0170b0a034400b817d06b2041c255805b074e0a240c7405b86b20ba416e83451db603e402d8389024e3f5a0ddcfa72152438489380d50009016e2ca8f09025a016c00f417d84a2034600b859506b203442c9826d03fe22fc1d381070956042c01283270a26090c60886010c2a36fc5e241078bbe0892068c23d002e041c068818e829b1d745614107917e0d641d3814d0712068408384aa829b0d641da9201065d03460938ee2802f03440be80170c7e0e940f5853e81a30d6406880170c7e05f41d3814d0782306a0a6c3590c7e390c30581b3048209b41188ae50036016c0a640d182fa005c1ae83a7074a0d64068863f0572165c8cb831c829b053436484ac82fb005c31f835d06b2027417582d90a7e14ec1bd81c71d5a165a068c2eb0b2d008686c846521c1005e1ae8359076a0f2400b8187071200841d380d10b2e09040be8ec7034e049c03b82e904c61aa20bec35907120c9c17d868c81a30e241ac8c0480430d6411c894d0b2d005e1ae83c906b20ed419380171d8e3fe401083a5214e033c0be85690c1609040d990df01a20a1c16e81bb220503461ac83b5064e09fc87c823b24761b5c068868a82fb0f24763859705d610d41408feb1306098c00f402186b20f2411c859705d6027200bc35d07920d641da83271f4a005c2cb85bd0c7a0bac881809d074a390c15c828121f200843df8feb21be260c125801e802f0d64193860b0482)) (q (ReplayFast.packedGroup 6 0x59402b406b80be3f8c217806121ba0084034cf8301b2013a030cae121c211ac86f8ebf246a435c86c83d301f5017e003805f087e12ba02fc007203e0664008404fa1be436c003901f1f0600ec02790dd083a01ac33485b900af149c86c84b309b9013e86f8007203e3e0c01d80690cc6482c21f90d7066a4362022c7071a61010e021840921720a3c86980110b961232021d0b9051e434c045828d0022001c00084250b960acc1438b9b05de44d455a85a71575004602290d300863e0c027801100be159410d8695050e0a2c081404584ba0042021c2630023004485c90dd01a609a4869828f02d619dc36d85bf059d004600884751f0500460218f83000e407c02b80ef208a03c483b81bf00224374069804101160004146843900d2198c332920b23c6395c86d804508de436487082cb0f5d015e86e845321ba034c003901f00821ae2027d0dd21ae013c02ac41721bd013e86e90d7000e407c39086730cea034c72a801100c1011620480010436172c57740439f0642e480e90d2807f001c63e403981b610f2018c007203e03c421f90d7004b0cd43898e548043061c0e5400d8832091c0f54007a1b2001c86b90df0042003428f840d095203fc0129045097246ac39a923703761c6c05690e0804b003400384a901fe1d7c86b83d521be1034010851f00021e0c84a9077231a43847bf81551f0600fc06a806b0cd216dc4208044800f437c010800d0a3e436400390dd11223f8c01290db006200e47c191a7015e19a425984b90b6e438482281c7212a210407240398062436401290db08be008400390dd11223f8c86f800d0a3e109c0589045212a12e406780cb02f2062c265851101c900c686c8021000e43744488fe321be003428f84151f0602c41318269208a425485c90d3035a010c14781970e6e43540c59077038238f2012c007087e4372003d0d921be104422c8021001a147c000800700620f7486d88511fc6034c224803908fa3e0c3948055251e02d2003d0d9009e01547c190df082200940038fe280ab436486f8411027e014e2148178809f436486f841108e6003428f84b109ba1cd490581e921b6460c29c4039a1be10748d3866d0c5e19a42db80cd0042003428f847d08b643843b0810720ed009600082530043437c00680391fc6008486b802521ba42540cd90770356147c0c380dd03aa1a9c2b684191f064a3c86c873b096204fa012c02121ae00e47f19095033641dc0d5800d030e147c0128f83007e03540ea86a70ada3a240354025a1b2008486b83d521be103401c8fe3212a066c83b81ab033a01540c3800d00023b9491e83fb004a060c8bd918d21c1009628f800121a6036c0ea86a7251e0cd4870846d08561242010c0391fc642540cd90770356061c0068025004204e47c14021a1b2147c06a81d50d4e16dc2b68021217209f420a90de8043406477282a10536015c86990d10042100a012c0391fc642540cd90770356061c006851f21ba03740ea86a70ada00947c1821b2559009686e90d908b200e47f19095033641dc0d5800d0a3e061c06e81d50d4e19f486f85390822032c8228155038e009425884dc807300340c3851f0072435c0298f83212a026c86e8091019a469c027866921c216dc485409b813641dc84a80531f06003486f8085019a061c28f800121b210548d386650cd2478c2db81d5037206bc87090d508da22e429e90d10b76434a04dd09500a63e0c006851f10821a9c2b691a70202437a029d09501364374006803921ae038c00090df030e147c86c841108b2032c822815500a5032e0d6919d0972032c351409b8072435c08f809a807300e4071c0cf212900e686f83e51dca038c82280f9021a3e0c0aa8038821b41dc006851f0836469c33485b7020f210484a40f981c6411407c81bf0759038e07184b921b1038e083871701c64362083c187001a147c2db919d2129038e1ea840d08ce0ffa065d20b246e0ffc0088136809f03748d3866523c6395c126404584a63f8a006d0d921be013c86e800d020e0112006d0df009e4374822800d2129011606584b121be013c86e8411008a277c26e81550b7221847c140cba1be013c86e8411008a05e4065811f212a14c40864045a1be013c02280e321b210b4092813f8972032c0aa9044824b436407190d70812437c02790dd0e76049438b40e3808a102486f804f21ba000425383ed08523e0c86c80071fc6094c84a91a10a62032c5004007a34e19b431780e30966438484a873d0892001a022c40921be013c86e80010962127c86c804523421d7c0298f8310c204962dc84dd020f14c484a4045809e4364258840921be437400082531fc6011486b83ed08523e0c071c861015e16e486d84dd0a4e460c87040458e76011422881e4819712cc25c90e11a5e4112027c0010196435c07190db07ae013c66090e121b2437c07dc40d231a4252027c0cb21ae038c86d83d70002102486f80fb024a047c1298fe3008a11341f5870b0bb2482c33691a71f06013c86c9039208903ee065875f0a26283c87040e388d6032c86584a88197109406540d19e5e137a065c00121b2437c02e8ee51f6a0344246848f198221742de845521c2436c25985c90b960a8c8698fe3015e3e0c0588263212a411485c81ad027d02c60aa809a815f105428591a68123107486f406188a2) (ReplayFast.packedGroup 6 0x944139801e819702fc31c847f0b7a0d740658d67018a07f2065c269017e16f41ae809d073a471c24a87dc8193381c10282da817f16f405a86390c3e177c185858b114e2aba024c58b0c7211fc1ae8c3d01160f9404f8c590a8615643a7864d0b2a308c0248c5109aa38aa024c09f06ba31642a1808b07ca18e42ac87470c86187c2f8847f187a165461183fd0ae608cc2de80bf06ba01244d940bf86ba316405f81ff040a09b416e8b0e817f0d7404f8c590a86015c15e8bfe811718e438e404991420124045409f813e160c115409f8b22027c05ac0b50c722284457836922a9027e31c861f0bbe229c04f830b0b2a162c557409f8026027a05ac6390c3e177c255847f06ba1ce40e3808a813f160c2c88e6317c502462d38bb4811718e429d405989aa44ba02bc10b0c720572010c0210c31012e0098bcc808b015c045804b09de01642ab80911eae04c4107811f07ca046c11a8045013e17dc73085851b45027e04f8d788123016402584ef0122022a04fce610be635fa048c9f713da17dc30a8e610eea0f9436f84af1f0a042c21881810751016602584ef0116015c02c84411eae069c098820f2342047c08d81b5008a01b410c805e80b3012c277808b00b201b427c8b47199607fc0858431062a19543bf8be90c2a17dc6bf4059809613bc02b808b1b3627cc5d18d9d0b4e3682025c0b500ae022c0a286150eea45a43b980591426108c730883305e2064430a877522d21dcc21191691066012c1f285450eae024421889ef22ee0be4225809e80b3155c0a28f57034e083c08f83e500b2011411a8e610b0a37aa05ac057011602d47ab81a7041e468425084a3017e01b4116805e817f015c04580b51746378c6f285a71bd102d650881450c2a1dd436f806d09f207fc05a8ccb02160c5421840b580da075c10a82271a561fe2045c0b502a217dc30a877522d2022c78e40b582a21364556858d1289015e0c78057016a3d845a38f571bb602fc1f28e611bad02ee0c08c90816b13cc27684d71ae1015e0c786110792062415a811f095e02d426d8056816b17cc1f28e611bae01b427c81ff175e200464840b180262eba057c0bb0f9902b624f8312814b318c64840a190662ed204dc8690451025e18787030ec614ba048c83300260814218408f80260dda045c03b106501ae2c88b9a80d30e3c04b406180a2028202fc059045d015e26b817880ab01340af405384fe318a027c27f100101362c4857b055d012623691548087312c70583971a0d010624f82228007127c0368c7d0952044c001403f9ce2032201dc1ff013100e60ff8786806340ec79a4025927a25542d8894680431dd436f83150419006e5da85b117d9004659f85b11679003647482ac800f004c5bd400387de31aa000d0950002000c0d8800721ba004406e852b1fc6003486b8851030e0754353800721ba436400d841121bd006e00d90db07b64a3c00390dd004a1eba006c00700223f8c00190dd0a56006c86d84610362111c0068f8300aa037423e872b0b6e00840ea40258596000a003c025000e00c47c190df0036436c00184610362020429481d28063000c86f8529000e006c86d84610362020413490d301b61bfa007c03b20163b743f04007800e407c0c3819311223f8a001c01b21b6000c22f90d88007003c86a81af0036436c0408007203e00fc7f18041019e064c018800321b20f6c8fc88e5014a1a8c01c90d28063437c01881011f0500c601f8fe3000e407c0c980cf0062435c00790d5035e006c86d808125e21bfc8f1851f04c6010c3ce403f8062435c87080011dca00fc20481cd21ba11b480c8049112100fe00790d5035e006c86d8081000e407c01f8f8300760354001403f8062435c00790d521be43840008ee5007e437423690191122109c024c38f205e45ec247403f835e006c86d80810002037429880570dfd00c60038fd4801f003c012c007095d003e8708025001e3e0c21381c9000211b434890d104c609a485c90d301b6006c86d800111fa1b4a007d0df02020354003901f007643840e48001004a11b434890d1201619948f1800f1fc6064c04785bb051a0974869400f8cca479433186c10ada0354003901f00760724000846d0d2243441c8801b21b6020c80c88910a7a0a1c0c38e8521a6438c7c982791c9a003c0d5810e804b437c00d90db000e407c00090dd002214c47f180251f0600ec006841d20161bec86b86630b7e016436090d3247a0a5c3a0828721a242e40f190e2804b437c86e801b21b6001c80f90d9004a435c223806b0061009621480248063111c024402584d200447f190e121ba037486f8531039a436402680010036436c04090d301be16fc0de872d17364a3c36d81e905a612c41da900923690046003901f0326004200dc05f1fc600c402680012436018487090df21b212cc0188007203e006c83b80f1030e009486b803f087e43740b2805280630184870801b20ee017c7f190df085e3e0c027806901ae4374869874121b2105404581870061022e25988910132435c068833480c33cb400384aa80af061c428401b80be3f8c000805721c201840c387610036486a030c06121ba437c02b90e108de3afc86b8007203e4b1c82280ef1caa1a1c905825921b101ae38687290e79015e03090dd21be149c0359095036203740ea86a70cfa))) (q (q (ReplayFast.packedGroup 6 0x18dc483808e812b16442c5892e811f01ec03f87b10f4a1eac3c086f504be1cc414887c90b121f42045c01f010902263c282d6804f009c09e4085921a020e27788d880ef304c3c0406f91ea13bc4624065802605340098eff175d01868ed85211e0d017605d8bae807f003401680150031003624f84ab00ba468c00d802d0c1e017424f84a9004a00fc094801b005a003481d83ef0c12165a006c02d0ffa003424f84a9007e04a408b8133034a009401a806103f238c401840618c12017424f8133001a069408b87fd006a12a4012801b0e0e08640368e2080bb127c0998025234600340d2805d007e006c0168177011e00548df83ab1732445c7cd841d0b92445202ec07701c2068a01fd1a3005a127c2ed83128037468c016849f0c0a354a006d1a3005a127c876800d0c0a133a006cc7d0252066c08b8127010a468c012802d093e00fc00d86090a2e003449d80ed0fde0c240f881f9157216844a7400d826600b463e819b007e006c0068015075601745cc8f1280bb021463e8127022e145c3048129033600b424f87ef061207c454f400d813a0ae4006401b8ebe006c012859718fa006c08b91a3010a0fbc116806d048500fe8d1802d011e31f40cd82dd007e0984153403fa34600b40478c7d03360b7409988e9079a189c1308bea80370b8463e859f033604cc158811700ba0ab401f802d0e0a018431a862103fe049c08b8085006a04a40b3801504de3d64252801a80c345cc16b800a807f18f41728c7a806f20e47014029826600947798b88804b00b40128d570b2a00b401b8029004600fc6cb4029807e00a202ed2f9056100fe01b869f0ebd00de0998037007e0fe42ca802d043900fe016801500521654009875f07ca00b4127806f1df61d4463e8655021606048cd8bfc805316543af83f1002600b424f8e05148e00a42798ea918920bcc5938658805330ac5938ee0804b1d7c8d1818f004a468c0148c7d2346009424f8037026602cc3138462805302643028018804b00b401b8025093e47bc014918517f100a68d180290282044c0848587099500a60168037004a0fb40ed402587da0fc424f802b00520dcc42b803f004a1ff400a403f893e00fa012c605004900fe05b8013061100de016875f1eba002c13b83aa805b00fc016875f07da00dc2218598806f00b40578065007e1d7c306849f0b0a0462016c065013e00dc02e802d00c205dc2cb40618c420b1a016c03f04c200fc032849f1e46183405781fb0082461401b81191d3e00b43fc405d80260d5a020c06101d900de032849f015e00dc064403f83f60194057860d093e032c01f802b010600b44ab85ee807f0174045875f07da127c4ed8c7d022e00d411e849f1d1e183424f84cf00ba022c3af849f13b60fb40208149019a0b64133849f00ba01040458149015e027c0328c7d235a1d7c1f680cb13b6045c01a860d1f1606140fc810b019a3a7c2a083e50642022444d8095057e00fc71080bf045608d47a340cd866e4b8c944826c808331f401b805d015e032c0328e9f005a1a4c8cc804103ee1d7c21482dd05c500de057860d093e178c2548f5d0016133c09a8341006e05a2065c58500b902d6872889a80bb31f405a805d00ca127c05786230193393c4d040b580ca017404f859f0b2d017602e860d1cb101760998065015e183424f81470ebe017405a8fb901920f7485640b381660472064c0ed24da002a032c6d9015e032474f854d02661684110806519ad032674085e311d602bc24f84a91eba002c24f81fb019203b48e280768193178c09a409f83f61d7c057809f0c42178c23f849f1eba04d204fc361013d02fe5d78c9103021b8c32285591bfe381c2d88e00813f02bc306875f07be3a7c63e849f0d5604cc0098319022e007c23f809f10e6189c0f981f903ee0b64154917f056e05241d740b3803a0842057c75f01661b641828307015e020c01a83ed03f63b1c2f382c30c1a127c26484cf02963dc413991be8037093c18f8d63003502ce36c8305060e02bc041803507da07ec2f382c305fe17ac306849f1cb22abc0a5833f07f611c42ba8596815f0bfc24f80af099a3ac41ab40af8c1a127c36c8305060e032c01a84cf06660cfc05f82ff07da07ec06483e50bce02bc06680770166098c19d40cd891a09cc136815f03fe24fc29a8b78815f183424f86d9060a0c1c0658035099e0ccc19f8149017e0fb424681fb060e183416f8ccf00ee02bc13982ae8197032417f83070db204cc4cb8e7710e6470a064c3050266168416a40bf8266167c2f3860d093e0b8415684c9099e45ac0a480c70a3102d676380e700ed027e01a88730259022e009921080af43fc88883b7214501260908f04803f0dc42c880130092007c2184049803e0d9c05a8bae803f022c2c88049003e027c31c847f0b2a162c0af8dc907fa28ac02b80b51c0638248a48ad523020c048a240578c7211fc6e484d5016a380a024c3e5003e015c1ae80490b2202fc2b18b0c817f18e4721404985e6027c2a183e500ae3bac188401f813e16ac2ca80bf003e289431c847f003e46fc04f8a0d07fa1354892401f817e007c71d81e6803f18e400f8269017e0124179809f00ae187c2ed80cb057238fc5ac858b0191032e06586390c3e177c23f84d523422a1a00fc0bf0b7a18e423f835d0a463b9c6b3809d018a) (ReplayFast.packedGroup 6 0x2f1c11280130d5a24fc0478b9b0b0203046ae8b78811f2f1c04a877522d23a4c1f28545002624fc3b98557011e00b40bc85f722ee2de2047c5a7011d02ae1ca8142807700ec63140a780463caa002c005029d02961798404814702945d7409d8bda0bc43a54095812a011430c409597d2000c5f484f109de2b348d189fc80f706bc22e80dd074602ac03d408f82be019459a40518b120d6c57688a70132092402890bd20e607c4118408b9626004c645815f191a3bfc5bf40418bce0104769400980120912044c009047d021600486fe810700240ac4081801219c203fc0090a1901f6004929a80f70024380407980120b9a03bc0090b6501be0049246807b0c9419684aa806b160c5e54029979e2d3c3ae8de4804b2a2c27b8c8e80372eb427b8a5e8007006c6fe80030b2a354200dc02900362d4c012875d1bd100960018d5107e214dc13f80031aa20c5432a877f0c2a17d42bc8df0803701e40018d510ba600948e786150eea1d5c8b4877304120a1c6c68df7008a328421183e708960bd40464003806a37f4001858b1bd1000e01a8dfd0b06000c01a8dfd1432311c8ae8de100262f4c03783e51eae01da001cdf1143200d46fe83750026000c01e818d1b7a1d1400d8f5080ef13d45714035806a37ec85580351bf6000c30c877522d216246f48f0d1b1900d650c8035064e004c5e980770af637a403783e91b1901de00186190ef6197403b8d0500f62d4c8a984791b1901ee12585bd0c2210242cb403580262f4c3088a19188e00d47a4827f1bd101de50c800300262f4c30c87750dbe01dc0ff806d1bd208145a98ee91e8501de009807717a501e61258de880ef318c6564003943201dc6f480030b1637f2001c0771bd2245426c80031b7901de50c807900ee311a03cc07b1bfa45746f084d500f101ee26c807983f636f203bc01317a600d40098bd30b0637c42a180771df60f9425484af0932042c30140779be21d1c3a8865502f500f65e9803516a6081478286e30c8a391401e40358812155c6fe812b0eba00d2037cc4700de37f43ae8b53005a36f44448df680df10248ad915d06c618d40fd8de11bf636f423d84d5093900f62c18df0806b03cc5a9402980262f4a013c0130109003e08581108013002446784ef12050026004800f13821d643408e9307ca1ddc30c875f0089003e004800f004e01f403f894b17d21dd4378838110f5009e00480290eb21ddc01340298052233401a85a70af624ca01ac009001e00a4466807d00fe00d42bb893317d21dd4378838110e900d6004800f076a254c5f487750de2020a014c08100fe15242cd400f8012003c013c615001217cc0518027001217cc4424027801217cc2fb8077123623c2007c00f004e1dd4009807911f213bc4644027813a004c3ba86f10f0216245e6400f804e00a401a800f0012008c4958009049600d2007c3870012008c2d38933007a18fc007403d81663bca01ac03510321dd4378807f105e1a9440d4035807a004c01a403d8eea19fc03f807b052607fc37887810012008c0368874806b002401187750cfe01ec03f8845007a01b4004402980121dd43ab8029138200d43ae81c2806b1dd401380290de201bc3ba9169005200d403cc75713821bc403c4085805a005a03cc085176900d6059807900fa020403d835506a20bfc3498b09042e07fc722855b119a150430585ef006a42047fa819b242500d630580fd07c600d2037c55700fa01ec03f881b0f02205c1aa83510d262c240f78fe720f23ae40cd91ca8053004c3ba802900de2ed43ba86f1010b1e0443d406f8b4a15ec46640298de2004c3c88844804f0024013877517d2227a013c6f1002600a2004c009004e01bc044882880df002401380850b0620bc2d588cc80130024042806f011613d42c188cd0b562492045c00900de021427a8591123901be042806f0116023c2c188cd0b561f62047d15d0b06162c46685ab10ce023c499408b81160254047c07b00fe0992045c08b0b22218a045c59122ba1f42037c0850026160c2c8884d119a16ac42540098012023c004808b00de202a045c00900f6022c3f680270fb601fc14886cb231e1e043f3406f804e00243ed808500f601fc2c4857d1006233439882050a861bac36740278012009c48984f1102500a641a878110d5009e01384f109ee2302013c009014e1ffc013864f00dd009e042863700121fec013807d010213ac01487f480df1bdc03740a7801213d427687fa8147004c426408f80261f7a044c5910109020e03e807f10fe0e0444b406f8012022c03e807f0fce0e043f64009801224340418009801201ba007c00f124901be3cb806e801f13cc46f4009830e022c0518009014e01f4040807f0a3e18dc047838f016638dc73a8089053e02dc83e819b20464264057853f0812003c0ea8f8f0d4e109c33a8e5521f502260448fe9016f18dc05b40898c6e14ec03d8081011225c41c780b31cea0a7414c8fed050e147c0c380bb1ffa07647ee40bb8f520aec3828607067502261c78089034502de9798f20816704f486780b321ca0a1400580c7254d02ce09e92c7010201fc7458efd0d2e2b84781408f8116004c04740af8c6e3f3c1b486bc811f16540478835106e205c41d80af0b22212a057c07b00fe11e414882c51c6a170204fc637039d02762c4887e811f)) (q (ReplayFast.packedGroup 6 0xdc0128565002a00dc0ff8013095e1d7c085804500410056012824b002a055c0098431004a0a2401b801503fe00f4085803905ed00f618a86550efe2fa44d940398712337431f9135247a1d0478b403780da009201ac4ef0005009601280148053140c0014025804a008c5fb4025804a055c0144025804a029c01280231e4a0094011803515d2207201ac025004600dc01280230b4e366c2d384f31c010096014837f00520094011804d006a386c6d0802318b217e430a8775070e11e414182c11abe0e440b18cba806b38641fd843509ce000c1ce92a71b4210cc13583c680530094011809903fe3d246a3402580e2008c6a7400989da000e00480030052009468140298012000c03b803d19fd002600f800880370fbc1fa879e8007004c0018009006a000c004859100ee2f3a001c0090052000c02783970bfe0bcc01c801b00b2475c31b91a10932023434485451bb5023600d91a30012160c18b40598052000c02785ff05e600e400d8543234202ec7ab404f801216440048595001200e4027915d011a0d8c00d804d234637742898db9089e0162046c039009e00241b1915d0006006c8d185130b2a160c02685ab19aa37646b4805880ef16ac001404f8012000c2c88583188616ac62040298036002401c8029009e18a48eb404f8036002408f91a30342392c0b0403d8b06002201cc0090b22284c00185a7142900a60148a1b0b160022014ce95001100962c880098006009401c80091dfe01da004c0290b1200e4004803d04e200940278cfd002639cc5e4403d816600a201cc0290b7a00f405b803d003600e41c78025012a1dd437886df009e01dc63181ff00da02ac67e4077807a004c04b8028807b004c0048025012a1dd48b4802900ee023401e8bac811b002401280950eea45a474983e50a8a1dcc2f9917680ef002401280950eea45a40148c8f007b40ac01e4039962e013c592802514d202543bf865725ba036c3b9915f1e0e06c401485bd001216d403b40098072002401280af038500e62c48028801302346f180250052160404a877522d200246c38deb1e1a121c0264009813e006c0068025012a1dd48b480c9004a00a400d85810be636046488dd900123c3478f8baf00720132064c0950ee6457c2798c8f23a235c204fc04f1a010236125802480530094014824b0006023404f80130b4e2f3a04fc1c3011b006c014838f050e009402780950eea1d5c37886df22d21dcc00185f3013e340c6f98de50ba61514749820907ca36242eb80ab07ce112c046857e813f032404f8ca681930094001804f003600a41c780950eea1bc436f80ab0b4e3402014c0290192032c066809f16990336012875d013e378a065c0cb000600a401280950eea1b7c0648c630b4e329a065c27f004903260148013176a027e2d38002805300a40098bce80530094185802904fe009404a87750dbe027a05fcbe90efe195c3b9915f0eea1bc49038e7314d23c1c96e81b701b611a48f3409f98c632a2027c04f017e286c04f82dd009e02fc651801317920094001801b0712357c1c880c8813f013c05f8ca300262f24012800300360e2404f8b488193058c476409f813e378a05fc02500360e240118359017e18fc63f83d904f605fa05fc013175e32440278025012a1dd48b48773000617cc6ed80bf0fed031e3598026809f013c012801b0496155c0098003071216245e78b4f1be602dc04fcbe90eea1bc4735914d1cb9013e01280030026169c5da804f194d00f62c9804c804b000c00d803d001a36ec2fe801317a232ac17a80251bce37d42a2809f0dba06040858b27095e02ee24c83e50dd9027e0128de7007a006c6fa8545001a36ec2fe801317a232ac17a917d09322c9c0c086e30c8a108a01ecd97003600f4026819f142d00f66c580251bce0fa40098bd116a2081429a8caa804b16246fc80030b4e37d200dc025003200f404f915d003629d427b8c268037027c01e86370036031c00187932336042c25583750bbe47b201ec96509ee27ba012c12b002608340a2802515b201b42c481ff15be18543ba877b0dbe191c18a810b18fa332c2578acf0af601341f284d915b641bc55f40259b06009404c821909ee27bc461803c804b1624012809903fe02543ba877f0dbe195c18a80bb09ee04ec0ca8ce2818f009454d40c181b601da05fc54510b102ee27b8d88816f32a4059c5891945009600d801f0032000c04c81ff10020092057cb4d1dfe378a00dc0130035027e5338ad6812f16245e4408f82562512045c4170099015602a85b10b4a386a035ce110a1e384a02ac30d1c2d013602a804d00262ea42c88055002601345cd85ab0b062e9202ac055009a01ac04780af166a022c66f804d012e0c3c6ad8763013d02be026806b015e16ac02685831a5902be026806b015e13cc02680b306c2160c2d5804d06063552059c08f16560b1410282ed0e2a2fc2057c08b009a160c2d58cd8811f155c8df80f31559022e00f804d978e004c047804d02be02543ba9169011602845d48bb503fe169c5cd91bf17460262045cbc7009a057c07a808b01e646fa045cbc7009a057c05785f30eba02543ba91690ee62ccc749854507ca45dc04540af82be174c0ff809902be02543ba91691ad63a4c1f285450026174c10f86df0ee600342eb81790bee45f4646408f80aa) (q (ReplayFast.packedGroup 6 0x13bc01185630041018629d83690a39005e277801680bf140c277801c800b007c00c875b0c7e001400f803680b30e5c0be4055a02e0e7c24a404d88420132029c40b00990146208804c809f103c026404b88260132022c4150099010620d804c807f1034026403d883a013201dc3fd009900e626a804c8017002c16640378016285a019c00b1bbd00660058018805f002c8a0402b8016365a013c00b11b5008e0058b408043002c5dc401d801635f200dc00b19dd005e0058db0802b002c6da40118016326a007cdad0017003c04a87750dbe002c009820d00a604ba006c05500d5002e0058589001d002e001800b0036232c00b8015049613bc00680950eea1b7c009888b11aa208c41e88d100a6169c008401b8006003c011806d044e08540da81ff002e005404a87750dbe004c277817500360074305802700a6008464b85b11939009e0098bcd01222eea00ec0270bdd006e03681ff002e005404a87750dbe004c00d809d179a00745da402783fe005400682610081008e036824b0026158407b401d8af6169404a87750dbe004c01040178b1a003e001800d012a1dcc8af87750de2002c00984ef19ce324c5d880391b41003600b800d003a0e2404a87750dbe004c007805c803b000c81e800d8c7e14fc00e8359114e02543ba86df002602640ff800d003a0d644538099004618fc00b8369004e096c25f80510425009e5768062804700741ac88a70b1a023a00ec0150ffa00742c6863f002e023c1c480b8803b00542c6800b1435005e005824b002e007401b881c803b002c1258944802f005c00a824b00163ba41b780751d4a3caa00bc01d03fe026416e801d03fe005c470824b004e3a0c78a401d802e3ba404a87750dbe004c0514017849600b4009800b008a00740ff801710ee211c4008934802f0d6401680131e36005a00ec359070e0b740098087002e188c2ed85e7055206cc0e84011864e02543bd877f0cba195c8a9827500f63d92006c3a918c610c2005c0350022155c0068023012a1dd48b486df02562774005801d0056009c0ff855d10661a3c05083e511a2182c04e803c804f0b740058087004e1acc05a820a80570074095800d012a1dd48b480110942128c16e802b010e01a40da402b83fe076c41988d0803b0034011812b0022155c01d85df006600bc015801d0016009c1ac82a5258e3c5201dc02b001a0044095800b0046155c013886d064500360958225012a1dd48b4800d0bda0bc417f803b046e2ed201dc0950eea1b7c8e9400d807e00340098011071e169c01d403f807e00441c78013007500fe04a877522d220cc0ff8b29177602543ba91691d260f9464e80950eea1b7c598403d847217ba006c03f002204ac0068581007a33c467485b119d500f60058176801b0044095800d007e155c46a8ced1b66008c0058037007a0e4416e80c6807f012c01f8c9c809700fc0258db30b0235746d4404b807e004c5dd403f876a2fa43b9915f0eea45a43088011007e012c02785451d2620cc1f281ff0132026c64885f322ee2eba027cd791b26474464b404b876a2fa43bf86570ee6457c3088011007e0a1c0258d79192e3c1c83392dd0a12141c060404b97d21dcc8af87750de21b7c8b480111d2620cc1f281ff0132026c02583fb0b02179425685b1021632540c08bb28097326401c8bcc807b35ec3c68d94807702543ba86f10dbe325c5da8ceb015636ba010cc9518c62eca008c0110046008401e804b00260d6404a87750dbe450c5da803b1639012e009803d012a1dd41878bb4807b004404a877522d220cc0ff8021007a019404c8ae912f500f6010801105d6008c1ac80950eea45a441981ff10920262010c03d012a1dd48b48773002600845e68b690be6012c2a28e9307ca45dc58f404b807a2d94010c04b007a02543ba86df22d2017c0c0810b004222045b340218096004401180950eea1b7c6318209007a06041ac86f122d21dcc19385f3009e169c02c802080bf00f459085a7163901661208001022a2bc407880828097004c01e8091160500f60088023012a1dd43ab86f122d20c3c01e801306b22ed40508e930b4e16a42d2820704022f94120800117163b2469382710d6e112c1eb843b00fe10dc17e8173070500f604a8775061e012a01cd2071e0e138c00140118072004402c806480731d74008c011006a2c8a008c03900b2004401c812b007a2612027c547055645f2008c011012a1dfc32b877322be1dd437886df0072147c09581870be6013c58f805f0cb60ef414183990b5e0374042405f802200e40958225012a1dd436f86f10ee6457c0278b1f0b562c6c1208327059201848e083990b5e017a030c0110072147c09580950eea1b7c378877322be1dfc32b804f163e0b240c38631077616bc0d8808480bf01e4000835f0751013e0558f070c52444a01cc0950ee6457c3ba86df0022004c0278ea31922169c5d780390145013e5ab8b6900c22c7a008c12b0b02013c0088002809f017c032830f009d004627780111685017e3ba809480b304ac027c03d125210c201ed1a31eae017c0d34039840602fa005c00b0c4209ac721400b81da0ed401c829500160b74143834f12724a9495392f3079e11540b685bf00dd00e61e18798806f18fc16e8d5f001a14ec0e4831a804b00d4670402196be2d942d58b66802b) (ReplayFast.packedGroup 6 0xa0024000800700fd0006014806b001a000c00580130001002e00584ae801b01ec001c00d0006001c500400380d600340018011001e005400d880e802b003403787c302f9003e001800d002201ac0038ecb001e146c0be40118022002e00684250015004e2128013002a01ac00c836920c20084018401180d612bc01480018002005a001c07b016201ec648806b0616419400e8003003e008c0b7817102e600442818027227e42bc89e878b0dbe028c02e804721861c42011d08b211a237428184b5096e1bcc3998c50803f0034725817c803b0034289400182b6000200dcecd0001006603b8000802b01c4000401189da3662003c03300010016015800180520014016800f010a00340008005005a0054007802500320314886800700da00d401c81dc800f00040128007007616ac00c8001004a004467d4019800a00b400791910106006c00c8257000a00b40748001002a003c027801d09220e74236854a8037006412b8005005a03a40008025001e1244236801a803b13ec00f40198002001c00a8d6700c216ac0324001801e00048e38005005a0e7424840018002003c002802d00f21232000c005005a0074074800f017a007400a801900ae41ac009801f0046095c0004023897200e4259803b19f62ebc53680430149000666a857100010076002802d001e00742918055003e031200ec019000e3b2c00e401f80ea14ea00ed06b002a015c022805b003a12e48248f54803b16ac66a4019800a00b400780eb091a124403a8368800f0014016800f000e031400e8019002a0034082801f18ba30ec0178c4e803f0014016800f018a44340118015003e0e5c67d8dd5005f00e401d91248047003c88b90a102fa44642948dc2803f335402c8e26800f006400a800f002601d402085df000e389c5f18c5d05e612ac3c991b2800f01d402085df000a00b403c80190042003c25484ab0a760da41f2810b003e315c0038c3b0ac600ec58689af2342148c448807304c609a4153828100ad007e03a80410bbe12ac08580790032003c009801f00762f0c5358dd4803f01d402085df001e004c00f84312342299200fc0750082177c255810b09520f9429d807900320014007919b0dc61e4c3238a41009a019c2914019800a0054007801300be0124031801f00ea01e402080250bbe00ec034853b095212ac29183e50216019c8cd80190099007e0078037002a017c002802d018a00fc0068025221a00ec2604005801a00a4002847300420054007801300460f9403d80870096014401e85311f3e09a487f802f00ae0d2c89381b10b7e007c040402f805e0092025c473224a012c13182570a65008e03e8022800b00a4002805300fb022c028911a80a700140148023a23e014c89240058052003401182570002098c134802108e6021c00280510a65001606e8005064e43fc86283a12476024c7f986bf2242115c03e81b10a26449a011c04b00464492025c05100963e92043d0a700a2428a042c005091901560198d66803b007402a4043803a010a002c3030009020e0fa800480ff007447d407b9f9e001203cc471000901de30e800480eb18dc00240718c360012037c58f000901b600e8d06804b0074012406b803a0eaa034c01d13a9019600e89d680c700745cb4061803a274202fc01d1a2d013e00e8c0a8093007460740418c3e001201fc01d1a1500de00e8d22806b007468d403386ea0012017c01d0072342c67d85ab1a0d00b60028595000a44b48918045007e3e8c88e8269220200b42c5825704c61afc00090c7225200bc01a83a10066445415d90f7091615c40ef4035800a448c89680451f46162c12b8263218e00fc88e86bf225200bc061800103c246241349101064e429401a800d02a500d606d800120a606b4044402f803a00d4193845f225a01147d182692202000485280db005e414c19584b91cde0ec40e09082805f007406d81e10652445401780a8806b007489680451f4609a48808001074248ec0199115214a036c11d81a9075d00ce01780db214900be91d823b035e4292016d12d008a3e8c1348ff704ae098c8808001038a431a015c361000900a62ca80048043162c002401f975e313c0248e02803b007c002401b800222d476a84b723b1005e00b801b1f56010489b401b807e013c7d74017a2663ea40229130802b160c002401180724492005c00b001f1644002400b800a18dc7e7919100c1001600580050b12005c001400b802a169c0074005802a001400d800300220e54014802105ea002c006800f0a8a13bc00e85fd09361a22014c00d00be000a008c0350021005601a8014803700d400d40278bfa00a43194021802600ca002c0050055006632686e4801b003400c800d234600da006cc7d0c0a003401080ac804700f47cf4021801a162c302884f0ebe048c2ca8621002643ba006c00d0b16008401181270031008e010800d07ea37b2010c49f0956008408b8018804300b40068021002604b4015875f18020fbc013802304a9009e31086251fbe3aba011c02f004d00868d18018801b004c010802300c6160c00640638b1e18d45c440238046150c2a28c7d00421d7c1f2810b005a160c5da856316bd008e63e875f07ca042c01185590ea2195402e40239fca00860168c7d0016042c3af83e50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34253 : (runProg 6 (evenMask 217) (s34253,get4 s34253 0) p34253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h12 h23 h28 h30 h46 h55 h64 h80 h84 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34253 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4096,(R Z7009 u99 99),(R u1 Z4 1)⟩,⟨Z871,(R Z4869 u12 12),Z871,Z871⟩,⟨(R Z1788 u3 3),Z5431,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z3032 57),(R Z5839 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4412 u93 93),(R Z7356 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4964,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2055,(R Z5523 u93 93),Z2055,Z2055⟩,⟨Z3386,Z6160,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z4632 u109 109),(R Z7692 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2407,(R (R Z5628 u109 109) u117 117),Z2407,Z2407⟩,⟨Z3614,(R Z6480 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4780 u12 12) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5329 u93 93) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5725 u102 102) u109 109),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3866,Z6807,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4210 u102 102),Z7102,(R u65 Z24 65)⟩,⟨(R u84 Z903 84),(R Z4886 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1841 u52 52),Z5451,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u126 Z3195 126),(R Z5864 u117 117),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4468 u127 127),(R (R Z7444 u28 28) u80 80),(R Z298 u102 102)⟩,⟨Z1114,Z4984,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5559 u93 93) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3446,Z6244,Z3446,Z3446⟩⟩,⟨⟨Z480,Z4666,(R (R Z7748 u28 28) u99 99),Z480⟩,⟨(R Z1338 u122 122),(R (R Z5234 u93 93) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2455 46),(R (R Z5649 u117 117) u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3658,(R Z6576 u99 99),Z3658,Z3658⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4801 u12 12),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1578 u23 23),Z5356,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u126 Z2816 126),(R (R Z5742 u102 102) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3976 u12 12),(R Z6842 u28 28),(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4286,(R (R Z7198 u80 80) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R (R Z4902 u12 12) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5483 u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R Z3315 u127 127),Z5984,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4523 u102 102) u109 109),(R Z7515 u99 99),(R u71 Z329 71)⟩,⟨Z1182,(R Z5005 u102 102),Z1182,Z1182⟩,⟨Z2212,(R Z5579 u93 93),Z2212,Z2212⟩,⟨Z3517,(R Z6316 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z523,(R Z4707 u127 127),(R (R Z7799 u99 99) u108 108),Z523⟩,⟨Z1384,(R Z5266 u102 102),Z1384,Z1384⟩,⟨Z2507,Z5677,Z2507,Z2507⟩,⟨Z3756,(R Z6716 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4822 u12 12) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,Z5384,Z1634,Z1634⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5798 u117 117),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4020 u12 12) u109 109),Z6889,(R (R Z4020 u12 12) u109 109),(R (R Z4020 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4356 u117 117),(R Z7268 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4945,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1992 7),(R Z5503 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3341,Z6060,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R Z4590 u109 109),(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),(R Z5034 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2297 46),(R Z5599 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3566,Z6404,Z3566,Z3566⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4740 u12 12) u102 102),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u84 Z1429 84),Z5304,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2596,(R Z5697 u127 127),Z2596,Z2596⟩,⟨Z3824,Z6759,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z814 1),(R Z4843 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5408 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2957 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4060,(R Z6955 u108 108),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4108 u117 117),Z7037,(R u1 Z12 1)⟩,⟨Z884,(R Z4873 u12 12),Z884,Z884⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨(R u121 Z3058 121),Z5844,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4426 u102 102),Z7364,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R Z4968 u93 93) u102 102),Z1077,Z1077⟩,⟨Z2074,(R Z5529 u93 93),Z2074,Z2074⟩,⟨Z3413,Z6184,Z3413,Z3413⟩⟩,⟨⟨Z436,(R Z4640 u109 109),(R (R Z7714 u99 99) u108 108),Z436⟩,⟨(R Z1282 u93 93),Z5215,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2420,(R Z5634 u117 117),Z2420,Z2420⟩,⟨Z3620,(R Z6508 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z653,(R (R Z4785 u12 12) u93 93),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5338 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z5729 u102 102) u109 109),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3881,Z6813,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4243,(R Z7134 u28 28),(R u65 Z28 65)⟩,⟨Z907,(R (R Z4890 u12 12) u117 117),Z907,Z907⟩,⟨(R u116 Z1860 116),(R Z5457 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3203 126),(R Z5868 u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4479,(R (R Z7450 u28 28) u80 80),(R u7 Z315 7)⟩,⟨Z1124,Z4988,Z1124,Z1124⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5563 u93 93) u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3472,Z6260,Z3472,Z3472⟩⟩,⟨⟨(R u106 Z485 106),Z4674,(R Z7754 u28 28),(R u106 Z485 106)⟩,⟨Z1355,(R Z5246 u127 127),Z1355,Z1355⟩,⟨Z2461,(R Z5656 u102 102),Z2461,Z2461⟩,⟨Z3691,Z6592,Z3691,Z3691⟩⟩,⟨⟨Z705,(R Z4807 u12 12),Z705,Z705⟩,⟨(R Z1600 u93 93),(R Z5362 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u55 Z2828 55),(R (R Z5746 u102 102) u127 127),(R u55 Z2828 55),(R u55 Z2828 55)⟩,⟨(R (R Z3994 u12 12) u93 93),Z6848,(R (R Z3994 u12 12) u93 93),(R (R Z3994 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4294,(R Z7238 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z4926 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z5488,Z1928,Z1928⟩,⟨Z3320,(R Z6004 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z333 71),(R Z4531 u102 102),(R (R Z7527 u28 28) u108 108),(R u71 Z333 71)⟩,⟨Z1202,(R Z5009 u102 102),Z1202,Z1202⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3524,(R Z6332 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z538,(R (R Z4718 u117 117) u127 127),(R (R Z7827 u99 99) u108 108),Z538⟩,⟨Z1390,(R Z5286 u109 109),Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R Z5681 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z6731,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4827 u12 12) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,(R Z5391 u109 109),Z1654,Z1654⟩,⟨(R u116 Z2921 116),Z5804,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨(R Z4027 u12 12),(R Z6910 u99 99),(R Z4027 u12 12),(R Z4027 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z4368 u127 127),(R Z7283 u108 108),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4951 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5508 u127 127),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3355,Z6080,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),Z4603,(R (R Z7614 u99 99) u108 108),(R u71 Z367 71)⟩,⟨(R u84 Z1225 84),(R Z5038 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2313,(R Z5603 u102 102),Z2313,Z2313⟩,⟨Z3572,(R Z6424 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z602,(R Z4745 u12 12),Z602,Z602⟩,⟨Z1433,(R Z5311 u127 127),Z1433,Z1433⟩,⟨Z2613,(R Z5702 u117 117),Z2613,Z2613⟩,⟨Z3830,(R Z6772 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z825 1),(R Z4847 u12 12),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R (R Z5414 u117 117) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2961 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4068 u93 93),Z6976,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R Z7061 u99 99),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z4877 u12 12) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1823,Z5441,Z1823,Z1823⟩,⟨Z3071,(R Z5853 u117 117),Z3071,Z3071⟩⟩,⟨⟨Z269,(R Z4455 u117 117),(R Z7392 u108 108),Z269⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4974 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2079 u102 102),(R (R Z5535 u93 93) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3422,Z6200,Z3422,Z3422⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4646 u109 109) u127 127),(R (R Z7734 u28 28) u99 99),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5222 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2434,Z5640,Z2434,Z2434⟩,⟨Z3642,Z6524,Z3642,Z3642⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4791 u12 12) u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1553,Z5346,Z1553,Z1553⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5733 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z3895 u12 12),Z6831,(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4252 u127 127),(R Z7153 u99 99),(R u65 Z32 65)⟩,⟨Z915,(R (R Z4894 u12 12) u117 117),Z915,Z915⟩,⟨Z1876,(R Z5461 u102 102),Z1876,Z1876⟩,⟨(R u55 Z3231 55),(R Z5872 u127 127),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u71 Z320 71),Z4492,(R (R Z7461 u80 80) u99 99),(R u71 Z320 71)⟩,⟨Z1128,Z4995,Z1128,Z1128⟩,⟨Z2189,(R (R Z5568 u93 93) u117 117),Z2189,Z2189⟩,⟨Z3493,Z6276,Z3493,Z3493⟩⟩,⟨⟨Z509,(R Z4690 u127 127),(R Z7769 u99 99),Z509⟩,⟨(R Z1364 u28 28),Z5252,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2472,(R Z5660 u102 102),Z2472,Z2472⟩,⟨Z3703,(R Z6632 u99 99),Z3703,Z3703⟩⟩,⟨⟨(R u7 Z714 7),(R Z4811 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),(R Z5367 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u55 Z2836 55),(R Z5750 u102 102),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨(R Z3999 u12 12),(R Z6856 u99 99),(R Z3999 u12 12),(R Z3999 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4319,(R (R Z7250 u28 28) u99 99),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4933 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1937,(R Z5493 u127 127),Z1937,Z1937⟩,⟨Z3325,Z6020,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4540 u102 102) u117 117),(R Z7568 u28 28),(R u7 Z337 7)⟩,⟨(R Z1206 u23 23),Z5023,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5589,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3531,Z6360,Z3531,Z3531⟩⟩,⟨⟨Z544,Z4724,Z544,Z544⟩,⟨Z1421,(R Z5290 u109 109),Z1421,Z1421⟩,⟨(R u121 Z2547 121),(R (R Z5686 u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z6744 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z774,(R Z4833 u12 12),Z774,Z774⟩,⟨(R Z1658 u80 80),(R Z5395 u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2939 57),(R Z5811 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4039 u12 12),(R Z6925 u99 99),(R Z4039 u12 12),(R Z4039 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4376 u93 93),(R Z7298 u80 80),(R u84 Z179 84)⟩,⟨Z1032,(R Z4955 u102 102),Z1032,Z1032⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5514 u93 93),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z3373,Z6108,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R Z4619 u127 127),(R Z7633 u28 28),(R u1 Z392 1)⟩,⟨Z1235,(R Z5047 u117 117),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5607 u102 102) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3591,Z6440,Z3591,Z3591⟩⟩,⟨⟨Z615,(R (R Z4750 u12 12) u127 127),Z615,Z615⟩,⟨(R u84 Z1438 84),Z5318,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u55 Z2632 55),(R (R Z5717 u102 102) u109 109),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3854,(R Z6788 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4852 u12 12) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),(R Z5419 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z3018,(R (R Z5831 u109 109) u127 127),Z3018,Z3018⟩,⟨Z4076,(R Z6992 u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R Z7073 u80 80),(R u65 Z20 65)⟩,⟨Z897,(R (R (R Z4882 u12 12) u109 109) u127 127),Z897,Z897⟩,⟨Z1831,Z5447,Z1831,Z1831⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5859 u117 117) u127 127),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4460,(R Z7428 u80 80),Z294⟩,⟨Z1106,Z4979,Z1106,Z1106⟩,⟨Z2083,(R (R Z5539 u93 93) u102 102),Z2083,Z2083⟩,⟨Z3428,Z6216,Z3428,Z3428⟩⟩,⟨⟨(R u106 Z476 106),(R Z4660 u117 117),(R Z7738 u28 28),(R u106 Z476 106)⟩,⟨Z1326,(R Z5228 u93 93),Z1326,Z1326⟩,⟨(R (R Z2451 u109 109) u127 127),Z5645,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3649,(R Z6552 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u46 Z670 46),(R Z4796 u12 12),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1563,(R Z5351 u127 127),Z1563,Z1563⟩,⟨(R u55 Z2735 55),(R (R Z5737 u102 102) u127 127),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3963,(R Z6835 u108 108),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4270 u102 102),Z7160,(R u1 Z36 1)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z4898 u12 12) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1895,Z5476,Z1895,Z1895⟩,⟨(R u126 Z3303 126),Z5968,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4502,(R Z7491 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z5574 u93 93),Z2198,Z2198⟩,⟨Z3501,(R Z6300 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4695 u117 117),(R Z7779 u99 99),(R (R Z517 u3 3) u12 12)⟩,⟨Z1374,(R Z5261 u102 102),Z1374,Z1374⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z5673,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3729,(R Z6660 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4815 u12 12) u93 93) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5371 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u55 (R Z2848 u23 23) 55),(R Z5793 u109 109),(R u55 (R Z2848 u23 23) 55),(R u55 (R Z2848 u23 23) 55)⟩,⟨(R (R Z4008 u12 12) u102 102),(R Z6866 u99 99),(R (R Z4008 u12 12) u102 102),(R (R Z4008 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R Z7258 u99 99),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z4938 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1984 7),(R Z5498 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3331,(R Z6044 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z341 7),(R Z4547 u102 102),(R (R Z7590 u28 28) u99 99),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R Z5030 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2250,Z5593,Z2250,Z2250⟩,⟨Z3548,(R Z6376 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z580,(R Z4735 u12 12),Z580,Z580⟩,⟨(R u84 Z1425 84),(R Z5297 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5691,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z6753,Z3805,Z3805⟩⟩,⟨⟨Z782,(R (R Z4838 u12 12) u102 102),Z782,Z782⟩,⟨(R u1 Z1668 1),Z5401,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5818 u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4047 u12 12) u127 127),(R Z6937 u80 80),(R (R Z4047 u12 12) u127 127),(R (R Z4047 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨Z194,(R Z4402 u93 93),(R Z7333 u28 28),Z194⟩,⟨(R Z1047 u23 23),Z4960,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2042,(R Z5518 u93 93),Z2042,Z2042⟩,⟨Z3380,Z6124,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),(R Z4627 u109 109),(R (R Z7648 u28 28) u108 108),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z5053 u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5624 u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3609,Z6464,Z3609,Z3609⟩⟩,⟨⟨Z625,(R Z4775 u12 12),Z625,Z625⟩,⟨Z1461,(R Z5323 u117 117),Z1461,Z1461⟩,⟨(R u116 Z2695 116),(R (R Z5721 u102 102) u117 117),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3861,Z6795,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4856 u12 12) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R Z5425 u93 93),Z1770,Z1770⟩,⟨(R u57 Z3022 57),(R Z5835 u109 109),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4090 u109 109),(R (R Z6997 u28 28) u108 108),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R (R Z7018 u99 99) u108 108),(R u1 Z5 1)⟩,⟨Z873,(R Z4870 u12 12),Z873,Z873⟩,⟨(R Z1789 u3 3),(R Z5432 u102 102),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u57 Z3033 57),Z5840,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R Z7357 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4965 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2061,(R Z5525 u93 93),Z2061,Z2061⟩,⟨Z3388,Z6172,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4635 u109 109) u117 117),(R (R Z7693 u28 28) u108 108),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5207 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,(R Z5629 u109 109),Z2413,Z2413⟩,⟨Z3615,Z6484,Z3615,Z3615⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4782 u12 12),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5332 u93 93) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5726 u102 102) u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3868,(R Z6808 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4212 u102 102),Z7112,(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R Z4887 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1843 u52 52),(R Z5453 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z3197 126),(R (R Z5865 u117 117) u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4470 u102 102),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u7 Z302 7)⟩,⟨Z1118,Z4985,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5560 u93 93) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3469,Z6248,Z3469,Z3469⟩⟩,⟨⟨(R u106 Z481 106),(R Z4670 u127 127),(R (R Z7749 u28 28) u99 99),(R u106 Z481 106)⟩,⟨(R Z1339 u122 122),(R Z5236 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2456 46),(R Z5651 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3663,Z6580,Z3663,Z3663⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4802 u12 12) u102 102),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1579 u23 23),Z5357,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5743 u102 102) u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R Z3982 u12 12),(R Z6843 u28 28),(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4290,(R Z7211 u108 108),(R u1 Z41 1)⟩,⟨Z969,(R (R Z4903 u12 12) u127 127),Z969,Z969⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5485 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3317,Z5988,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4524 u102 102) u109 109),(R Z7518 u108 108),(R u71 Z330 71)⟩,⟨Z1196,(R Z5006 u102 102),Z1196,Z1196⟩,⟨Z2213,(R (R Z5580 u93 93) u127 127),Z2213,Z2213⟩,⟨Z3519,(R Z6320 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z525,(R Z4712 u117 117),(R Z7808 u108 108),Z525⟩,⟨Z1386,(R (R Z5267 u102 102) u127 127),Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z5678,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,Z6723,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4824 u12 12) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z5387,Z1637,Z1637⟩,⟨(R u116 Z2916 116),Z5799,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4022 u12 12),Z6892,(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4359,(R Z7273 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4946,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5504 u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3351,(R Z6064 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),Z4594,(R Z7605 u99 99),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5035 u109 109) u127 127),Z1222,Z1222⟩,⟨(R u46 Z2299 46),(R (R Z5600 u102 102) u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3568,Z6408,Z3568,Z3568⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4742 u12 12),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1430,(R Z5306 u127 127),Z1430,Z1430⟩,⟨(R u116 Z2598 116),(R Z5698 u117 117),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3827,(R Z6760 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z817 1),(R Z4844 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5409,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2958 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4062,(R Z6961 u28 28),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4111,Z7050,(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z4874 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,⟨(R u121 Z3059 121),(R Z5846 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z247,(R Z4428 u102 102),(R Z7366 u108 108),Z247⟩,⟨Z1079,(R (R Z4971 u93 93) u109 109),Z1079,Z1079⟩,⟨Z2076,(R Z5530 u93 93),Z2076,Z2076⟩,⟨Z3415,Z6188,Z3415,Z3415⟩⟩,⟨⟨Z440,(R Z4642 u109 109),(R Z7715 u99 99),Z440⟩,⟨Z1288,(R Z5218 u117 117),Z1288,Z1288⟩,⟨Z2425,Z5635,Z2425,Z2425⟩,⟨Z3632,Z6512,Z3632,Z3632⟩⟩,⟨⟨Z654,(R Z4786 u12 12),Z654,Z654⟩,⟨(R u126 Z1544 126),(R (R Z5339 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5730 u102 102) u109 109),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3882,(R Z6814 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4244,(R Z7141 u108 108),(R u65 Z29 65)⟩,⟨Z908,(R Z4891 u12 12),Z908,Z908⟩,⟨(R u116 Z1863 116),(R Z5458 u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z3208 126),(R Z5869 u117 117),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4482 u109 109),(R Z7456 u80 80),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1125,(R Z4990 u127 127),Z1125,Z1125⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5564 u93 93) u109 109),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3473,Z6264,Z3473,Z3473⟩⟩,⟨⟨(R u106 Z486 106),(R Z4679 u117 117),(R (R Z7755 u28 28) u108 108),(R u106 Z486 106)⟩,⟨Z1358,(R Z5247 u102 102),Z1358,Z1358⟩,⟨Z2463,(R Z5657 u102 102),Z2463,Z2463⟩,⟨Z3692,(R Z6604 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z707 7),(R Z4808 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5364 u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u55 Z2830 55),(R (R Z5747 u102 102) u117 117),(R u55 Z2830 55),(R u55 Z2830 55)⟩,⟨(R (R Z3995 u12 12) u93 93),(R Z6849 u99 99),(R (R Z3995 u12 12) u93 93),(R (R Z3995 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4303,(R Z7241 u99 99),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4929 u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u46 Z1929 46),Z5489,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3321,Z6008,Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4532 u102 102),(R Z7547 u99 99),Z334⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5010 u102 102),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5585 u93 93) u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3527,(R Z6340 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z540,(R (R Z4719 u117 117) u127 127),(R Z7843 u108 108),Z540⟩,⟨Z1391,(R Z5287 u109 109),Z1391,Z1391⟩,⟨(R u57 Z2524 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3778,Z6732,Z3778,Z3778⟩⟩,⟨⟨(R Z754 u80 80),(R Z4829 u12 12),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5392 u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2923 116),(R Z5806 u127 127),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R Z4030 u12 12),(R Z6913 u108 108),(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4371 u93 93),Z7284,(R (R Z163 u3 3) u12 12)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4952 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2007 71),(R Z5509 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3357,Z6084,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),Z4610,(R Z7615 u99 99),(R u71 Z370 71)⟩,⟨(R u84 Z1226 84),Z5039,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2321 u61 61),(R (R Z5604 u102 102) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3575,Z6428,Z3575,Z3575⟩⟩,⟨⟨Z603,(R Z4746 u12 12),Z603,Z603⟩,⟨(R u84 Z1434 84),(R Z5312 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u55 Z2625 55),(R (R Z5704 u117 117) u127 127),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3833,(R (R Z6783 u28 28) u80 80),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4848 u12 12) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1734 u42 42),(R Z5416 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2962 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4070,(R Z6978 u108 108),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4119 u127 127),(R Z7064 u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4879 u12 12) u109 109) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,(R Z5442 u127 127),Z1825,Z1825⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5854,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z270,(R Z4456 u117 117),(R (R Z7407 u80 80) u108 108),Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4975 u93 93) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2080 u102 102),(R (R Z5536 u93 93) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3424,Z6204,Z3424,Z3424⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4647 u109 109) u127 127),(R Z7735 u28 28),(R u106 Z470 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5223 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5642 u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3644,(R Z6536 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z663,(R Z4793 u12 12),Z663,Z663⟩,⟨Z1554,Z5347,Z1554,Z1554⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5734 u102 102) u117 117),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3923,(R Z6832 u99 99),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R (R Z7154 u99 99) u108 108),(R u65 Z33 65)⟩,⟨Z917,(R Z4895 u12 12),Z917,Z917⟩,⟨Z1879,(R (R Z5463 u102 102) u127 127),Z1879,Z1879⟩,⟨(R (R Z3234 u61 61) u64 64),Z5956,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R (R Z7464 u80 80) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z4996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z5569 u93 93),Z2194,Z2194⟩,⟨Z3495,(R Z6280 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z512,(R Z4691 u127 127),(R Z7772 u108 108),Z512⟩,⟨Z1370,(R Z5254 u117 117),Z1370,Z1370⟩,⟨(R Z2479 u64 64),(R Z5661 u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3716,(R Z6636 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4812 u12 12) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5368 u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u55 Z2837 55),(R (R Z5751 u102 102) u127 127),(R u55 Z2837 55),(R u55 Z2837 55)⟩,⟨(R Z4002 u12 12),(R Z6859 u108 108),(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4320,(R Z7252 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),Z4934,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u46 Z1939 46),Z5494,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3326,Z6032,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R Z4542 u102 102),(R Z7578 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5024,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R Z2241 u99 99),(R Z5590 u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3545,(R Z6364 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z545,(R Z4727 u127 127),Z545,Z545⟩,⟨(R u84 Z1422 84),(R (R Z5291 u109 109) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z5687,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z6748,Z3784,Z3784⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4834 u12 12) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,(R (R Z5396 u109 109) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2941 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4042 u12 12),Z6926,(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4392 u93 93) u109 109),(R (R Z7300 u80 80) u99 99),(R u84 Z184 84)⟩,⟨Z1041,Z4957,Z1041,Z1041⟩,⟨Z2030,(R Z5515 u93 93),Z2030,Z2030⟩,⟨Z3375,(R Z6112 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),(R Z4620 u127 127),(R Z7639 u108 108),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),Z5048,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5620,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3593,Z6452,Z3593,Z3593⟩⟩,⟨⟨Z618,(R Z4768 u12 12),Z618,Z618⟩,⟨Z1439,(R Z5319 u109 109),Z1439,Z1439⟩,⟨(R Z2637 u52 52),(R Z5718 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3858,(R (R Z6789 u80 80) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4853 u12 12) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1753 106),(R (R Z5420 u93 93) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z3019 57),(R (R Z5832 u109 109) u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4080 u102 102),(R (R Z6994 u28 28) u99 99),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4199 u93 93),(R (R Z7075 u80 80) u99 99),(R u65 Z21 65)⟩,⟨Z899,(R Z4883 u12 12),Z899,Z899⟩,⟨Z1833,Z5448,Z1833,Z1833⟩,⟨(R u116 Z3106 116),(R Z5861 u127 127),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4462,(R (R Z7434 u28 28) u80 80),(R Z295 u102 102)⟩,⟨Z1108,(R Z4980 u102 102),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5540 u93 93) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3441,Z6224,Z3441,Z3441⟩⟩,⟨⟨Z477,Z4662,(R (R Z7741 u28 28) u99 99),Z477⟩,⟨Z1331,(R Z5230 u93 93),Z1331,Z1331⟩,⟨(R Z2452 u127 127),(R Z5646 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3651,(R (R Z6556 u28 28) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z683,(R (R Z4798 u12 12) u127 127),Z683,Z683⟩,⟨Z1566,(R Z5352 u102 102),Z1566,Z1566⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5739 u102 102) u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3967,(R Z6839 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4271 u102 102),(R Z7167 u108 108),(R u1 Z37 1)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z4899 u12 12) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1897,Z5478,Z1897,Z1897⟩,⟨(R u126 Z3304 126),(R Z5972 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R Z7502 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5001 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R (R Z5576 u93 93) u127 127),Z2204,Z2204⟩,⟨Z3503,(R Z6304 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4702,(R Z7787 u108 108),(R (R Z518 u3 3) u12 12)⟩,⟨Z1375,(R Z5262 u102 102),Z1375,Z1375⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z5674,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3739,Z6664,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4818 u12 12) u93 93) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5372 u102 102) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u55 (R Z2849 u23 23) 55),(R Z5794 u109 109),(R u55 (R Z2849 u23 23) 55),(R u55 (R Z2849 u23 23) 55)⟩,⟨(R Z4014 u12 12),(R Z6874 u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4344,(R Z7261 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z4939,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1986 7),(R Z5499 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3333,Z6048,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),(R Z4548 u102 102),(R Z7591 u28 28),(R u7 Z342 7)⟩,⟨Z1217,(R Z5031 u109 109),Z1217,Z1217⟩,⟨Z2259,(R Z5594 u117 117),Z2259,Z2259⟩,⟨Z3550,Z6380,Z3550,Z3550⟩⟩,⟨⟨Z586,(R (R Z4737 u12 12) u93 93),Z586,Z586⟩,⟨Z1426,Z5300,Z1426,Z1426⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5692 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R Z6754 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z783 u12 12),(R Z4840 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5402 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2954 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4055,(R (R Z6939 u80 80) u99 99),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4407 u93 93) u117 117),Z7334,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u23 23),Z4961,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2047,(R Z5519 u93 93),Z2047,Z2047⟩,⟨Z3382,Z6128,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R Z4628 u109 109),Z7661,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5055 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z5625 u109 109),Z2401,Z2401⟩,⟨Z3610,(R Z6468 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z626,(R (R Z4776 u12 12) u109 109),Z626,Z626⟩,⟨Z1464,Z5324,Z1464,Z1464⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5722 u102 102),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3862,(R Z6799 u99 99),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4857 u12 12) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R (R Z5427 u93 93) u117 117),Z1771,Z1771⟩,⟨(R u57 Z3029 57),(R (R Z5836 u109 109) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4091 u109 109),(R Z7002 u99 99),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R Z7019 u99 99),(R u1 Z6 1)⟩,⟨Z882,(R Z4871 u12 12),Z882,Z882⟩,⟨(R Z1790 u3 3),(R Z5435 u109 109),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z3047 121),Z5841,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4419 u93 93) u127 127),(R (R Z7358 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4966 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2064,(R Z5526 u93 93),Z2064,Z2064⟩,⟨Z3390,(R Z6176 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4636 u109 109) u117 117),(R Z7708 u108 108),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2415,(R (R Z5631 u109 109) u127 127),Z2415,Z2415⟩,⟨Z3616,(R Z6496 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4783 u12 12) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u126 Z1539 126),(R Z5333 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5727 u102 102) u109 109),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3875,Z6810,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4236,Z7123,(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R (R Z4888 u12 12) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1856 116),(R Z5455 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z3199 126),Z5866,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4472 u102 102),(R (R Z7448 u28 28) u80 80),(R u7 Z304 7)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R (R Z5561 u93 93) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3470,Z6252,Z3470,Z3470⟩⟩,⟨⟨(R u106 Z482 106),(R Z4671 u127 127),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u106 Z482 106)⟩,⟨(R Z1340 u122 122),(R Z5239 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2458 46),(R Z5652 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3689,Z6584,Z3689,Z3689⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4805 u12 12) u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1584,Z5358,Z1584,Z1584⟩,⟨(R u55 Z2826 55),(R Z5744 u102 102),(R u55 Z2826 55),(R u55 Z2826 55)⟩,⟨(R Z3983 u12 12),(R (R Z6844 u28 28) u108 108),(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4291,(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z4922,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5486 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3318,(R Z5992 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R Z4527 u102 102),(R (R Z7524 u28 28) u99 99),(R u71 Z331 71)⟩,⟨Z1197,(R Z5007 u102 102),Z1197,Z1197⟩,⟨Z2228,(R (R Z5581 u93 93) u117 117),Z2228,Z2228⟩,⟨Z3521,(R (R Z6324 u80 80) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z529,(R Z4714 u117 117),(R (R Z7823 u99 99) u108 108),Z529⟩,⟨Z1388,(R Z5281 u117 117),Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R Z5679 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R Z6724 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,(R Z5389 u127 127),Z1641,Z1641⟩,⟨(R u116 Z2917 116),(R Z5801 u127 127),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4024 u12 12),(R Z6894 u99 99),(R Z4024 u12 12),(R Z4024 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4360,(R (R Z7274 u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),Z4949,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,Z6068,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),Z4595,(R Z7608 u108 108),(R u71 Z364 71)⟩,⟨Z1223,Z5036,Z1223,Z1223⟩,⟨(R u46 Z2304 46),(R Z5601 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3569,(R Z6412 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4743 u12 12) u109 109),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1431 84),(R Z5307 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2602 116),Z5699,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3828,Z6761,Z3828,Z3828⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4845 u12 12) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,(R Z5411 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2959 121),(R Z5825 u109 109),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4064,(R Z6964 u99 99),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4112,Z7056,(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z4875 u12 12) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,(R Z5439 u117 117),Z1820,Z1820⟩,⟨(R u121 Z3060 121),(R Z5847 u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z267,(R Z4440 u109 109),Z7367,Z267⟩,⟨Z1082,(R Z4972 u93 93),Z1082,Z1082⟩,⟨(R Z2077 u102 102),(R (R Z5531 u93 93) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3417,Z6192,Z3417,Z3417⟩⟩,⟨⟨Z446,(R Z4643 u109 109),(R Z7723 u108 108),Z446⟩,⟨Z1296,Z5219,Z1296,Z1296⟩,⟨Z2427,(R Z5637 u127 127),Z2427,Z2427⟩,⟨Z3635,Z6516,Z3635,Z3635⟩⟩,⟨⟨(R u46 Z656 46),(R Z4787 u12 12),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1545 126),(R Z5341 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3883,Z6818,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,Z7147,(R u65 Z30 65)⟩,⟨Z909,(R Z4892 u12 12),Z909,Z909⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5459 u102 102),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z5870 u117 117) u127 127),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4484 u109 109),(R (R Z7457 u80 80) u108 108),(R u71 Z318 71)⟩,⟨Z1126,(R Z4991 u102 102),Z1126,Z1126⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3489,(R Z6268 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z487,Z4682,(R (R Z7759 u28 28) u108 108),Z487⟩,⟨Z1361,Z5249,Z1361,Z1361⟩,⟨(R u46 Z2467 46),(R Z5658 u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3694,(R Z6616 u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4809 u12 12) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5365 u102 102) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u55 Z2831 55),(R (R Z5748 u102 102) u117 117),(R u55 Z2831 55),(R u55 Z2831 55)⟩,⟨(R (R Z3996 u12 12) u93 93),Z6851,(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4311 u127 127),(R Z7244 u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z4931,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,(R Z5490 u117 117),Z1931,Z1931⟩,⟨Z3322,Z6012,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R Z4535 u102 102),(R (R Z7548 u99 99) u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5011 u102 102) u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2238 u108 108),(R (R Z5586 u93 93) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3528,Z6352,Z3528,Z3528⟩⟩,⟨⟨Z541,(R (R Z4720 u117 117) u127 127),Z541,Z541⟩,⟨Z1392,(R (R Z5288 u109 109) u117 117),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z5684 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R Z6741 u99 99),Z3780,Z3780⟩⟩,⟨⟨Z761,(R Z4831 u12 12),Z761,Z761⟩,⟨(R Z1656 u80 80),(R (R Z5393 u109 109) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2924,(R Z5807 u117 117),Z2924,Z2924⟩,⟨(R (R Z4036 u12 12) u117 117),Z6920,(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4372 u93 93),(R Z7287 u108 108),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1017 84),Z4953,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2012 71),(R (R Z5510 u93 93) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,Z6092,Z3359,Z3359⟩⟩,⟨⟨Z387,Z4614,(R Z7623 u108 108),Z387⟩,⟨Z1228,Z5040,Z1228,Z1228⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5605 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3579,Z6432,Z3579,Z3579⟩⟩,⟨⟨Z606,(R (R Z4747 u12 12) u117 117),Z606,Z606⟩,⟨(R u84 Z1435 84),Z5315,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u55 Z2626 55),(R Z5706 u127 127),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3835,(R Z6785 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4850 u12 12) u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u106 Z1740 106),(R Z5417 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2963 121),(R Z5829 u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4071,Z6986,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4120 u127 127),Z7065,(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z894 84),(R (R Z4880 u12 12) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,(R Z5443 u102 102),Z1827,Z1827⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5856 u127 127),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z287,Z4458,(R (R Z7413 u28 28) u80 80),Z287⟩,⟨Z1103,(R Z4976 u93 93),Z1103,Z1103⟩,⟨Z2081,(R (R Z5537 u93 93) u102 102),Z2081,Z2081⟩,⟨Z3425,(R Z6208 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z472,(R (R Z4648 u109 109) u127 127),(R Z7736 u28 28),Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5224 u93 93) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u109 109),(R Z5643 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3645,(R (R Z6544 u28 28) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u46 Z665 46),(R Z4794 u12 12),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1557,(R Z5348 u117 117),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5735 u102 102),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3939,Z6833,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4263,(R Z7155 u99 99),(R u65 Z34 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4896 u12 12),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1885,Z5474,Z1885,Z1885⟩,⟨(R u126 Z3301 126),Z5960,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4498 u117 117),(R (R (R Z7470 u80 80) u99 99) u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z4998 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2195,(R (R Z5571 u93 93) u127 127),Z2195,Z2195⟩,⟨Z3498,Z6284,Z3498,Z3498⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4692 u127 127),(R Z7777 u99 99),(R (R Z514 u3 3) u12 12)⟩,⟨Z1372,(R Z5257 u127 127),Z1372,Z1372⟩,⟨Z2488,(R (R Z5662 u102 102) u127 127),Z2488,Z2488⟩,⟨Z3725,(R Z6644 u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4813 u12 12) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R Z5369 u102 102) u117 117),Z1606,Z1606⟩,⟨(R u55 Z2839 55),(R (R Z5752 u102 102) u127 127),(R u55 Z2839 55),(R u55 Z2839 55)⟩,⟨(R Z4004 u12 12),(R Z6864 u99 99),(R Z4004 u12 12),(R Z4004 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4326 u102 102),(R (R Z7253 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4936 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1977,(R Z5495 u117 117),Z1977,Z1977⟩,⟨Z3327,Z6036,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z339 7),(R Z4544 u102 102),(R Z7588 u28 28),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R Z5028 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2247,Z5591,Z2247,Z2247⟩,⟨Z3546,Z6368,Z3546,Z3546⟩⟩,⟨⟨Z574,(R Z4732 u127 127),Z574,Z574⟩,⟨Z1423,Z5292,Z1423,Z1423⟩,⟨(R Z2556 u117 117),Z5688,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,(R Z6749 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R Z780 u12 12),(R Z4835 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),Z5397,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2946 57),(R Z5815 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4043 u12 12),(R Z6928 u108 108),(R Z4043 u12 12),(R Z4043 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4399 u93 93),(R (R Z7303 u80 80) u108 108),(R u84 Z187 84)⟩,⟨(R Z1044 u23 23),(R Z4958 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2036,(R Z5516 u93 93),Z2036,Z2036⟩,⟨Z3376,Z6116,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R Z4623 u109 109),(R Z7643 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5050 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5621 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3594,(R Z6456 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z620,(R Z4769 u12 12),Z620,Z620⟩,⟨(R u84 Z1440 84),Z5320,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z5719 u102 102),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3859,Z6793,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4854 u12 12) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1758 106),(R (R Z5423 u93 93) u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3020 57),(R (R Z5833 u109 109) u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4087,(R Z6995 u28 28),Z4087,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4204,Z7090,(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R Z4884 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,Z5449,Z1836,Z1836⟩,⟨(R u116 Z3115 116),(R Z5862 u127 127),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4466 u127 127),(R (R Z7437 u80 80) u99 99),(R Z296 u102 102)⟩,⟨Z1109,Z4982,Z1109,Z1109⟩,⟨(R Z2105 u42 42),(R (R (R Z5541 u93 93) u102 102) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3443,(R Z6236 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z478,Z4663,(R Z7743 u28 28),Z478⟩,⟨(R Z1336 u122 122),(R (R Z5231 u93 93) u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5647 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3653,(R Z6560 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z695,(R (R Z4799 u12 12) u93 93),Z695,Z695⟩,⟨(R Z1574 u23 23),Z5354,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u126 Z2809 126),(R Z5740 u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3971 u127 127),(R Z6840 u28 28),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4272 u102 102),(R Z7178 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R (R (R Z4900 u12 12) u117 117) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R Z5480 u127 127),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3305 126),Z5976,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4510 u127 127),(R Z7505 u99 99),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5003 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R (R Z5577 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3505,(R Z6308 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z519 u3 3),Z4704,Z7788,(R Z519 u3 3)⟩,⟨Z1379,(R Z5263 u102 102),Z1379,Z1379⟩,⟨(R (R Z2504 u80 80) u110 110),Z5675,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3742,Z6680,Z3742,Z3742⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4819 u12 12) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5382 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R (R Z5795 u109 109) u127 127),Z2878,Z2878⟩,⟨(R Z4016 u12 12),Z6875,(R Z4016 u12 12),(R Z4016 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,Z7262,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4941 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5500,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3335,Z6052,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4550 u102 102) u127 127),(R Z7592 u28 28),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R (R Z5032 u109 109) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5595,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3563,Z6384,Z3563,Z3563⟩⟩,⟨⟨(R Z593 u80 80),(R Z4738 u12 12),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1427,(R Z5302 u127 127),Z1427,Z1427⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5695,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3821,Z6756,Z3821,Z3821⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4841 u12 12) u109 109),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1692 65),Z5405,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2955 121),(R Z5820 u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4058,(R Z6940 u80 80),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4408 u93 93) u117 117),Z7337,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4962 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2052,(R (R Z5520 u93 93) u127 127),Z2052,Z2052⟩,⟨Z3384,Z6136,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4630 u109 109),(R Z7688 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5056 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2402,(R Z5626 u109 109),Z2402,Z2402⟩,⟨Z3611,Z6472,Z3611,Z3611⟩⟩,⟨⟨(R Z646 u93 93),(R Z4777 u12 12),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5326 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2697 116),(R Z5723 u102 102),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3863,Z6800,Z3863,Z3863⟩⟩,⟨⟨Z859,(R (R (R Z4858 u12 12) u102 102) u127 127),Z859,Z859⟩,⟨Z1773,(R Z5429 u93 93),Z1773,Z1773⟩,⟨(R u57 Z3030 57),(R (R Z5837 u109 109) u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4092 u109 109),Z7003,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R Z7031 u108 108),(R u1 Z7 1)⟩,⟨Z883,(R (R Z4872 u12 12) u117 117),Z883,Z883⟩,⟨(R Z1791 u3 3),Z5436,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z3048 121),(R Z5842 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4420 u93 93) u127 127),(R Z7359 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4967 u93 93),Z1076,Z1076⟩,⟨Z2073,(R (R Z5528 u93 93) u117 117),Z2073,Z2073⟩,⟨Z3412,Z6180,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),(R Z4638 u109 109),(R Z7713 u99 99),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5211 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2418,Z5633,Z2418,Z2418⟩,⟨Z3619,Z6500,Z3619,Z3619⟩⟩,⟨⟨Z652,(R Z4784 u12 12),Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5334 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2703 116),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3880,(R Z6811 u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4240 u117 117),(R (R Z7133 u28 28) u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R Z4889 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,(R (R Z5456 u102 102) u109 109),Z1857,Z1857⟩,⟨(R u126 Z3201 126),(R Z5867 u127 127),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4478,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u7 Z308 7)⟩,⟨Z1123,(R Z4987 u117 117),Z1123,Z1123⟩,⟨(R u106 Z2171 106),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3471,(R Z6256 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u106 Z484 106),(R Z4672 u127 127),(R (R Z7751 u28 28) u99 99),(R u106 Z484 106)⟩,⟨Z1341,(R Z5243 u117 117),Z1341,Z1341⟩,⟨Z2459,(R (R Z5655 u102 102) u109 109),Z2459,Z2459⟩,⟨Z3690,(R Z6588 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4806 u12 12),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1585,Z5360,Z1585,Z1585⟩,⟨(R u55 Z2827 55),(R Z5745 u102 102),(R u55 Z2827 55),(R u55 Z2827 55)⟩,⟨(R Z3990 u12 12),(R Z6845 u28 28),(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4292,(R Z7223 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4925,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,(R (R Z5487 u109 109) u127 127),Z1925,Z1925⟩,⟨Z3319,Z5996,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R Z4528 u102 102),(R Z7526 u28 28),(R u71 Z332 71)⟩,⟨Z1198,(R (R Z5008 u102 102) u117 117),Z1198,Z1198⟩,⟨Z2234,(R (R Z5582 u93 93) u117 117),Z2234,Z2234⟩,⟨Z3522,(R Z6328 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z535,(R Z4716 u117 117),(R Z7824 u99 99),Z535⟩,⟨Z1389,(R Z5285 u109 109),Z1389,Z1389⟩,⟨(R u57 Z2515 57),(R Z5680 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3775,(R Z6727 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z749 71),(R Z4826 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u80 80),(R Z5390 u109 109),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2920,(R Z5803 u117 117),Z2920,Z2920⟩,⟨(R Z4026 u12 12),Z6896,(R Z4026 u12 12),(R Z4026 u12 12)⟩⟩⟩,⟨⟨⟨Z141,(R Z4367 u127 127),(R Z7275 u99 99),Z141⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4950,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5507 u127 127),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3353,(R Z6076 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),Z4602,(R Z7613 u99 99),(R u71 Z366 71)⟩,⟨Z1224,Z5037,Z1224,Z1224⟩,⟨Z2310,(R Z5602 u102 102),Z2310,Z2310⟩,⟨Z3570,Z6416,Z3570,Z3570⟩⟩,⟨⟨Z599,(R Z4744 u12 12),Z599,Z599⟩,⟨Z1432,(R (R Z5309 u117 117) u127 127),Z1432,Z1432⟩,⟨(R Z2611 u122 122),(R Z5701 u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3829,Z6768,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z823 1),(R Z4846 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,(R Z5412 u117 117),Z1718,Z1718⟩,⟨(R u121 Z2960 121),(R Z5826 u109 109),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4067 u93 93),(R Z6972 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,Z7059,(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R (R Z4876 u12 12) u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1822,Z5440,Z1822,Z1822⟩,⟨(R Z3069 u127 127),(R Z5851 u127 127),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z268,Z4444,(R (R Z7379 u99 99) u108 108),Z268⟩,⟨Z1088,(R Z4973 u93 93),Z1088,Z1088⟩,⟨(R Z2078 u102 102),(R (R (R Z5534 u93 93) u102 102) u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3418,(R Z6196 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R Z461 u12 12),(R Z4644 u109 109),(R Z7727 u108 108),(R Z461 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5221 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2432,(R Z5639 u117 117),Z2432,Z2432⟩,⟨Z3641,(R Z6520 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z657,(R (R Z4788 u12 12) u102 102),Z657,Z657⟩,⟨(R u126 Z1546 126),(R Z5344 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2709 116),(R Z5732 u102 102),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3886,Z6823,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4251 u127 127),(R Z7152 u99 99),(R u65 Z31 65)⟩,⟨Z910,(R (R Z4893 u12 12) u127 127),Z910,Z910⟩,⟨Z1871,(R (R Z5460 u102 102) u117 117),Z1871,Z1871⟩,⟨(R u55 Z3229 55),(R (R Z5871 u117 117) u127 127),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R Z7458 u80 80),(R u71 Z319 71)⟩,⟨Z1127,(R Z4994 u109 109),Z1127,Z1127⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5566 u93 93),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3491,Z6272,Z3491,Z3491⟩⟩,⟨⟨Z493,Z4683,(R (R Z7763 u28 28) u108 108),Z493⟩,⟨(R Z1363 u28 28),(R Z5250 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2469 46),(R (R Z5659 u102 102) u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3696,Z6620,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z713 7),(R Z4810 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5366 u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u55 Z2833 55),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u55 Z2833 55),(R u55 Z2833 55)⟩,⟨(R Z3998 u12 12),(R Z6852 u108 108),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4312 u127 127),(R Z7248 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z4932,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1933 46),Z5491,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3323,(R Z6016 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4539 u102 102) u117 117),(R Z7557 u108 108),(R u7 Z336 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5021 u109 109),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5587 u102 102),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3530,Z6356,Z3530,Z3530⟩⟩,⟨⟨Z543,Z4722,Z543,Z543⟩,⟨Z1393,(R Z5289 u109 109),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z5685 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,Z6743,Z3782,Z3782⟩⟩,⟨⟨Z768,(R Z4832 u12 12),Z768,Z768⟩,⟨(R Z1657 u80 80),(R Z5394 u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2928 u119 119),(R Z5810 u127 127),(R Z2928 u119 119),(R Z2928 u119 119)⟩,⟨(R Z4038 u12 12),Z6923,(R Z4038 u12 12),(R Z4038 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z4375 u93 93),(R Z7295 u80 80),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3372,Z6104,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R Z4618 u127 127),(R Z7627 u108 108),(R u1 Z389 1)⟩,⟨Z1232,(R Z5041 u127 127),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5606 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3589,(R Z6436 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z609,(R Z4749 u12 12),Z609,Z609⟩,⟨(R u84 Z1437 84),(R Z5316 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u55 Z2631 55),(R Z5707 u127 127),(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3837,(R (R Z6786 u80 80) u99 99),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4851 u12 12) u102 102) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R Z5418 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5830 u109 109),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4072,(R Z6988 u108 108),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4191,(R Z7070 u80 80),(R u65 Z19 65)⟩,⟨Z895,(R (R Z4881 u12 12) u109 109),Z895,Z895⟩,⟨Z1829,Z5445,Z1829,Z1829⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5857 u117 117),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,Z4459,(R (R Z7419 u80 80) u108 108),Z290⟩,⟨Z1105,(R (R Z4978 u93 93) u127 127),Z1105,Z1105⟩,⟨(R Z2082 u102 102),(R (R (R Z5538 u93 93) u102 102) u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3427,Z6212,Z3427,Z3427⟩⟩,⟨⟨(R u106 Z473 106),Z4654,(R (R Z7737 u28 28) u108 108),(R u106 Z473 106)⟩,⟨Z1322,(R (R Z5227 u93 93) u109 109),Z1322,Z1322⟩,⟨(R (R Z2450 u109 109) u127 127),Z5644,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3647,(R Z6548 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4795 u12 12) u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1560,Z5349,Z1560,Z1560⟩,⟨(R u116 Z2713 116),(R Z5736 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3947,Z6834,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z35,Z4267,(R Z7159 u108 108),Z35⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z4897 u12 12) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1893,Z5475,Z1893,Z1893⟩,⟨(R u126 Z3302 126),Z5964,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u117 117),(R (R Z7479 u80 80) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z4999,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R (R Z5573 u93 93) u117 117),Z2196,Z2196⟩,⟨Z3500,(R Z6296 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4694 u117 117),(R (R Z7778 u99 99) u108 108),(R (R Z515 u3 3) u12 12)⟩,⟨Z1373,(R (R Z5260 u102 102) u109 109),Z1373,Z1373⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5672 u109 109),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3727,Z6656,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4814 u12 12) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5370 u102 102),Z1614,Z1614⟩,⟨(R u55 Z2842 55),(R Z5791 u109 109),(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨(R (R Z4006 u12 12) u102 102),(R (R Z6865 u99 99) u108 108),(R (R Z4006 u12 12) u102 102),(R (R Z4006 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u109 109),(R Z7254 u28 28),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4937,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1981 7),Z5496,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,Z6040,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R Z4546 u102 102),(R Z7589 u28 28),(R u7 Z340 7)⟩,⟨Z1212,(R Z5029 u109 109),Z1212,Z1212⟩,⟨Z2248,Z5592,Z2248,Z2248⟩,⟨Z3547,Z6372,Z3547,Z3547⟩⟩,⟨⟨Z575,(R Z4734 u12 12),Z575,Z575⟩,⟨Z1424,Z5295,Z1424,Z1424⟩,⟨Z2560,(R Z5689 u117 117),Z2560,Z2560⟩,⟨Z3803,Z6750,Z3803,Z3803⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4837 u12 12) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1666 1),Z5400,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2947 57),(R Z5817 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4046 u12 12) u127 127),(R Z6934 u80 80),(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨Z189,(R Z4400 u93 93),(R Z7322 u28 28),Z189⟩,⟨(R Z1046 u23 23),Z4959,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2041,(R (R Z5517 u93 93) u117 117),Z2041,Z2041⟩,⟨Z3378,Z6120,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z401 1),(R Z4624 u109 109),(R Z7647 u28 28),(R u1 Z401 1)⟩,⟨(R u57 Z1244 57),(R Z5051 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5622,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3595,Z6460,Z3595,Z3595⟩⟩,⟨⟨Z621,(R Z4772 u12 12),Z621,Z621⟩,⟨Z1443,Z5321,Z1443,Z1443⟩,⟨(R u116 Z2693 116),(R Z5720 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3860,Z6794,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4855 u12 12) u102 102) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),(R Z5424 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3021 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4088,(R Z6996 u28 28),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R Z7097 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R (R Z4885 u12 12) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1839 u52 52),(R Z5450 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z5863 u117 117),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4467 u127 127),(R (R Z7440 u80 80) u108 108),(R Z297 u102 102)⟩,⟨Z1112,(R Z4983 u109 109),Z1112,Z1112⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5556 u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3445,Z6240,Z3445,Z3445⟩⟩,⟨⟨(R u106 Z479 106),Z4664,(R (R Z7744 u28 28) u108 108),(R u106 Z479 106)⟩,⟨(R Z1337 u122 122),(R Z5232 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2454,(R Z5648 u117 117),Z2454,Z2454⟩,⟨Z3656,Z6572,Z3656,Z3656⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4800 u12 12),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1577 u23 23),(R Z5355 u109 109),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u126 Z2813 126),(R Z5741 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3974 u12 12),(R (R Z6841 u28 28) u99 99),(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4284 u109 109),(R (R Z7195 u80 80) u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4901 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5481 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3306 126),Z5980,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4518 u102 102),(R Z7508 u108 108),(R u71 Z328 71)⟩,⟨(R Z1177 u119 119),(R (R Z5004 u102 102) u109 109),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2210,(R Z5578 u93 93),Z2210,Z2210⟩,⟨Z3506,(R (R Z6312 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z522,(R Z4706 u127 127),(R Z7791 u108 108),Z522⟩,⟨Z1381,(R (R Z5264 u102 102) u117 117),Z1381,Z1381⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z5676 u117 117),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3754,Z6714,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4820 u12 12) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,Z5383,Z1633,Z1633⟩,⟨(R u55 Z2888 55),Z5797,(R u55 Z2888 55),(R u55 Z2888 55)⟩,⟨(R (R Z4018 u12 12) u109 109),(R Z6878 u108 108),(R (R Z4018 u12 12) u109 109),(R (R Z4018 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R Z7265 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R Z4944 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),(R Z5502 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,Z6056,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4551 u102 102) u127 127),(R (R Z7593 u28 28) u108 108),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R Z5033 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5597 u127 127),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3564,Z6392,Z3564,Z3564⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4739 u12 12),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u84 Z1428 84),(R Z5303 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2589 116),Z5696,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3823,(R Z6757 u99 99),Z3823,Z3823⟩⟩,⟨⟨Z811,(R Z4842 u12 12),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5407 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2956 121),(R Z5821 u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4059,(R (R Z6942 u80 80) u108 108),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4411 u93 93),(R Z7353 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z4963,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2053,(R (R Z5521 u93 93) u102 102),Z2053,Z2053⟩,⟨Z3385,Z6148,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4631 u109 109),(R (R Z7690 u28 28) u99 99),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5202,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2404,(R Z5627 u109 109),Z2404,Z2404⟩,⟨Z3613,Z6476,Z3613,Z3613⟩⟩,⟨⟨(R Z647 u109 109),(R Z4779 u12 12),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5328 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2698 116),(R (R Z5724 u102 102) u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3864,(R Z6802 u108 108),Z3864,Z3864⟩⟩,⟨⟨Z864,(R (R Z4868 u12 12) u109 109),Z864,Z864⟩,⟨(R Z1787 u3 3),(R (R Z5430 u93 93) u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u57 Z3031 57),Z5838,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4095,(R Z7005 u108 108),Z4095,Z4095⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34253 ok34253)
