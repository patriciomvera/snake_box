import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39498 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 7969786163542802956324) (lf 90117)) (node (lf 12148056227) (lf 1117015860944044056) (lf 12148056227) (lf 12148056227)) (node (lf 4765294601) (lf 8486511179185817124916) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 1130534359494672422) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 954848891969896476) (lf 8781695110963702595632) (lf 221195)) (node (lf 7449468971) (lf 98967589650476) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644900102929465414) (lf 1008908578226700346) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124760752) (lf 7674476113383164837896) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 100064887128118) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 123159530176596) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415255) (lf 9150593983432754987092) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 6493920523659648335884) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85231410240267290920763402) (lf 810742494416699416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 954857685043019820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15034212566) (lf 1130507969470382092) (lf 15034212566) (lf 15034212566)) (node (lf 3178801) (lf 8781541973183208931348) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 3252619) (lf 7453340380972290916390) (lf 1138823)) (node (lf 1035927981061849222) (lf 136349911810076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047159817) (lf 8486367065097252634678) (lf 7047159817) (lf 7047159817)) (node (lf 136355549880550) (lf 1130514568956166192) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 112710479126669) (lf 14362402902) (lf 8560181070686570725444) (lf 112710479126669)) (node (lf 62126769446957) (lf 112162266251316) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159329734800) (lf 954868681233039424) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056419) (lf 7231862342004387381256) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 963886877818667092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 136354475212896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769431) (lf 1080987063388209242) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 1035926877187244056) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1035922479409578028) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 1130514567077117972) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 7453250300183650320406) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 8781559997477323096102) (lf 1409392645)) (node (lf 783720904639398026) (lf 7822230220953321111580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624688778) (lf 8855392018564662329398) (lf 13624688778) (lf 13624688778)) (node (lf 7584194637) (lf 1130514570298343492) (lf 7584194637) (lf 7584194637))) (node (node (lf 647199) (lf 810742500255236140) (lf 8781623067663315697738) (lf 647199)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 7453340364479616499720) (lf 974935) (lf 974935))) (node (node (lf 30238650343447) (lf 1117015860944044039) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638710399003) (lf 8855247897879028072492) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043093) (lf 137998105485324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 7453340366678639755276) (lf 3195157) (lf 3195157))) (node (node (lf 12953297041) (lf 102261695397912) (lf 12953297041) (lf 12953297041)) (node (lf 15235375299) (lf 7822257255745224917044) (lf 15235375299) (lf 15235375299)) (node (lf 15638225061) (lf 1130534358420930582) (lf 15638225061) (lf 15638225061)) (node (lf 3391821) (lf 8560262110191096102934) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 102263909990424) (lf 7674755355251759988778) (lf 188423)) (node (lf 97318390292645) (lf 8855274910680699322396) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 864793389076840506) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 1130534361910591562) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731940489) (lf 864790093561856052) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 12885639232) (lf 12550824099) (lf 12550824099)) (node (lf 972894631594852500) (lf 8855473095452583051340) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775456473) (lf 7969903241739952013320) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677910025) (lf 1080949679992307736) (lf 1677910025) (lf 1677910025)) (node (lf 4094124085) (lf 8855274919476792344620) (lf 4094124085) (lf 4094124085)) (node (lf 15101305045) (lf 1130507969201946632) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 8191029990041315360788) (lf 3195173) (lf 3195173))) (node (node (lf 6644129827) (lf 116555346771992) (lf 6644129827) (lf 6644129827)) (node (lf 5302181955) (lf 8486421107193269551156) (lf 5302181955) (lf 5302181955)) (node (lf 108203214782563847118798918) (lf 1130496975964553252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 7674737332057157451802) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 7453376408669798318116) (lf 155659)) (node (lf 12148056197) (lf 136347495776280) (lf 12148056197) (lf 12148056197)) (node (lf 7047159879) (lf 8855473082258443518004) (lf 7047159879) (lf 7047159879)) (node (lf 9076843046387410583718) (lf 1130512369530224682) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 11543085067) (lf 7969876249829001691198) (lf 1269899)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 7583965263) (lf 1080966172667363386) (lf 7583965263) (lf 7583965263)) (node (lf 958563) (lf 7305577260705321746440) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 102263641817146) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 136353669906516) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571270) (lf 1117009263874359380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 963864884028997656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 8855392013067104190508) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827030) (lf 1130522263121756172) (lf 1827030) (lf 1827030)) (node (lf 3326257) (lf 6272586621870053474326) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204363) (lf 3449251) (lf 8781505954281794551846) (lf 1204363)) (node (lf 58827831877675) (lf 7084324429206577840156) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 7896125297933001785398) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930564976683) (lf 1130531061630828592) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552835717) (lf 15033524320) (lf 8560262135479863541828) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 123157382692916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728595) (lf 1035933474257322048) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7969732104954111623176) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 117657073041494) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623157) (lf 16107044970) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882073) (lf 1117019159478976602) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 864791188308672536) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 1116987273641803820) (lf 5570617411) (lf 5570617411)) (node (lf 1013431976714764496) (lf 1130488178931875862) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457347) (lf 7453340372176197894166) (lf 3457347) (lf 3457347)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 7010555475006696325162) (lf 9463472261)) (node (lf 1417261) (lf 8855247889082935050268) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8855401025763917086774) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1130531062973005892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 918828891312324652) (lf 8560289163674697580624) (lf 1187975)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 8265105227498765598796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 7453367386077380771848) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 136348770959466) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 7527091331768779194412) (lf 32439015923739) (lf 32439015923739)) (node (lf 123159866687700) (lf 138001863581764) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227927) (lf 7969903243938975268876) (lf 3227927) (lf 3227927))) (node (node (lf 12886179984) (lf 1116998268757737496) (lf 12886179984) (lf 12886179984)) (node (lf 46734412128323) (lf 9150422829054728552500) (lf 46734412128323) (lf 46734412128323)) (node (lf 15571108004) (lf 1130496975293464602) (lf 15571108004) (lf 15571108004)) (node (lf 3178833) (lf 7453232287984164061210) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 117657073008664) (lf 8781559999676346351658) (lf 1237127)) (node (lf 792728653582860428) (lf 8486421093999130017820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 918836584605384762) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856716849) (lf 1130525566220091472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187977) (lf 963869285632622644) (lf 1187977) (lf 1187977)) (node (lf 3557187605) (lf 131954281152576) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 8265105231896812109908) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708339416) (lf 8191291192222633558024) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 48929945329673) (lf 12214255640) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 7453232284685629177876) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1008923970718318616) (lf 15235063971) (lf 15235063971)) (node (lf 47834057990211) (lf 954862083089530932) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108608643271) (lf 1130534359360454692) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277151) (lf 8191264180520473935898) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 7969930278730879074340) (lf 548883)) (node (lf 10847144907794593103878) (lf 102265050841116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094341) (lf 837769592289312822) (lf 7047094341) (lf 7047094341)) (node (lf 66528037642343) (lf 1130522265135022122) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 24740152582149) (lf 12214919222) (lf 7674755366246876266558) (lf 24740152582149)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 8265060184905422045248) (lf 7584096337) (lf 7584096337)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 105560230330375) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 15033172058) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1117010363385856086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3252619) (lf 8559955859918876213260) (lf 3252619) (lf 3252619))) (node (node (lf 837755303000948874) (lf 1080958476085461016) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105565935550638) (lf 1008900880974168108) (lf 105565935550638) (lf 105565935550638)) (node (lf 193520556818512) (lf 1130485979774369812) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277113) (lf 7453223278585886048278) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7969876236634862157862) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8486276978811053899804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 918834386655871030) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164705535475786) (lf 909831586185822270) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7527046280383705464964) (lf 868359) (lf 8560226107782356140102) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 136351522422836) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 1008911876761583680) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 7453232278088559411208) (lf 958549) (lf 958549))) (node (node (lf 117110136348821) (lf 1117010364392734806) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362510361) (lf 7084360466799689891884) (lf 4362510361) (lf 4362510361)) (node (lf 8120901717) (lf 8855473106447699329120) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 7010528436916257636364) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 100061598367768) (lf 121506572181645) (lf 121506572181645)) (node (lf 97322144410151951708749891) (lf 7822239241346715402292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459523) (lf 1130500273559961622) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 8781505945485701529622) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 1105944) (lf 7453340383171314171946) (lf 10000375941)) (node (lf 59926672416811) (lf 8486322014807327686684) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124496039062568972) (lf 1080963973643976758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61030076833839) (lf 1130522267014070342) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95667176423558) (lf 1008900883859898412) (lf 8781695132953935151192) (lf 95667176423558)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (node (lf 121510330785989) (lf 1035940071327088716) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 8781532959386884407304) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 810733698323546136) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584825526706189451290) (lf 819749697295401004) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136354476007636) (lf 1130480481410842632) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 8191327223218675843084) (lf 3162395) (lf 3162395))) (node (node (lf 15033958544) (lf 1035940071326973976) (lf 15033958544) (lf 15033958544)) (node (lf 13758931139) (lf 8265006135112823734324) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 1130512368456482842) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7010528444612839030810) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947288) (lf 7453340386469849055280) (lf 9739988966106397196292)) (node (lf 96768634421388) (lf 963856088204754972) (lf 96768634421388) (lf 96768634421388)) (node (lf 6376005711) (lf 8265096210403906191418) (lf 6376005711) (lf 6376005711)) (node (lf 13577312605488510795824) (lf 1130531064315183192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1712273) (lf 837769595577647158) (lf 1712273) (lf 1712273)) (node (lf 99517816152213) (lf 13690945612) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1008922871206723668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914994790460) (lf 8781623031379431981064) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1269787) (lf 14227767320) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9150449846254446313516) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 1130534357481406472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7969786154746709934100) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1117010363385823256) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8855392017465150701620) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 1130511269750145062) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 8781650062872800903194) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 7674611237864660615206) (lf 1138821)) (node (lf 127005875298467) (lf 117658213859356) (lf 127005875298467) (lf 127005875298467)) (node (lf 7046995977) (lf 7822284278442500816950) (lf 7046995977) (lf 7046995977)) (node (lf 16175145191) (lf 1130507971886301232) (lf 16175145191) (lf 16175145191))) (node (node (lf 80999653353768227677749252) (lf 12886007872) (lf 8781560010671462629438) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 7896161332227578953792) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 7969669054559328321544) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 1008918476045942860) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 16643981402) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401685) (lf 9150593984532266614870) (lf 5973401685) (lf 5973401685)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163))) (node (node (lf 1279055281468424212) (lf 918833285130780696) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 35738356260913) (lf 1116987273641672748) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101321437) (lf 1130496974890811412) (lf 15101321437) (lf 15101321437)) (node (lf 3522875) (lf 7969741119849947774998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3441021) (lf 7674755353052736733222) (lf 872488965)) (node (lf 102816082665643) (lf 6715425576528734748700) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385788735498) (lf 954863182601158710) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 1130525565012131902) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385041) (lf 16107233392) (lf 8560289158177139441734) (lf 385041)) (node (lf 132504104607889) (lf 116560447045686) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 8855473088855513284672) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7674611221371986198536) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248530) (lf 9329000538) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1405158271735988248) (lf 810742496966901804) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 6510288921) (lf 9150666047623862812768) (lf 6510288921) (lf 6510288921)) (node (lf 3260687) (lf 7010555458514021908492) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1080963973643681816) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 819754095341912116) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 936831193717538838) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 8191246163922941165590) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 98965375057944) (lf 7674728333653995716650) (lf 13221666949)) (node (lf 33538393350157) (lf 7822257242551085383708) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 1035927976967716918) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1130517869235929162) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 1116987274648551468) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 8486511192379956658252) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 117659959222406) (lf 954848888546885656) (lf 117659959222406) (lf 117659959222406)) (node (lf 1126004372998013082) (lf 837764094731173932) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558297154224275530) (lf 1130493675550572552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 7010438369321756573716) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 963886874261880856) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 7822338320538517733428) (lf 13758931077) (lf 13758931077)) (node (lf 61029808365607) (lf 1130525562596212762) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408215) (lf 7453340374375221149722) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9195012228) (lf 10470121500) (lf 7969903263730184568880) (lf 9195012228)) (node (lf 4228259887) (lf 1035913683316555804) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 102261695660090) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 1130534363923857512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 963870385144250422) (lf 1812111379) (lf 1812111379)) (node (lf 12148048020) (lf 131955086458956) (lf 12148048020) (lf 12148048020)) (node (lf 119311441748119) (lf 1117009263874228308) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986864191) (lf 5682263784414951669772) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738724379) (lf 15435874328) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592311) (lf 8486421102795223040044) (lf 4362592311) (lf 4362592311)) (node (lf 6376087631) (lf 1130493675819008012) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 7674728321559367811092) (lf 3309867) (lf 3309867))) (node (node (lf 10773132750418740527108) (lf 136347495645208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 1008905279020679220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 1130517866820010022) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408231) (lf 7969759141945038684196) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 8560081973902582349860) (lf 155653)) (node (lf 99517413499013) (lf 126450951569432) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352519) (lf 1008905279691817012) (lf 5973352519) (lf 5973352519)) (node (lf 9076870068535266394310) (lf 1130500274902138922) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 85771235967004) (lf 7305793463174249873470) (lf 352267)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 5534689829625983565832) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094675) (lf 1116992772206690358) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 126458065109076) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 1035944469642133588) (lf 122609976631495) (lf 122609976631495)) (node (lf 210014640521278) (lf 7010429357724455305228) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590831888008332066826) (lf 819749693805658136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 8265096202707324796972) (lf 106115691405495) (lf 106115691405495)) (node (lf 15034212566) (lf 1130512367516958732) (lf 15034212566) (lf 15034212566)) (node (lf 3211569) (lf 7674755343157132083220) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3375481) (lf 7969849215037097885734) (lf 1204359)) (node (lf 1035927981531652230) (lf 6641602571436743295004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101532535098593296452) (lf 864791191127326774) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 61030211084387) (lf 1130517867491098672) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 112711552868493) (lf 14362435670) (lf 8781541999571487998020) (lf 112711552868493)) (node (lf 62125695672337) (lf 116560312827956) (lf 62125695672337) (lf 62125695672337)) (node (lf 131955422757008) (lf 9150539929242110165056) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056403) (lf 7305649318299359805448) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 1008922874092453972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 15435907174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1117015860944044122) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 14832345243) (lf 98963160465432) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 8855473077860397006892) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 1130517865612050452) (lf 15101305049) (lf 15101305049)) (node (lf 3309887) (lf 7674611229068567592982) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7969930279830390702118) (lf 2483134469)) (node (lf 837765199746654346) (lf 810733700873879580) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 963870381855916086) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1130517868833275972) (lf 7584194605) (lf 7584194605))) (node (node (lf 647215) (lf 819749699509993516) (lf 8191327260602071187536) (lf 647215)) (node (lf 1080969475564880016) (lf 12214681654) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972254741) (lf 954875278302806092) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 7674701293364533772296) (lf 974903) (lf 974903))) (node (node (lf 47830836387863) (lf 1117015860944044043) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064422427) (lf 9150395803058917769260) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 137999716098084) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 7453367388276404027404) (lf 3227925) (lf 3227925))) (node (node (lf 15100780689) (lf 1116994970222805016) (lf 15100780689) (lf 15100780689)) (node (lf 8338874188302428700867) (lf 8264979113515059462196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15235326117) (lf 1130493676758532122) (lf 15235326117) (lf 15235326117)) (node (lf 3457357) (lf 8781650060673777647638) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 105562444922904) (lf 7969903260431649685546) (lf 319495)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 8486367067296275890234) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040902830) (lf 972891876573773904) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187981) (lf 864790093830291508) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 1080976068272013388) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708339416) (lf 8191264170624869285896) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 48929945346057) (lf 1116978477548142616) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124077) (lf 7527136367765052981292) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 1130511267736879112) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 7453178241490100633620) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 1080980466318344216) (lf 11208532131) (lf 11208532131)) (node (lf 6912794691) (lf 918833287144243252) (lf 6912794691) (lf 6912794691)) (node (lf 108203214782563847118798886) (lf 1130500274499485732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 8781541976481743814682) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 7674737337554715590692) (lf 286731)) (node (lf 810742502000967812) (lf 94568469331996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973270537) (lf 1116991671688314932) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266164902) (lf 909820591069544490) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 11543863340) (lf 7453376422963449479230) (lf 1400971)) (node (lf 11879702695) (lf 116559775957036) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 1116994970223198266) (lf 6510223437) (lf 6510223437)) (node (lf 974947) (lf 7453151213295266594824) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 102263910252602) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 14362034262) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 1035945568885227606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 94564040146968) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 9150539918246993887276) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1130525561656688652) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7453178242589612261398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3473785) (lf 7305793449980110340134) (lf 1335435)) (node (lf 32438747488291) (lf 7527046286976412385308) (lf 32438747488291) (lf 32438747488291)) (node (lf 50032947060803) (lf 918834385582129206) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076801099) (lf 1130534360165761072) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552966797) (lf 15436144742) (lf 8781623064364780814404) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 126455917625396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 105560230543424) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7010510420318724866056) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1008923973604081750) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362526745) (lf 16643981418) (lf 4362526745) (lf 4362526745)) (node (lf 6510288981) (lf 131948912394330) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 8560027917512914272268) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 918834384642424856) (lf 10537312397) (lf 10537312397)) (node (lf 6644359235) (lf 9150666019036560490540) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1130493676490096662) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 7969849206241004863510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 7453277332776530870314) (lf 10000343173)) (node (lf 26941055131685) (lf 9150395794262824747036) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1008906378532306998) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 1130534361507938372) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433745) (lf 954857688331354156) (lf 8781650092559614853200) (lf 1433745)) (node (lf 3959857203) (lf 112162668904506) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 8486466156383682871372) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 7674728314962298044424) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 1117024658312331376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455804051498) (lf 7822239236948668891180) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454570708) (lf 138002266234954) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277079) (lf 8191264172823892541452) (lf 3277079) (lf 3277079))) (node (node (lf 15033663632) (lf 954875276826345496) (lf 15033663632) (lf 15033663632)) (node (lf 5704884293) (lf 7527136372163099492404) (lf 5704884293) (lf 5704884293)) (node (lf 127558517031076) (lf 1130500273828397082) (lf 127558517031076) (lf 127558517031076)) (node (lf 3375445) (lf 7674593216869081333786) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 9060433944) (lf 8781587021274110623786) (lf 1368199)) (node (lf 96768634470564) (lf 8486457122796149047324) (lf 96768634470564) (lf 96768634470564)) (node (lf 990906280989720716) (lf 8265060181606887161914) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129454063665) (lf 1130531063778312272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 11879456905) (lf 11879456905)) (node (lf 4094074901) (lf 136352327729216) (lf 4094074901) (lf 4094074901)) (node (lf 47834326425623) (lf 8486466160781729382484) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712007896) (lf 8560226073697495678984) (lf 16712007896) (lf 16712007896))) (node (node (lf 5972893717) (lf 12482723864) (lf 5972893717) (lf 5972893717)) (node (lf 4362575901) (lf 8486367059599694495788) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1130522262853320712) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 7453250299084138692628) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1035945568885194776) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 8265096207105371308084) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608643239) (lf 1130496976098770982) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 8560199061995336056858) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 8781650068370359042084) (lf 548899)) (node (lf 10847144912193109417990) (lf 105563585773596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436383241) (lf 837769593363054646) (lf 5436383241) (lf 5436383241)) (node (lf 7584161895) (lf 1130525563669954602) (lf 7584161895) (lf 7584161895))) (node (node (lf 24740957921293) (lf 12214951990) (lf 7969903271426765963326) (lf 24740957921293)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 7583965201) (lf 8486421113790339317824) (lf 7583965201) (lf 7583965201)) (node (lf 811059) (lf 7010438362724686807048) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 15435874394) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 8486511197877514797142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 102264984453258) (lf 1116987273641295896) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015844192430) (lf 1035922479141044268) (lf 105015844192430) (lf 105015844192430)) (node (lf 1585320401457315920) (lf 1130488178797658132) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 7010510428015306260502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3375485) (lf 7453376409769309945894) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 774704904928591900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 8855355989767643299894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475754) (lf 1130514569895690302) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7527046286980976582794) (lf 1106026) (lf 8191327255104513048646) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 102266795671606) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 8855446067257749012544) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 7674593206973476683784) (lf 958517) (lf 958517))) (node (node (lf 117110136283269) (lf 123154631229530) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705077) (lf 7527082324569524437036) (lf 8120705077) (lf 8120705077)) (node (lf 5973385241) (lf 9150621011627589025888) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1008906378532012056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 7896026217641687826484) (lf 13356277955) (lf 13356277955)) (node (lf 7181459491) (lf 1130507970141470742) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 7453367393773962166294) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 1138712) (lf 7969849217236121141290) (lf 11074117765)) (node (lf 24741897609229) (lf 819740901202378780) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 8486511180285328752694) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449960527) (lf 1130525565549002822) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 126456320278586) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 112157300310092) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 7453376393276635529224) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 819740897712504856) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 8855256905078282829868) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1130484879457419272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 8781695091172493295628) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 112157300195352) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 8486367063997741006900) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616103) (lf 1130514567479771162) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 7453250302382673575962) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 136348502523928) (lf 7453367408067613327408) (lf 79174032212100)) (node (lf 1433647) (lf 8486466129995403804700) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9150539925943575281722) (lf 7449747535) (lf 7449747535)) (node (lf 13577312604388730732592) (lf 1130534362850115672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 918834388870463542) (lf 14027202705) (lf 14027202705)) (node (lf 12148162724) (lf 123158993305676) (lf 12148162724) (lf 12148162724)) (node (lf 103367511405016791359471638) (lf 1035944469373599828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056413) (lf 8560289124092278980616) (lf 2056413) (lf 2056413))) (node (node (lf 32437673631771) (lf 14362001432) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 1130484879725854732) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 7453340371076686266388) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 123151745499160) (lf 15235113123) (lf 15235113123)) (node (lf 117661100425350) (lf 9150539922645040398388) (lf 117661100425350) (lf 117661100425350)) (node (lf 128108608413863) (lf 1130512369261789222) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473761) (lf 7453232293481722200100) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 8560054953404329705510) (lf 1204357)) (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159889) (lf 7896071254737473241142) (lf 7047159889) (lf 7047159889)) (node (lf 16712016103) (lf 1130511270421233712) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 12886040640) (lf 8191327250706466537534) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 954868680159297600) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 8191029983444245594120) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 112159515033676) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 126458870415456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 8855473100950141190230) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 954862082686615576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592305) (lf 8486511174787770613804) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 1130500273425743892) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162431) (lf 8191102048734865047574) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 7969903258232626429990) (lf 1409359877)) (node (lf 102815948431523) (lf 6862999529118679597084) (lf 102815948431523) (lf 102815948431523)) (node (lf 112163810721930) (lf 8265096208204882935862) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584194667) (lf 1130531062570352702) (lf 7584194667) (lf 7584194667))) (node (node (lf 647185) (lf 16107266160) (lf 8781650087062056714310) (lf 647185)) (node (lf 864788446912544912) (lf 117659958689846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 1080969471202246720) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7453277314084833198088) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 131950724382810) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405189058732671028) (lf 8264952087519248678956) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 66526963769369) (lf 1117019159479009382) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 7453277316283856453644) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1116992771199516696) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 8855256909476329340980) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1130517865746268182) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 7674755344256643710998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 100064618266648) (lf 7453376411968333201450) (lf 13221798021)) (node (lf 59926672416781) (lf 8264979100320919928860) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 8855473083357955145782) (lf 121510062301381) (lf 121510062301381)) (node (lf 16108085478) (lf 1130522267282505802) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 112163071557696) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1008918473831350348) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147497) (lf 8560181037701221892104) (lf 8121147497) (lf 8121147497))) (node (node (lf 13745439023113) (lf 963856087935844376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126002723126591642) (lf 8264979109117012951084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224275482) (lf 1130494775062216712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 7453160227091591118868) (lf 3391773) (lf 3391773))) (node (node (lf 3422871587) (lf 116554273030168) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 7896125296833490157620) (lf 14295801989) (lf 14295801989)) (node (lf 56631493189671) (lf 1130531060154433562) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 7453367395972985421850) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9664798854) (lf 774704907143184412) (lf 8191264192615101841456) (lf 9664798854)) (node (lf 7449485359) (lf 8855473069064303984668) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1080966172667232314) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 5460866824533992112136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 100064618561590) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 8486511196778003169364) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986733119) (lf 6051198665889813790732) (lf 7986733119) (lf 7986733119))) (node (node (lf 32437673615379) (lf 868376) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362592287) (lf 918828889097732140) (lf 4362592287) (lf 4362592287)) (node (lf 6376087583) (lf 1130494775330652172) (lf 6376087583) (lf 6376087583)) (node (lf 3375405) (lf 7674737328758622568468) (lf 3375405) (lf 3375405))) (node (node (lf 1315075282931302404) (lf 1035951066443415576) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436399685) (lf 1035926877187555380) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941383) (lf 1130522264866586662) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424615) (lf 8560054952304818077732) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 7453340379872779288612) (lf 286725)) (node (lf 12148121765) (lf 1080990361923141656) (lf 12148121765) (lf 12148121765)) (node (lf 7047094343) (lf 8855446060660679245876) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266394278) (lf 1130507971483648042) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 1116978478823964700) (lf 7453367415764194721854) (lf 614411)) (node (lf 7449468967) (lf 102266124582956) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 1035930175990972474) (lf 5436465229) (lf 5436465229)) (node (lf 132506722107568) (lf 7010429355525432049672) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 12013707411) (lf 1116992772475125814) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 14227947604) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 8855473099850629562452) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014103650366) (lf 7231790286609372577804) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85232590957989897477251082) (lf 918828887084204056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 8486457131592242069548) (lf 106115691405487) (lf 106115691405487)) (node (lf 1835231) (lf 1130514566540247052) (lf 1835231) (lf 1835231)) (node (lf 3244337) (lf 7969930269934786052116) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3408249) (lf 8191210143922015158310) (lf 1335431)) (node (lf 8486322024707295297670) (lf 6715389547731715719196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535097922191368) (lf 8855301946572114755638) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 61030211084363) (lf 1130522265537675312) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293049477) (lf 1138778) (lf 7969930296323065118788) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 117659824472116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898653840) (lf 9150548936441364922432) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056371) (lf 7453223270889304653832) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 1117009265149542484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362526773) (lf 131956831289446) (lf 4362526773) (lf 4362526773)) (node (lf 8120901719) (lf 126450951569498) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 7010501415318493364236) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 1080962874132037656) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 1130525562193559572) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 8191291208715307974694) (lf 4630618117)) (node (lf 837764100167843978) (lf 8264952078723155656732) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 8265105215404137693238) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1130522266879852612) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 837764092583575559) (lf 8560262142076933308496) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 131953610063926) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544308436063486623812) (lf 8855392030659290234956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 7969849198544423469064) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 1117019160485757030) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115739) (lf 6863008545114027376684) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 138000521404464) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 7453376395475658784780) (lf 3162391) (lf 3162391))) (node (node (lf 15101075613) (lf 954868679756480536) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 8486340042399976734772) (lf 1613893) (lf 1613893)) (node (lf 15637979301) (lf 1130494776270176282) (lf 15637979301) (lf 15637979301)) (node (lf 3490125) (lf 7453223280784909303834) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 116557292929048) (lf 8191264189316566958122) (lf 581639)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 864793390150582330) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 1130522267685158992) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 954862086109429812) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 126456722931776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990910679573102740) (lf 1117004865827848268) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712122600) (lf 8781559980984648679432) (lf 16712122600) (lf 16712122600))) (node (node (lf 5972893719) (lf 11543085080) (lf 5972893719) (lf 5972893719)) (node (lf 4094124061) (lf 7822284272944942678060) (lf 4094124061) (lf 4094124061)) (node (lf 15101304989) (lf 1130512367248523272) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 7453223277486374420500) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 1117009263874179096) (lf 11476967587) (lf 11476967587)) (node (lf 6912860231) (lf 8855355988668131672116) (lf 6912860231) (lf 6912860231)) (node (lf 108203214755541699262988326) (lf 1130507971080994852) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 7674755346455666966554) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 7969885242734605287460) (lf 548875)) (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 7047012361) (lf 7084387493895012302902) (lf 7047012361) (lf 7047012361)) (node (lf 9076870067985174806694) (lf 1130514568553513002) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 12080701492) (lf 7674737351848366751806) (lf 1663115)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 7583965261) (lf 7822338327135587500096) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 7674512142180183867400) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 102263910383674) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 126458199326806) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 117654858448982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847))) (node (node (lf 85772310036618) (lf 1035922479140667416) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935583414) (lf 963864884297777196) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457315920) (lf 1130531059214909452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 7674539171474529533974) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3506553) (lf 7453367402570055188518) (lf 1597579)) (node (lf 58827831894059) (lf 7822194192156302082076) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 8265060179407863906358) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130511271360757822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 15435874315) (lf 7969930297422576746566) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 12080463924) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1080969471202115648) (lf 6107603027) (lf 6107603027)) (node (lf 1126035161941164210) (lf 7231871349203642138632) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 99516339626117) (lf 1035945568885194763) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705079) (lf 136355548954736) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769429) (lf 136347495776346) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7231871351402665394188) (lf 3195149) (lf 3195149))) (node (node (lf 14832345237) (lf 954863182198259736) (lf 14832345237) (lf 14832345237)) (node (lf 5570650179) (lf 7084369478396991160372) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 8191210135125922136086) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 100064886702087) (lf 7969786166841337839658) (lf 11074084997)) (node (lf 33538393350187) (lf 6863008536317934354460) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 1035927976699183158) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 1130514570432561222) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433739) (lf 963864887586111532) (lf 8781695128555888640080) (lf 1433739)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 9150548943038434689100) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 7969876220142187741192) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 10469212184) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455804051482) (lf 819749696221659180) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136354006221012) (lf 138003608412254) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293463) (lf 8560199054298754662412) (lf 3293463) (lf 3293463))) (node (node (lf 15033958556) (lf 963882476215304216) (lf 15033958556) (lf 15033958556)) (node (lf 5704818693) (lf 7822284277342989189172) (lf 5704818693) (lf 5704818693)) (node (lf 15168209060) (lf 1130507970409906202) (lf 15168209060) (lf 15168209060)) (node (lf 3391829) (lf 8191102050933888303130) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 123154362794008) (lf 8191327239711350259754) (lf 1630343)) (node (lf 96768634470540) (lf 8855392004271011168284) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465227) (lf 918836585679126586) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510992464) (lf 1130534362313244752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 1116991672963498036) (lf 14026940553) (lf 14026940553)) (node (lf 3557072917) (lf 116561923440716) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 963886875604074580) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 8191327221019652587528) (lf 2056379) (lf 2056379))) (node (node (lf 5972893705) (lf 12885426200) (lf 5972893705) (lf 5972893705)) (node (lf 4094074925) (lf 864785693569187884) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 1130525561388253192) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309863) (lf 7969759133148945661972) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 117654858416152) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 8486457135990288580660) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 1130500274633703462) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 8191327230915257237530) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 7010528451209908797478) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 112160655638556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159877) (lf 8855274924974350483510) (lf 7047159877) (lf 7047159877)) (node (lf 8121032807) (lf 1130531061228175402) (lf 8121032807) (lf 8121032807))) (node (node (lf 24740957888517) (lf 12483354682) (lf 8191264200311683235902) (lf 24740957888517)) (node (lf 16040452267) (lf 11543593004) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 918839884214009920) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 679987) (lf 7453160220494521352200) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 954875280517398604) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 868442) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1008923971389489238) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 5682272791614206427148) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 819754091852234776) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 94565114265644) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 1130493676355878932) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7674737338654227218470) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 8855211860285916020764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 9150503894947532996662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535279146) (lf 1130517868430622782) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7527046286980775231620) (lf 868363) (lf 8560262136579375169606) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 105565330604086) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 9150593972437638709312) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 126452897726554) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120606745) (lf 7822230229749414133804) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 1080987063388291168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7969759128750899150860) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1035927976698888216) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8264961099116549947444) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1130512368188047382) (lf 1892579) (lf 1892579)) (node (lf 3408201) (lf 7674728322658879438870) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221601413) (lf 94567328481304) (lf 8781505956480817807402) (lf 13221601413)) (node (lf 26941055082509) (lf 8855256896282189807644) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1008906379203444790) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 1130531063107223622) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957193) (lf 94567328989228) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 12483117114) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 1080976068271882316) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 7674737322161552801800) (lf 16577650871) (lf 16577650871))) (node (node (lf 117657878806662) (lf 837755296490422296) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126004372998078634) (lf 7084387488397454164012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 1080976068271767576) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 864790091615698996) (lf 14295867589) (lf 14295867589)) (node (lf 65427989127207) (lf 1130517866014703642) (lf 65427989127207) (lf 65427989127207)) (node (lf 3539285) (lf 8191120065332397817882) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79174032212100) (lf 136348770959384) (lf 7453376415266868084784) (lf 79174032212100)) (node (lf 3288719403) (lf 1035913683048022044) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1008908577555562554) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074449) (lf 1130531064717836382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 954863185889493046) (lf 1204243) (lf 1204243)) (node (lf 12148162708) (lf 126457528238156) (lf 12148162708) (lf 12148162708)) (node (lf 103367511432038939215052822) (lf 116555346821204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2048220) (lf 8781650052977196253192) (lf 2048220) (lf 2048220))) (node (node (lf 50029859676187) (lf 737304) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 918828888023990316) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338135) (lf 1130485979237498892) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 126450683035672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 963869282344288308) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143526599) (lf 1130514568285077542) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 7010528450110397169700) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 7453277330577507614758) (lf 1335429)) (node (lf 819750800901554310) (lf 126454307012636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973352457) (lf 864791190053584950) (lf 5973352457) (lf 5973352457)) (node (lf 136905372803303) (lf 1130512369932877872) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 8265096213702441074752) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 7453178234893030866952) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 1117004867103031372) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 15033253984) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106603545) (lf 1035951066443415642) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 7674521151578461880332) (lf 3482023) (lf 3482023))) (node (node (lf 1279055281468375052) (lf 963869282075574296) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575601) (lf 1008900881645305900) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 1130507970007253012) (lf 15101321433) (lf 15101321433)) (node (lf 3211583) (lf 8560036930209727168534) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 8191264187117543702566) (lf 2483101701)) (node (lf 102816082649251) (lf 7084360458003596869660) (lf 102816082649251) (lf 102816082649251)) (node (lf 13691871370) (lf 8486457137089800208438) (lf 13691871370) (lf 13691871370)) (node (lf 7315742797) (lf 1130534361105285182) (lf 7315742797) (lf 7315742797))) (node (node (lf 253963) (lf 16644104312) (lf 8781695123058330501190) (lf 253963)) (node (lf 1080969475564880044) (lf 12214550582) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 1116998268758081600) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087519248516) (lf 136348770959450) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058732671000) (lf 8486313016404165951532) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 8120901657) (lf 9150666050922397696102) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 7969786150348663422988) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 954865381221548056) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 7084387492795500675124) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1130522263792844822) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 8191291199919214952470) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7231862348606289805445) (lf 100064886702104) (lf 7674737340853250474026) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 8486340029205837201436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1080963973644107830) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436235950) (lf 1130525565817438282) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 819754097556504628) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 116561118134336) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 8855446073854818779212) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121032793) (lf 8781541966586139164680) (lf 8121032793) (lf 8121032793))) (node (node (lf 1677910037) (lf 85767946993688) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 8486340038001930223660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224209946) (lf 1130496974085505032) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 7674521155976508391444) (lf 3440925) (lf 3440925))) (node (node (lf 6644097059) (lf 1008922871206674456) (lf 6644097059) (lf 6644097059)) (node (lf 954875284410613892) (lf 918833286070501428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65428391780391) (lf 1130534358689366042) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490135) (lf 7674728324857902694426) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 810733703893778460) (lf 8781560002974881234992) (lf 1138699)) (node (lf 3154468903) (lf 1080949679992946716) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1116994970223067194) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957392) (lf 7231754255613330292744) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3422773267) (lf 100064886997046) (lf 3422773267) (lf 3422773267)) (node (lf 4228309043) (lf 117661971955796) (lf 4228309043) (lf 4228309043)) (node (lf 122610110881943) (lf 1008922871877861460) (lf 122610110881943) (lf 122610110881943)) (node (lf 7449862207) (lf 6124985642184786214924) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738740763) (lf 16107044888) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 8855355984270085161004) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 1130496974353940492) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 7969885233938512265236) (lf 3457325) (lf 3457325))) (node (node (lf 1315079680977813508) (lf 123152416636952) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5973270597) (lf 98963160776756) (lf 5973270597) (lf 5973270597)) (node (lf 135805726941351) (lf 1130525563401519142) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 7010555471708161441828) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 7453367401470543560740) (lf 548869)) (node (lf 11611185285) (lf 131948912394264) (lf 11611185285) (lf 11611185285)) (node (lf 5436399625) (lf 9150593965840568942644) (lf 5436399625) (lf 5436399625)) (node (lf 8781695141208057757862) (lf 1130511270018580522) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 11543085063) (lf 7674728344649111994430) (lf 1155211)) (node (lf 7449600047) (lf 105564659515436) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 8855473085556978401338) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 7231790284410349322248) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 918836587893719098) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 131955623329876) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1080980466318524500) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957988797898440714) (lf 954857684640038936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115691372719) (lf 954857686116761644) (lf 106115691372719) (lf 106115691372719)) (node (lf 15034212566) (lf 1130517865075179532) (lf 15034212566) (lf 15034212566)) (node (lf 3309873) (lf 8191327227616722354196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3424633) (lf 8560145025396877279270) (lf 1597575)) (node (lf 1400875) (lf 6862963500321660567580) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 7822338321638029361206) (lf 1663051) (lf 1663051)) (node (lf 61030211084331) (lf 1130525564072607792) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112710479093893) (lf 15033491552) (lf 8560226106682844512324) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 12080332852) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131956429430928) (lf 1008911876090445888) (lf 131956429430928) (lf 131956429430928)) (node (lf 1859795) (lf 7674584199774221926408) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 117656804606038) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421721) (lf 136354877866086) (lf 3691421721) (lf 3691421721)) (node (lf 5973401625) (lf 1080990361923141722) (lf 5973401625) (lf 5973401625)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 1116991671687872536) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 1080958476085968940) (lf 5033746499) (lf 5033746499)) (node (lf 15101272273) (lf 1130534358286712852) (lf 15101272273) (lf 15101272273)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 8191327237512327004198) (lf 2483200005)) (node (lf 837765199679471754) (lf 8486313007608072929308) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162635) (lf 8486466144289054965814) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 1130525565414785092) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 837764098019508268) (lf 8781623070961850581072) (lf 1187979)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 9150539935839179931724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 7305793433487435923464) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 131950724382826) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 7084369473998944649260) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570708) (lf 138001460928574) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211543) (lf 7674755338759085572108) (lf 3211543) (lf 3211543))) (node (node (lf 15101075601) (lf 963875879145439256) (lf 15101075601) (lf 15101075601)) (node (lf 5704818755) (lf 8855274923874838855732) (lf 5704818755) (lf 5704818755)) (node (lf 15571108036) (lf 765696606900404250) (lf 15571108036) (lf 15571108036)) (node (lf 3408207) (lf 6272640667264605274138) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122439) (lf 117656804573208) (lf 8560199070791429079082) (lf 1122439)) (node (lf 97318390243469) (lf 9150449837458353291292) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 8855301948771138011194) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913457) (lf 999913474338046032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 12885770304) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 16712122584) (lf 7969930263337716285448) (lf 16712122584) (lf 16712122584))) (node (node (lf 1677893641) (lf 12080021528) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 864785692495446060) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130514566271811592) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 7969732111551181389844) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 117653784674328) (lf 12013838499) (lf 12013838499)) (node (lf 6912925767) (lf 9150503893848021368884) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563847118569510) (lf 1130525563267301412) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490139) (lf 7969903251635556663322) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 7674755351953225105444) (lf 286739)) (node (lf 10846928735012479320070) (lf 100066027552796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973352517) (lf 7527109351664846848054) (lf 5973352517) (lf 5973352517)) (node (lf 1908841) (lf 1130517867088445482) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 12080734260) (lf 7969885257028256448574) (lf 1155085)) (node (lf 16040468655) (lf 11543461932) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 918839883140268096) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 7969660047360073564168) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 105562176700480) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 136353804124246) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1080981565830021206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 102265051635850) (lf 94565113888792) (lf 102265051635850) (lf 102265051635850)) (node (lf 105565935583406) (lf 9150548925446248644652) (lf 105565935583406) (lf 105565935583406)) (node (lf 193520556818520) (lf 1130534357749841932) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178809) (lf 8191048005539336503318) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7674728331454972461094) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 774704903854850076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 8486421108292781178934) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 1130512370872401982) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7526974222789667537028) (lf 15436177510) (lf 8191291226307494019142) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 1116998268757950528) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 7305658325498614562824) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 117657073172566) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623129) (lf 6862999537914772619308) (lf 8120623129) (lf 8120623129)) (node (lf 53332287332377) (lf 1035951066711900256) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301))) (node (node (lf 14832345229) (lf 963870381587218456) (lf 14832345229) (lf 14832345229)) (node (lf 6644392003) (lf 7527091336166825705524) (lf 6644392003) (lf 6644392003)) (node (lf 6913024067) (lf 1130496975025029142) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 8560145016600784257046) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 85770966892568) (lf 8560081977201117233194) (lf 13221568645)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386436) (lf 100062672404534) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960551) (lf 1130517868967493702) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433735) (lf 94567328858156) (lf 8560289168072744091736) (lf 1433735)) (node (lf 3959840803) (lf 12482986042) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530389) (lf 1008918473160212556) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 8560172030501967134728) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 774704900767711256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455803985946) (lf 8264961094718503436332) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136354476007638) (lf 138004682154094) (lf 136354476007638) (lf 136354476007638)) (node (lf 3408153) (lf 8781559983183671934988) (lf 3408153) (lf 3408153))) (node (node (lf 123158188490896) (lf 1008918473160097816) (lf 123158188490896) (lf 123158188490896)) (node (lf 117111747289283) (lf 864790090541957172) (lf 117111747289283) (lf 117111747289283)) (node (lf 15570862244) (lf 1130511268944838682) (lf 15570862244) (lf 15570862244)) (node (lf 3424597) (lf 8560036932408750424090) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 123154631229464) (lf 8560262121186212380714) (lf 1122313)) (node (lf 95119165653132) (lf 9150539909450900865052) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465223) (lf 9150503897146556252218) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510992432) (lf 1130525566756962392) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1450129) (lf 837769590141796359) (lf 1450129) (lf 1450129)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 892989) (lf 8560262102494514708488) (lf 892989) (lf 892989))) (node (node (lf 10330573011789929414664) (lf 13690830872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074909) (lf 8855301941074556616748) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7453277320681902964756) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 1080981565829988376) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 954862084163272756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1130507971215212582) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 8781623041275036631066) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 7453250308979743342630) (lf 1106053)) (node (lf 100617059360931) (lf 116558702215196) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973254153) (lf 7527136373262611120182) (lf 5973254153) (lf 5973254153)) (node (lf 8121098345) (lf 1130534359763107882) (lf 8121098345) (lf 8121098345))) (node (node (lf 42334217805837) (lf 12483387450) (lf 8560199081786545356862) (lf 42334217805837)) (node (lf 12819226791) (lf 131952938975276) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 9150503900445091135552) (lf 132506252353741) (lf 132506252353741)) (node (lf 13651122103079349665842) (lf 7674521149379438624776) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 15944596496403) (lf 112159514902604) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 16107044954) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 6272568601973985820684) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 837768490630152216) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592317) (lf 1080958476085837868) (lf 4362592317) (lf 4362592317)) (node (lf 123710025212121) (lf 1130494775867523092) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506491) (lf 7453232285785140805654) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3416479) (lf 8191246172719034187814) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 9150359765465805717532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 7896161326730020814902) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355929156955920744490) (lf 1130522266477199422) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 253969) (lf 1138794) (lf 8781623065464292442182) (lf 253969)) (node (lf 132503030833297) (lf 112162400469046) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 1035933474525855808) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 7453250292487068925960) (lf 991351) (lf 991351))) (node (node (lf 954848892909928580) (lf 126453166162010) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705049) (lf 7896017206044386557996) (lf 8120705049) (lf 8120705049)) (node (lf 8120967257) (lf 1117015860944126048) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 8560054939110678544396) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 100062672109592) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8486322028001467220020) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1130514567211335702) (lf 1859779) (lf 1859779)) (node (lf 3457353) (lf 7969885235038023893014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 98965106622488) (lf 7453367404769078444074) (lf 11074183301)) (node (lf 59926672416805) (lf 7084387479601361141788) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 9150593966940080570422) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 1130534361642156102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 1080958477897957420) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 1117004865827717196) (lf 121510599237781) (lf 121510599237781)) (node (lf 1117028512710705334) (lf 7969885227341442498568) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870385950048390) (lf 918820090991050776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 7527109346167288709164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 50033349713947) (lf 1130488177992351752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 6124994653782087483412) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1117004865827602456) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 9150449850652492824628) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 1130522264061280282) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 7453277323980437848090) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79174032212100) (lf 10470088732) (lf 7674755358550294872112) (lf 79174032212100)) (node (lf 3288719399) (lf 8486511165991677591580) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1035930175722438714) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074417) (lf 1130534363252768862) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 963870384875814966) (lf 1543675923) (lf 1543675923)) (node (lf 99517749035156) (lf 13691076684) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748167) (lf 1080980466318393428) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986864223) (lf 5534689831825006821388) (lf 7986864223) (lf 7986864223))) (node (node (lf 50029725442067) (lf 15033171992) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592315) (lf 8265060173910305767468) (lf 4362592315) (lf 4362592315)) (node (lf 6376087639) (lf 1130488178260787212) (lf 6376087639) (lf 6376087639)) (node (lf 3260715) (lf 7453367392674450538516) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 7114276888) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 8486466143189543338036) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407143526567) (lf 936839989810561062) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 7453250307880231714852) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 7305766428382346068006) (lf 1597573)) (node (lf 1035923583015338118) (lf 10469851164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094281) (lf 8265006136212335362102) (lf 7047094281) (lf 7047094281)) (node (lf 16712081641) (lf 909823889604427824) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293082253) (lf 14228217940) (lf 7969885260326791331908) (lf 95118293082253)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 131956429430988) (lf 8486457142587358347328) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023603) (lf 7674539163777948139528) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 963886877550231636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 131956428636256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288983) (lf 123152416637018) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 10537361557) (lf 1008905279020367896) (lf 10537361557) (lf 10537361557)) (node (lf 12953567408) (lf 9150593961442522431532) (lf 12953567408) (lf 12953567408)) (node (lf 15101321425) (lf 1130512368053829652) (lf 15101321425) (lf 15101321425)) (node (lf 3244351) (lf 7010528442413815775254) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 8560199068592405823526) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 7527082315773431414812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112163810721930) (lf 954863183674900534) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742765) (lf 1130512371275055172) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 16644137080) (lf 8560262138778398425162) (lf 385055)) (node (lf 1080961229026328720) (lf 123157516910646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 963886882651390098) (lf 8265096220299510841420) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974951) (lf 7305766411889671651336) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 123154631311456) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 810742498040643628) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 1117024657037197418) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178773) (lf 8560081960708442816524) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 102260621656088) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 7527109350565335220276) (lf 15235342531) (lf 15235342531)) (node (lf 15638225093) (lf 1130525562327777302) (lf 15638225093) (lf 15638225093)) (node (lf 3342667) (lf 8191327228716233981974) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 102263641554968) (lf 8781541985277836836906) (lf 73735)) (node (lf 90673421238057828838834188) (lf 837755299711893532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1116992771199942710) (lf 121510062301325) (lf 121510062301325)) (node (lf 16108085422) (lf 1130531063375659082) (lf 16108085422) (lf 16108085422))) (node (node (lf 5436219409) (lf 837768496066019380) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217428) (lf 9150593979034708475980) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872496543863466164312) (lf 7674755336560062316552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48929945346069) (lf 1035913683047514136) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575931) (lf 837764095804915756) (lf 4362575931) (lf 4362575931)) (node (lf 1558295504352788506) (lf 1130500272620437512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 1035944469373550616) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 7453376403172240179226) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 819740903416971292) (lf 8781650074967428808752) (lf 106507)) (node (lf 4228243499) (lf 1116978477548781596) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 8486511182484352008250) (lf 7449862223) (lf 7449862223)) (node (lf 132507124957360) (lf 7453115184498247565320) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5570256915) (lf 1008906381418037302) (lf 5570256915) (lf 5570256915)) (node (lf 4228309031) (lf 14227816532) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 8855446078252865290324) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 6272559594774731063308) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738707987) (lf 16643981336) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341791) (lf 9150503889449974857772) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 1130500272888872972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 8191246162823429537812) (lf 3522861) (lf 3522861))) (node (node (lf 11611185315) (lf 1080987063388209176) (lf 11611185315) (lf 11611185315)) (node (lf 7047012421) (lf 1116991671688183860) (lf 7047012421) (lf 7047012421)) (node (lf 131407143297191) (lf 1130531060959739942) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 7453277329477995986980) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p39498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26fc0ca8186937f014c0b380751ae1061e03c91cf1c2e47ac715824f1b1e021c1258de900a602b40d58da7016209d404180f923ce061c6e08061036a47940a387490e221cdc06289bf234239848f6ce7723c711b48e3418780f2473c70b91eb1c56093c6c78087049637a402980ad0162061c4df8e610aaa39dc8828e6d0b1213f473984030a0e395a0c3ce2b049e363c0c38e61137f44fc22c84571cae392c1fd8e6c8f7b03143a9871590621cd20c3ce2b049e363c0d58da701f2110c04191e31cda11b44df87bd0e2a1d5c0c3822913ed26fe04186ed086e08a44df51e38886441422e8e771c9646840dc91e2a3cf47ac03c91cf23ce385a8f5c6ed23d30a341ce838ea3cf38ac125824f01b637a46c78d7100a614428f2c6ed05f60c0c1c982971c01478e1d2818308661d5c40387bca387470c39d51e18dda02240c751df8d4a1a64034806b063e1c128eec10102a5476e3a588070ed547660a3807123af1d148eac82f0e41474e4188740a3a3110c21951cf8dda46de04591b6a39b012403a51cb88ae10f28e4c5d722ad471e8828e6ca38b0bb402381f8a387083c8e0c7190ed946fe1c791bd852e0c7a8ddc845100320dc40051b98eda031438c873aa35f1bb48d751b78526090a8dad1051ced46ce04491aea363076410751af8212064a8d6c2a5235703148d4c781234f20bc39951a581be0a943c087090e660314236846f22a9468e02880aca34311ec23b91559cae44fc73047058dda033c1c940798e0a01e48aa519fa32201da8cec6ed2337032c1c9515595322a0c19789649cf301ac14b871b83c60872382c0790e0a186c38d8017003600741108e0115060c0c408c1531b811c6e382861f0c1e01e438d85c51c960dcc88d8d7115062a5454b86c30c76104c3fdd1550e011c6e35282f315062a0419389648e0b1a6437240798e0a35c403380788e0b1c1434c86e50e0a0dcc307861f0c362a5c549871b15291c7e035829703c6087a38ec71d10211c1673c870515311c6e31d85ad0d7e1c0442088470e3e1c6c40687fb0cda101c2f0407980f24646350804d009e1732382c60f0e0a14541b991078d6e1c04871d0e30dbd39e635085c90b8e2a6473c8617220e19f454b510780b6441c73c86a10d32103472b91090c0a0c446e0816112c91c163508e730e0a17242e38e7900b6106c2108e6d220f44046b84705a20e46443828ba8974b007c46cc03304151c1630791071ce61c145d58619174a1afc2d688d9108e1c6c3fd85e10816100c1fe8d711cda392c5c7c04f220123661b987008e0b441c5cc860f06e61a8c34c863b11b219b4406871f0ffe210438287010ade15dc3458b8f0c6214342aa8151232a377246cc8d91ce6120c201840f083a12342488e571c9635c45bf8b9f227e013c7bf919781c201da883d107232e39cc8ccc53d0a4a26228cbce7302a2466472b91971cc2023422083b507fa392a8cbce73232e14f44c7842d0a620ff44c2898707aa392a8ccd1951bba39cc89f85071cc239dc2aa91978a7a262a8cac6ed232702240c95107a3260c4414b8e730dba39e46e086a30d32441c2878e5709d22a32883c06b0d4217cc883821f03c617328c9c6a50d320c7a8c8c6990dcd463e14d8662a31b159c26e518b8a821b9a0f7c1ed03de1ab28c4c6b90c2a1b7a8c3c1790331461635b8702a3071b141f384eea3030b4c17a512985ba00d22c8c6f10b2244a441a517f8d9e1b9a8bec1e9006945ee3618702a2f30b5417a51778b1a45d63e69129906e1fba3c5c6f122521e2a8b9c4ad098d206e40d86968ebb1d743e7c8290f9d45c607880d0a2df18748b6c6cb0dc945ae3e5916990861f7a371c61d0dc5459e07782baa2cb1a5c3f188291035458e27791618f961f5e42187d6a2bf0ae415880d0a2bb1b24291814509e1456e1488240a2b3159c1ea8462a2af1bfc8aac66d1082210c40651538b1a454641388290fe1453e3588519095613128a6c01b00620f728a5c1e703ca0d6a8a4c35706b6022c0f282930481451e2838503022545162b081caa287158c0e5514185e2041409a513f811a0eec220513d820204d2204c4091dce101476b4409a26a3bac2048ed4a2770a9c89cc765226f20bc3c0435b8dda0d6a3cdc82f0f3544d620d84031db544ce03683f50da20fca898c0e900e91ebe3d7912f900e1d2a896c06d07ea17a62f485f10d5944ae16a82f2a25320a441c41e983ce07a4356512780da0fd2892c06d07e5448e0468440a24303a40e444bf820e12fa7bfc56308cd3d867c38f6109d23dfa88fc6cb0dd112562368494a23b03a40e5511b81d2144288cd1052215445e0808136a22b158c23551138b3e129a888c067221f03ac03b451180ce01da21dc08d0875142e288869d0a1544362d286f4a217359c2aa8d6ca1ff02341da90fea21301b4883c3b307e944162cf8584a207019c1fa510180ce03b403a50ff88aa10ea87ec4bb097a1aac17990fb8412080401a50f98ad61bd287bc42d0c7a156487ac6f10fbe43ce4218832a1e30a5412150ef83d608fa876c63d085a18d2875c6450efb0974378877d102620ea874c5630de9439e216855ea1cb17fc86b50e3904643864218840a1bf04440c650dd896e12e401a50db8c7e2ca286cc643054219ca86bc1eb0522089286ac5710962156236fc6af0dbd434e246849119bd) (ReplayFast.packedGroup 6 0x4abc6bc8d7ca587013488d52c18b36143a8cbc049232d1c46706913f1c111c26031827b018a1cdc38887690e661c243c086ed249a46c417d838d072a193415552bf81160a4c3768243048e09240e991f8a57b10f422b84430072026a95dc1d90bbe085295cc0632362084c2ef8e08a56f031491091b0a56b20843b452b382b6051a958c0db01ae3542957c255049e3782956c8210e494aae6b3913f1ac94a560319294a55318b46fa52a788f211f4952cdf5227e37ca951c061018a488c0a752a189ce13b42c48dfca53f037c062479390861e4a94ec0f12537169c0e8529981b6035c90891cb1aa1115e046913f087a360c22b8e4ea52f32dc65cc64d1971489e3b99227054d35e61258d78a52b00ec03852938dda1a9434c831f07254a466fa85df1c9948c6918809ca51f20c4396528da3560a9a945c2fb23614a266e28dd30bbe44fc6e850f38d2e1bc48798816a50f1ccc3b880c502fa08da942c70325071bc48798840a503393c9228e68a4ff360c9228d8a907320e4378527d81ce49ee02980aca33b021493d8063248a384c37681b9233a03148d68737072a1c441c6876905f6084a93dc06901a6036c06b8d5d24cf47346be519da48a384c2aa81b9010a018c8d782490e1a031406980db01ae35746be926724d51c36124808500c61bb439a87370e1a1c443a987b90ed2084c10882fb001e004c8ce8393030610cc06681950886025c0598d7ca4f3020c03181d9249a49de11892758ece49ce4188772a44348843b4527180c64932937cdf51ace493406d913aa4db1ccc417872aa4d7021c02480aca4d31bb43258c84a4cf01a4932c07524c71bcc024804b0365498623c847d1c99497e388925d8e6e031292dc8210f5949468d786ed071e0e4c1ca82fb05561e0438487330eca03141099250a4b3161428452578eca493292ac76d0fd61ec2929c06300ca37ca928c17d1b89493e0e98246a49b076410851cb810e472a925c3a709da0fba924c02f048d491e1498246a48b141c2c4524388f211f491ece21227e38728d7c089235d48b60b09202a3ff44fc7294747a3fe061c8e7829700d601e437686a50e8e380c6be827b00fe035c1c7839305f60c446d7923d248648b4903919523c2067c6ca801b005e0bd412a820b1bc148b60309239018a357439b80e90e2248b43a48146a48711cc23f8e0f24834414709523d81ea03ec8ca8dc8a45b0574039804b1b3126466e8913f1ba51d1e3a380790502020c8ff8187052e01ac376838f07260bec188922d1aea26441258d79247a1a046c38669247f2ca41148ad6a47b44146c5847f037a48e46a8923b809a440291cc06101b6058406287330e6e1c2438887210e9248760388003028d264603083950502020c4c8921d1b0e03c444580d0a46f0134288521d81be11cc90e521ba43603124c8c1b5037a35dc6c591e1033e44146b986811b0e05743348990a46b013403b522d849e01ac4458a950c962a5c8b886809b2b0e54352919523c2067c00d802f032a0bd41059235245a365291ac0d7008648ce04c82a524631cb4913c8310f051d1e03c8281010647fc0c3829700d61bb43528d7f07260bec1888db1244e389c918847f04a61d1c6f18dcb03c646548f0819f0036483a913cdb100c20a0404191050d02388c06c8473244e372c90480fb018a1cdc3888749029e051c27381650b0216747125227a3c2067c6cd815d244d48c66d882810106389c23f87471b9647840cf8d9b245b05744b24747837a018407d922d0e921d1c38881970e6e366c06280d301aa357c917c04b00e548b60de8061028e05740b08d9b1abe48ae025911a8e8f1d1c3a4870d0e221d4c39b8183018a15540698e2124530234068521fa43e031265dc8210e9132e665d864f1971489e4bd864b12f948960358076a4471d24910c8210e6d487e39c912f028d4876062866924371cec15487198e321e1a90cd2171bb206f46d45217836a06e46df52158c5a2c52909c08101063722908c0df01b635a2907c2f5041548361e885c6a417038c06852099b9606d46d852079b9206d46d751a3810e06ac8d1478f8f1e48164178744a40701c48d3c0c5234e1c82900c8070ead47fe0718087052e01ac06851fd8dda08a43278ad2a3f72a543278a92a3cf0bec1ca91f0937f44e415247058e221da418191b080f301e48f58e2a80f31c148f38087137e01e4376829f04d60a4c123802501a147e613b80630dda03148d68737072a1c441c6876923eb0bec10751d5a3aa1d928d2d1a5235a39b48d091b4a3e706d40a347058e0a0bec8f3807904ce38ac8f98d7100be099470b8275137e092437691f9071e0a5c70091b10eca1c248fa51f9a3ce1c1404389bf070e47de8ef80d0834306848f051f581b6017c3908781054a0e540e481ab23e91c168f3807904ce38ac8f98d7101b6017c1328e1704ea0924376838d0e0a0e4c1ca82971c02076415287810f0a1c2438887650e4a083c1818dc102a604048facda70076059c03851f3a3ce014c03389bf00ed47c61529139041d47be4178764a3cf01e48f58186a3cb20c43a941878dda09b4138808b0526061a4dfc0790dda031c065838f0566038c1368271030f07941234079a39e385c03c91eb1c56093c6c780e3239e385c8f58e2b00f2093c6c78087049637a402991df015a06ac6d381a11bba)) (q (ReplayFast.packedGroup 6 0x1c4423c8e16a7134c9c9c4538d9c5e38e489f85551c654e2e38885551c254e2670282811c794e1e20083b51c594e169bd8e16a707110c21e538182b605229bfc1e103be1914879537d80e6442c6ee44398c5a10e29bdc6fd1c254c9e13f9326a6f310047035377888238329bac37121e54dce13f83470022004c0c48431046d38a62068e28a6e31bf4713536f9c7610347175357a27e110472983b526ad4db689f8e5ca6d709448795261a4c2395c23a8e60a6d31ccc0625367a39638ca9b2d32d04f238128d4d1a901894d8e9098dc926c307648dc499188ee11ec4c851a9a3520aaa9afce290bda38729aec47708f638cc9add13f1c5d4d669ac8285050e37ba9acce01050638f28ffd1ff1cb94d5e2008e46a6ab091c0e98210a6a71bf470253518bbe49329a6c62d18f208c421b843906860d2437b934c86130c2418290f2a69f18b463c51b9a37208429a6c645075a0ebc879534b8fd61db4108534982c24762990d32101894d169a28212a68f18b47025345a2720aaa9a1c8372683206434b533f88922ada99ed2931c714cee1bb8ab2a67319ec161532386f24c8a60ec6ed183a0df4630533380be4cca99bc34707014cd61d983f2a66700f403853318ba2198a997ce1725f237a2996c27f04ea3862995c5ff0cc54ca63168e5ca4a300e401d8d7b24a2365a993c2871c2d4c961808e32a3b3017c90e87eb0eda083c007800523b1487602f87290e9a48728d0c47f234148869108212a6471bb41bb8c10a6431ce43d0c8070f414c7e12482baa63b38641838db0a6371bb41468392a63303ec0da8083068e0c1c0c092f719761d5238ac015018a1c5438553178e7608bc98ac7eb0ef14c4e1478662a61f4c3c6ee52f983ca4be2988c06909fa0552987c3471c2d4c260db808126114c363d287b2a617021c376826304854c261c081810f461fac3ac526da4da0312983c05304ca4c160f2820aa6071cd40625301851e19f23a0c74102454bfe70183471c314bf60459172a5f7039415d52f98dda022c1308244a5ef03ec0a352f5896215c42ad471b80d61c6a979c16902c63642978c289048d45ce37691728f2b20dc3ca52ef900e1dda976c61b0dc94bae352869906354ba6118809925c71de43f58730a5c317cc1fb524f810e0394133927aa37f47ac6e5517383d60a4412351518d4a0bd25dcc7eb0e2d22d6145821c91671bc44128837106922c633c865e8e370a2c38d47e1a2a2163a3efc845031f20dc3f0415f99761dd2039c6a50dda22dc0398ae702be064c081818f15860c9417a8aac831f1f7c09f86a50d320c7437680730fbe04fc3528699237d01ce039815f8fbe22cc4bd816102ba4baa039c8b10fbe2c5445988b70dda064c0c7801b020607140e0897b163a01cc2b988b50b1e058c0af8d52916b15cc3f787f5106e1fdc3f0884b0ab61a3438148b18fbe04fc3768ad50d4a1a641b9837d25c1209e41488268fbf1bb456a8b1511661a9434c87df155a0bd4179805722e622c46c9837d15862ee418e8101226225ec0aa8d5702da375c27e8dd90ae62c740e2853f222d22c68b987df155a1a9417a82f300ae04543768ad5162a22d445988b1116e47ac97492c7020244c46e5897b02a605546ab82fb070e0c440b680db1b8a375c13b924f09fa1db46ec857b0fd615e4968c73b018945ce3ef8aad0d4a0bd408a86ed15aa2b9c1bb8d9323d64ba41c6838f258e0c4417d80cb04e60a4c6e58dc50392372497181ab049e35da6c9cdcd235e36ca3efc6ed116e1f7c6d481930036040c4bd8d9102ce446c6aa47df85ce2c5434c91af12f60cc419a917315ce2cac3e586e710864b443ef8b05023e12b46c9855b020204e42b981c5163945ce3598b150d320cd459586e70a2a4b44582811f22e54b4658a85450a822c742c092d0a5d7364c6ab804b22614ba66d492c71b214b9e3ee87f710951f3641b87cca5c30c7456152df872a1bb497092dea26f1dc489b82a498cb1bb463252e58cd23222971c0631b92484c0ec9277a4ee46c2632d2e118c9493e03186ed2362083c9278dc8a5c30df41bb8c22a5bf0de460952dd846e1dd43b9882110621da43c191b1249a0de42e892db8556199432d52d98d8215d438152d79c6611e471e52d581121bb4122802f23294b4e0e98244977346bc04486a50d321bb418e8bb905ea040c0c940e18092038428852d18ae63762928c0890dda4942967c0890dda00e401d8d811b3a494608181a5032147ee166837d0699468e07191a2906720cc37851df853619d432f4841908621048c247418e8220c43914887853e1a8434c888700f21d1c54a91fb0c96181430c8a96a21737243168dd29113442c6ab4887a39e1a64352829b0dda0e4c444831f235e484c966838f23be2a14547888b110e198c32f80d10ba2199406981c1038e494450585850af205e46ec457b82fa15ec6ec48898dda0a6c1c78393239e0dcc1888663053e191c34c85ff0bde1b946ca8a990d5e1adc3808845106e1f8440c88889b2b4414342865e9113222454a8a8f0dda2a1434c86a30a262a342bb8dbf1c2609d49678dd9034236546c552cf896205e41a48a0b0d2e071431790d515214b3613a82771bd54b2e23d847725494b26070926aa58f040c8ca513b853609dc03186630cbe1744332913b24994b1606287150ee54abe41787709af3) (q (ReplayFast.packedGroup 6 0xa3c13980cd0aaa06e40408d4b227e10f48e584551c824de43c386751c9238fc20c8e549c9310342008e488f0f017c32d85d124be1e1c6f9525f80be11ec92f92b6a6f3036c06a8d7ea56f017c3b48401249a37c2720c55526f21c426a5c29505320a3c139805f1c1a38846fa80db0f0e196433a8e5f081a393488484191c811e1e0ec865b0ba215e48dc455384560a6c2a9938d080e38d22a9c22b05320a3c13980cd0aa615540dc817f01021e1c6a5913f08820ed495b8407267b104c71f52b79c9e47e62008e429a97017c6a58e591c4237d406e847103b203148dc87330e6a1cdc2e8882f1062208432d87810ee61da433282a7046e083c31f824d0b5a0c223c3c22b052a033c2aa92b6845715540dc808100be1bb411591f90cbe198c33286790ba24ddc9e88e331c1a38841c780db04ea0e5415587850f0e20843f587690e7649340628df508f64cac72651f98de6197c33191f9011a10f499e8440a3f3198c32f822b276a15540dc80811c6647e48f586850bde4a4a9dac5550372020432f93b5277e383c2038710a76b1bb47198e591c1a0e3c06e8471011645cc1218df5056a4afc710422b8aaa05fc115865f0cf219d49bb93b527a2225632f867926ee1bb407893c1112a03429e0ce210dda4f029dac5550e224e2e2068e14a6ef1bb40458247004a4e2a115c6f3045602349e5843ca67b009c1da93b501a108ae115827f26ee15540dc808100be4e6472c80dd08e2031439b88210ed2198c2e884071c9a4cac6fa830703b20852115c55503720204115933d278f02340138440a6ef15540bf86ed00d24ddc32f867927164eec7068e2101e203449e0c0871b0a09b412788c6a77702349e3843ca7171bb40458243048e03440f293c0a6ef01a4379933d04fe4e2c9bb53b5a79211aa9bbc5550372020402f8e5901ba11c4062873710421da433185d1080e3934995924d1be94cf62aa81b9010208ac9df92b7a76a1c42115c6ed1c1a022c8b9824703a64eea0bfc17d02fe4adc99e80cf053608ac71c533d9b7e1bb49bb8e3907260e3c17d8395267a47ac97e8e271c26036c0b08275243a1fac3c393d38cbe4f3633282aaa6ef1bb41a3822b1c2600940108246a56f05e40be808100be4adc9bb8483279a09cc147829b052a4d9c702935d1c32035401c824f24da02629e6d3770cbe4f349e8c08d087a110424d93cf804e03429e6d3770cbe19d495b855502fe38cc72f9293265610347265377a56e1bcc9bb808d087a11041da846b011e4f3414d9367080e4e329e6d377011a10f437993cb88820ed423580270cbe198c06893c981ca186434253a58496221a9bbd2b70aaa05fc0be80810dda4e647198e5905360e4c23882fb252647ac97e8e211c1a09d491c52b78aaa1bb41a393a5004a008401380cf048e4dda0bfc17d00be1bb4034817f045638e414d8393071e0bec18883951bfa4adc32f86630cca19e42e893c91c4d4ade14d86ed07260bec02f86f31cd2037495b938b1cb94ade734808108da4f2c95b8e12a79739a42368081257e4f0e8f58e268457020437683471c26022c8b9829504864efc1238dfd1cba074c0f2828304564f0c734422b80be037423693b882ff01a402f86ed0aaa4e940bf938d05360e4c1c782fb06220e5411593cf0cbe198c89f86650cf217446fa8e212793036c13b9344845701a49d2817f271a0a6c2aa817d01021bcc11591f92717023421e844101a20ed4071846aa3f3396423893ca845705fc03493a50aaa05f48fc938b08e24efc72c417f80d24e942aa817f02f205f4040805f07be11ec9e493cd09064f3c9b38e3301aa00e4046843d0882110c1d0809b0e5e1cb441088310e1e1cd400a822b01894f3e35086990dda0a6c8ef83930cc60c4430453cd82fa155403493a507be11ec9e480810de64f2c046843d08820ed4235808f279a0a6c2039366a79b02040be855508f64f2c046843d0de611041da846b00d2482a9e5c05f0dda38cc72c829b01ba0e4c17d83111bea4ade13e92b6a387470c06253c980d247e49d88e0d1c0a023421e829b0cbe4f1e24d80d0a3f301a437991f9011a10f49df84411c0a0ed414d920b08d547e604086ed1c1a38cc72c808b052645cc12180dd048e37d412481d323f24f168f58e20a74b15540be80810dda0d1c9d2938b011645cc14a8243048e074c0f293bf27764f0e32f80d10cf24f060738270a77f1bb40458295277b091c0198440a777017c72c8df501ba11c414193b98cc64ede2e891b8a74b0d1c2aa817902fa020402f83df08f64ed424180f1276238349d2808d087a035401c80d10886026c139926ca76b155437993b3011a10f422083b508d6038c20380d1052a383a9d9c4071cb14ec63508699011645cc14a865f0cc619d430453af9c5a106471d53ad8cbe4cac70e86791c9d391e72384191ce94eae73b84ed1b814ea66c791cb1cd94e9e9cd8e60a6cf38e471a8d810aaa4d9a9d2ce131afa383c2aa91cb1c1939ae2068e6aa747380c33c8e0ea743370471e80fb068e06229cfcdb31b6e4e769b98438a6531bf4994473d8e7a03129cdc6fd1cb94dfe1a3862d0aaa155c9b98233046e10d46a686f906e24dfa9cccdbf0aaa36da9cbce570dfa394a9cacdc108f236da9c9d2fd1c124cac9c75391a72209fc1408e2f265638f29c8d2fd1c0a38249959326a71f) (ReplayFast.packedGroup 6 0x166c2c248118e6e20843b48e17011645cc700837326b2017c376932f05120754123820f004a00bc17d8307102117662ec9367a5fa0a6499586631c1217bc9c545d98b1206dc21f8e490bb24c2c92284fb1bce37ac7088daf26ab058c998c30723b14c2e96e8e4d1c1211b49d88e4ea5bb0f7c23a846f1c1a4ec472c4e4984f20a0c6f645d9887e06dc040805f018a1cdc41087ad0ed217647208e090bba0a549984e418b12139c0db8081248a379c6f582571b5d379e14a865f0cc617b49bb86848bbb017c3768df31c12022c14a93548bb31624273858500be154c1d383ef0ba2102c2038663052a15ee707859b1c21154e1ef8e0d27624eca21fc58909ce06dc04086a10d320a7c147865f0cc619dc304806d248a03bc068808b1c1a37ac9d18daf050611b412bc0fb060e4a8a0bac43f061205d421f8e771cba095c06d80d51c4e362c8f58e39060a384c316834709331bb456a442b8c1a0e662ef8c84860b0a24985425782ea10fc73b8e5d08f2095c71c83051c2618b41cc8e491bf90e660ba843f1cee0c14709808102e21bb48f58e270e1215ec56a430580be1bb404591730526473c6fe824707260e3c124828503a60bec1ca820f0eca20bc3c082a52785095e0ba843f1cee11e4040805f036e0a1c062873510621d4c3b987b904ae4bf4709862d068e4dfc11b800f0301095e0ba843f1cee11e404081b700be0a1c062873510621dcc6fe82571c2618b41a381d9046d095e21f8dfd02ea39dc23c8081036e017c14380c50aae10ac71382570cca19a473493770196128c2218479018a1cd441887b90c96193421a80132371095e0458287018a1cdc41087690e6620bc3c08d4d0dda0aac9468399049209140e981e52372083c6f385dd0bb20c1412b90f28857022c39a88310e161ccc417872b087e020402f86ed05124c2c12182471b1609240e980391a9602642158177002910fe0ba85531c8210fc24c92dd01aa03747249366a5bb39040ba8553087e126471e8281011a46840dc808100be0314399882f0e564b743a38e19271a101c92f9366a5bb05d47208553087e1264145938727ae4ade8f58e34893306e4040849905164eec24c828b256d126624c80d501ba1bf49d4449989324ade37e91a104fe017c0628733105e1cac89f8e571c56101c04693a924bf093c9c18d4a89331bf49e0443f8aa605d421f92dd0932036c06a80dd26ce0a349da449982ea154c720843f25ba38f40468441076a09cc89f91a10372020424c828d27aa497c6f8c5df080237c224cd3c5271910fe2a9843f0932036c06a80dd26ce47ac9da44999c8205d421f8e3d0502154c89f91a10372020402f80c50e6e20849e593d50ed20a040468573080e4f3c87f93d1087a110401380d1256e1264327864d1a694f5671e8e2f1be61c2470e53cb82ea468404081b91c8210fc71e828100be031439b88210ed2154c89f938727964f529ebd13f27954f569e78e4ea797101c9e55387811a4e1a9e7c28100be1bb46fc8e3503b2177c1c982fb04294f2e8f58e2e887f05d42a98e41037202041a386fd087d4f261da80e508d510fe21f80d501ba4ea221fce0103b209fc89f808d2342017c062873510621dcc11793c11c5639d412783b51b1e116421f53c1a27e395c04684071cda4e1e0799357a79e1102720d3570aa6023472093c1052611049c3938ca78b100471653c19c82154c04686ed277929e6325864d24d205e453c4e3d80f238f2720c553011a11041da8e40a777036c06e93b5a6f2472c711535782ea154c96ed13f011a11041da86fd1ceb395c2008e4a9a9700e404e45538aaa05d48d081b9010239846a58e751c1a154c7198297051a391c9ab45538aaa05d42a94e759a9605d42aa92dc9c8f036c9e24d4b82ea15547308e471c1a0a048d081b90102017c6a580c501b638848f58e749a9705d42aa8e611c8e352c7064e4782ea155473091a10372020472380db01aa38849858d84a6af37d43848e20a5bb39841498e758dfa38ca6a5c73710421da46a585531c6639268f587469a970a043768df50dfa38cc1c982fb1a95391e02f86ed011645cc1238df5004a00cc0e98285237217441fa92909a97017c8d845538dfa3982115c2ff1be905d61158175061302349ab4251a55a1dd2126c08d0882009c0bfd3bb0cbd05d6115817f0102017c72e8175049a09cc147829905360a547138dfd1c72384c06d81d9036e09447298309085e4b72184c05f2372174432d91090cea391a128c475237217442eb865b0cea39d2126c175045639740bf80810dda197c33c86751c4e4ddc73a8e13049a485c03480f1112e0342126c27501b6198c2e8805f081a394c9958dfd03b249348dc8769085e20843ba823682eb08ac72e85571a9a05fc040805f1cd20374236817504e60a3c14c829b052a389c6fe8e391c2607640db91b9018a174439a87370cb620c441086650ee61da4946823723620944126862f061105d61158e5d1cd211b406e805f0dda197c33281751c26154c05f81b7242e38e41c9838f23d60bec18883951c4e37f43c3c2ab227246c22a9c6630ba208ac72e846d01ba020402f84071ca64cac6fe827d26c105d632f8665045639a406e817f0102017c376808b22e6090c1238dfd049200940f280d1056e389c1388277251a027c0ba8a108457154c11582950532)))) (q (q (ReplayFast.packedGroup 6 0x1a64376840b27c60a6c1c7865f0cc60e5433285d10c1219d49f28e2307de1ecc15587a50f114f961d083a7224639629f1ce350b3638da9f0d1051c694f7e0bb8175080e4ade88292b6a77716149dd83a1074e448c0f053bb88fa1624273858500be0fbc20585df27754f2e334860d19132c943278b28990f12543268c88892b1bb49348c8683bf09ec1428dec82ef05d40bb80d301b6035406e93c326fe0d1c9e5808703be4f3c22b910509294f76183862d182512561b9856f0d4a1a643768e4f1cb24a049dc8df900da0c8c1838d41182618b473641df82ea05dc06a80dd2796021c06d93c326fe0d1c0698585279e077c21e845909294f3e035828b01a14f2e8828d8683bf0f7c24c91051cb239b431681dea7874414711537fa20a4af66c383051c1d38fe70b83051b1d12663508699279510ae316849883bf0f7c35086990dda10ac6fc417783be05dc71f51f9890611cc8aa8e5b8532396a71fc08d02ea11041da913f1c7e104c9e2417782ee05d40ef846f1c89396e9e7865e9c8b023422083b5220a47e22bdc40b080239120bbc17503be16140468441076a10f4221913f0af609fc0db808100be03143998737105e20843958749092a38fc01f81771bf6394470e841308ae093c04e4e51811a11041da8027087a0a2c9c380d101ca44520bbc1df011a05d422083b5227e16141d0858909ce15ec13f8081036e017c0628733105e125471f803f0e6a20c4385872b03b2095c00a8db502ee13f495e89c1883a394224ac40708161004722859b1c85077e2bd81b702ea077c2c484951382393492284fb1b6e396c0b1937f27b6398423993c2a7b70a64995537f9b6e09fc9988df4938305d42bd81df092a0d1c236842f0b1215bc37693c509f644144e093b902c639926a0c28f2751125623a846f2785077e2bd827f036e05d4040805f018a1cd439b883110421d4c3b987b90e92350424a81df1c9a49146db858901f6139c27d814902c6396a24acd410af609fc04081b700be031439b88210e9205d42c484e71caa1f246fd849504ae39349228db68f930a6433187c91b2b17bc6ca4e558b12139c02f8e5726fe13ec07d814902c639ca3e4c28b053e4eb4995865f0cee107c72a449582ea16142c5858909ce15ec13f8081036e017c062873710421d2439a88310ee61ccc41787c9068e15bc6fd81d9046e10b412b937f2746196c332849527b344149dcd2811b754e8e02f93b6a6ff395c9228dc084af06dc04082569ce3017c9dc4d418af609fc04081b700be031439a88310f721dcc3a981751ce2077c2c281e18816101c72d859b1cb1077e1a3827f036e0204376855726e618b421a8237121a08cc2218645001e075c0f081df04921be40c0819506e2025c8798d411a86014c05a5361a5224d82738c57b068e4e8c738937f1cc20a6432f8895279f198c2f78684a6ff05d49e7829926fd39c69d1857b04fe02040db805f018a1cdc41087691ce237d49d9c2ff236139c62bd827f010206dc02f80c50e6e20843d6873510621dcc3a9822706e605d49b9840723c616242c2829d09ce0fbc206840b0ba2196c9d9859b0cea39c29d9c59d1cc94e8e2bd834727460a2c9e78e61112a4eca9e7c57b04fe02040db805f018a1cdc41087ad0e6a20c43b9875302ea4dcc20391e2a7470f7c3508699274639849e5c28f0cbe198c33b8608a74715ec13f8081036e017c062873710421eb439a88310ee61d4c0ba9373080e478c2c2828f1cda48c62cd840b1ce5478e02f85890b0a139c1f7840b0ba2198c736859b1ce515ee0db817501021bb48f18427011a44fc21e8441088600cc1da857b1be24efc1238245051209249d191551c3a38fc239803f08ae48c49e553a3a27e11f473a4df1884e1c4423791051c1d15ee2c484e7011a11041da83a1004e00cc89f837300be1bb42bd9173277e091c9ac8289018a1cdc41087ad1cea37c49e78df29be3017c6f883ee8af7109c2bd8710a3c705d48f193a308e611e49e1d1051cb14e8e8f18287036e05d4040805f018a1cdc410874927464bf49da8e09248a36bc2c480fb09ce13ec0a481631c214ed697e857b8b0a102c203857aa747478c0ba9383276a4e8c0ba81b7050e020402f80c50e6e20843a493c31bf7017c6f992451b5a162407d84e709f605240b18dfaa787022c143805f018a1cdc41087490e6620bc3c083730d4a1a6437693c3019e162427393cf248a13ec19193d527b2091412482a5054e192c96f53d98e6e20843b4805f0066074c10893d78ba20fd29eac05f263a38946d8816302994f3e045873710421da4399882f0f020a1c02f86ed1c3a4f2c1248245005e074c10782fb060e054c6da53cb850e0a9c33493c5a20a393a9e1c08b0dda4f061218247004a07949058270a747022c1438081036e017c062873710421da43d686ed07be4e8c6fa92910422084c0e9801305f60c1c12383ef1b6e033c2738158a74702049d185850816101c9ddcdfb0b3637e29d1c3a700be031439b88210f5a4e8a9dac08b0dda0a241238025275303bc0685383850e02040db805f018a1cdc41087ad1c1a37ac9d48e09248a4e0c6d753a980be0e9c9d1c5df27170fbc2738588a3c705d42ec8e6123c6385c04591731c020dcc9ac81b701024dfc72b92451b824e0e2c480fb060e139c951537f8816101c7398e6d265f) (q (ReplayFast.packedGroup 6 0x38bc89f93a9238f1bec7194e5585164bf403581750dda351c2c48e711ca7139c02f8e090a0e13ec6d78e1101f6058c0a44d478dda394c7098e77227e0d1c9a78e5c8f934f6c3e48e52875b020402f843f0516101c9c880c50e6a20c43dc92fd02ea1bb48e38e551a8e381471e8e2f227e0eb471951c7887e0a2c97e806b02ea1bb49ed8e2f1c1239c61a3890b27510c260ba80811cee384c18483af1cb9395621f828b25fa01ac0ba81710dda03bc068890b0dfa4c3a223c449122d0ebe1d38438875b18b49f38c79086e0eb41d7834906861bdc22390f29bff06dc0dc8e38887f47ac21f49c1800a01c2458d2210189176e13e91b0887f05d44e0843f1c6a03cc458857b25ae176c9ad48b1938210fc4588937a7c238e2458c9c1087e38d40798d471bde05d4040805f0dda06e42bd93591c7a031439a88310ee61ee42ed8e2f00da44fc71986fb01a20a2470281d926991bee04593471271176e71e8def0d421a6437683df0bbe183449a89371a4a31dc068864b0512349c70282af04522e4a2bdc28f116110fe4e081750d4a1a642ed86fb087e15ec9e2913f248a0c8c9ca91c7254e0c1c3298c4e8af716141ef847d24c239b487f859b0af51bee37d91a11cee11f423c936d272d1bee24c828f0cbe44fc33c8e6908ee39622edc1b7138205d4040805f0bb610fc9ac80c50e6e20843d687490df64eec6fd85db138206dc040805f02ea10fc9ac80c50e6e20843d687490df64eec2c484e70ade095c9ec46fb8b0a39b49188e548bb706dc4e080811bfe4d7c0db808100be27046ff9359018a05d437685db07be44fc37d8e5f068e4ca463c4e5f80da353e37e8e691c2603cc9f246fb836e020402f80c50e6a20c43dc87730ea605d43768e6d10224554079834703b24dcc219890b030a08bc2218097032a09240598d8e8bb74d640ba86a10d321bb430693970bb6177c49a8d2518ee0d1c37e864b1c26397c69345db8e6a20c43b98753036e05d404086ed1cee353c408834703b231e40c28189045e31dc37d80ff01fa0dc431f85db21e537fe24c828f0cbe01b433c93ed1bf2383c14181d91ce118a60ec8c79030a062411786290c5e1bec07f80fd26e927064e08dff08de11cc23693df22a937fe4e08dff0102017c2c493df09ce4d6420393e2a7e7101c71753f190621ee24e0cdff02ea2704237847308da10fc8aa49c1836e37fc0ba808100be1624273843f26b2031439a8737106220843a987730f721d2420389c11caa37ec036913f248a095c9cf938327df03bc9f2c08b051203424e0c58909ce101c6f982571b6a13f44e053d1811a10f221fc6ed09320a3c036913f275210fc9dbc347121537fe0ba808100be101c9cd8dff1c7237bc71781b900da44fc71993d126b238f4062873510621ee49f383a100264edc1fa53d1851e197c33b93d0a73711c423691fe9bff101c6ff9359272e4d7c89f8081036e017c062873510621ee40ba841d27de4f949cd81b7010205d439a88310ea60d1c0c480f500da4e8473984ff02a94f9639a88310f7205d404093e510214fbe0368081036e017c062873710421da41d0801307ea17449f4c2ff0429397e14493ec9bff1264147865f0cc601b489f86770ba24fb49f48dff036e05d4040805f0dda0a0c062873510621ee420f8e5f1c2a10cc22483471b1a242c07280d0a7d34fa46ffc41f1bfd4fb6376808b04860ade15b80d0a7d703bc0e553e9802606dc040805f050646e29f3c4390866381422483051b014e6e21c939aa7cb1bf472e8e1308660c142248d8aa6bf37f437e8e009b2b37ac1828d7a8f1336041828e0482ef06dc0ba808100220e9c0c483470aa505d60ba81770f12036c06e93e123d64f0a3c4c1750f124fac9f282971b2a1d1a3c4d35f0f1205d42b793e927ce4fac88280811bf2388c72793b9227e06d472c84790e124afc70753eba6be05d40bb92b6a7cf4fa4323878902ee38bc9f3913f25ad4fa69af878902ea05dc71e92b727ca44146fc8e2304ee4d129f2c17502ee4f849afc78902ee4d7c9f48e3d08e64fac3a38e1904f64f929f5d35f051647ac0bb878926be4fa471e847327224f929f4c48305324f6c32f86631c5e17bc8f58684a6bf120c3c481750b12139c0bb86ed26be38f423993e723d61a040ef93cb248a13ec949829327d219a49f5817d15ad4fae239808100be031439b88210e9237ec20e87091c214fa604081711bda48246d880fb06064a8a9e5c4830d021a8434c93cb1c394f9e9ac93e58f1205d42c484e702ee020402f93e39c5e491427d8db31c6e03ec0da8163244703149118148a6bf120c3c4817727be4f8c139865f0cc61a1430785ed26be09dc6f953e382ee4f7c241878927c64d1602f86ed05360e3c1c9865f0cc60e5417d86650d0a174430785ed26be4d146f953e38f1205d42c481771c5e13ec20e8e36a7bf0a3c32f867723d64f4620f8e3a8f1305d40bb93df080e1e249e8874727c14f460ba8e43853236566ca86628f13101c9ef817702ea020402f87891c7a11f49dd81df0f5a208439b80c502fa441434c83df0d4218346fc86810bbe12523c4c40727be0f7c0ba858502ee1ecc3c48475081610040f093e3011a110414d83b50cbe4f4472147b38d421a64139865f0cc6182433a8df904ee388a3c4c40727be0f7c0ba858909ce16140bb805f0d42) (ReplayFast.packedGroup 6 0xd1c4858189030a003c0ca822f0492093c1258d439af649f46ef47b38e6e20843b48733105e1e0402f91b1249a0bec2e885d70cb6199433a82ab264638ea2a9c1e101fa05d435286990dda38d41a3831b073e4c8c630417787be03f40f081750102017c31493b10f6638140db80c50e6a103420088311c2a381c3a987b90cea43fc0bb865f0aa6032c63dc4330886128a314c3ad01fa1bb46fc8e0f1c6a0a0c0458295048e090c0db843f83a609246a443ad81fa07840ba8e23075a10fc7158629247a1fe631792151c0518be14993768c531d1c6f68e2b0d421a641ef85df0c1a2c4a21fc3ad01fa0784711808100be1bb414d93770726198c70182fb0ba210fc9d68ded220a09f471381b9116110fe8ef8e28875b07840ba808100be38640db83ad1c560a1c06287350e6e20c441087530ee61ee43a4843f1c3a48f431492fd273a380a314ce191c5606dc3178dec887f078470c81b70102017c1d68e2b050e031439b88210f5a1cd441887b901fa388c31492fd087e102c184932f1c4918a671593bb24410eb60f080fd1c460eb414c93ad0cbe19d471443ad83c238640db8d4502ea020402f86ed1c9237b406287350e6e20c441087530ee61d243fc8e1d247a379c1d68e0325fe18a471347f983c238640db80fd1c4605d404083df27624bfc0c481850816100407a80f9032a389470d8d9b00b2136409b40fd83c205d435286990dda120c07e80c308de11cc236939b22aa47e49a28c7b227e49147198df50ff2176263dc46f08da39340468441076a4cf23fcc3231b6e03fe1a38307182103f624181e102ea03f434080ff00f2394420381e101fa03fc3a380792796077c2418681010205c402f8ded0ff203140dc9209248a389a3fcc05f0dda1cd439b883110421ee43b487f91c06022c1498247072620660e991f48ff344fc7108175010218b421b848d1a5503fe24181e101fa1a0420381750102017c37687f901fe4bf49c491c7036e031439b88210e92206433486fd18f6351c1a38e530b11206607e80ff25fa4e24040805f02ea101c24181e10d021fe48e381b7018a1cd441887b90ee61d4c0b886ed1a8503fe3fc848303c203f4340840702ea206491881b7036a03fc6ff523181fa4d643fc848303c21a0420381750102017c37692a51c7a37bc8e386692462022c2e8928d23724b4e12492d2a54b03f49ac808100be0314399882f0f021fe424181e10d0205d437692a50cd231ec9a0c37705554a9607e935902ea101c24181e10d021fe440c806d1c0210742098e731c960ecc1f991e389ce13fc12b8dc0a38f38f47178e050cd244fc8f14de58dfa37f26a4c08100be031439b88210ed205d48d6820f05f64c8a6a1d1551c2e4c3c9b98c7b091a10ca40cc6a10d32395c30692308ff3120c0f080fd0d02101c0ba808100be386470e8e2b238e06dc143808b22e603146f6873710421d24317d371075b162428384e709f64f5207ec4070906078407e8e5b03c20eb49a292cd04ee379c6f943ad9c3a379c9ed9345075a380a07ec48303c2396c20380fd036e06d46ff8e2f01ff49146d940fd880e120c31781e102ea020402f80fd1c5e37bc89f8de704ee38cc70280c503b21cd49d188310cc6196c3a987b9019a032c332928d0492093c1258d811bca014c05880ad0886065421b8229030903f624184070c5e191c0f081750102017c3768279018a1cd441887530ee64a94342860f26820d1c63c81890826003c07f80fd045e092c9a38c770b5a1afc2f087f9106e206434b8d430b8a35229a3c5ed274637ca9a0c1e109064a94342808100be101c3178279018a1cdc41087690bba382403685ed08260fd41d98e068bbb0a546f386630ba21772952c08100be120c203862f04f2031439a88310f721d4c0ba86ed0cb64d041a3818918f60044007848d274610cc9525341880e196c2e8865f052a020402f80c50e6e20843b485dd0bda4ade20f8e148c5f191c0f081750102017c3768e191c3a35140db913f1bce38849ed8e0325fe37b472481d918f24e8c062862f0cb631dc39a86850d7e20c430785e10ea61fe40c4883701fe03f49a052a78c963492918c6691ca9488670c93711c55478e719862d1a55471e37692ff1c5631e4738c64b18f539ae71384ed1b613956695864f1a4d39463348b16887f386437e8e2a83bf4d640ef8078875b09f46f641e182ea0a7c21f806b051607841d68e5127264eb48d08e551c7a11e440880f301a2194c49c4e5582ea1bb47384e51875a0a2c1ef847508f620449c3857b24c120467348e591ca216121d6c46f08e611b49cd91550b0a4f6c7288e4c83c30eb40f081b723d64adc6ff41e1a3d607841d6843f05164bf4035829f02ea020402f93ad2722031439b88210e92471c72a8e6b1021471e71a8e3d01e64e1c8e380d09cd71bb49104811a6a6385a3e4c6fd1a8d07868f583ad087e0a2c97e81750102017c7359389018a1cd439b883110421ee43d688110f920c242c28e51276a07841d383af23c51f26040805f087e4bf414583ad1cd64e24062806b02ea1bb43e49221868e242c37e80d101e639b2735c65f0af619dc73548119c0a38d471e9387075e38ca3e4c6fd10210eb61d681b7036a47ac6ff8db30b12141c9f943ada3d610fc145806b02ea020402f84072722031439b88210e920eb43e48e551c7a))) (q (ReplayFast.packedGroup 6 0x15fe1cf84568aa70eb400880fd03c205d435286990dda38d472d83471bf2154c727913f1cb211dc9dc9281060e0c8c6084553802203f423a847b1cb239147344457a64630721d6c011075a468421991b508fa11e488291fe886700448d080fd1cda39a423e8479278a44fc72c43afa48638aa1d6c01103c2077c70283ad0e22109c23b85d91c250eb623d92dd1be2384a0efd3bf1bce4c2a0c2ce231c060a549bb401183c205d41d68011030a01e43a381df075e01be02f806f0d421a643768acf162a193c114862d0c962c4c937913f0c190ebe0f08011030a1d1c0ef8079075a03f40ba808102e2017c350869902ee18bc6f58b150c9e192c589860d07be1c448ce9207018a1c3494641779c1e0a4c0bb4185802203f40f0817505360ebc2198185087301ac4529170830b004414d81e101fa1bb41d6818504ea0ebc219865f0cca0e3c1ca808100be44146fe81b9235110ce72d8df8875f0eb40c2827500220e96376830985360e4c17d838f072a017c8d88765105e1e049e9418580220a6c1d680fd03c205dc8ef862f1c2a0614995840d1c1106161d681e101fa004414d81770c5e477c33185d1049a3834376839305f602040b8805f0d421a646f591050c124b34458919d243105de376839305f60e3c1ca805f1c1e022c8b991cf048e37e412481d304ee47c2008c3ad01fa07840ba808100be154c0bb92fd26ca031439a88310ea61dcc3dc83a508660c240c28e351c7a38bc89f8e330df618b421c84370022004c221818304620654124824f1b02039c0594185a6ca154c04086ed068e31e44858189030a15fc00780f901f606541178249049e092c22b85dd273e1bf43168d47248a3932184c433074a03f42a9808100be0eb40f0817725fa4d94062873510621ee4399882f0e5605d41848e351c7a0ebc719808d2396497c6c0430988660e9407e85530102017c1d681e102ee4bf49b280c50e6e20843d6873510621ee43b9875302ea1bb41a38c79121606240c28011001e03e40ca822f0492093c125857f0bba1bf4327938b061117766d38d8f1bd2015c63d457f8dda31e43408e711cd910ce1d280fd0aa6020402f83ad03c205dc97e9365018a1ccc417878102ea10cc70b443f80d64b82219ce0526ca0e7c1cd8cab0c960aaa1d2c0fd0aa6020402f83ad03c205dc97e9365018a1cd441887730ea60a649b383a50cc64f6c2f7936e874b0a6403581e102ea0204376834712160624007822f049e396c33180d10bde039c6c693db081a360a0bbc0fd0aa60eb40ba808100be05dc9ac80c50e661cd439b882f106220843c087530ee61ee43b485dd086610fc7178def1c7a44fc719924d087217441d291091c5910fe0ba80fd26b2154c04086ed068e31e40c4800f045e093c22b843f2552380221fc0fd0aa602040ba8347031203d4376890900be46c492682fb1bbe054c9d044338bba03f42a9808100be05dc9ac80c50e72201c3f4873510621ee41d681e102ea10fc71a8e2f1bde3814036913f26ee38cc06587c9221238b41d28433082e110c1fb8e370942139c27d858b0afe38e23e4c08b018a1cd441887b90dda17448dc81d300260914219824908864a3433284a2887f177407e85530102017c0bb9359018a1cdc4108749087e38046fd8de4887f177407e85530102017c0bb9359018a1ccc4178781075a05d43e4843f1a86033c2e88d491bbf1bb4327864d268231e26a4ce572212392c20b83f723c639ca3e4c5dd02ee05d470b8711084e4e0c3e44d4381160314399882f0f021bb445891b905f6074c99182450c530924152443f81160eb4376843e8bbb03f42a9808100be05dc9ac80c50e6e20843b4873510621dcc3a983ad03c205d41ef86290bba350c1a38def26a238f26a1c6990d4218340ba80810dda31e44858189030a31dc00780f9032a193c1178da71cea092412780591b1e31ee07380ac8bbb1a640bb86a107be18349ac80fd0aa60eb40ba808100be1bb42ee8def1c0a38f404585df1a4a46e40e9864b10330914124928c8bbb03f40bb85530102017c9ac80c50e6e20843d685dd1c024eec6f245dd82ea078407e81770c521a6435083df0c1a154c040805f26b2031439b88210ed21ccc4178781075a1bb46a1808b26ee032c2ee8665251a0aac1249323103209122eec6990d420f7c30681750bba05d40f080fd0c520f7c040805f018a1cd441887b91cea43fc73083a718f5350e1ef86ed1c2e4ae42ef837d18ed10fe123843f048518a634c86a107be18346fc86811cda17762ef92a71a4d05de07e855303c202040bb85dd265a18a46a18e2f1bde07649d1865b221219d49d74d438102017c062873510621dcc3a983ad02ea1bb41a3890b031206140078195045e0924127824b1a861ece02f80c50e6e20843b48733105e1e048d893a306f24b6a314c0fd0aa6020402f81e10bba4cb4062873710421da4399882f0f020eb40ba8df91c6a07648d893a305f6196c99193cc8bbb03f42a9817703c217747178de71c09177631480fd0aa605dc1d681e102ea020402f86a50d3209e406287330e6e20bc41087810ed217743888deb0f661994155831b26451ece040805f018a1cd441887b902ea197c32d80cb2746128c00991d08aa706dc9f08dfe82ef05dc2a981e1265a0eb40ba808100be1bb4062873510621d4c3b987b31bde) (q (ReplayFast.packedGroup 6 0x24d437681930046040c0188e490ff20fd44c847f99a86162427380c30f561ecc04491af126a1bb40c98023020631ec14a80f51c92017c2e887f9249a020c0ec876d27461fac394874d030a36dc183814e830b11b488281849a87030c3d587b3011246bc49a86ed0326008c0818c7b052a392402f8d431bd649446d68d971bfa020c0ad92cb2405350e06187ab0f6602248d789350dda064c011810318f60a540188e490ff226441fa8d4303b2020c02f85d12746493423b876d1b7e36943f5830702b6487263dce490cc6197c06880f10d0a17b46f98c1d132336d463d8d9e8ff3366463d8dae8f6739240088dcb1ba637446e280db0f66162428384fb1b52375c0dd93548f6700446e88de71b9207640428dcb01b601bc6ec89910f651eae06186ed0f5602240c980230ff2396c14c91708ff30f7c3d591af183a030c49a86ed0112064c0818e490ff20a5444a8d479bea350e6db8da118f70c1c0ad91d8983b004434c86a300de24de2c487e90b0924d60d09378912b0e9c23a80851c921bb40448193020603d48d7805f018a1ccc39a8737105e20c441087210e161d243b480fd112a24266d68d9725424e0244ac6ed0112064c08180f5235e017c0ec80150076364418391b081fb1bb40448193020646bc6cc8daf01fa37aa3fcc3df0d421a64331865f0c3218223d5c0111ba61eac14c86630bde10346ed47ab818600446e587ab0b0a102c2ce8dd68f7344146ea47ab802237143dc82951b92076423a808504f2036c02f806f081a46e46ed85d10f56196a3dcc3df00221a8434c86630cbe18243d5c6750e1b101c6ea462f85f608720f0d32d26ca380a0c2c1e11bf236ec6d180fd82b64a52061c01100e61bb407e81851b9a38f404481930062030c316843d888238ca061c18501860a24702418581fa1bcc31792fd0516061438687870906023421e844127924f3a317c0110dda1eac317808d227e11046e88031032518be3d580fd26b20044039805f0dda1ee404491af03260614011803101ea040c144862f0b12139c40888950c5a37d47268db71b420764183815b0ff2052a44ad1af1c1a36bc0dd87c89023017c6e08e171c02395c0dd830703b217743fcc74b100e1dac9eb82148c5f0a24008806f049a18bc3e4c6ed0112064c08180f5235e0044039805f010a11e43168deb1b3236bc0ad8307028e1d2c4038739018a03540d08d7c849b004403786ed0112064c08180f5235e017c70b8e770bba020c8d0874b100e1ce412680c48f7300446e8878700da4fba3d5c0110f721eac2c484e70b0a0f7c07e93590d321a8c3e491af0fd3167428747c987be4984008805f1bba37146e987870bbe0e9c97c83ef1b861ec40ea934a8f5700443d587b9811a110401883b5232a10046e747ab81fa0f7c9ac801100e649843d5818505124e1404193290f5b1bb4044819301ea46bc008806f1b824eac70083072546093606a824c8f5700446ee87898dfa37620c2c6ed03091e1e008937c8e23020c951470d802201cc6ea8ddd270e442a317c6fd23fd177602f8dc11b4e0eb4700457f832600bc18e88b48aa706ec6e08db7087318b46d743ad860e4aca126c1a11b1d03f62bd828f00221bb41d680fd0af600442198175049910ce3798089010e02346bb8467088e374a214c4ed27010ebe1418dea81fb0a3c00886ed01fa06146e640fd8af60a3c00886ed01fa0eb66ea81858112064c01193a881fb004420380fd27b606146e840fd851e15ec0f086630ba203f413f8227002201cc02f86f30dda126489f824d0112021c6e28dd308ce11b4216890706fe4d8a126c49900da35020f0c01101aa03746c381a11ba903f62bd801101fa4bf46e48185811205d607793ce818700443768dcd1c0a022406140fd851e1264331865f00da17b49f692b71c1d030e924819280df06ec0df8dbf235e3762008c1750022034c06d80dd00de030c9bc8e23010e472c72380fd0ff201e207ec29b23ed030e8f5806f830a05d400880db01aa037406180fd00de360471e91cb242a38ca0efcdef1c7a1a8434c860d1c5e177c692406f8dda05d403781858022036c06e80c3030a4f0c91041858022035406e80c31c7e4dfc3c4818525fa4dea0c2c01101aa365406e937f018638fc0ba81851cbe4e5a0c2c6a10d320f7c2ef860d126a353a07ec6a10d321bb47118e351cda4af41a386fd18f218b43278e5918ee44fc408860c8187030c2bd801101b605d470c80fd0afd05de8f287aa81fb030c2bd801101ba036c0c28e19068e1bb40ba80d326f2021c48480d105324baa061c01101ba035406d81750dda388c71a92bd00df0d1c567401182ea078400880c3075a03f403c8747075e10cc23e862f00de4e3a07ec3ad002203f40f081750dda0a6c1c783930cbe0e5417d866502ee077c1268439018644142148553259637f22a9c05f0f0d10a671084771c4d077e0f080fd00220eb40bb81750dda388c72d8df922762b3c1148b1482ef0a6c0c281df02ee0934706847724810eb600881750dda0eb421491a10866154c1a38c790ca646d22a9c0110852468407e92d71c7a38e489f847d278910a61d680110aa6177403593db053209342148e2f08ea38ca214c65f049a05d43768347112a31e4485842901a2126c63445dd802203f42ee935d126d1bee0ca81c88bbb05d40f085d9a5d6) (ReplayFast.packedGroup 6 0x9360bf806900220a3c077849901a2491400c8309049a355a184c0ef00eb01a403a424d80221bb444493b71ac106160a9801b226105fe0088d5d01d601a403d40fd81a2006403a40c3818609fc13e8dee81870ebc7024011818647ac07e801102fe030a07ec011018603f4044829700d647843768553071d03f606180110dda0a5c1c9831125fa093490c878723d6390a008c6ed01fa02341d680fd011a030c00886ed030a372414993bc830b06140088dcb1b8a03f489f8dd1084e030c03986a10d320c2403c860d251247f4549818723961c32184c24d016e02fc1d280c281fb030c37683090112064c01792470dda0c240448193003600bc0c280c3002201cc2208079092a06840c388871af2082c17380fd0c5a093c6c240fd8dda02240c980f523c2065496391af049a02dc6cc80fd1b5e00ec0ad87408613061412680b7017e030c008805f0dda37146e583090116473c149824704920e3c1c981d323cd0c26008824d016e02fc06186ed0f0e0c246e4417f82fe1d1a126c24d018610a43768297071e4bf4035843d0bba030c0088dc904ea46fa21ec0c308521bb414b838f00d610f42eec08923c2154e0e080d0887b030c21486ed052e0e4c18882fb25fa00446e98787242636a40c28dcb247211d49ed8dd08853030c3528699085210f48d78935063e4c6a21ec0db018600448df442981861a9434c86ed085209cc1c9843d235e0c7a21ec0c30022371413b91be885310f4061801100e610a43298078885310a4220c0c3235e0a6c949443d8852030c21e82930882020c0428e0c888300440398185018610a421e82930536125403c805f018a1ccc417872101fa18b43848df4887b46bc94980c2885306140088dcb1ba63714214847708da1ee46ec44298022374c04280c300be1bb406292bf0e6e1e1c6e4882105361da49458392830b47ac061c0110dda06146e68089032600c421e8011030a364c6e686ed0112064c0818d9d02b603d4011802f018624d40398085085237bc97e8e0503c218b471e82990aa611040de8e431c71110602f84410189154e23a93db1c5d110602f873710421d2431781468853021400881851b26373437680890326040c6ce815b23c206540618935259e4a5439188310e5a10a40de8e3927c206846c08449013510a606181851c3200446c98dcd0dda02240c981031b3a056c49a92950e4220bc3a2873304ee021407a805f018a052423b84e70b1238e20c2c24d030905fe035829902fe396a1d6c19300621102126d13f0022448c01883b5232a373c2008dd0830b00440398185075a4bf43c391af0aa606141d692fd0f0e1bb40448193020603d401880c3126a46bc993824d00be10a47268db71b4238340ad80830bba03148fc91a11cb2441472e45dd80d6017c39b88210e921e22214c185075a4bf43c386ed0112064c08180f50062030c49a91af264e093402f8085085217740624429802201cc97e843900d6017c39b88210e9210a43168e091b32056c3c4c14909ce0fca214c733105e1c8402f8da700761eca1d6c24d030a030c00886f30dda4d642148089235e064c08183ad037601bc6d88dc11b6a36dc2c49105034213ec3408dbb08ce35d46de866908924bcc4ea43ad81860614126935908521bb40448193020624d48d78d47030a4d64061824d085246bc352869906461e241d685dd88ee11e48f643ada5aa021437680890326040c07a8935235e017c06287330e6e20bc41087210e9217741d687ad24a236b46cb87b382b601c23d6c08500be031439b88210ed21ccc41787810e5609240088073054e46b432493232372084c216800503aa0c1c04e8dab04ca35d21d6c05f1b62366c1d68dec8f131bb40448193020603d40188023235e1f244084429802237743c38dcb1ba637446e2808508f210a40dd806f248a36a2214c0db01160044039805f0dda031439b88210ed210a46d483071162083c32481d3103110a600892450f1109360c280c3002201cc12692fd0f0e46bc49a85530f0e4c9c21491af07be1eae34c86a3126d10a63c386ed0112064c08180f5235e0f7c930801100e6017c3d58085018a1cdc4108749087210a431693ab2702369a214c05f1b3210a47094439887237023d5c05f1c1a36dc6d08e5d0106056c2769222892b3884701862d1c5509361ef818501864d6424a91af183a030c0c29359092a1a648d783df0d4624dc0c293590186125404491af126a1bb40c980f502060f7c930805f0f66031439b88210e9224240c280c326b212548d787b30dda02240c980f5126a0f7c930824d0f564b5412487ac8f671a8c34c83df0a261a8430680851cc236dc72e929109da24b23d6c3df0d321a84306805f0f5a46b494685df24d20dd445847ab9c424c746d88e6b010a4a8a126c495126a0f7c930805f112a4e14126808326c112561ef86990d42183493080111bba374c6e285df0f5601bc882868106fe12523d5c5df010a00446e580db00be0bfc4584185818600443d5818500d6396c14c93db1ba202248b841858f56030c00887b3235e06140dd81bf00de30742c484fb220a36f420e93b8830b030c3d587b3011246bc49a86ed0326008c0818c7b052a03d4724805f1a86162427387f91bd636b46cb8df50106056c0a487450e9620bc40387210e72061406247f981861eac3d98089235e))))) (q (q (q (ReplayFast.packedGroup 6 0xe66035839f0731093600885531ac108be048806b049a08bc1ccc3a5224108be117839e849b0e641a3822f01224bf400886ed1abe09341cf842907363182214c0112232396a126c0111abe359c6b8824d220a1a042144399845e024497e839f002235741cc926322410e6600892fd1aba03a4912422f81220e641178553068e00446b38011085635c2117c0ef01224bf403580111aba473404892fd1afa00446ae8e0d0de61a9424c8de105e608bc0259263009e36647038469032e0bb42258a3e8733024400883990aa6359a1ccc091073210f42a9c0ef051601ac117801901a11266035804d226110f61a3843d010e05d221ec0110af635a407786f30dda35442338449120e4f3a1ccc09125fa00446ae919100224bf46ae822f81de4892115d2c5046d0246048822b002208bc6ab4345811643c2115c091002208ac1178d60860b0a54331422b812200441158d67045f0e7c074806724ca0722115c22b01220c1488286810d4a1a641cf822f068a0c6c1cd83990dda319c1be8c248733192c6324345873e441434086a50d321bb46f68d4506360bfc1a292df06ee126207fc37701fd08be72481b701021bb47158e011cda018c23680df018a1cd439b883110421d4c3b98769045e022c1cc839b234a4b4c107422f802235c407481b70102385c98781d9045e09241278d8f24d6468c0ca843d1b4d10ce2ab90f2885300443768d5d1ad20d1c31692e4860b08ac9d3855304560244352869908660c142148dfd1a9a0c6c1cd82ff06890936008824c8aa702441cf44998c9630521a2c4570aae1bb4632862b0c4a0d146064433885239da12bc06327d108ae04886ed0456022c14a93c08457024435286990dda095c7108e0d068e0c6c1cf822b073630321efc61322ad095e0488257220a0f7c24c84330aa6176602491008aa74414048801111121762219c347012239240db80810dda09b4219824f01ae2d644628b5f0aaa10bc6fe80c503b24c5a24cd10506090f7e88283de892b012428843ad8e720312182c4291c4d095e048830504ae37ac1a380e11bda37ac6fc86f30dda09b42338d7b0892093c5ab425781220c141d680e104ad111e236929e88831da48d842578b12139c2c2859d0ade392437986ed04da119c220834704ae388c6c3824f16be2d642168b5684af11b42238d7f1b12037c12b8d75080649fa223c34701d2019c376844916ae093c12992351bc511067248e031afa383c70880d708da39042018e08875b018c72481b7075a0f7c1a381d9085239a423680e90102389c06f80c50e6a20c43a98773045e092493591a3032a369421ec0f903010f7e2148e12875b1bcc376826d08ce0eb41a3843307be388c734824f0aaa2d62219cd8b085315542ec43df8dda11245ab8c69049e155471343ad8d4a1a643768d7d1c26383c2aa844918d20df418d8c2a860b39240db80810022356c6b48d5d1abe018c06f846d068e0764062873510621d4c3b9822f0492093c1258d511ab2021c02991a301c6354c05680f9032a06020efc049222105fe031931881ff1bb46098c11085a303a048c0110dda02440458289048e007401280ff221e355a07fc6ed0122022c1448247004a007400880ff221e358207fc08103be1bb4048808b0512091c012824304920c1497c81b7061203fc075817e81ff00446b380111ae211e46ad806301fd0d161a283410df243ca184c0f301a1093637e8d6c83bf0244376808b0512091c01293ed0cbd05fe012801d00ed03fe0088d5b1ad235646a882830086112406c80c3a4da0272048c6a10d321bb404880c326fa06dc0da8dff1c6637bc7028e3d1b664914316860d1c5e077c2ef817d1909030e07f8dcd037601bc0618da881ff06dc0da8dff1b66030e92284988123484c00886a50d3205fc191824d26fa0c2407f80911ac238cc6f78e3d1b6603ac31683030022358403686ed1826313c0bc926514a5024635286990646030c3768347012237d46db8e6100c6076407d830718261bf43278e5d042a16243b684e70fd61d340a740918d4a1a6419180c3068e0eb40758091075f0bfc1d74091868e1bb447788f11822304c2178555087218b421880fb1c0239dc0ec858909ce095c0a7874b0e92201c41087130eee1d5400a822f030200dc0488249032a02b46c740ff861209349be817f0f5603fa1d7c3011b590eb600886ed1ab635549ee8d7081ff03fc03383ac861309349be817f018638147068deb1b5e385c23c937b0b12139c12b91050022357407580671c1e0364933424d8d4a1a640bf832300221bcc147857b061201cc6e68dd31aae37146d48dd500ce03ac18380d1010e093421943098af60a3c352869902fe0c8c3798309093201b41ef86630bda0ebc9d48589010e13ec233842927c238ec20d8e3688531bb41a388f112162434483842d04550ebe2bd828f0d4a1a6419186f301fe03ac068808708ce0ebc719938d1c6a111c6c043af8dda0d1c478890b121a241c9cc842d060e37d207fc6a50d320c8c00886ed1ab635546b0888901fd0c262bd828f0d4a1a6419180110de635747028e0d1bd636bc03380eb060e0344043890111fa0936233842d11e505fe0bf824d26fa0c2403483ad81d6467a1d2d26322610e6617f8e008613004435086990dda356c6b08d671ae20d1c3168c791112491430683991ac9) (ReplayFast.packedGroup 6 0x1d4e3a987ab9fae40743b9d04b0ed302041a3828303b21da23a9c18501fe1d4c7e987731d6d1e8e0d786f48ee7405c034815300361e1c1d7806902a604047b581af021a006c0ac80e301b6018c0db808104f21dcc83184df02d24a5439382ff100e26a44d68791038a0cf429689b28ee7036c04384ff09fa416c832847b235a092405884070802418422e90568ed308dc3ba88210ed11d4e0c280ff0ee61d4a3b4c76900c64eca3cfc0db25291dce0ec827900d2054c00d80f502021dcc74e8f6305fe059c4db470f837e3fa428384fd1fbe102c7f343f583b2018c041877510421c3c3b48015249a0f8c2e883f51fbd1dce071808707d206543b94753830a03fc7588fc9068e06dc071806902a6056407a81011ed21d4c3c4c03b01b6017c0418395039207440ca81810eaa2084392807102d240ec27f85a72066101c81c4753807603d400d8347036e036c02f80e3010609e43c3819503021d543a9882110621c9439a878300e2031415581690cca122481d86f920711e1e07180870ee702bc87481ca8edb01a40a94185830a03fa3acc083068e08dc3bc87eb0e620fa400180988e971dd4410876900c609e49d9474184621dcc3bc88310fd61e0c39882a501321bee1ca86fa8e0b0bfc1bf457f849e092c79343e9810606dc1a3857f03010616034818481ff03fc1f4902120e23f648288fa903b203ec0da808104ee018c3a08f41049e08c438287748e83076413b8063060646c43b588070ed21d2c41081470eea05741188f730492468a1f4c3e91fae40748258fa5010206dc1a380fb0506076418382370ee61de441887eb0f3a1d6499b81810e770e54220c19522410fa613c80e10f0e11047e98fa11e6602040db80fb060e0fa41f9d2c31fed0fa606b806300ce0754021820f0eda1fac39d87170e9a031400a814f07420fa427383f320b5110613c808303b211043a08f8a88830764041806304f20c1c3c4830703b2020c0318279068e11023c4cf23049e49da3c3c279202e3f247cb8f2f010606dc1a380fb049e08cc3bc87eb0eb206040cb8757a4563da23a4d2371fed1d16124820a8e830d1c11b877510421da4031827903c246c239cc1b700c60c1c97b44478b3e160a07fc0ff088e3f621fcc0630e720fe439085d1105e495a39cc071007e4cd48424499804600c41fa40ff81fe126480e90171d623f247cb81e10e111cde0418087046e08cc0eb824924f63fca384c0fb036e036c1a3808304f21c240c48181032a1c3481e873901c61cda39cc1b701b6017c1a3827925ee1d14417872100be020c90e87eb0ef2270411b473782c618bc81d470d8aee15e4951470980be020c3aa87571042201c3a4877725ee08cc0ad824923463da224cc0ff03c2126237cc5a7094d1266141806309323a747eb8fd31f16036c04181d9037646c48ec876902b620847b187752346092411844998506018c0408499068e0764220c2370eea208422044998932412a317c59d039518962ce81cc8bbb01b41fc4499850606dc24c457f846e15ee97787568aa703c425140ff81fe111c0db81e10aa6407480b8eb11f2e09e41cd80db02c24cdc90e85578fd61e8a2a9c1b70506154c75d8fa51e76058406a91d88aa70a0c0db839b06fe12667d08eb708af036c9a4437f8506018c0db933706fe46c2223d02120e23b047d4827701b6058421cc1b508570c0c8ec43af8736412a1bfc76910421e7a0f0c2ff06023e5a07fcfc91fb23a747eb8f8b05060c1c06d816103764762039c0ff00e506868f5807681ff03fc0d0817914f229f20d0c6ed190d03fe72a864d1a49030e3d287be812320bc3a8407780221a9434c86ed012205c48d78077073e0c7403980c31ace38cc7108db7264a019c1cd8c0d03424bf4706822901fe465c13641a18d4a1a6404891af063a01dc1cf80c31b6e3884719839b093237d20c9d1b1045226fa061c09102e201cc04480110dda064c01180c31ac203a40d092fd1c0a18b471e829901a106860618def018602440b88d93060600446b086ed0112064c00d81a10d4a1a648d7831d00e6111c55e842d156d03fe3768b4706ee2d12061c091235e01dc1cf81a123c2067c0b886a50d320c740398457085e10b41d792fd03c2030c21c86ed0112064c00d8447060203fa061d2fd04da02143768db11b2235d46d7839b0082035c127842b16aa0dfc06143af812205c43528699235e0c740398077073e10e40d086f3075e03fc2338b8f08d112661818ab4888f1bcc8808466887b00545dc876c887302148f0819f032a06848d780111abe35549588d511aa609e403081bb008210e404c872d10621cd422380c51ad211dc8828d6c88730044124824f25aa3572215d2fd00ca24446da93db087101de03b806b012246bc04486a50d321bb42bf4077812202243768193005e01dc214c6ed25e101de04881a102e246bc3528699064601cc37980771b2638cc6f78d811c0a18b471e857b060638d4233933e80ef1bb404481930036008c8f0819f01de06840b88073235e01dc21440ff81fe115a214c0110de6356c6b38d551aa63574183862d02ba35c44d8857b085a119c4d540ff885a03fc60b4399809a4442117c06100c636b2048c091045e10a400883991aad10a611780910022154c6ab43a585da2ac2126cb3917320ccc5b3422f845e024412680111ac2)) (q (ReplayFast.packedGroup 6 0x5a4831474981d21cee3a480d704ee010c0ea8255041e1d9c8f7928f0f02026439d82a4907f0e5489044818556121c2bc87f709010f86384827704be01dc06282fb03b20f84791824f0ef608c21f0c1d904ee0f843bdc775256a083a3b9d2b50bb50f8611b8231068e093c7a0425f8e12097c83887731fad097e070870900ee031441f8fd31d6e0c640349051036e020417d807707ea3dac07c83e103ba076c0ea8ff700a61e1c0ca816704bd17562ce85a720ca11c4830429d8ba20f9482d84ff07ed097e01d80f901c6036c82881b7010209dc043808f00c601dc3cf87210e461ca404891ef0f4e474c38c81810306084c092834101a212b414e85d50ef60e6c15582a50c86097a2eac0e31c1645a438b85590baa11c483390610cea222688684a687c30fd47b5803b01b609dc031820f0ece470439492d1138205a4385906307420f84444905a87eb01441fa49c181b61e7c0388f6b006e0fd241fc70901c201dc41f80c48f3b08dc939879c916324d4421c1550daa0c6a41fc1d904ee0bec4218ec10bb61d9c8e092730e5208c412491a3107e3dca444c4ff2249210e17d81d904ee176c3b391c124e61ca411b8231068e092474e91a31ec620fe0b3879e864303e41f4431986321a7c190470980ee031417d8fc92042405c80e834704fe1c24797824f04661ddc3d0839b137d1c268109017203a01dc06282fb01c23ac47e481b7068e20fc38481ab1ed11c267e48347036e1c2441fc0e304fe072439b83950f131ddc3d083808e1300ec7e480f901c61c247cb80db00be06dc13f8347010206540c093090eaa47941ca8789255a4c0c0e8815500e200c40b49125207640cc2c485a708f6101c822470d837e1c320c9c06303250d0e13a83428eb309fc3ac407f80fe48ca41ec063237120ee03188b0906f0eec89643e984fe0fa241ac065257520c623b924a8813183c204482f8ad6450a414c569228920863769148903f01b4184481b80fe352a40bc27d24f1204e00888889017107489a407180be01c20c0c0810301083e031820e813b01fc04e4235810608d2118c0830461060e0408182831302040c4409980fe026221ac08508690fbe03283ee842b018c10a421180c60842109c0630425053e030814e829301840a4414b80c2052a0a6c0610299051e0308146886f021421b409b80fe026a177c6b305dd132e35884ca89931ac426444c78d62131a11bc083046d131635884c48467020c119480980d248ba403c82910351f6e41487da8fef20dc40b47c1906e1f023adc8370eb51d8e41087628e8720843a147a7905e4da2383c82f0e0d1e663d387988f1b1e9c3c6477f8f4e1dfa3afc7a70ebd1fd63fb87f48fcf1fdc3f347dd8fee1f723e9c7f70fa51f163fb87c48763204c1d84805902620123fec8130ff91f0e40987c28f6f204c3db471790861c5a3ffc8430ffd1e963d2880a8fd71fac4044791900e1e42385c8310e151d8641887608de320fc378481d907a1bc240bc8350de11f1e41d86f08d2f207c34b47a9903a1a5a38bc8170d2d12063e3848087631ea41d840158e2e0052389c71300291c2e38580148e0f1c1c00a49bf868e06dc13f83808bb7018c2ed49a981f601848f948b580d622d24c8c6cd231524de045915a926b015c8a0492d81e2444a05ac087016902c604380b0922301ac872421d80d60872112c06b044908860358220843f01ac10f422380d6088a123c08b048d08fe045823e8483022c12042438116090a486c08b21dd0916045824486af1bb41ab415980d2056203dc06700f502be04380ae815b021c05640b3810e02ca0abc06902ad0556034815486bb1bb41ae43598dda0d621aac6ed06a9242e04490de831b02240c64191811206421fbc06d07ed242621381a08853022c214490788de4e6a037c1b700dd23c600892aa8dc71b2c37148ef87764492462c04f2235225603590d6903300446b84811802235b23fcc0111ad51f260088d688f7f00446b347b3802235923d5c0111ac51de60088d5e8ee300446ae47658022356a3a9c0111ab11d460088d548e9700446a9473580223542399c0111aad1cb60088d608e4b00446b743f583561e1a1f1c087015e054e87481ce81ff0a6c06840c581fe03140a99020868744dc1184153a0a207647ec808120e209dc3d68f7302a63d0406b824f0082065c97441538f5a3dcc7ec81851d8241c406d905103b2020413b806300d2054c0ac801b0f0e06541a180c10372425427e909302d24a54390882f250e27da1a1c03b01b603e40ec808104ee018c1a18169212613fc27e908b07c642521a1c03b01b603e40ec808104ee018c71892950e4220bc38387510eca1dc400a8181030649348d882310b5e12cc1a483430d8e4daa0c2c0e300d24732062c0ff030a1d4c06287aa822f3d2427f8f44818b045c7e98f331d6e1eb47b58167032e405c75b80db00c606dc040803b04f24a5439087230e4a20bc41888210e661cb43c280c501360fd41d782aa87eb110c33284870aa641821f1c47b018a46e439a88310e160f8c00a41178f5a09e403480830e963d8c7e48e9d1e4600ec0ec80db049e08c43ba877910421fac39287310f3e026408b815300620fd23a5c0830f5a09e40db83470f6607643a582368f733a2c0cb8e7e8f67020c7978f69049e03e40cb82330af606023d6c06923b9) (q (ReplayFast.packedGroup 6 0x1084839907908ba169c2504c2b81c6222260ec7e70ab1117e07381b108be02ba608c7931065206e1d984fb22491dee1d983dc8e8313b40a7473181a20a6c83e43ed8536198208bc3b30bb900561f6801500fe03143a080cb01e2036c0ec8275022e1dec6338c11049e08c45dc93150e62123440d4c1180c6020c0b681611e923c6c3d6810105f64c442ed8f4b0e934ad43a4477b83b209d4608824f0ef64abc118477b8e56036c1278039103602645dc8197091a3e0a08bc0db03b209d43bd81170e4247bc957820f04620bec12787ad1855045e038803918563d1c080841d080e045c0aa477b83b209d45ac872123de307410782fb0ef530760ec91ef255e083c11b8c0f85f60cfc1c54b5981b61e7c03880391e111d061f6801500fe031460780db03b2018c13a80830e8230740b681611e923c6c3d6810105f6055498885db09fe3d2c8e08b591e8930760ec874101b6004441f8f2718561eb40808315061a0bec0aa85db23821ca4038803f1e8629e460e8f4909f2170c3564c1d802210842058f4d1e8a14148964c158a0e1772607c3ed002a01fc0ec87411e12303c17d85db23821ca4608879e981f01fc0ec80150e820fb46088c0e8e83036c13a8083049e00e43a04c1182ce3c22607c07f0ef6074460e81c88ef7036c0ec8083072a0d0c60a8249049e30ac3b6802f00361dea458c1b923822d122eac4e70ba217722bdc1810af608da2bfc76d005e082a1f6c01501b601fc0ec808301c60fb4607816701b6004463d8c111ec90fb61f6805301c6175412480ad035e15fa3bdc10b241d175606d877b072a17521f6c83f0022076413a83f507da3d943cf872123de083c17d876d003622c241fc0db04ea092c12845d581c607240e885650aff004437a401580fe0054632857f01a6035c73f92371e4e17549158f088aff076413a80830afe20fc73f457f81d248dc2bf4c6783b209d40418f47107f093c41f457f83b209d460a857f18cd31ee0ec82750496054c633c23106561dce3b9877498cb03843df83f51d1617547528c1180a622c241fc23106861dd495a832b041d005603f801501a6035c41f8e7f1822013403a8c2a9823035c0ec82750afe3c9c1188775256a083c17d8c2b0baa1eb4784483f802a01fc1f1883f00a61efc4584c0da21a074241fc1d904ea3a9412582310eea4ad410782fb107e3a2c3d68c0c907f175475243ed926a3e442ea8f5a87c701240698510802b01fc1f181d900c609d4041883f1cfe093c40b82310ba21dd498a8cbb256a1cc410782fb18221eb474a81b501f6052496884e707da3b4c2ee83a1076600540228ec8982339fc3dc8c111d1520fe915883e98c31dac3c88338907f03a491b883e985724d478d483f81d2076460a8395107e30960e88c1d8aca06ca41fc1d9107e305604181530686093c7934c11808202621f1c07f07c6076404180e3181f468c0d5824906860e540e44c0d926a3a525dcc275244e08c21f1c07f01c6038474585d51d4a014c1f18249015a06bc5dc43e38baa3a943df81d901060d0c1ca87a300a61efc07183e297731efc37a4b5983722d1623d92d0926b0c0c2ed91db13511dee13a8083054a0d0c3c28005255a01c2242c0e708ba02c21dcc41f0ef509460eb803d0462094403841f98086075c0f4c09925c608c20a9c0830496075c1a1407f818a054c79780d7049e07e47f9807f1ed2065c02080990e5e4ab49618eb1013b059c038407f9e5e48ac758803903f23fcc02b80d7049e37d403f8395013a031c06480cb01e240e42428f9702021eb40aa831503d2065404c872f255a01c40b68407207613fc81941e98202015c49a81cd222e12d42b0853f03d21ab426e83b90069121601c81610e120bec1c8409d807207240e8819501321cbc956807102da058481d8f970b4e04040aa903909fe101c819407f8072017c06b824f04ea020c152807f0f0a1e0c3c08195255a4a3c9398071013a08cc0b6816102e640ec7cb87a70202445c0aa84850a7e40e453ec0f1039507e606b824f04ea020c02181d704620d0c3ba9315072a4ab43b1873103f202640ca833100e244847584a7987720edc3564a3fa08211fc239903d220a40e2458c7a30f0d1d260dc847124b91c2603891d71351054e0708eb11bea1d243848ff301b637d401d816700e21e8c0a9477b8b8a40fa0a9c7290e32014c0718df504ea02b40578249054a0e540a947499bea1754384c3f51ed1175613a824b008e05a2244c45f0de905a60eb82ed046207e43b18774818b01dc062870902d23f5c244904a8af34a0c37f4489a0e2076413f834705f60f863bd8236875f065c190429d903a097e3fa858c82d301dc062870907c23f4c12f8f330632035c82881b7010209dc03182fb0e923adc01c83af02d21d9c8e091ef053a4a3c39492d10f023fdc03882ab090205b4244809b20c6418422185d5090f03c42504169a0a23ccc18c8eb7075e00e406b827705f6083c10981d3001e07547fb848100fe09240b48f6b0202015c0aa86d506360bc4105416981ae06dc040827700c6059c0b491a70f3d12060ca81971ed60404458429d80721d9c3b081d504aa07ea12dc7c51039096625683cb098905a601c80d704ee01fc12c825b036e382c0b487210e461ca4048928f0e32060c04d82ab0d7e19542bc8481090e47220b4c071053a) (ReplayFast.packedGroup 6 0x35411981f91fe600e47e480750e56026c1dc9039088637d400a80ef0e87443425043b988260ee481642339f92405c0268eb100963cbc06a8039002a01c407781971ed240840db834704fe035402f80810e424abc3cd87a7046609243a182bb0eaf0e544df82fb0f5a07823a1c28f147d1cde0d886f48e17159c37a445f80ea1c840388003000a0fa203ac34704fe02449578731001e08da025c01501ca021c0268eb11bea405c7e4870b00964084146839d03fa3fcc01e80750172037481c881f2066117c0d58f69263e05a222fc1cf0b4e117a0fec7a3249d01d6038872323a607240d58f6901f201d2025ceb103fa06ac7b480f900760fa439881d303ae1d547f9874300a6012a398c347036e0602385c01501ca013480b8fc9032a07f481084c1873a072222fc40b207507f6758924f1fe600f40728df504fe0d1c39b8775255a01c406e903903fa3da41fac05108be1bd20fec7370eea1d8c01e81d703f90ea61c7839105b60d6a1a1c28d061108d602480eb249e099c87c80b0830b04dc09e810505e5013600a9017008701340c280431e5d07ee020834280870e7414680eb073207247f9819503ae010c1298235017208c43ba876303f508d6129804303ae026439592af046a0cfc1c74185851a03ac03380c5810e0342026d0171f9240840708f2f009a4b0c7f9404d83ae0ebc3ab404b8246099c173820a802b005480e8fd720963884031827d010203140258ebb02da05840b390791f4a3dbc1fa87ad02023cec17d931102aa03542ed907b09fe47040dc8b4520e9012e80e804b01a6412c13e80e10099012e82580e11e76407413e804b2235031600a8fd7203a03140c283a91d750eae08081568753412c49a8fa503b2020413e80631c3e130406980bb01ba035483b8f3b010e15fc83e873120ea177c40b927104921d9c3b791a324e61e947b782370cae03e401d83490cca190c385892d07560ea4632907b0ce61bdc38e87a88e63021c2bf907d209609f471087310ba249c43b787a50cae19946154731a2120fdc83984ff082e41e2260c1d9010209f403187311e7600e403887210e4647bc957928f23a6176c11882fb04a61eb47ff8f6f01f2065c383812501360e842608443079241cc39dc05b07b91cc603481d904fa018c04380e30e761744398907b01fe350c83e85df20e91cc60718087010206e43cf847f0e611e7e98187a724e61c841188071049200ec8d18f6e8e7709f440b9271049247048d187291ede00ec038457f80d203fa220c5d1224d0c360aa80312249061607480152096407413e830d030a013679d80d920ee2e3c8398045245614447b7804d1ffe0d0e1298168861b0054825901d1fae03a413e81851e761444025c04b009a3dbc7ff819703f1061600a904b203a3f5c49a81851f4901fe023807585da048a00ac0c500fe018c13b80151c1a3f4c040807506863adc06d816d02c2059c8318fa11ed61eb408082fb062a0c340aa931109f213fc83286ad20b606e423d840d25a2419c8e0820f03aa17047fb434381c23ccc07483431f421cec07482fb0eda0d2e00d8510868705749158f6a83d330441a5407580fe00547e982770686034c06f80d701b641847998eb7009207a403a89a90e9a470410781d524763fda1a1c0c500fe00547e9834308823ccc3cf81b90afe41923a2c3b3224915fe75b827708723e842bf801b107d15fe75b803900e21c8c8e9928f0e4247bc13b84391f4215fc10781d3001e07547fb87451ed6040441fc1552622141c831840b20b51d1675b8039032e048c04c82e70e891e7e75b803900e21c848f7827708723e8404080630f4e20fc00d81550eda1e7c17d8212907f018c13b80811d6e00e403887210f4e47bc21c8fa10afe084c2e8879f02aa00c42ee905b08de11ec830844720c91e7e2e88eb70f3e419423d905b221213fc82b841720c51e7e2e8850720b611bc23e85d720c241a4833867507d915fe75b803900e21ca438c872323a60bec3b687ad01ea3dac0cb812305da15fc7fb4441802a01fc7e98343088203123cbc315061a1ab23c3c2770ba6199c32b41fd85da07f2314c3b10f51110613b8eb708723e84034808701c61cbc22081b920ca03fc8348e0d13820fd43c387210e461ca47b5819523de474c38c80f90076048c1768ff70afe084c2e885df1a86416a2bfc2e705f60c94314857e8e5f00dc028805300e23dac7fb872303aa0bb43b081fc8883038c043827708723e8403480811c1a018c1b989c107ea1e1c39087231ed6065404887a723a603e401d81830302048c09284ad06c20344174829b069641a43cb847f18390d0e00a8fd301c23ccc88d8037009601347b58ff701f2065c12a82ed0132048c3a1872e83d30124074830300eb01d47d0401580fe09dc04181d90f3e093c06b82310eea4ad400a83430656176a00ac07f03b209dc3cf824f04621dd495a92ad01ae023c04180150686176c1ca82fb06063e2c3d68f6316b2010474e844103d11e7e00a8f230f3e374c07183f51ec6059c24a8e9c8f3f00547918dd307ea0054791807f01c23a7441f8fc500a6038c0ec82771ec61e7c39092af0462092405681af1ba61bd26a1c50707ed318663085da990f1e443b54c85860626a20fcc25303f131ee2b384de83d3093c0f4407f9f9201fc80b4c678a0e4492632c0e30832)))) (q (q (ReplayFast.packedGroup 6 0xe406980751fa6383405c8f6b01320a3411a839d1fee0754890819500fe1cfc90291ef190a083c7d082fb0ca9026682882ff1ed6026489081952586048e7fb81d500fe083c8f7873e813338343d18395249e0f247fb40758072034c02580150246004406e80d500ea3f94791809907ea3d8a04cc08701320a3440f8fdf081a10042058feb1fb63f9c33d845d0b4e127a04ccfd900220bfc04c87a3039102661ca8c6105da094203ac0390246035405b80b901a6012c00a8075013207843ac8f4083c307641a382370eea32ec95a87391e361eb417d85da81333c2407c83211e820e7414681d9098206542bd833f07160bec1d740758072034c00a809907d2026401c804b017207648d1824904621dd465d92b50bb60bec3d681e100e9026600a87590131026e53c83dc813300e409180dd002202e4069804b002a0f8c04d803b06420264029900502d209243d183f8813302e406987a3249e02b404c900487f3004424480b28137076404d8f7287c7076404d9090824700e405c81231d3a0f8c791872b03f64b0c7e24123802a1d6409143f3896a13721f4c39d035607221d4c28d0751048e091804b007202e491580fc8247012c0ec80150072034c05c812302be03841cc83e186423dcc7a081fb20090c860ec809a82bf3b041908e8a824b057c11b412381fa06541f49121072a03843828f4081fb0764760809b868e0bfc1f04099849205a201cc0150eb200e2026c28d057500e607e804d1fa6382c0258015053e414414181b705fe10e40928fa11fee00e414182ff024a3fdc0db8e0b053e03e401d80710e421c8c04891ef251e083c0e9809b1e66065c04c409b807601c439191d301f21cbc133924f04160654173812280733dac1f98f33007201c43908723012247bc947820f001e0fe404cc0990302026c1a090ea87f312043d643f385060bfc0928ff704ce468a092c1d52666475410740fd809a005407e828d1d6e03ac092839d05760e6413743eb8d361b921f2c2d305e503f602680151d6e0f94075806701f90f9602690510096005417f8fd3051e41a41f981b70506020403181d5041e1dac8e0912f25a21ce423f847d1f424194922905a87930bfc14181d5041e1dac89787910e720ce47d082ed10123daa0bdc3991fed04960ef8eb680ff03e403f404d802a01340bd8124876303cc99c425183fa3f120c1c78b05dd05ee008817381de1e7a092c04d024a012c0b98fd91e4600e4038872123de167a0b9cfd904fa076417f85db0ece47049398729046201c4124803b23463d8a092c01501de0134025827d03b2020c0318015107e060c0db8e3104a23d0401c80710e421c8c8f792af251e474c2ed9271046e08c417d86c7069205cc0bd82530f5a026c38390051ee616bc09284af07921ea484283b10bae171484b4251836e004413e81d904a2468c7b980f9007601c43908723255e474c11b817300fe07f48024183802a012c026883f04fa0764041806307d60f9411b8347069238c47a0803900e21c8439191ef0f4e4a3c8e985db24e20bec36381830f5a3dca0c1c09103050f9613e808300c61dd493992ad256a4c0c0389271007e00e41f285d11e8644247a243eb802a012c026883f04fa117c128808700d209f40ec808300c6468c7b980f9007601c439091ef0f4e1c1c93883a107d60344845828f07f24264283847f2129117e13e81d90106018c1a3845f046e06543ba9273249e4ab495a9303266601c4938803f07ca174480391092011060e07c81970e0e060c04d81250b5e0fac25983c90c5120fe13e81d910c23ea41a3845f046e06543ba92ad266601c47c88039107d218613e8438907f493c78d42518492099c1289004809b00543ac804c875f176c1d787668f730c0c2ed479f873a1e6e0e881c90ee7159437a40c5851a03123acc28d073a0ea232ac38b0eda042c1ad43af857649cc1248230809b0054077804b002a01347ec8e9d04fa0ebc0ca80e11e4607e41cc8fc4875f09f40ec86551e460e647e28253075d1cae9158f628cab09f40ec92c904920ebe11882ff0ee501360258015009a09f40ec808300c60fa43958ec1068e06dc1d7875902fe08dc74582491d2a1dd43bb92730f5a4ad43d0930305f608543ab86551dca1e2614782ba8e5709f40fc872b246e40123b1c28f0cee0afa395c1d9075e0e649158f6487d3023c13e81d9032a065c1f48ec10f720d1c11b87770f421d8a1f4c3e924563dca1f4c27d03b20d1c0db82370eee1e848908233872a08ca026c04d009609f40ec872b1d8239fc1a383e9046e03e43bb8e8b0f4206ac3b1c75703911cae026804b03b212547a083e902fe03e478d88091e11167e17f85da84670bfc1c0404d809a012c13e81d904663b0473f8347010e08dc3ba8cbb0e723a541dcc06901a108ce03380e11e820d1c068835910c101d66428fa8809b06540258015051e09f40ec808300c608cc0e7804d0b3e44847608ee51dc60d1c0db847f0455013600a828f01060ee403a84951d82013477243b9a2423b7a119c27d03b20e5415682331e820d1c0db82ff0f1208da119d2c90e0a3b0203ac0831e823d3c026c347036e11cc115404b802a01340258f2f00ea3ac41ce80ef04660a3406a80390772035401c807087731c8c947931f013108ce0ca80ef098101d60268eb1202e408413f804b1e5e) (q (ReplayFast.packedGroup 6 0x43542908571031e08aa6acc08304ea4b426abc1e3043d35562ce8586874f11e41d385df07dd354e07d8a3e9aa30a0c0df925c9a9f0d4c0c84d4d8d7e1c026a5c2890481352633d84a29a8f0a241308d4583ca08fa6a1c031126a437409b4c659082208a630c449088a3c12615c66f184b1c7441541639e1a058c77b4c1d81e2038c7854c0f80ae04ea606c5ff04492d663fa881c968b022c14980d0947f018491149c180b600d249ac5bb11671b4c35648b18196197a051c2b3014609b2430c27503ae092c118483f8cd20aaa404c4fb07ed1f961a98293071518ce3198373044e0d52162c7e710961f94402864b0c621a2c37f42bd858a032c15e47b18452192c82a47af87060b6c1aa47a9908a16b49a147a3a1c21bfa3d0c6990ee51e7e24891568f3b123c8ab47918d321bd23c5c3011f311d6625587588eef163c3b4c7f510951d6628b92d9098e1f3c42347578ac21bd23a4c56109b904f63678338827304f400d81388e7f192c38047398b8e1cbe1e284c48e571a9c2e3472985260e42391c3bb224d1c3e34e86e68e0f1f1c38e86728e0b039c05846fb80aa116432ac3b507b918d630f86ea8c5f1aa42e646298fa620722fac6cd0dcd17662b9858e8b5f0b541ad457b8f9a131221cc63b0871157e1ea84e289831b5428944b38daa0c72257c6a70b92171c02d83b707b9125625a84de89030f542e6445f8dda1bd221cc64b0c690fe62db85c687eb1f342ba83e98fde16321f1c5b900690f862b9855c87931f8c1dec7cf098d012e2dc804a875f1ffc41942b7855e0ada1d4c1c301a10ce630f86e4864322cc36f425185aa0d5211ac2b50d0108ce0f2824084571fbc2c741fd878a171a0fdc4ad0abd07e603187b124b6470492e800b0421078604284790f4d077e043920a839f006c105417b8ffa1ea20b4c055015d057e9e89123076a445207ec06109da20c43d7814e81230a3c33c865c809f013c288404b8b6e00d2024c103033e064201cc3031f75005612581d71771004600a80390022011c75b816d02c2059c8318fa11ed604040aa84ff20b603bc7068407081a4184833867b0b4e127c87c81ca808f03ac03d40438102018c14181b72385004601c80150086012c069804701ba0354008804901223c8c0ef81671ec50246008809103be05b43b48f491e82169c0fe4091802202440af81f902f64a6a048c39d181901260088f4703be073a023c047009248ac74e404983c2011e02580d3008609f400a80fd1d3a3d8c1cc8fc5008e23140b481fb04923c8c96481af0092440404841fd873a074207ec0150eb20054021827d01fa0e641f0804301c203f20f0c043002a1d6491580fc832f00c408281070bba02662fa85fb0d59012e025804300720054077809902ce3d8c0cb8fe503c207442d3816d1fcd078613e806301060e747ec816d02c20bfc7f38f8b0bb604048e0931102aa3fa438784ff25a211ec7ef419782ce3d8c0cb81e107523f620f0c19701de09f4031808303a205b417f85db1fce47042ce8fe908e206fc968419784fa018c041839d1fb205b40b082ff1fce3e2c2ed810123824c440aa8fe90e1e11c49684099802a012c0218039032e02641d480150072010c02581970132078407781d10b4e07e63b4816d2125026613e81d900c6020c1ce809902da05848498fa902021eb40aa931105f613fc84a85db1162422a0f0c0150072010c02581970eb203bc0fc827d00c6020c0e88769212205b40b090931f5216740f087ac83f309f40ec806301060264848816d02c2424c7d481010f5a4c440f0c2fb212a1d242ed41df81de468c0d5805104ce02bc3858184832f1d640cb41cf82ce3e0a0cbc27d0642057a0bdc1d904fa0d1c11b87770f4206dc119415f82ce3dca091c5690de903162b580b08097010c13e81d900720054077804b024648ac3df8e9d018a3032091c0ef03b2048c74e8e8b02f606540af839d03a2169c0b58ee082f703bc26080fc824709f41cc81231ec63f140bd819503f21764791417b82d63f9c2d3911c82470e64077819702460e740e885a5092a06ca091c0e102f5012e00a804304fa0764025922b1d3a03141d480fd84fa03f2062c39d1d8202661a3879d0ead012e00a80ef0086076403180390246026474e8e8b02ba05ac74a8ee100d2012c0ca815f073a0314612404b81de18bc0e48ee3073a06e4238804b1d81026600a804301de09f41cc81cf1ec63f14023816903f6231412480991e45073e00a8399008603bc0cb81cf02f60e7461241cf83be00520cbc39901de077c260817b84fa0f82091c0ef04fa3b7c7c18399201e011c0b481fb04923d1c4628099a59201240d7809188c602c203fc3bf077a1ab2021c01501de010c7588df50072059c7b4816d02c240ec7cb810102aa13fc81984072072169c0e58075835a1bd2021c0430029012e041827f068e08aa01cc015009600e406980b9016e01d470680991d6e037406a90611e660fd47e98e0d00fe07f47fb407f9ed6383403f828d073a02448868195039d01fe0ea8f6b20a20bb417f820f0ece1dac8e9879100fe1bec19c4099a456012c01c807501323ccc7e980b7017200547b5819702460a341ce817b012303e40ea807f0e7e02448f78181181e083a091c0751fa602647998f6b007202e4025801520a2065c17f83990245026691580150096) (ReplayFast.packedGroup 6 0x34235cc6b90dbd232e322844e919312d4461c6d50d590b1631d8573058a1a44346863123761bfa442c3ed00f10b162b9863b058a1562441c6b70dbd21ee1b8887a8cab17242e3805b0ca921ee32280970f8e1f0c22947b18daa1422363c2d902560bda2acc5730ab10d460b6859485cb015405a4095912e00446b680cd0f62224c457835105ca0e4c331809506fa19341818fb086a318ec45b42e586a21b9444988af0d8e225c16680111b32021c014808b005601f445b826f05ca223c2d685c10d5a1acc1b084a921e521561cf884d853e19ba04ac0111afe033432e8897012a0d443d8802b043a35b401686cd0bba0e4c42686e106fa3e4c814901f20461924274892e909b022c044901b1f9e0d1c81347b19afe22ea1a8c8bf06a2004204ac0111afe22ec04a8613115d025600880950d960d4445f4095802202541a8c07d1af1025630786e5117d024e008807d810e022c102826e8023225c6b680950022071403e819b06a2024c466884d0dce1ec446a484d90f6023401480190112151409b88cb10aa12ac08e81451b1e3d547ad8555119d1ec66b680cd0d96234c33183930c9e0df47d8858b860640a2049c351038a35b4066808b0b16220c114839306fa024a2c5c351033635b406680890f6205e41c985890b1621341148577125d213604580891f8e0bfc7e847b19b0a1ec411489388f630d446b680cd01160e4c0494339823a3642049d01506063e7a03ec011038a025403e80cd0116236c44283390126252c1c9865f0f62252219cc91d012e36246b680cd010e022c78b830107263cc2008c07d0022366404a83390e1624f446d8087011221344428569036604c443a832711d9213648e8d6d019a021c044809702f23c5418083931e41129636384318b5a43ca19cc07d0022025449288db12920b3e3588039859a36ba008c0951ada031c043802d00320d4421880111b560ce446186cd0bea1b9428a82cf09420f7425289231266246425683cb098a00e43e591690ab2112442e8303205d12964618d6d012a0d442188dab067200b400c86cd0dca0b3c1ee80c7094212941b188cb11a22322252c8c31ada02541a88431002236ac19c802d003217d436686e5059e0f7406384a10a2a366442688d11192365c25248d189160f2c81783031f6921364658915109a122c2c687ef0fee36e41818df69187025421880111b560ce46cc88cd125624841b1884d094a14bc434484da1f235ba252c6b105a10ce604380890ad226440d9813110d20c9c47440399e320c0c79640119b560d4404a8d6d018e022c461856b067212946bd80110072233c499893b122e08a42478fa30606406201cc0c7094a023442688d111ae2324247842d007240e2426c2cd011a022c114884d1f420c0c80b484d84520d8c2aa8c108023031c252808d0116022449f89390022251c48d8555091e3e341818fca867310c442683389187366437a487f891a19b2426c6cd125215cc49544318862213242ec85d1e3a111478c485d8892112c7da484d909a0252167c56b059d213627383511ada03341c9858706fa1e667d683032049162e7c783031f9910c62ba857712650d46066834f80560872167c0c7011a021c30f8d74812b01f46b68905012a23f447f88c31aee0d8c04380891b4e21fc1678569132206cc47c81310ae2217446e85230d660b465ac858e859f369c43f88c311ea23fc063802d0032217428882cf0ad623cc25083dd09160f2c7da81611d950b3e3588d7706c6021c04481b3022a18a46ca409580fa241447e819b038a21fc04a88c28337150c2fa409582f2022c04488f90b1215dc6d98fd480fb35b4445858b1b5236c403e887e8127158c6cd407d91fa05e46bb884d06c61abc046808700fa022c04486f10ebe1dfc3cc8db511ba066c48082291e3e0d447e98f89069e0974049809505a20b3c217843104f206ec38a419b82f20d8c0fb82f305f20b1c08a8c1104a6066a6dacd7706c60b2c6088db3845224026d8c88b1b6222da3d8c37d0f6136c616686af1b5f0df46be4da9838a36a447f4dad8d2e1f4c2624da9865e21ba2c5c88b1b5235b42c5832f10a535be3228d968b17162c1b186af1aee21fc6d68d6f11ea20743e987f510ba023404385951b5e15ac47988fd095a3654262844d088a057478d4daf810e02240d981151b2a23f26d6c087011215a40d9813110ba0cd446e4dab818e072a6d4c58b1b4f031c0ca81ca9b4b1aa41794da38c7a23526d0c5610a7e12526cfc25304963ce26cecf25049e3ff26cdc08d010e125c2334d99819a02341c980769b2f18fc48d4d958a5e364e25684c69b2312ac28e84c69b1f1b240a2851d023a13c48b084c69b1b1e343ea4d8b8c3e1ba26c4c2291291361e3e3871d0cd93046045808906a2371c6084d8586fa23f26c1c5b50d59360694187009aff021c04582b504d935f61b181e89af735ec4a3864311a935ee31d863f11ad35e64498329111d35de31f89009aeb129c2334d718ae6156a6b7c8f50a5a23fa6b6c0290ed935ae06384a6877b0ef441c4d698c5213126b3c29103d6087a6b2c0ef1ac6078c45a86d305160aec15f820b0c3216d42e3839d05a61bd435682f5063a13440d691169ac70a2c6ab4d6180aa02c26afc68b0d2213ba6aec63f0c9e1fdc4228d4c83d318fc11481e89ab707c40f986ac8457))) (q (ReplayFast.packedGroup 6 0xcd44e24e6d897600d2735c6c306f21c02726ce4d17a139a62b5845e8a131b442844e618d3243a2701c5ad0d7e380a0f9c1f303ca172272fc2470066448a71fcbe91c7e2fba72ec4ad0a5a38ac17587e28d73184435c4e5b8822163272cc64d0c22441a72ac31d1ca704240c64e518b5a4592727c0f1094d39361968bb485d71f3c17584c6879338ac256852d0791392e1b9817106ad392630d85b51c79391e2488b589c8b12443364e3b8aee38ea721c61b22d9390635f864d0dfd38fe5f882c517d538e671c8d069c7b1b2c3014e3b87ce42ea71cc64d1a0538de5748325158938d6141842a9c67192c3278d309c63192c3278d049c5f192c3278c089c5b15cc24890ca9c5712b42ac4e29898a13bc1fd858c9c4f00d4171880b897a1ab20eec1dd1015388e2568e2303f538962ac8e23a2d61312710c5771a25387e080831e9c3b12f40a884c09c371a7c1ab47998aee1e6270cc3331655385e8b487ec9c2b14b42654e13866a25ea708c2b304e1380e70186389c1f0f9c2f046398b5a193c31c46238c461bfa706c1e50b99382e32591069c130c9462a4e0787b2381610385cc9c07201c4014e018d5e1ac45f94dff8c9a35326fecd37066632c252dc36106de296a6fdc5d71b9937e628a86e89bef1fdc4128882887329241b28bc6875f10e431d83ae9b3f367c5de8365147937d61948df3866a25a26f8c1990eba132a6f7c2b5073d37760f58291048d31fe3278c7e9ba70d841b7836714ad374614a865e9b3f0dac1af8a3a9b2b1afc6ca48d784f2235a6cecd9f1b3920fe06f883e9aa3018c6a840fd837a03f222bc27708ad35ee2418d7a9b130d948c3494b881a252a6c2cd851b110b1632582c491ab06e446a4881866e22026a4c0f31a91372614693a8906b0a0441a483180ca20c2491c56b1245303614c8c0c9b8b0de48bd48ad810202146e9913f1ba2020c6e492fd1b8a4efc6ee86a10d3222b26f6c0cf00d2009c891806b252601da6dfc5eb1b7d21c62a088709b4719146d1490d852224326f5d05d20b2100475c48ad8bbe18344564de9891e16326f3c2db0635364608f8d9084470a2c111490383c6088205cc31912050276181816101ee00ec04e8147017e02dc10991d500e1027601d874d225e47043938213017202726f2c6ab063d378e07380b291a307644684de1970e190c6834ddf86de0dc45a14ddb8ac2137a6ecc16b1d0535ee2038dae88131b4c2da860283bb0774204480b83ba3bac4058eee83bb35ec0ee45038a0616226ebd1db029907560ea8283041d37563568a791b9f16f401a4dcd8d6e438c37f4dcb86b60e4a6e3c5ed224d24de0f589369b870a0c17f883a9b8303a403d479b81de1e6a6dfc69b0d421a9c0f78dbd8516087a6ddc05501591d8674781611ebd0a968e28761054936e628e85230a5234026dbc367059243ca479c5df11e503160648017018a02b26dac4ad098915ee256857a9b67075447a4b5996b216526d8c20b0b991f9617d87e49b33153c2b48d989b5f36bc2098419216136be84e841f214136a62b484949adb009c00b85611ad9369e2e38d9b8d4e138a6ccc4b509c5252e202894a9b2f16d42e34d958c9a17826c7c06d00d21a9c34d8512927f009c00b893f07b928fe355869f0a251e9e06d82770f4e28fc390800300e136266c4909f084242826c4c417083242d26c2c401081a102c8544d7b8816101c20690c49af3076441e4d7784fa49c26b6c56307b91d863b08782927f136449f4d53a74a1dc2608c9090f7d1c5e76f844b1d0107760ee841d083e42d20eed0ad084242c20edc1dd03b61c5a4a5c3ff1d9525262da85c8928f1a9c34d850e927f008c00b90f9026d182e31085b50b99181e305869b0c0d24f625a85670abd248e055846a90db06d46a945938b26248c372886d125d24ee2559182927301b449c840708263dd249cc06d00ce3a241fd8e8692671ecc37a49238b26248c453492f80da019c49590b9083e3b62495c407080a3bca494c6cd0dc9249608f84ca9247187c24888b8924312ac262491d8d9e2412438c6cd10e123e6064891c90e301b403484b50a1d21b6366858690bf01b403480671dda3a6c2748ed88b27164c373859310da01a4036850b0d961b3c450889111560f9c42f486d8bea161a2c9c5850b2520be10a91db029d164e03388110b2601a443680c9094220bc37a486d9f7a0584774459391f2164c28a886d0d7e16343f690e10dfe193430f887091f323e42c9491d8c3e129a48dc7a30fd9217e036806b00d23ee4181903690b7097c38145938a2a21b448c885b0dca1a7c36688670b0e164c1b9891a8b2721b403580690f320df442f835702e2164c3f7886b031e4bd248dd17b04bf097c42549198d9e1b9243ec8fd22b9213e43e884e922f0814317c62f05e524564488851064e2232482c06b00d20b4c18f490180da01ac47fc5b50c1123f63eb87ec91f3186c45548f584ee20f2215c161085523ce142821091d3007c013802d0066437427048e58196198a46ec3b50875236e0f7821c91af0e6c15548d58aaa0622469c1b501f6053a468c27d0429205e0dd814e8547021431681d9107a084440b876f05461e9432b488186622ac2432c3db00ae1732427c84f10ca048442b487d91a221f408f888091a3047408d88e4919f01a40aa802901a12336035821f0056) (q (ReplayFast.packedGroup 6 0x37da80ec3331f463b045708ae3049b093456d42e986da0d9c5b48fdb16c62d9c21682e8a00b407431e863f16e935c62568d709bfb37f431e863f16ed37f666d8645173932ce3598dfd196632448028ca6a08b16e42db9044849b10b412650b58796334a850cfd31ce12f5e84c85c70b920f448a5904496873f2c5eb836916853786299907c9713378431d863f171134a654d832d153d029e2b5801f014e0f6481c4d078d6634b45cc8d2906da3572681cd031a0d30ee194852d1875363e04485b90b6e363c82250998d5216e47de505b8a6e327282ac35706b24154170905aa12f348c2568d00a12b13246805093a126301c2958bf2a12714dc2988bea987714c461d5091958e0c94575508b86660ca455a5085866625b283eca010a5627926bac087011a031c6ba50558112008482a507b8c2e25f283ac2e306a936e683a852b0a6e27946dc8ceea0eb41ec2989074a0b7416c822507b99d214946805079a24a181a83bc08900563ef283ac5191a3141c60649070a0e7055418c5071a78e129c23150698ae62ff270bcb3306d22f2a59ccb3906d22f3a2aec58d1c2e1572833c2d502620bd2832c5390a3e26725fac5750ae62fd26c7c5851b1d418e59f836917a9418621683e0a0bb2a7c1b48a80a0b7033c12050598c2e2aba82bc64517c541561ab835901160b8a828c08901160d62825c0c703a14116171803503163ef2820c53d0a4a27a212dc25b1a450b8e17082e3006940fe0448087036540f64b68327156940ee24890d8a073448c2344b6986ce2da281bcc4b185a20cc8b490e6a0670f5446e48cb8dda0b842dc86ac84b71acc69c8cdf173e10b41b6848d04b6232a671c42d05892df6671863d0c7e18ec5be502d8a722d626a6c5ad0c9e18cc6a64ff79fee34ac31f8b969fef18ec3218b9497573fdc31f863b175540a6814863d0c7e2dfa814cba90c8a3392812c61b223d40863269156a03b2e543228cd2a0372db43228c94a0330c9c4f95017864a312a338c48d0ce140561c18de6a01f16d489350098c9610b4876868b0c62089c1b9869106b205c48735007992239ac6164f558b8e3d542e75005885a0ebc3e38833044e2014870835506e61a2a7d2c4b50a821372308c64d0c2219b27c6cedf06520ccc60f4637a24a18222acc573058a2df47c68ba287c320cc8b487c7100a15cc1f0855902e21a443468637250a089c7d24f3b85b63cea345c64b0c621a2c3804fff8a6e185c6fb4e2d99564a5c7164ffd854219c27fbcd3f0c862ea2681ccf51fd2340a7f9c8210b993756376803505c237527f5c48b10f5338e7f58ce30c8a2e9a3d1c8330d7e19342ba87a29fd719043218b7a9fd315cc7204fe782e21d7a7b5cf6b19553f961b68df69fbf01440564fdb86ce0db45b64fd998aa0c9c4fe4fd786da28ca5b4c36d16d13f56145867e9fa715a422f4fd186da28da7e7c5731f113cee79d83549f9b15cc6e24fcb86ce0db45b84fc98da616f43564edf9dbe32d27e3c5770ae634627d4c6a70d3a3ea27e2cb3b06d22f427dec35b06ae3ee614982409f5b122c2c64fa984321832190c6af06413e961b983589f4716d430c85c69f431b443564f9f9e3234ca7ccc6d31ba9392e72591849f2f1bb416d86cf0d59300660082409f1f2fa459a8beb17da18fc7c74f9185620e7a7c7c5731ee53e3631e8f729eeb454c4414f739e3246ec7c44f6b864a313a799c4ab1a213c5678a8a2306d228f2706c36706de0db45144c018b723832401c6ff1e66163231cc4ad0d6216b432786bf1e3218e44018845100e3dcc3804801a2d21ffc60046398b5a12b4358818f10024d0c0fd8f6b0c71093635882e9049a0db431f87c7066620147ba4f8b90963e2632786bf0dfd3dd678c8ca89cbb12b46b44697879635a2311c329169d0f261948b4c85d312b435b86b11c5615cc1e48e5d0fce0ba442586230d2d39763588e2b1cba43d27b9c373058e0d527b7c49727a13dae1138f6a9e8b158c7a24f6b82e20b1c1ad4c019e322fec7158c009dcb1f3c77284ca9ed30b6c3d783830d9e24dc18d4f658aea1bfa7b1c6cf06350f8e2e785c907b20f8a7afc32918753d6e98086849c534c4c34247dd8fea1f743e986c1095615d47144f558d5220827a7c6d3063d3d3636686e89e97187c4944d8b8d9a362a7a4c0ef039135a63588d689b231ac46c8881c9e8f1ebc1c18f3a9b231f4c6c84f45892e16a27a1c5311bed3d0624b867c9e7724dc6f34f398c9e3002799c4830c8e19f2791cb73170a18f47914f2f80a602d2796c329184d2d2e1948b4a9e4f1a7c3724f258956131a791c7c7100a3c62790c61f0cf93c7e30c8ebb0c0e1a0c204871a9e3b0ca45a443c18066007c1e04f198b5a193c3184f178c7e18f45994f1586e20dac5984ef386ce0db45b24ee58a2a1baa3afc2db07060d5a0cec75f033936c604b881d0f8a11421e0c3c1076a36c2771c3dd0b993b8602980ae9dbf0c9462b4ed386662c825e9c64f17a53b061998ae69d7716d430c85c89d730e0c1cf4e3d86e60e7a30ec61d1c7918a631484ca9d6f122c5ac4eb18dda0b6c49a4ea58aea0b4274ecaab155a193c6a64e9b86f230e274ac29b0d01397e0658e5e9d171a8c37a4e898c9e38ea743c10302693a0e35786b311d53a0614482469c3300c48914cbd9c3232f273bcc0f1ceb464c0d94e718666) (ReplayFast.packedGroup 6 0x3f4c38387c3075e0db45bb8b83169e0b245c886b3085a0bac8b68b9a875f01040fd84f71cd21bdc38387c31bfa3da435987f7103a20cc42287e70ffe1a4432583af20121acc3fb884518961b0c38086e506e6386a1d7cfd3008207ec27b8e690dee1c1c3e186910c961acc6fe87f7108a3da465f8c2d0d8618e4380837306b2333c113861d0aaa0eba348c6b3008239a46fe88330ffe07ec37b87070f8645b434847c39bfa1acc5ce8d3506da1fdc42286e50d3e1b2c1ab8d2f06e637fa383c70706da2a42383c0410c36183c0fd86f71cd237f435987f71066203c3ff8b1d1c661a4433686b9891a2bca348cdfd0e0d13de7348dfd16d207ec35980410d221bdc27b87f71072207441988450f9e1f9c3ff8dfd0dee3f4c3e287c30c96250c80390090d71250e84c82db128320847de8c9d0b951f0e6fe86f71a42337438386cb0f851f1665f8cff201233c227bcdfd0082183c30d87f7103a20cc40788450fce1ffc71987070cde13dc5bb900917211c1e6908cdd1a6210b478c46f78c3e3c9c65946919cd237f45b481fb0d662e7466d8cb110721f3c3488d3505421bdc5ce8cb11a6a0a8466d8b6921321acc383822721d607dc2e4470799620d6c16d8e088def183c24687068d233f4c67e8cdb0082187c68f8f550f8a0f148a78d148ce3033c1c890548c5715ac7aa83d91aea2f5a27bc2a115c507ee35980411fa605c40fd8f691cd237f47ec84f70c560db45bb8b91169e10b416482eb1c862e6a315c1710c3a4064625461d8d6620743f388390f9e12b487390370ab60b242bb84a519923364366861b1bf21a4227bc6b317060db43fb881d106621143f387ff0c3907ee0b886b300823f4c5b48e691bfa1fdc40e8833101e21143f387ff09ee18740fd813d0c562e446538d21199e0a8432586708c571b3c16d86b3095a439c5bb825b25da33620fdcb6903f6405c65341fb8d6620743f387f7108a12b40fd90e70ab640dc64890070dee18aa348c4ad21ce131c08f89ce8c3b33c465f90e7085a402434884b11e3233fc3188ce919f6191c2da861d1f463aec1f8873a89ef2da43598dfd103a1f9c67e8d1f196212b42ad8e0919622e743598b691bfa20e43e78d1f19b615dc68a87c51a6a0a843fb880f0dda0b6c3388d351a3e15dc68a86470c9a34bc30d88b31c9213dc88f47c58d9a187c3e1c6e90a2a096235ccca71cd6312a315c62b1b6d18e632586c30dfd08f611e835a8c670f2c8a746118c22309435c444f96ce096c654443396ea096c66843e98b6a172a175c4ad0c72089c701425b9aba193c2d68632808301047348fd31552424c12d8aa7167e2a84170c4ad0796122c08c8db5085a1f3483483e884b701047348fd321263f4c5f48bd917de10b471f825b1f1e3aec1708fa3049b016c1054041849a39a402042e9895a10b429581198796122c262844f0f861f42020cfd305d2010408c836d05d62e645d48b7f079312b4216852b07963892175c36d079210cc256852d0ae60bac3f88fac88670db478e41198d660464814843319ae1c4e2958eb688671acc41990e1103a1f9c6b884330a56188e1e58e5c88671acc6728c3507c21b0c2b982c9086616ce31586fe8233046419485b18b62191431e8b508b6330c431f8b4882330ca455e86b3103a1fd42968e5d1bee15cc72d40419fa60ba40ca8dfd00820db43118b9e80831acc19f881d0f8a1f4c3f38b3918ae337c4a18941212e348c69b89f905920f2c36190f721e610b42289095037216cc2d88041023206049008712967330ec359881d0fa60ca4616825918950ba61748b3918720ca467c4b398aba2ce41b68b4b17152ce63598b391a1241846634b398d663cb41949061187d15762ae86450c7a2e1a2aeccc30c7e2dca174cf5f1a0109367e9824d21260b6c734825b0aba38041748bdd21422ce25eece0105d22f743f18d7102e21d7c8318e17085a38aa5eece0105d21f3c6da90a10796385a174cb3f05b61bb440e87f70fce20945ee82e917fd2f7659f8d711cba05c41e290991fe50ba65ee83cb231235a41748bfa967f3c5c82b8b3e8abb2f7c5fc8c031bfa10b41e58e5d1c463f9c7e2425b9fa62f645f48bef17d610b42b9848b1c7e3e3c865855c849b39a4126825a9803122c295858c93f3337c84b8d2321ce34da12dd0a11fa642ec81486b305b63f2c12d8d0713f208f67de801d006608f41ee8c009f3f06cc07180b093f320743f381711ae2335c245902d13f1341e81486b3103a1f9c16d86ed06b60d540b883731ae2335c68383cb0a5622cc2548d6884b740a435988330ffe20743f38fd319be425c6918d37085a0f2c8738f9f04b6432e0b88619196542ee81486b319f234046848b8b198e0db4830424d849a42863d789370ebe062c1c18de706321b540aa501d895a439a7a1c64b0cd9327600e803307b915ee1e58c8e85d312a4459424d8d660b6c7348fd30dda09341e28c9d05d20ccc2bd860f0dba12bc65988b302e23d0c80e90051b6a45ac6b8501d8fee3974412918919513d0e6fe8e5d194d15ee7a1852d110637dc412857b20093d0e6fe8f429967426441085c8993b1acc7348fd31de60ccc64e8ca119362d94646842d0c7e0f82459c5b51165093616d8e6921420ba4199901d16fa32cc85d860f0b8e16d4760824d15c142ee80e833305d22df4659852d0d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec87d43af821a055a175c2eb0b190b1643e858c847b23f42c741a78fde21141d740a789761ab2020ce69014e010416a8fd30dda1bd411e81a705e9029e0538fd3058a183c30d861f1cd22df42d9862b0c3a2f7c6018bf9180a10b479c848d10022034336462b97b22fa45f7842d1c7d187630e906917c604645fe461d96fa2a9c717857304b62f845f286bf0f3d16ce37682d505e60bd441081a70de916c68b4855a8ab3146429989e8889f147c29c89d887eb04b410482f687c314ac1fa914e85c3045417a42c59fa607ea12dc52b05c107ee37286eb0d9a1522053c25b1fa60b9c0fd82c506da029c5ca8b8705d315cc08cc3cb091614ac8bb8db4814f0b1412d8fd305ce010405381fb06da1bbc08c8b810ae610b47b9916d1709046637782e906da1bbc48c86b3169a1b0c164811912522e3208cc52b079612ac3ee85751b5a046442585b2858b096c7e982e70082029c0fd82c51cd20f84359844f0aba33d441987f70ae6122c8b487ef25ea163467685151e99113e2278d71079614ac3f187cf1b69113e3599005216a20e4772811f13ed0ebe360857510050b167e982e7008239a405383af0d663f4c17380411cd2096c31e883322d2438405381fb02e245b4162862b15fd0b16359863d0fee1fbc4199169203a3004359863d10661ffc87085750dca1a7c3668d4d1a15096e7e982e70082029c0fd8e6912320b146618c3119a62dec361836d089e2df437b817104b5113e2b986b3250a20cc1b991691ae205c470d8638886715d472042c5a2da39a416283e182e20ebe79383e0858b24643598433058a0db45b98b49075e2dd2219c6b3200a15742d8863f075f35c425686c3059239445bc42c58d6620cc3ff82c51e4e10ca162c6b30f51096e3598cd3198630c46b884ad0a560b2436187e3100e1f3c2d58738814f010405381fb0c3e39a430d8f691fa6096c1b682c515110bae3fa8814858b2df430782c505d60ba454742eb970210b42ac42c589162e545d38b51174215cc361902084b73f4c734861f0c36183c5be86b30fee203c422825b058a0bac2478f4285d71acc1d7852b05d50ebe8308cf685d7122c35987f70fde163417583cb1cba2c5a175c57319ed0b1635987f7108a1c4c681425b95ee1a4466a8fcf19c1029e0fd80411fa6029c377836d06ce3bcc7ed8b670ae639a45b1842d1c560b147b987e316de2dac3e786e31f4614541e28db4814f0bac30e8671075e0bac0fd80a704b50f8684c894084b71acc12d8b7d0fee211440783e10e0e127c22747079a4e3134654864b1cd5113e32d864f089e32b4647848f0c264332227ce6b169a1c1c62843e187c215cc2168f8919263714617425b9fa60b6c4a1817116fa20cc3ff87f7101e196c24f87c30866113c245825b1a4e2e4c3258ffc84b7193c12d90cd0c262e5a3e1cb7d0f5320743f387f7108a18ae1f085731ae210b47c48cc0814f19c41d782eb03f61ea47e980a70c5605c43e2808913f22ce41e886b30fbe1f0c17188fb064a243a3e1c6b310661ffc40e87e7089e1f0c192825b18992ce635987f7103a21143f385731ae23e247188c3d1cd6327a3d4c671075e0bac0fd80411fa60b6c65981710f8a1ea24fcc0a70ad641c482285c68f530b6c659817120ee029c3598fd30f5220cc3ff8b39169641146c789f896971b3c2e38f97078a12a46fc8d6896732e0412d8cf28f530b6c83b8573103a164c3f390450ab612a47cb467185d601048b686ed00821bd42b583af05d607ec7e9813d0ce21acc802855d0b6218f431f8573095a0b243618b6316f21ea46e246718d661fdc40e88330dee21143f387ff02e21acc33886b316720c94793844e96732d346268f2704b51f7e5c08cf319363a6c6ae467187c235c42b9842d191a371461343af85d607ec020861d075d18e635985730dd21454168461da2da01021d7c6390d662d2c3388b7d0fee21141d7861d064a32aa30ec5730c3919c67e980a70c5605c459c8b891fee15cc6b887df0c3918ae7aa862b07a219c25a5c6391fa61acc5a58b7d128605c459c4b4b85b632cc0b880a720ee1b3c7e98b3917123fdc2b98d710b261f8c82287cf0b8e0f146fc8db496731fdc40e880f108a1f9c6818d711a5634946558b950e0f184c81d46399fa61bb437a856b027a18e480d83250b6118e637b81710d6620743f387f7108a18e46b88f6a8c7333d46508fcd187d0bae0fd80410c1e187c30d82eb0dde0db41b38fdb16de2dac32584910d7e455c2b98b6685d7010430f8e6905d6183c0fd86390d662df43fb880f1c6e1a463258e448c733f4c73482eb0082186c30f860f03f61acc16d869102e218e2348cb7d103a1f9c34887070f851a463488f2316e610b45c0472986b61ca41ab49f98b2615d449347c597123fdc31d863f1ae215cc5d187e71f151f0e6b88a8e8e0f20cc3ff881d0fce096c6b88b128d2320cc3ff87f7101e096c7188d05193e13de150866e85d7010430f8e69093e2df430d860f03f61acc7e987f7108a340c17581710c72211427b865b0c3a0ebc2b7857306f238b469546399fa60b6c11e461d8c3a1b0c6e292970dfd187662e8e4118b113de42284f7172a2db47e68b5089ef211440783af0d8645ec3808573252e40ec69543af989e31747f48c5885d720743f38d71162907ee02081fb09ee1bdc7348dfd1ed2) (ReplayFast.packedGroup 6 0x1c1405880e518dd15ee4218318846302847d180e1049202ac2bd8c9b0aca1dcc35085cd087609941338c7f0f7e01dc3b8877910320e343a38275224e18b417d87650f66076441a92750461326e0508917015602847d1853512021bec199909317c9301689392588d0700d425080cf0d050ffe1ff8ed6923712f4089481392363ccc67c457b815602847d180e1006216dc2e6820504ca30142b287730d461eac3b893d1078631fc3df88190c5a465458b8ca716f21fe4404881317ca15ea602c5b70142173410285c71f462f8c30780ab10812f4e4418dcd10462f4c8708ec11f122b925f2c33317ca2ab43278aaa908314d4420890093d314d448086fb19362102480c53513e6329c5708adb03620462420c6fb17ca220c1998c0510460ea41bb88408df72c2458b83c996320f2457d43a9a0d215cc3278bfa8143028437681230751131634f890105c50ea605083a90c323aec3768773196601021d4c0a10dda1dcc02080a10dda1dcc02a80ab013e0f742db83a9198617221d4c0a10b8a44ac307805501560f741d986fb0dda1dcc1e289c705b629e436a8db9098a2c5c0d78c7f0b022c9c58c8e89161d06c64f48ae28143021c0d88ebb0c3202842b28cbd04ce1bd433f8ded0cb20ea265ec485197932d609390fa99631a7c1698c8d11b60ecc30440a1836218646648485196a32c466484850362186475d805501c2021c05081dd00da0ecc64cd0fb191a3262050ccc9090a06c475d8055010e082c01981e703c60f740508ccf138e1b4c668c3b9063d333e75d81e3006616d430c86591e3e2da48924cc98362186475d8cb381563322658c1b10c3232c41ea8ccf090a32ca667ccb107aa06c430c8ebb1993027c661c267187532fe3698c390d5932c60d885b50c323aec2a386d11962099c07282bb0cb20a2c3024cb18362186465881b10c3202ac04f8c3a997b1a147ad92fa996b0f54659cd6101ca1a125f2cbe5180a0ddc8834cb1890a1a12657c3b3191932b661a933b156932ae1658d7c995314dc82044c5910620943e68ca7098a12ac182c30515bd329e7388aa2994b0c7c651c10d0d593286065838e993f0ddc6ae4c9b8666424a64cc12705e9324e6498a9898e742e449590c8836303840d8805518e603940588459182243e264bc6d51015324e30a8a92992336942e44c7398e6323e1da9122991b0b5c16c8034984b0f4c6124c73836231cc2b58c7f090a1a0261cc2dd18712dbe03580cf16dd31fe60586f498e706c42428d6118df23943404c599c3a44a4464448580aa1212627cb9f0a562e2a280c501189713e43564b7b96f63082615cb9f0ae62e620d8c1b120661bea0d8c1b104ce171404f80ab185630ee250868498730b7c01a46838cc61a0a61ac37906fa2b22616c299043d30ae3b9867f1817463c03b42a3850a0a8a3d3c0630f4d06c605588dd03610c161998aa483630154055830501c2021c0d883d318161dcc6f68819184a22045c68bdd17a530960988c02981706c46058c24984f1fe437a4c0b8ad2302a612c05501560c1461241b180aa02ac18280e107ba00cc0d88c2704d630941238773052601da613cc110de93096055809f18012e162ba8d10836302ac2b281b105f222045c68bdd170930866f0907d0a723402605c1a10de930161998a9c98071b1c17b82d700693006250868097ab308c3278c2097a72f4c5ea4b8998fe320229acb8915510c16182826b0cee172435085b702460f72294c5290a692ff636a84bd05be1ab25fcc4b10aee460a5fac56921ba00d409484de97df121c34249f393e632d25f4c61515c92f96199861515552f8e5cb90930666424c584852b17112f36355831a972f2e5c651852b19692e5e298905a93e72f345cb49e98ae62b82383c70713e615dc4f4444f8a56113a585c5750ae62c2a5efc05907ba04ec1698a7891032bac440897e97bb22044b34bd995d62b1c195897e97af0cdc5e8c32d12d12f3e6398c7d18de04646414bcd995e15cc65a4ba9864a2a6c54f832b12cd2e9e3678ba0820b041408386ac9747186c365860897430b7c18d4b9b97ea2aa25cbcc97195e04646514b8d866a42125c4ced315c5272624589c8970b2f445e78bcb05d22f325b7c069071e0c625b3c28f0585271e4e289c693930f2c29590a4938f424455849c5a11634a23cec6410f390e161c280d08a6b272465145298a52146c2948535138d14a664c852913892d8e5b78b6696a32d8c2998b509393329428e89c896f714c429e898696f314c429e89e093b314c429e89d896df14cc28c89ec96d31b443024b6799da149c4f04b6399de149c4f24b518a3227c25a6c32712fd2d2e3b6850e967310b48604b17997a302a4fcc69f0dcd27de36986049287192c61588829283192470745b18b6220ca37fc6c1100e1bfa48dc4ad096233ba487c56909bd23f607c930891c30cdc47048fb8da21ab42dd8dce90fb3f2401a480d879e138a403d2e709e1156e34a855a900712b44128823031e4384725855a900304fc18c47ff95ba0cb455c47e787220a6c14b86068fc73b7c60347df8a821ba23e2c08d26ad1f0e3bb87028f5315a47d2479f878a11a239cc91b0b1d1c4e2b985751a1d1c1e2b9857513cd0c9681e8331064a25a237bc06d01a11b0e03f85dc8d23161428646718532236a126c24d0b8d18e63d6850e8c3b)) (q (ReplayFast.packedGroup 6 0x1320bfc0f309410246472878880df07141ca80a10cca02442b4845f0dea05fc12482b50d1e061c136820703fe01dc97e8247277e386488d8427227e494c139881923261de439688f10b0a11f445692b100de486a0bfc5690dea1a8c0e0807b0e6a05fc3bc811900ee4f441ea912309c604c41e04119a39e221c127877081230284048811908be1bd40d28205056a061c03b8e191ced06962a881a525861fe43bc873516f6093c3b8825983ca09120d2c2b902ff0ac48f587c500ed046604880a10ad607041648119056a07fc1368247052a069208cc2c9035a07042b5817f1876183c30c8119073e460447e839282ff0b242a880912586068c0d6856b0de606546a3839d0752096410482f523023594355869f05b21db41a086910b021c1c84d8fbf208e3fb40bf906c84b30ea49e8825887532dec61085310efa157a12cc8430aa209641c48b2086831db43b0425989860ea41a082588753073c25781e70af622cc6b141e78d52079c12643418c1e186433b867b06820ea2261c1cf0eda37d43b0899b132a268c4c082cf132d0b260d181ad038215ac050875f22f2010415a826d18760e7c113860f0c320dcc16490931bea3082164c4c307120b223b0c76102ce057474c48fd853630023bec3630d5e07dc14f8b790aba08a43be455f8a6e31c212dc5850f61096630786190b8a19dc33d8883220e208c870918504b637f412c8b8884b71abc2b9900504b623f41b18df6839f00bc0e742c99086301c69b8c570592157a47ecb8113922dd2048c0a10d1e024422f86f50382154403d87f90e6a1d4c5bd825504a61de43b882b104850f261da8034812306b417c8090875337f412c83a88123068c0e0856b01420f240488705984207a629b81e881231a3c03d85511d761c1447e85c9187616dc048912703b923f63078677023338f408c4705a7a2154475d8705094219f2382c8430c1e04641b9839f0cf61c141c48341910620b43fa858f0ae61bf4802825b1fde0d046fb47059bfa0ea412c8b2087930284347804084b31abc4418df7104a1f341b18b8316ee09645c843a998d631d45c48b391901096e6348c7918ee122c32790c682d710ec2db83b50b9904664218119212605ac5ad81e98a622c020b5c53703d214ac67c4119908604646fe825b1a6e320c5cf816b180d096e8838df7171224041e4411990860ea4814811903d21c1412d43a99106441c41190e1230a15cc1d490051fca23f25adcc4f1a6e320c0b5d09719be34cc6918229059605aa480c36d06c22d6a12dcbf317ce096c5ff4737803a00cc771470598fa32ac696468f856a09c2050c0a1035606bc8a886f48abf425c66f8d331a4605ae2168e02814305ac2b486f50d42028424093d100ee0dcc2e4860f01c21d4c75d86a303561d2c26f82ed0a2a130c55840a181420714050816b0ad21bd4351855f01c60e740d584e30b8a0f5461d455f8ad21bd435180770356157c9e8416b835e05aa0f4d029023215cc5e78363250a1a3c35f81e91a75130e88388831046438474e8e13066a193c4bc416b82d6028407086f50ea6071407085510ff2424c17681ab0e9505ae0d780a1038a028437a805301c21c1407180b1056a30ec0d585c50aa21d2c3d587f902d6130c4b847058dea014c07080ab041600cc2a887f91b72308438286dd0c321c92382c6990d463012341c293048d0f261b18b3a82332dfc5cc8b8b185604621c4cb0907922caa11cc6b7064108c68db8d52834b128411a40c5a24601da050c0a1018a15a40d281310387138c0d4c6ab05e9069606280a11f46021c11881c3013e271c16d81a50b9a06a434d8d67047233420d2c2db014a15a4043930703fe0d6c1aa81a50712138c6ab869d21ba01a418f4231818a02847d182310ad21dcc35184dd0a2a307a311c155063d08c629a80a11f46220429b8c1e818b0314376823105aa1cdc17a461d973e0da430e426584ca230a30eccdf1a02348c322862284cb325c30e4231818a1bb43b980a11f46070c05582310c1e271c5f182db04ca17340d4869b1ace379c1b98901186a2202132c9c705b62f8c29a860f015609941aa8373120230d437d4231814a027c05586ed0ee63e8c04385c70b9e1aa42db85b904ca099c1ad818b0d0506a61ad81a908bd070e37687730081031605080e10462031465e87730d4a0fd438287c90f5615940e180b108c6109c661c3fb11e132f665e8cb3910214c46534bd3953218fc7b98b2697272f945e948fd972a193c5c948438d66380213fc27f11f91c1624b8704818b02840438843018a2e5c5f1862f196a32ca062c843046202840438cbd0c5e014c64c8ded018a1bd265ad18116de32d265ec0a11f46307a611c297043d307e4408be517ab2e3454f4b478aa21fe247ec34711f90b3656486af168e0df41668a871afa2b9a5a3cc23182e307c5a38bd50452122c8354c9f8d5e0cb45418ab315822b0c63fc369193d230e16988c2908700cc118801f014216dc2e6820b1f46038412288431b722e5c25d8c7f071a0b4c36a8b7b18422de435683370ee208a44b54c7f972e31fc659cbd919370cb42988ab898ff36e407082d323021b5461081a50d5a0cdc3b8872d0e660d1c4b54c35866e441c4bc864f12f5210e00f8c7f108506c6441882321c206c46e69185186a2f5263fc0e10aa231be3fc90f89087) (q (ReplayFast.packedGroup 6 0x437426e485b8ffa2122403c9430f6b0dcc5a1474180b60d0229dc53b16521c0e3208af68a7718ec31e8af884d3022c0438269111513ae2f9910883b7022c14880d081ab06f43a040b98f9a1ed2021c8a10172010c42d888d114e0ca444885750a2a01b4035806906322ddc1b992d91226211c30788270c12462445540b99142010c28a8587114e01ac034809d1706163c3f690e125b20dcc5bd80b8813b2e4445340438b0e216c453806900ce010c04e80d503b621cc115cb890b25076e291876081ab1b9c498409d80d2019c04e88670a761d8204ec06900ce01b403585210ec22e2442f90b3208e3efc7b08b930139010e49385930086239c498833510cd010e49385930b0e229c034885f008621cc29181611f7d010e01180170086065409a4043925e164c74188770d82229c290806b208e01a47df806d216613ac403885f033e06ac7f68f5101aa010c19a886a80871484360822b0b1e11d43f690e103b6010c381492f90be164c453806911d614845cb8fbe91c30cd4470485b979e2de45cf888d16fe0ca42c388a711221ad45d183731226183c497885a979f229c29b8b7e974701ac0348318973f2de44934b9782c2215a5c9c5df1bf5201e5bd91850606201a5c8c5750b252e36180901e971710048534927924e229a5c4c57510cd2e16036806b00d23ec47c985df1f4d2dfe5bc8b7e970715d44984b819bda1bd25bfc8bd114e164c493c5750ae6249a5bdc06b00d20c0417f8f9a96f31b3445e8b791119200e2b9880296f31b54194889096ef01ac03486a90d360c7a5b4c2b50cfd2416369890496b716d4036806b17452d0e14f839e9673366c2e64b179ede057a41fc27b107d115e1818456938f1b344e34ae79c1a3c52564c10102a901e672b8079227e01da4f9c0331a8508b6030921e832708b40c9493f89b224fa0eac2ff03a91dae2ef83a724aa084a393c76b0e4e01c4002821090db020443649e985660ab406849c980b2453409b49c78a861ba24d1c05907b9265616c82f48ebb12b408e84c70eba362249ace290cf9244e632888291fb09c413782ad048d23c64b88335154523b62b9917a813f027c70848d9810e023423443ff9b0a3b341ff8eee910f0544893850e9103054418f48759872325a437c69d0d3e044a42cc87512260cc44764841866e0ccc42c480b8b6e0f4c2e3479f9f1a39323acc5cf0b9216dc1ee45fd8a6e14f443740a18d521a6c18e40918bfa1ab2037c6d30c11009605080250122081489582f305ae01ba39bc4b923251bee2dc81ff0b9107ce0f9824689871964123443180b204ea1fac2df23250dde7e38b851a450b262dc8736855f032425041a589760f0a053c6d5014d01be1378271055e091a012c02500de024409891810986226445e8119865a2242048c06f004f22045ea8b8d17b9009603780a101223e8c01281190592009c1e880410df62f62013cebb1f46016c2da8619229a0f74257802d004e0ecc0d282f50aa248ac5ec8c210ff23e62164c0a100de024401281191f460b241bb83d100821bec5eb437785920cdc050806f0122009408c8ebb1f46016c2da861907ba12bc0168027076601040d282f50aa204544b5897712e2202c1bb875912e5069635281a4859302840378091004a04647d183f507a2010437d82c887eb01bc0508091004a04645cb8ebb1f46016c30c914d07ba12bc016802708620b4c7cc85510597446c3fc41a58d3e32c432c8602804b3aec7d1805b0b6a18644e381a5039e079c10586d304320f44012802b063e0c6c30486050c6e141432c8dd5071d0246048806f01420b2c08c83f5184215445ec879f230114d61048c9887eb028403782cb02320fd429a8b9687eb0fd429ac3370d5e01bc05082cb023201044bc897b12ca31fc4b543f5814201bc16585350233157c3b986a51bda0fd417a82f32236049c1008735023201dc7b793d10682445229ac2cb012214d48c085510f3f48ac61346fb87ca412c65a453580de10c602082c985922a1a165c06f19660b2c2af806f183d0b2e0378091014214d4165843116322c5c5848b430ae62a645e9863f084e1e7c72e443180de0b2c37d8534859701bc4218ca710822f945708be50a6a1adc25685731726324c54f8ac906c63b041658ae50c7e10c2420c09108bd202e3688ebb1f46016c30c83dd095e1f161f892588f130b4c49a4119809a04643bc425d845209723bec35f165d18763bc81190e69157e376877289870244098903f0abe0f24261455f89c61a9c1e484e30b9a12e487d44c387b6326461243c987a612dc27143c18c8a18fc64a43a98da2202a1c4c08901160d6a1accd9d20923cc412a8ff4868302341e442cd859a413479e825320010b36166824b04aa3cd2166cf29049e3fe2164cae715ba2b241678ab484631de403b82310ea5090e2db920c83630a2412141a396d241e20bfc3c10875024603785690aca06b40488b9717c6460464d8c20812301bc2b2856b0ad20d040d6856b0aca15a4037809100820e248c083a90aca15ac164860f059a06c2048c1a3035a01bc2b2856b0ad205fc8b38289051a3d6c1ac860f0c3227a48c08090875318645f74389871206967d181a51d750e26164860f10810d064f983890c390b3619b8c3506ee25aa164cc3b11ca19fa048c17f0122327c16641a580b623641ee404d9942) (ReplayFast.packedGroup 6 0x16747864283805e087a140c03d02c21c220bbc28304e600bc10e828302ee3c4c1408eff1bba0a1c78183531df200c4014802300360b8c19f80f505f60c4477b811306123c1c281913f1e1e3c2446a8755197632d44d4430980620c24213d1231e110c2601880290046006c14181771e260a0477f8ddd05c60a1c78183530622044c25e802f21ba3bdc17d8ef904f63c0413980f5084e1554787858106123dfc78583fb229a3c122aac55509da03f43288d0c99e73c2c678c37b1e0d32c616f810906220d5a2fbc4051e2105de1398023005200bc0688177048e32c477f4177805209cc01182830062006c6b982e302ee198c048c5f7012105de018833f050609cc07a810d022212f477b91231df23c2433185d10bfe3c1c0bb882e85073bf41418f0304ee3c0401480231b9133be019912699370b747d48fc8850b0a1427685df193533b620e8f0c99c30a3c068468b860e375c3454cdfa382234266ec0dd19a1336e6ad824699b3036c668cdc11cf5333e20c840d19933c148848f06997b0fdc7834cb78be6087a65acdc102c239ea46bc47d08fe11e47838f0f17aa3c223c3c06d004203445a28273052e0a3477f8efd1e02076446b82110ede1e9420c841f0f0e3c14785862d196743fc7844cb184ea03bc78043b981de0ee2655c3011ded329e20c8ca3a24e0ecc7824c718536371c01680d091af00842e980ff1e2520f614c8f130dfa20be2c48f0e81bf3c4c334847301be174413984e718e23bdc03081bb042a3bf41488eff1ab21fac41e421583760184183800b24ba4a8c95a800f0429002e004800b105d0a9e33480df04e60a5c1498efd1dfe235c77d8d7722720a9a638c3f118e123d604181d911e9327e139828b051a3bf478181d9060e326e10a91db11a53266789847d08f21e1478342a388f20a8a64bc41d1cf532560858ca29927075c13e8210912b1db477b414da40a225417d83111dee05840a648959222225478385ef081a3c42643c2fb0622234c77b4c8388563bf2075c06701d60342640c40708163c2c2cd8f0c98ff10847884c7d8e8a27062098f0490c329e44e0403780d635cc99980711df600dc0f1803f006a29e47824783983a0dee20383fb1cf6231478242a784960a9a154c62d04ea020c430824b24e61e0c981837b055131e60418d78925b235c91d8f0a91af101c9618e7a88ab1154782483d8cae18b43c2d13f1e1119ae13b8063107a4a340e981d904923ee477f40e980da17b478880210cd645c40688f0b01d2107c73d445788ae3bda335c5ed1e2217fc77e85d105360a5432c8f031dfe35dc95a8785125a3c2c33588d698ef3bdc0b1933098eb076463a88f31e0d31d60ec82850422176c2e882fb220600c43b64c71a24a31ae28386fd1e1d0e8e2ef83a308fa0fba3f4c7e90a2531a66348ecd080e4292634c3fb08023b9a632c2f32302015c09b4bbd98ae0d8c1b48bbc98c730e42594c6198c2318c516811f1445318e08d811d166931864c3894f0242260262bc36706da0d845aa4c4f98c23de2225cc4f1f06112c7854c4f889a11147844c3b95ca0ccc5554c359ace358c1374b5986d62d62615c5a5090d29ae4af8a6b023e291a612c40707f63b3a60fcee9081a42ba46fc4b51f41231e0988c1e9183231c46f83631181308632f8408983f15a481f48d9891e1652451c4ab0a36131a449c56707aa2362010c893111e228c01048c786c20db446348e38db2009a451c33510a5218e886868490832104431833511c5226e6b78da31511224e06680c7005a16bc44981d103920e3c06287729127024c8c0889300fa031c04680870032144437a8077073a1872449c0c7005200640d681cb0ac204da049c5af0125222e0aa831c8f331a7c3548602869f183c2068dae804322fc44580cd183e022c044860f07221b9434f86cd06ba16240148157019a0e4401080c7069e226c4498897114a228c1ba8798983f183c48c8c1f22da025260fc0cd0c1e2464045808920a23c9c6e54831810e022c136438985b60e222d7c08b011216ba0bbc83102ee2352114c8b704d208a444b46e3819a197c3718662982f159c1ea8d9b0901301e1ed8e04980b09bc600c0e5015d2ffe2dc81ff09012f961b887f681ef03dc0a5445d88ba05a2537ca6f023e292a5f1cd410cf92f7632c867e907f037c41f43238da60c8a46dc60d11b60c2c35641ed852e39e410e81ed05e52f5627d88ee91b70a5c46d4bd3863e3294464815484bb0d8c12e4bcf9d4e102c8054bcd840a25225e5c56707aa137243ac87500692506309894096d72dac65b822918c515962b2818c90bf15a442f4ba3818a0ed403b4b9f9b42158429f8b9780b21372402c9210956458a3e3c56909c51a2e14182128d131a745e64687852a091a318c63b0d0e2014318868b0d124a0a343c8490f8e1a1c3804b9381e216a25c8c5450dd10d3e1a780d0971b0a6c32f4b898e961bd25c1c05b07a600d241fc27b235620fa5bfc27505552dee1818b8c96f303b403d499d933e15d44ce41eb83d60a4410e4b4382120552594c3bb0bb924be169805705e9003600680131079249e4938c1706662eba493c32d06522f2a473c2190415222e307891890ef16ec1f8860890ab04c48c0433b86e6203c42a41d585fe0754643833a90d71ed439f4867870e0e7a2f0c56708d505ee0bd85e090bf)))) (q (q (ReplayFast.packedGroup 6 0x3c3c03092d10aae4c0c8f28731137e0b8e0ca83950c4907ae781817101223c1c00980230052183c0a4829903d60a8e237830883d7004c04881710c1e052414c86011dee06d40408f0700c205dc07a83ad225e042c171414990de1e6430186a70225026600983031ded024604c80131dee02440a540bb851a0a4c7808eff19b231e2048c0bb0932026417d80131dee018401785ff0be622d40f5821d1e263c447808eff052e199c66c8f03037602446ac83750e322dfa05dccd100263bdc0b080bb018212642e880131dee05dc07a8031224a139c0a4912f0e4e3bf42ff85f31e263c4446b8316841f3c0c5a28efe82c7004c77b802300520d0c0798f03279e0c1c77e414b86063bf204cc01b041e3c2c04c91011cf5026604c8f010062449425e84e7224e004c77b80f5029613ec78781bd029e44bc0b08cd90ba2004c77b81771ae61c9c77e85030bfe043c7898ef908fe21b20a5c0991e02336401891270ba2449425e9133002605dc786850d02c6052c89787271dfa17cc63f420f9b8239ec0189125041e089e78784fb19d9083e66e8031224e174489284bd09ce004c77b817701ea35cc0de8471254602040058ef91dfa043c28141b989d63c420a5c0131dee03d427384fb02c6052a04cc0131dee03d4018809905160a341448efd1e063bfc892912709ce174440b8189a3b6234204cc02300524ea2048c02901223c0404c812582ea3bf2085c013195502660098ef7060e07640488f010376020c030817701ea00c4011802901321dd492e82370ca63504789409180263bdc0dd808300c205dc07a8031227e3c240488efd060e026492e846d08ee0c32048cd7301223be408781110a06126204cccbb256a053c2ea88d081231e1407a80131dee06ec048818902ee020c04c8efd060e1c3478781d90062042c2ee84e72546234c21781248217174415180e91e250266041817700263bdc0dd806102e2042c1d6912f1ab21fac018802f01323c4c0dc85d10be644fc7888f090cce18b432b41b980263bdc0dd817701ea00c42ee84e706024a8a04cc2990bfe0262085c013006200bc0858c0d0bfe0b7c48d85dc82173c4c23c87848123004c77b81bb010601840bb8755240232ec1d680911dfa042c14c8c988217004c77b8031004600a401780d1013217fc78984731839026611285dd05f6139c46940918eaa4ad40ec8063860e083a009c17701ea00c40848ef9010202440dc80131e260a3c14d829505323c047818eff1dfa33641a380630132042c7838c151e1e448c78488d508ee1ef2085c09100263c4c14c8efd05363c0c14a8eff0b3e02440098f1305323bf403181091df20a3c7808cd9037202040bb8031256a0d7492e40998122004c78982991dfa0a5477f828f1e02336414d8f0302123be4086810b1ae6174404c85551e0d004e04880131e020a34144828b1e063bfc77e82270ece0d2c2e882ff11a10d2e11387670122004c780828b1dfa0a3478182891dfe126478382ff1069089e0848ef90122004c780828d1e060a2477f834705163bf40ec8177006249cc11b862d084d004e086810b006200bc6b980131dfa089c78385030bba0544110422782123be404880131dfa0a5c78181b90102089c73d805f08fa0e6c41f86fd061b3c2c8828f0e844f0244065834a802733640dc809102123be404081770062089c787847f002639ec1868f070882336463c8eff0526370c781430d99b2177c6d9892d1df5004e0dc806302123be4040817724ba496c96891c1061a3c1c2ef88f31076004c17d83ef09ce0562186c10d021600c46b9912d061a3c4427f831788423c32113c031044e11f46338f06844f018c66c81b90122042477c8081021a042c0bb803125a247041138f030372042477c80810062319c328422781960a4c77f81d918ea23cc73d82271e0d06e604880cb02123be4086810b0062008c01480c1037206dc7878f0301fe37047898e7b044e3c1c2058f0d09fa1622113cd730f0e141c78885e90bb902460848ef90062095c78380910372319c78740918052008c0688c1d062e3c4c1dc8f010cd211cc06982271e06024477e81091df2020433582571e0e00c42204317844e3c0c086810b1ae6463c04c8f0704af00a4011878301a1089e113860102123be41b980911dfa0434085802f1ae60c5c2e880991e0e095c2aac1b702ee00c463c835d88ea109a18bc663044d0c2660e80d0844f008c0148555044d095e1848efe844f3c4c0848ef9036e024477e8063010205dc18b835d25a249748e0925b044e139c6358f070bbe0fbc0098256844f042477c808102ee06dc0488efd00c60d7496891c10062089c2ef85dd1e0d089e1b980911dfa042c084802f06123bfc46882fb044d194678385df1b850d76085810908fe11f423c8f0f1e0e3c248a38b28862f3c4c2e883170da6089e0848ef906e6024477e810b02ee00bc1848eff05fe089a18bc10d021635cc6c1430986ae091a113c1b706e6018c0408227068e23441ae8c13256a194c92e409182123be4040810d021605dc6b9830905f60c4478181b7062e3c1c032828301223c4c6588ddd08fa3bfc30092d10aae26fc1ca839b0f363c02300c0230052155606980d0862f0c24085810d1ae60c5c356802f0bf2087a281c5f90c021ab2184c02f04390b8e06a814f1e1e0a1e27384e90b0e) (q (ReplayFast.packedGroup 6 0x370473d8d73021e3c1c2f9843f224e1c8c1df8f0908f218b40a9890305f6029c1878ef7037648e20a9ceff19b23bec1cd8152821f076c659812505223bfc14c8f1303b611f414b8f03016e33646e08e7b00be171477d82a90cca043a0edcdc11cf61004782412580d648a478481251e1601ac0ed80d11dfe00840a782a2836b09ec2d3929d072a0aac3328649093e110c21a41259b8239ec0f58cf10be6089205bcdc11cf63c0405b8f11050e0a2478581251dfa0a2c2f981b4824b04940fc8efa85473c4c31688b683f30a247858f01016e3c446e08e7b0b8a2702092c2891e163c04143806d024a07e439091ef19264f9477f41f99b8239ec66e800b266610740b081f91e190a2678080b71e2219ec6b98888850f02dc7888d7319e619ec444410f9b82043c73d428585120b0a12bc6191ac507e60fc8ef6824b049477e85d1016e3c4412b82871e26177c783872305463c2c33d8d4922120a12151c0b71e22095c1438f13024a3bf42ef8f070ba2370473d82938826328a143c67716cd095e0928efd0ba202dc78882570cee0ac478985df044a3c1a12bc1251dfa174405b8f1104ae1d8c78985df1e0e4424782872305063c2c6a48285821611a2141cdc1082639ea12bc1251dfa0ab42e882571e0e177c32d8f1284af1744112c06d01a200b489341258ba20a2c46640b78042049405b80210ba6175c7898f07051e1bda05bc0b71b8239ec03680ba816f089478980210c1e370414182571dfa181c9f280d11dfe02dc14680831aee3c0c95a8dc11cf610642108f051e1a206c46b8d511e1d095e6e08e7b0176370473d828b0042095a0f7c1ef043d0a0e6e08ccf1cf5095e40f841f1e1508960108ce08443101c78341f989fe05520dac1b503d7107c78841b599de32da0c5c80919d9062677b81bb18ed06062058417199105de77f8d4f1df1053e7888483183a053c7868dc11cf6105c2058f051e0e058e1d98dc6829f19d437c414988ae39ea087c4a70816169c786410b8946158c25340b79cf602ec73d8cd91e020a3c789828d1e0602dc0058c6b02a902de77b8cd91e020a2c77e828f1e26174c1468f03016e058434584e708321d1478240bb881a3c1a04cc28d01de0e7415d4091a3263be2030c02d011a00847848f1108ea371c783400b81223c1c005801388f611bc186400b81223c1c12b810b00163bf40488f0700263bdc0bb809900c23c4c2ef82151e060a341498f011dfe0a9c6bb8f0b0ede4c341d383a31e1243fc78240998216002c77e80911e0e004c77b80f5016e337466c8f0b1e02058c1478289029e3c4c77f874d0bbe337a030c10b00163bf40098ef702ee03d414d82951e063bfc0dd83070e21002e6e08e7b0016026414b8f0300c23be4088810f01223c1c6b9883d0da2103405d400b80263bdc0058f0f01223c1c143809905163c0466c80131dee0a5c78181bb05223bfc041817701ea00bc95182fb0441026604c80611df204440488f070062006c0118029005e35cc10e821f197e17ac2fb410b81223c1c0098ef709d23c34273800b01ab355478740bb8d5a17ac7884099804600a48b88f0a801700bc0058efd01320a5c05d82fb043902ee0058efd01320a5c0098ef7037a024478384ed00c23be40bb80f50c024a8c0418eff06a6377204cc00b1dfa026466c8f010516180204ccf0301223c1c07a80131dee042c0de84ed02ee0524951400b813202ec78080911e0e060478985df01aa004c77b81bd09da05dc07a860100164a8a06ac0911e0e004c77b80f505120a3477f8f03060e062406a418181763c040098ef7037a024478384ed00c23be40bb80f5051e18040a492a305f60c1c781839d01de0e2c0c581c8829300c40428426817702ec66840eb8bbe003205dccd900263bdc0bb81bd085500360fc800d07dd01860a480bb1e26018477e80131dee06d40bb8029051e1804075842b1cf505260098ef700c23bf41818f0103020244783802300520a8c0a48f008303336405d8f1300c23bf4009817110de3bdc0488f0705360a547818eff060e0c2423d846f1e1e3c2c2c48585097a4b0205dc0611dfa004c77b81b501223c1c0bb85df08fa07ac1128f0119b2060418380bb1e0508960f580911e0e018477e85df00263bdc144828d1dfe3c0c0ec8c9f060e0a1427384e903023c3c7868cdd05c507ae30080131dee018477e830303030244783847d00263bdc0da81770102018477e85df107501860178061030233646de8f00830305c4030818100263bdc0f58291052e3bfc7818301061107ae0308282830302447838013005e11f423d8f131e1e0a6411282df022612f42c4406182e202447838013005e060414b80611e02087417d82df022612f40a4847b105d05260098ef7036a02040bb923919a1018601788b50102004c77b81b502ee060414b860100c2024478381491e1611bc1d6912f01ea0bec64380d509d23c3c786839d01de16740e8414982e2060414b80910026008c01480f319c205241ce83b08303004c0b8886f005e060466c8f01116a0b7c18e41819e0607ac78885ef1e26042c0488f0708fa0c2477f8181067e3772171c5870b363c2a0c0c0911e0e004c77b8081036a03d40bb92a309d23c342768f0f00c24b442ab930323ca0e0417181808613024478380131dee02040da80f502ee4a8c2748f0d09da) (ReplayFast.packedGroup 6 0x5261028c02828f038c0a1c051015d05063cf87e2824b15cc39c410f99ae19145cc41098922122c66a40eb8a5a0c82074c04b0b95037e247866c81ab0e0c3af81090639034e15a86848187172c35482f6818324bc1f240bf8b760fc430140bd85a60f948c0839f0636015c6b240bb8c821a5a05bc11d07790246018801f02690216042811d023e2922042ca6d02362fc2040c11d023e290a001c0031e7e3cac1258f3680e301c47ae81671d2d01c60ae81611d19018e68585751a3901863898d2080bf0b6c1fa403f8d3a1aac18e403d87ce179a01bcc6908263b5a00ac6cf123245fc7b1831d073e36fc6258b42802701ac030400f896a2f2a006c3710c8a36c2005c36317850026101813305ed001e354869b063500163b0816502da3762001c003209e094c801400384aa093c7fd4001800e30746e08e7b01de3c04110800104f23c0c13a8eff04f63c4c13b8efd017e003477b800701a6031c6e08e7b001635cc2ff891106160c4c361816109ce00dc0a687208003003477b800701a6370473d80010182307464180131e0e370473d847108e63c3c78985ff031500060068ef71b8239ec0b080150012000477e8005001a3bdc00380d31b8239ec02f9203000600f41168efb05f60242002c00b0106020477f8ef906a6464a000cdc11cf6003477b81610012003c000803f0e41000600380d31b8239ec03880150002001201fd1ef240a003477b8007001607043dc8c8502ed003e004800f000a0056003800d1dee30740de8f0f1b8239ec2098f0506f61074783881b1e19001600a8f01001a3bdc00380d31b8239ec02f925d24061e9c95a800509ce08441f385d11979003e0068ef7000e034c6e08e7b0106020405e8eff1df21f948ec4009800e034c6e08e7b00be003477b8f030376002492e92b5197602ec782803f1dfa0c1c41d8063016e17440078407102e3c1c2738116807f00fc6e08e7b010a00f477d809183c6001c065821c810b003477b8f030376370473d805f000e034c9168009800e03240058083010a3bfc78480091df607943a080bb1e0900267818dc11cf6003477b81611b8239ec004800d1dee06ec00380d30602030a01fc007007e3bf405d8f05183a370473d80070f060242061c14723ae4cca05dc0070506307205bcc1d000d0246783841f037101860f18860807f00341068318801b00fc0308f0709fe0032030c783000d00fe0058154801b001c60e800d1e1900560778006801b370464b4007801a00fc78580071e0e370463e8e7a801b003401f8f0b000e3c1c6e08e7b002a3bdc0de8226802b00fc78580071e0e370473d84ff19d9003601f8f0b1b8239ec4e080071e0e0ecc0068eff011600fc78580071e0e01b405b9127168a03448928f03052a037a006c03f1e1600340038f07016e005477e82771b8239ec66c8c790ba20a4a01fc00d000e3c1c03680b7002a3bf413b8dc11cf6336401f814f0042034414a8eff00c231e42e88ca680c300fc0038f0700da053c01080d10536035201fc0071e0e01b46e08e7b016e005477e8cd9018603545a28eff012217448848f05007e01843dd92ad256a01c405d85da80c3001c78380910ba2449c1d080611e123c4c03680c301aa2d1477f862d001a35cc21a84430e8502460308f091e26001c783806d018603545a28eff0c5a005477e81d9001a02dc13b800b1aee1d9c3b7927327e21e9411b8657067e19942518443086e05f404840c380c23c2404280071e0e003403680b7002a3bf413b8cd9018631e4074820e818702dc00a8efd04ee33640308f09010a370473d805f001a1cf40618f1303c21e040038f070ba2449c0c083a1036a3c32074c00d016e005477e827719b2002c41d82fb060e225206acf03037606fc77b8f0f0a0e111a030c0071e0e1c8c2e88f1300c23c0c0038f0711de003405b8cd9002a3bf413b84e7042a31ac77b4061800e3c1c1dd800d00da370473d80b7002a3bf466c8b451dfe449439185d121fe23d478284171e1a13fc5ea8ef7037a3c3a006cc99016e005477e827719b2370473d800d01aa062478180071e0e01b403080fe81ab001c783806d11ae3c4c06a8f0f08e211dc7858f0924521c8c32c86f881ab235c78980071e0e02dc66c84fb01d20fda006c0071e0e370473d800b02aa13fc2838f0d1e1e11c423f8f0b1e2610840a740078016001c060800c800f002c00382fb112a001c00a814a81770bec00581411129001e087837b1e16370473d80b7002a3bf413b840d029e3c4c2008f05000e02ec3b58cb28177002c27381430175001e00a8efd06f63c2c0758dc11cf602dc13b821323de1c843b7930d021e33642058f0d001601c400383ef09ce055477b81bd01a9043e005800d821e0034273815481d7177c0a4400d801a11d423d8f09024a3c3a006c37b1e1602dc00a8efd04ee336400680eb0293175c0a78f12824b0dec7858dc11cf6100464084550941043e05b80151dfa37040a440bb82aa3bda00acdc11cf600547858221002a3c2c6e08e7b017613ac4e040bb802a3c2c6e081eb1cf5005609282911dfe0a6478980b719b2370473d810f1e22199c05d8efb002a18b40a98f088177043c05d8f1082a743fc20c8f048177078c6e08e7b024a0334035800b08323c1402d8035076602ea087c12505223bfc04182971e060a647898273016e))) (q (ReplayFast.packedGroup 6 0x1a742d640cf813a0abc2a28ded024603240e54023813a139c15780230a8a033a011c4e7055e008c067c22b114d008e15786eb0dce1a742d6809c802f027427380cf055e008c00b804308e21b9c34e81c5026a376a04ec09d0bbe0abc37385e99bda179e2d186f48bbf179c0678023002e1a7c2ef82f48bcf139c15780430bae04ec2f2c6cf1229175e0e280ce82770abc37285c50dce005c011813b109e175c2d08b808bb71004817409d813a0aba2d6c5c50e91166e2d68940881b12ac1414405840a3242157c405090637b406488bd081a229c25382af0a6e1bd422d85950fe2209c8c48fa3115510362028ded22191016202840d0ac22e02206c40d117a166c8c08891065e2142206c8bd080a10342cdc851066a2232206c0c90262072a202c06d00ce22f42ed8115080a10342f188a70a8e00dc0ee83c50b8a183c44e8e150f9a010c1f288250b35178e0678023002e177a202c5db019e008c00b84050bbf071409b44058bb6177c036806900ce154401b81dd0b8a0bcc35584048bbf008c00b813a80d715bc03545db8bb601a403385510bbd176e03480670bb6177e00288508bb7033c0e285db109e175c6b68b808bb701b403482f50d561a7c3f4854c8baf01b403389391ef63de42008e8c8bab18842e3459b8b361b7a2e9c2f50b1701b40348a3e898301ac48a44a58ada1bd21c8c1310ab50de60558270839318fc252406b80da01ac03482a30981046609881a90f8d033e44c811907220de40678ded019201ac03482a316ee230c5b791790a9a04c40e4439186f2033c44c8ded00d601a41c882a316ee230c482858b066e21422c5c06d00d2019c4398931128a149c1f38ed702c23eda206c5310a4a247a1c8c8990233046406788bc86f30de406788eb11c2215a1bcc0cf11320cc41998872819f01ac03480cf05462ddc7cb8b6e819f22440678391081a226430f8b5b117219841bc806b115619342c58b8488e315144388042881b033c1c8806d00d601a444885d308e217542068b7b1f4d1756035806900ce3aac1818e928ba701b4035806900ce174c18082ff1d2210347ca45d380d601a418082ff1f3911c6035806908e2409a2d8c63b0c9219b22d4c51b1241167e51a836f1681166e35d86bd11ed0e2e1c58eeb171642c22c3c6a90d3e1a9435586090ce21e621c5cd7b07163b6a2b8c3d50ace369a2adc56909c91566320887e8aaf1bb44658e268aab16e40f185c88a8734e42988cfe8a67025c000452d8e8e01da286c5af071d141e325863089f71b5428789470d461aac05344f7a1ba138a053c0a710e913be55d8adf065a2c3a276ca0f14420cb450941b990ba06e478d844d1f7513ae5968a9905422baa160c0ef073a0b02274c5430b5111fe26984be88f70d941b08a4a88f314f429289ee88ef1274340415d82c2057474244759eb2059c7494473921a46dc18d447186063eba237c361144d11b6042896102422692233c0f3094d118e2b184970d0a119c072842388ce36ec23140b98a32453c05c842288d306d4306445d88ba14e42998bea88bb267c295899a88af150400741e18ae6078222ac33f04e1113e1c7828d1d29112614d838e888f05440894443a24e251a0f0c17903c10a5e01f8297054511060668c390daa46f463144278882109c4cb4441823604745e0443f896a1d2221cc43914de047408d8bf2887327944b18121134d10de35886b3154510d607088c516f211aa217cae912fa0cc4557442b892e1a12213c42714b2047c4aa44278242046c4de44058d3e143a1facd8d05dd0fbe21c836106de29821deca5b148a296c1b28bc2876312c42bb84ee875b190c27b40f181e203fa116c6bf04590e9e28c87dc81ab0b7c06a43a38d823d921c5c4051849097631f825c870337b449f427b8ac209ea05fc6d1017d0dee1248bbc86eb159c406435d830e18721a9c2b504d50d363688876828f06ac0a3434b896a2e7a1a3c6990d42196c304913f171a01da1a1d1951bda02240188dc901890cfe073845c805b00b44f94317a29a2f7a189c2df194908c63768230861b210442c430984422d42171c32916990aee2db900e85570b747e442a981c605a2153c05722f90a8e34e8de4806f00dc634840b08060ff47654037806e0a8c20b840f1da90a8e84e841d1d8d00de01b909e852b1a6c35486a10d850a4e3f0888285231b343ef428986fa3962143c64d0ff5037e32080de83eb08640fa42838d620ef213dc54509bd09e60bc85b084e716d424040b78d6202da132d16109e500de01b90ac84a7186c48c424f9726128c2d4424b8c76250a11bc2371a7a193c69f42378c96193469d422d8b5a193c2f142278c8a2f92110c52513b108565f186848427113c2ac89dd0a4e33a200ac6ed05b60e0c00a875e83df0c7418f829703dd08464fc82f2841f1514375420385a609920c1c6b30a5e047c10186b3023e060a101c695077907e628f8571053907ae3628d5f0bc907868c2818f908a1e540c7855b0699076e0ed8a2906be289a0edc36906c6295a0dfc06d195d06f6358862883773b2c2248ec8837321747d941b580fe44920c5c01d005e04da0c4c0cb039100ce017803307c632720c0ca6b0302047409089a08303277c08d8bec82fb038c0594177a24611920a9c05700a606ca0a7c1071cd90536169878910f9052e02582050b99) (q (ReplayFast.packedGroup 6 0x196410d860487b31b54443406f8b8e1cec2e44033806601bc1dc40f59dc209b2019c0210c1e00cc40580f501fb0f948c0812b027503d636c802500de05cc07a803307b21c5c30783e30d521a6c07e43e38b8e17241ed81e7039e04d40aa86d5096a1a2a1ecc60f10160c54010800503c221942e382b70e4100ce30786d9004a00cc07a83150db21c143fc84a481eb183c18a806f00661b6401285510a9e1b54307880b00421c5c07a815109fa13fc38c813b03ce0f6402d85c305ca17441f188dd0cf60c6a1ecc60f1016008438c813b0e2e079c2e380fd8b721cf41b9838301f903d607a83d905a6079a393c6dd0ff11c8626d879101e90786354873081fb185407e8ad3143a078458947198042183c2e785c907b6012a266c5c709aa1bd21ecc5cf0b92133435086a90d3607ba019c06f00660ee60b9833717d10c5696188c50b9d05ce30a89788067183c390817300de1c9c01087170e720f4401983152302040409d43158c1e01bc393872102e61c5c39c80330b8632a446287f900420f441ec82b70ba20c4c18a83b88067008430787170e720f441ec82b7118a045c39585c900661a6c39e83870e311cf618d8f91043d1ce62e78155020246040e7472b87aa1cac5e5417380de1c9c654872102e517462aa8c2d16d2082a0b9c60f0e7203041f282d30402446c07a85d10ff21a6c18c86f50b8e116c0b947398e2e0084307873907a20f6446282b70ff203d434d85c9041615543a083188e73173c2e381e70e631a6c07a47278e4201bc39386d9001e1c14010873102a21ce496187f911c604ec2db82028e631b54010860f0886171c1e883d9056e03d2393c6d90e4201bc012800f0c1e1c9c36c87050daa008438b873102a21ce49618ba503ce1fe439e80130af61d061c3830b02e705cc342473d8e72008430785c70b72012c2e88053000e0e1c18581768e73008430782af8b9e0f4415747318daa110c07a81e70b911c9e36a82d318ca054407a47218db2183c2a883d50b8e1a843854719861607721cccb8f07321a1238bc0210c1e1af65b480d301e237ba07ac31f01ea0c722e8cc23089f358c1cf44438b6e110a185c49b019d03f630a8b1a81eb1554611406f8db201bc01281cc81db1bb4227406f9f463aec02d85b50da6174417d80210c1e01bc076830b101618dc10c92c30cee00d42c088dd17461efc07a8811224a0c443d980fd0ea10c2e0768fa31d76016c36980210c1e0f74257914d0a8e36e41d988ff25861fe4459814d061637bc0f340ed9f463aec02d85b50da6008430783d507a2151c6dc863704324b0c01a87f9020a460410580d308b61bd2037cfa31d76016c2da80210c1e01bc388880b096a175c5d181ad0d7a1a1407680e706b91c4636983dd095e15443e2406f9f463aec1ea85510e0a01bc96187f880df00847d18ebb00b60f4415b85b50c1e1b4c4598bfd002601bc18f470d879619146b4466d9e82125c714428386de048414141db83b619b41b2837116a91bf65a1831887730e7c18c82b107711be634b8f868def2aac19a89788d8712d428946958d2a0db41b08a848d7b008430781ad17ba033a34bc707066a2e6a34aca9d06c62a02345c6ad0de6137a33dcc1106b919de06485d6805b007c0164675863e0b4c0aa810105e919c6292853d12e5131e09984c681570b6c05583568cdb0dac0ed466b972e137a037c6a70a0a01ba1a3c2a709c5019e1a380668ccf0b6c1c18e550ebd195e632818b02a213ea263c12b006902de25580b686270c4c31143f5895604841fa84c68ca70adc0534651897617da0c7c103026d05e61b2837d11da15cc0bc818e8c63466c0e546298a7e10fa0f0c36503c118960bc88330f2647ea30ecd5b0489128606584a0897312d42fb444d8ad2137c25c8e74888b06e40b0802380461c5c222844d1cfd182677781611f81180e135826f01ca0b0a300c131035111a635386ab08d117fe0c582f689ef03940594017802e13da27dc01709f5029e00b80a68aaf005c2ab42a7802e0a9a220c017088103c600b80f0842b005c10a4149802e0522074c01701d1052e00b814a8067005c019414f802e053a2fbc01711f5053600b814c8bd3005c63845e5802e21822f1c0170e8103fe00b80fe8bbf005c63145d7802e32fa025c0170095174e00b8e268b5b005c5c14593802e217a2c5c01720e914d600b89e88683005c1a044c1802e14d2101c01704050e1600b838488e3005c5fa43e3802e31621c0c01719190ade00b8c38855f005c1f14285802e2d12016c017005908ae00b8dc883bf005c15b41bb802e077a0d6c01722bd04ee00b90fa81a3005c87e40cf802e034201ac0170069032600b90dc81572d0c18e409d9bc602cc072868080db02ac137406b879e4632034c0ef0509019e10c89f6808732540aa4023837639f200bc2af002e008c02182f9042215142f14043808617941574043855e1b9c2f48023855e008c00b82f30b2615bc2c5821105f203241c085490232072a011c2af0b2615bc2608042802f0abc00b802303362282011c017055e008c0fd88711141008e01182af0b2615bc6f680c900da019c47c85c50dea00dc0e58829035a174c2a44023922a0abc8bf891d0d9e11c401185d70275008e157891d0b2601ac0214017802e0abc04e80c900d2008c03380cf000a04c40e586eb0dce) (ReplayFast.packedGroup 6 0x1b442bf40399d760634100800d1f460f1436c80250026183c36d84ed07ea0b8424e806f09de00e41dc85a90c8e19642fd87cb21c20e6411982518fce0942037c60f1d76080424e8fa30b6a0d34231806e87eb0dc41b58a8685c3004c00686d9004a3aec0c684ed1f460f1417082d522f2208408a81711be10b86009800d0db23aec36d8fa3078a0e3412c82e10a8e13bc25585a91ad21f2c8708cad0732414c96c862716390e66656870085c3004c75d818d1f46016c1e283e3097e0b84561835b8c7e2a0a0c6c00d0026271201cc67f0e361d14303400d8e2e00e4376818d1d763e8c1e286d9004a004c357860f142e0d6c5828a8b06e22bf431f87f70a4a069c58090e915da2bfc216800c8073004c0c686af15722c1454580391599063638b818c83cf0dbc1fa418d88aa117c37685310aaa3aec7d186d9004a004c307839903ce080416a849d1f7a0ee42b690e9229a06322b6c5470b5a15b20f3c1cf03ce0634410458786522cfa22ac5310aaa3aec7d1805b0db2004c307839908aa080424e83b90b0e1a6487483dd076644342a681dc8b0f151c3fc86f50b0e16b622d81dd0bf619f22c3c3dd076630ac0ee449d8e362f7410e445580263e8c1e2849d08a9155638b8ebb1f461b6401280130aaa0d6e37686d100b616d4010835b04020f8c2bfca790ba50d6e37680210c1e073c98281e70bee242c1ad457186e20db451d45558c1e16d43688ebb1f46016c1e286d9004a004c22a84bf0aaa0f8c231809b07ba2e8c73c834c88c70f442314555974a01bc231d12308c512fe75d8fa300b60f1436c8025002612741f184bf0a872c7456a8a1f02f22c5225fc4bf09860b8431f8a0b152205e454744c386ca0d8c50542e185c206f225fca8514222b3c31f83711cb912761948aad15020b3c54e445595862a0c559863f06c6397455e43e38042183c2c383f1070103f62da80210c1e202c07e41119ace04421e0c105026d0ee62da88ff076618da1a3c3c1151218f45b643418d5207ba19fc4bd07b1061e1e9818685cb0f542e3428b81921372126c2e706da167a069cb3d06c60dc45e28041148d019e1b6836106de2d740208a3080670db41b0859f00822d82009c03300ce00cc009824d0516183c069428b804212d429f8da10696019c3a485b507a6175c9158726849b00cc03386d3049a183c4a4820105a600842da85c7179a00cc36c8315051622cc1018a790bca12fc2a6810d000a41ea145c6ed04b21dc430b923f152d09360199059066a41ea009c0330026019a0efc5c70ae2053634d86a90d421a9c56481ee8227032c0b44111843e0a2c13540dda1b62a5a033c6170c2a2c92009c0330c1e019c00980d390160532009c0670c1e16d42e380d30db2151c18a801300770ecc0ee40138db2019c2a38db90c1e004c18a87f90b6a17241038bcd0df6034c36982fb004200d42eb8105021a04442c080050df21c1c7f68fbf1dda430c01d80dd0e11019e009860f0b6a172410386fb0da600cc0108067096a202c01a81510d22183c2da85c9040e008440584b50bae171c1ea843b00ee1bec01a8151056e1b4c26c811306862e343a3860480cf004c30785b50b92081c2e386fb0db2008418a85510e0a1c443fc83d10ca5004e03382d3002632a436c854f0da60f9496187f911660cfc53c847f230103f631b8219030e171a033c0130b6a1b4c30781df174a18dc10c824c80271b64010860f0026019c40580fc80cf16d401085510e0a0f9496187f90405004e2da80330042183c0ef81cf174a004c25a82e500b616b42eb855500cd004e0ef92c301a61b64307855103ba077c96186d90aa21c143fc8ba5039e16d436980210c1e0cfc02d81e70bae004c28282a2867f16d4172c60f0b8d077e2da860f0b91061e2da83db0ced05362da86d30c6e449410d8c2082930d7403b40ed8a6e150a069c0331c9d031645884a6806700cc36c80210c1e03b42b0880b03be0b9437d8149018a034c0134149898e0522062c03301da0b9424b856103be1b64012849d015e0534307880b07720ad437a818701890b9630782e51eb61a148b3860f0d0a0ae47ad8021019d077e00d83db03be1c62172c033092e1b6401284830c1e03b440585610042053433683c50b8e173c0ef86a70b72073c26384e283bf183c40580210b8e1a9c350869b068d053624e860f004216d41f180ce81db00cc30781df029a1b6401280ed05ca24d20efc033029a1b64012860f01da0b9437d85d103be19fc19f820708aa45341a08c0b22191156010860f0b8e1a6c025918f17410cfe22a85ce83bf00840ef814c85cb183c25786fb1f4616d4037865507663ac420484c305ca1a1419f826c85cb183c7d183b308123aec96180210cf208ac03b86f50b460772076cf41092e38a421582b5092e3e8c1e890e901da03120a6c60f0afe16dc2e383c505ca00cc36c8025029a24d4241866d8d5e18545498a1d10f62bd22bfc6d9004a00cc0a682e50042183c03786a90d3616e42e881e10cda1a1433f849d0afe0c6a336c60f05ca01bc30780330db200940a685b90ba2026400342e580661b64012814d0c1e19b20a6c0211f463aec02d873100620f441db83b5174a0b940a692c30e7319ec03b47319d7616d4307806f0856118c9278b168e4305440f745d1843e30b47ea44fd97b6191459b43e38da6))))) (q (q (q (ReplayFast.packedGroup 6 0xffc20990c5093e090c89241a38062007c09b418d820a180436c86210b6a153418487f90ca600340c681a309420e7a318c0cb039512860828601031e1b6431085b50a9a0c243fc86530c61068e08286010db218842da854d06121fe4329800d27d606368748b7d094206320c2c49f1ad617da082c10503460bcc17c86a9030a01642e541a3820a1c4c2a683090e621014104818f175619bc3fc897f000a0bc409b8031020e1c9c874914d034617741ff41a3838e16d4459873b073e39e438081a28e77359415f828f03451c9e18487268e6315b416986248e4f2cb45848a2115322c8435883711c8d1c5e7279125006d19d616986d30ce9041608287170e3348ac17c4717a586041608287088be30be40c2805906f104163898205031e18842a683090ff216d4329856d0be2082410285c5020917c68868e4e836b17c40da41058a9a18842da8105000a27944e18993059e26ea082c54d06121fe409b81050be200da389c66f0e2645b437586e50d321a7c17982f500ae07ec09b80310bba169c87483dd03b51c4e36d87088e232d5c5ba8a2b16e61d744c2470985f2061402c862e8e073a8c75383fb1d411be637c8eb28e030a6c1c946db8c361b6a37ccead07f63aba36dc5c5040a082436d924f073a03bc0e583f702be1b9c34c86dda21a00da0afc5a70b461bd40af80768db7063c1cf85bb015a1b9c34c8631221a1952056c549038e168c05685db86ba1bd21c5c38b0826101c815438b8bb640d20edc1db07151b1e1ae839e8d77016402d82f88cff18c41cf467d92fe149c58740f381e6128a33cc6790a72147c4f846799402149c68c4673893e434c32590c68cdf48ac336d2c305f1196617a922b0b8a2f2c24f865587ee00da030c71300c116ee1f282d30d9e0e1c6ab8674898b1aa42dd84c48ca746042c586d30209192657d842d163118de3098b268c4f122c67340619a2e15dc03042eb85d619ca312c2f305ea015c88b45f98bf20c7a30bc4011fc1185653f8d090d6218045d5818f0ab6322c3128d2c8c0f1c2c5be46058dda0b5489591790b82133c3564601922e08142bfc57f05f114962f58c2281cf012c15b88c880a714f42928868802f305c44983d50ace0f2481c8053002e2ffc05680e722464562290c6bb0a420c822b8c63b0ae117fe59c8207002d17ee15482708bef090c09d82ae8bcb14944e645d38a4a256a1c0c38105e50de630585ce80db15445a5406986f201a403641198232231c1e9812c8ba309bc7408270831f0ca416a912b22f23ef4104818e8b7b18f454445ad825e04a4025446d95ba228c56f408588da02144f1459f892216c22cdc64901bd15c631e8c3280fb0dac1b48a2c80131b1c03e85cd0d520022196c32d15cd110e2da844287631b041d8447f86c615c2160c3b708fd0a3614682c086eb12dc1ba442984e210a4137458b85a631922c3cfa30c15052e3578ffe80fb01f40a544c18d8a166a096c4c1025915fe02c81848adb0eac4ca81568ab7156c1b8836314bd156e5af8365146515560988da88a1b16d446f44ef8262180448744ed96ca0dc453244bf8da21aa425f838089a71ab453c84d3134513162de83e281db1b6407644c3819a1432224c4490c1912fe1f8860c8943201c705449d8c96203c422886b0cdd118e25b84c688ab130c508837115090d9e82e836d06ce2a1a196c041065900ce0208033178e0d8c5a0432984020ca213cc4b10aee09e2170c2e114460d8c51d444d8c761c0a21fcdd31b3d018e03185731c410e661cc8a3106ca2d721ccc37106c629721a7c34f06de0db4505437b942a18f450f434f941a0dc45404347971e0d72199c55b1ac21132096c2f305f204b41c0432d98ae0dec3be8b3086530b5c2ff42e186e20d9459740f18cfe0e7c078868482e718fc57b400d85c20034197817285c318540068013158103d607a826a84a30de413880a50eb10936071826c846716d436884b50a7e0d2c21f83d30aad08762da82e4801b003430b824c835b0f4c16b84c6801b0034009860f179a06b44e241db869e252c76384111da906b638b800c80df01bc5eb832f156901be5e8896c801b00340378013035a1584307880b1d763e8c01082010dea127426386991b420ee20d6c01302830b84194832f12cd01be36e81ad001a3e8c1ed860f101616d475d8021002601bc37684c511be050489281db04a219641194141802600842da800d00de1bb4307880b1f460f6c26288df0db206b417280250d5e2b9c10e83290b0e2e6c3fb87ef02823eb4493421d8b6a00343078fa30db20f14172802500261abc22a41dba24a00842da860f034624dc3f3858a80df1b640d6800d1f460f14307880b0b6a0b9475d802500261abc0ed8333040201bc35b8455224a087432380130d5e0cb41cc8347250508762da81a31e3e128410e4455957e2a0c5078feb156d0cce0d686d9004a3e8c1e2860f001a16d417280130d5e0ccc1948141065a249c5988feb14790cce00981ad15360ccc55a41ad801a183c2da82e5004206b45f743f587020f8e26382f485c337cc54d400d8c2e0034126c013031b2b14197897c8073167c126837114910036009860f001a00e45e689c48073003401c80130ffd00e636e803880df3aec1008fa300b600842da86d107c601bc1c68ba30d5a12f42f2406f8dda3aec7d1805b0b6a) (ReplayFast.packedGroup 6 0x93c20b840f1dd5093e767841d214d08be209861683871a9c354869b0b6e0bdc0dad1270c71058e37a845b0d0a058c34041a98352122c2488af883531ae458f41858d3e0fc42c286c2808b01144bf853712ed02d62ad897a808b14f429c8b2080770114336803a808b48ac01dc045038a011401d81190a9100ee022803b0dce1a6434f807505e900ee0d48045016a00ec2b581c507a235d4096403b816a011427781850352071435d803a830b011405a85c505f207142a987f900e902d60da80b5035201141c88309038a46040938184836b02d40228391061206a40e28917029204b40188185830a06b205ac04507220c2405a91810ff201d402240b5808a0e440e28db90ff243e40228917029204b40da8037072207146dc801f0ada06a431085ed006e23bc0e281c1016202d422281c319ce19cc67241c3865e2ada0dac045038a01141c88db90ff206a487c849e835b14840d6841108263bba0d6cee7083243120d4c0450352187c08c86e50f4207ea0d4c025008903a62dc85cc8187030c09980e8829b3afc1fd8ec2808b19bc02240d98d7602341da83f4816b16040568707218502b61e789ff091a273a022c0b5008a02b417986a50ead01162408045029202b432980b5015a158406c8e8b0e91036605a8481015a15840e191a30ac203642ed839e81b3169c2b086f50f561f244848cc2819303244b44045815a02d42b0918102560364056918102560b4c02280b50ac21bd47d1869901f6188a022c481015a011402d814d029218b20a6c045015a02d42b09181025603662e283d302761bd40108724808b02b405a804501b105262d7801081b31d2435185610b1243a41274045808a03646cb83f703b503ee38f844e81b3169c05a4045815a02d42a284810ac2070c8d1812b0266169c0a4856d0402063422f86f504b200440c888ad0e661eac3e487350ea208bc3b2877107ea167490b804501b2241c07d827d03b20e8438a41498c421bd433a87ab0f920fec2f987b28193111455b40b5815a02d417982f909020f948958011035a02d431740c589ae1bd205ac0ad018a153c2a987f9090202d402d86f504020f4c26d83f5230245e400840b5829202d405680c50a9e3e8c0644149818a153c2a987f90b8a02d430c84a10a9e1952062c0b50c6a02b406286e50d3e1a6c17a84d90b8d031630f80b5818a02b40a480b50c42032408b872b093e0772064c1a9026608040a683f9019105360a685c68293031405a80ad0dce1a7c34e86590dd5031605684810402082406284d509b20f4c22f918100220fd2062c0b5015a12042a783f71c9e03140ed40c987ea02562d78094818b082410086e10b821814062839f0c6216ec1c940c5a49e18541fa80c9078617849e840b5815a17c405a82010b8a0f4c062912503b902d62da85c70be212042628201015a06a40998679016a0bc4727803711de05240da4679a31a224c06444c5890202b430a84c50ca7016c316c2010c130f4c1fa44c5815a120430a84c50c12171a30ac0c7019a0afa304c5f1015a493c0d4860901e60bc401b88ef182206d2304c567231a12dc81c45f19c86153a240c0ad040a0bcc3528757015a0814240455b92ee25bc4be8ce312e9120617982d70d3e1a94355912b11fa1204135863119b5120617982f902661aa42408c0087c719c433e43cf891612444ea40c5893e1d1422d80c5079e35d43cc83e28aa732a433c41a9835213822a1d10715f5148685490a5083e3b32056c0ad0e11095e7549011080e4032056d2c30159065e014858a815b14840cb8257015a077489283f707663e8a290c19704ae1bac18487f90941095e2a6854904231b942d18790832f02b412b861f06121fe4108839f09421a0414d8197230245e41c9419786121fe402b81370b8a065c01b44a1a21a29f212bc4a10159084630780ad056a0e7412b87310632128430f83090ff20844290800500ae18642e086d7078114864dd89b712a6260c1b8863f0471128630f854c891335fc35e438b87163ad21ffc6ad0b6e0a9a1c5d0310826410a194c54315850846108830305fe3eaa108c78b2045063e6bf82b5050a03fc13680f5091208d2056c0ad0e324b0c056410587161be2056c0ad020a08442f84105820a2d8c056818f0dd618242a9897a831f0ffc056810516c6183c36d8621040a17043fc90e916fa194c0c783290c2a317a1ffc10516c602b41ff86eb040a1824375818f0ab6154c50489ed13fa12842904609801a2caa2a9c7310c1112865038643131d0ffe08284a1040a02b45b187f90c421704329860f0e62063c2ad83ff000a282450389ed13c227f44db898f0d92190c07543ff8b8a08241ff8136894302b4373869f05ea015c09b85c507ff00c438b415f852a045c2e340ad8e1218042a48209015a0e7c927815e815b0e74056436592f6111457b427986ca09e2194c55b0471090623593d0831b1c6c73c839e820b19bc082403b87ba127c01d4105820a1b64184854d031a09042bf85cb07d20a541ff42418652041436c83090a9a06343fc8209040a128412090e907ba0ecc88681dc84831b64184854d001a09042a9906e848318c412045538aa61d140ee4553a1fe031485f862d21a1128608286d9061200342a6818d0ff2128487490a91dde104c2a990c48943041436c8309001a15340c690a91dde)) (q (ReplayFast.packedGroup 6 0x14541f9855281e704cc145403b821603cc01d410ba1063af4205908881ff1514387874881e7105c1fe8ebe81e3057423a40ef80c237fc03140d19c6238e2064c0cb0cc1031660f841f12563b62061c36b146d02f6602826a80fb01f427640a186e20da45334095812a3eac0b08ec4812b05940b68e9280773b14200908e80231afc14340098cde00240e2801107ca00ec00488550142025448c9181017a1b54169861b01f60e7418d40bd83561b1a050c009002201d48c0401180120714004803b00221a9417a8131012a24a430f800900221a9417a86f303561ce43638c8f27a2119c23540958aa20ed2008c009007600447a580248023002487c849f0606004405a81a900e1004603a800980121a941798205012a002435282f305ea015c008803b0142468c36382010c2a031405e913f182102f634c86a3222e1fa204ac0090d4a0bcc10280090d4a0bd434c86a3002200ec8d18739227e1eb43f44009802202541cf803b00121b5416980c123020f9405e831f03c6308c2da88df078102f601d83e505a6189431485c31191025601d80090daa0f941ce820501790026008803b001202541cf81c706061bd443185a50b46166434085e90a1502560f6800880ff25bc3228238801300241028009002200ec0cd8149012a0e7c0e3830300fe45e417a8da10d561a7c3f481bf031a03fc89f90e904123cbc25184bf0c42030c127407f8022071c0a4800900760bc402b90e904020e8406289c90946015c03f40c58c1218a204ac149012a0bd434f86ab0012004401d8da1249e1c6c0cd80ef057e0c0c14787e9037e44fc874820901e612fc310824f22f2030e28a80c906ca0a241978258812b002402b82f10292004401d90e9074203cc03f8757139101fe0cd86210c5206140ed400980fe0be437a860109b6002203fc2f30d521a7c35582f9002200ec0a487ad02761fa2008c07f00221a94179803b012a0814050c6a505ea468c36391eb0d4a0bcc34c84b3063601dc0a881e31ac6178c7d1409580221a9417982f5040a468c727809523d60d7204ac6f300ee2e8c120407f80221bb403f40118076004436689910dca02548c080c105a6062c1e086250142149418f40958076004436686e5132202542e2857e812b004401d80c3012a034436686e50c5e170435682d500fd030e01d81c30021024e580857315fd01fe9f5867e80db021c0368d74802300ec00880c123020f9403f86d505a60c4425a812b11260ffa036c08d018e042c232401180fe01b404980c502c60e7c0d6872304b6063c03f8093018a00440368163035a1c8c12d839f01e20e1430780c30e0a0ca40bc845504722b1c5848ad9059e2a620bcc63f06b62a445478a0b02f22a1212dc49b01c611920d6c07f0126031403681631f4504ee0df85cc818b07b4049c06d00fe024c00880c51c9e04ec17a86a9037e175209dc13b0e4644242328205234504ee310801105e61aa40df85c6818b024c008806d00760fc40d682b08023022c04385af04da0042049c06d00fe119c04980c505f20bd492782d9037e11941dd813a818b01fc0368467012606b439180c5249e442423240c58c4203120d6c06d018600ec12d86d10359096e17981bf06f101b6061806d007506b617880d107fe1ab40808551088501b60d682f50d561a7c03641ad8b0a096a062c2f305b217da036c2d900d9030e385807f8076030c1f2918101820b4c36a807f132224641e08625063e17ac07d407f8076030c36a82d3018a01fc893803b0186460406080c5035a1b5416983c10c4a17e20d6c2d305762322062c0c5093e030c15c91810c4206b215cc0c3007603048c082b905a6143215cc13700520ae2061c0c30076264425241c38d9a4bb20d6c1db075207720c2c499026d030e06180c5030a0be40d682090c42127c2a8824e835b061417a82f901860b6416b86ab0d3e00ec2a88b4b07e2180410481490069061606280c3030a188424f8551139206b20c2c03b0da2030c0628551139216d41e080570c16070a061c0c501860be410282f505b20be40a4838b05ea0b6417c803b02761db40c240c39b560e4c17882d70d3e04ac062803b098e0f0c31083cf0766030a1e7c621025612d45a584d901850f0e354869f096a0fc45a584d9077f4f440d2439385e60814179812b026600ec062814909720e2e310880b027503160628f4b00750c462a8862508860f0215cc2d30aa2195a158c2f905ea0b6409d425b8f5a154428541ed85720ad40a482b1019d06fe35d81be818b03140a7c2b90395031601d81cb018e053c2a880c52302030416988c90256012a062c631073e0e4c0a78551018a45e20a7c39f0396031c01d81ed07ca460406082d30daa053c88b8151062212d45e982a7077e096a0a7c6d5063e078c27d814f00fe140c89341ed873e18c40f6839286071eb44ca876c83db0e7c0e580c7090e18c40dd837300760b548bc912b0f5a034434281ed0c1e17143408647071601141818542871720dc2c2850a860703240dc830307150ed62aa87050ff10ea626c89c88387172c1f481c2851325e44be896b12fe0a244b4424f83ba1dec0d6c24f035a108420a841b1d9505361d4814d0802104c84643a9a10e3af42039082874308042da83918752194401a427d8896313c7bb425988aa19245638b2d15b20df4283424f835a) (q (ReplayFast.packedGroup 6 0xaa42c340038066002c28a82090db200e42fe8ca9028e014c095800280a716d404e85cc800712d431085cf0b92202c1ed83d9000500e600581ad041200cc28a803900be4664113818f012e1914029856103c61abc058809d09ca04540ce86f08163002c0d682090066145401c805f2332089c0c7809702fa003436c86af016211e432d86210b9e3cfc7a983c50cd221ea058c0330ac2030c03d81d680bf36841a5862903b604d4014809c807315843af890b1bb619ac743403382da002e01c800b04121b64012803301aa017c7e9837907b60f4c0b58075010e098c15b808f005e11c42a781510162068428640b18c42035a047c287006a1724089862080eb0de4159804f055a09bc0b9862103e5017e36c803901aa00cc005805f0411019e2b4801b025e39d202fc041004a18549e8805f01ca3584058801d025e36640c3405f804a1854020806723661cdc02f8343232622cc017801b006207bc23886d50a9d019e2b481b3034201d2019c6d900720094005829f035a00340198379078a32740e280eb11fa023c06980670471034e36c8039004a14ea033c883104a1f043e680670496034a075c209001600cc1c4853481c3001c2e440338db200e40128b7d00160a7c0d6800d01aa08e4020803304961adc556836d01d503560e280398016082401c85b501c20acc2e68169009e03540b9c26f011616d42e686d3180e0f4c0f688fd02d630441448d5a81ab038401c85b50b9a002c159816904de0ab41048c9d229a091c214815d094900e600582090db200e407082b505660ab41bc862102d20f6c2e486fb04de1a6c123808b01aa012a0a3c6ed05b60e0c79d81470d3623220a3c2db07061ebc49b814881c306b4104800d01c20e0c3d7875f126e096a01cc00b04121b6401c82b5055a0784310826f186a17240f9869b2029038635b86df104a05fc0b98320807300e40d6817f001a1adc36f882502e608e201cc00b04121ebc1648d4a80170e54104800b0b6a3aec369803903e2092413582710b9a20c405280e103ea3f4c1e98ddd056e071424f814706362f4c34187790ea61d943a581d3242209dc15241f58da632741ee83b707663ac46ee86870c19061e199812f0b25027646285b511ba08c40c3809d022507c60058ebb16fa00e40d6800d038a010434a82388073002c2da803904e20aa42e641ed8dda08ec33b41d78dea05ac118417f85c211fc1b7846e807300340d6800b1d7600e45be823882270b740fa409d8da646dc49b8245068a18740f88c9b06461414234400b84121b6404e8113004a002c1358fd30c4237742e486fb0d06001a005c6d9022600940e28b7d0015044e10486d902fe03a61358eb9022609ac6f785fb01d21a0a0bfc2091d7206b4006817f03da2df40eb41ed825605fe0d6809d02fe3704118875682e71abc0b94165896a12543358164825718c4243812a83b736841a584b50a7e059604883d90269027636c809d02ca0a2c12841658db202740128b7d02ca002e0d6800d0d5e220c412882b0e3a1fdc020800b0065027610486d9013a09ac13881db03c318841bc80550eb1076e1648def03270e0c341409d83261b641048eb902ca0272089c62106f21bec08941d783ae08e41de8399092218420ebc3ef0471064e5be81ad001a00e411c40d783c2172204ec551035a04e416482450cca0e5410482fb001a0274166888318c220ac0008f671eda3dc43fe80d703ae2ee45428a93032608b20b2c1c502c900e60ed803882cb059410485cd0d521a6c2dc8eb903da09ac147cddd0d060c6a0f6c20902ca3ae40be816b0b9a16e412286a1035a04e437a85a30b4a0b34630827d0e2105960e285fb035a45341e28209001a057435b8883104a1f340b281ed05c10a2e01286208513134437a42698f5e1d7c6b3825b9ca60c62113c53d0ba5063e29e85e482db06b429888f0810323c444188250f9a36d4265808102d9057622f85650ebd0426113818e81db15c412d8c5c81a71bbc55680d306c231b2069c48d08a5019e076815d08a2114c033842d02123482033c48b1a69002e005836106da24040338b5f0b362d5a005caad001609a42cd80d282bb057466a42878b72012c05288fc81d72e1c5ce8b5f06c203aa134cb3306c62efa005c00b1675096e31d86411861089e3218641169107b60f6836f06da089a12cc36f06c22932120c36f06da2892113cdb5145d085e5468aef044e28620b9c37b02e616f454a4173844e05ca104c1ad0281076e0ed839f06e6382a0f6c1ed06de0db451641ed966a0dc452041e38a7a078c1b7836d129d078e4c0837112a1076e556836f1fae2ab20a1cd67042e180a065c0bd0286032c123411391fa044c12341c38c4248ac39284d2800716fc001804a813b02cc472809c82cb0c840b2855d1b6a2dd431e8b94835b0f940d6415392e2228c4b94021a326054a001c08b0042021c00141bf84320c4a001c00304d101be0378bd881bf2a2454b80df1521054e0a98f9e835b0024037418f96a61914619418d95ae2b4456a8ad30b362b2a0bcc17912e506164b088d912ad05e628d897082db279c2d489da82cb1574322863f1b6a334a0b1c54522fd05862bb857882bb36d4662415b87a6131a0a4c6fd06ad04ee2478b588187239423b40a181422dc405080c2826709f4011815b037104ae33186808217) (ReplayFast.packedGroup 6 0x200c55340eb8cca12d41ea893d06f2015c5d281cf0296012c2ab869481b7033c009853709222c2c7ba40d18d2e3dd2067c02115622a641b686430d660114723405d8922017205ac575013316343b48e40812719341ef40758d661e8a010c02100ea26440ef8023086e04f42178491048a190c113857306ce0a72047c573044d01d6010813d065a077c0f0842f0922091436786e50c1e01d42ba81f080eb190c175829d05421acc54f40338b7e00ca018c01b0062054407585de80bb184c0b4402388ba14ac0fa402184a604f448c80230b8a17040e78ba522fe4b0c00a81f70a2a0e5436c82fb01f601742a48c0f09ce02648c98075070e3514047849f00422df421d86f3035e06e434a80f701262bc42b98af2811f43e489388850f561dc492987650e6622b43d9874b01a220d41e683c703b203e421e4075802a24648bf85150c1e0e7c7b18319053e1a9409f90f904962df434a80cf016a1fdc41c86f10e9e1fbc40787cf0efe063403a808f04ba036c08f8aac81332464011917f00ba152427381cf181e03ec2e285c1174a4b0c00a8515072a1b3c36c82fb029205fc31880731c9e06ec89381b902ee0a8c21d8b7d0a2615bc049c43701ee0b44579405d81f6073c5d2917f002a15040ba85dd02aa16041b983872526048c385865b02fe2df402e4023827a008c00a8099123245fc2a485150c1e1b646e081c10126119c14693cf1ec60c64352813f09fe43e41ca80cf078a092c5be8695016a1fdc41c874f0fde203c3e7808f01b6059c0d840db9b2605bc588841306a1033e1258b7d0d2a02d43fb8839101e1f3c0478db5124a2a9a049c09300450266011917f0a820264049c39f070e07040674023a7d6008a039c1390e962214042864b00e5017607786b315562a9c55281131c75008e0a48387002a24648bf85150d9e0bec6e081bb06ba008c2a4813900ba00345fe819101ba0fb42c285cd02fe0f1488485130952036c6b4809281b7036c6b480d080bb05440dc85bf00ba012a011cdc102920e1c0dd835d002a05fc303917f1b820e1c0dd835d0a82393c1b98515004607b435981ef155103be0f68833250a4384077424b8d62092a06ec0dd0c8618ec54a424b8d6618aa047cb0715da023c58140b7816e2c22124c65b049104ae369812a849308dc8404247870609a4369866682934fac1cf40ab85b602ac3d783830da6359c0a4424592ca2a041988a8684771f5c5fc422d95b625bc1988aa0844f25d45708331154d08364a68a0d0662284a104c1f5154507960f28ae483eb2b74198897083e32a944b9833115bd07be58587c283db1afc3608b0c83d3160440841e592f20cc455541e38c461c7c44541e1a0ca0784198851f12e5078629c896c83bf25dc554833115c5076e0c581d78386308c70f862283872b2418e4099838202640e940238a2a1bd438584d509ae02d40e193d10046059c13e41d58d9e075410f817483ab00bc16e888a83a70e7c9e7817483872bcc7528aee837313e43cb41b39bbe07147e88a4a83630534381810505da07520d6c2df110106ae1bb8f8683430cf43c789a8833b02441ba418f84da09c40f2819282671a9409140f7837209f409980f70f1e0cf20c3c58106ee127c0a785530a9e430a0bacba720e5036e77a90131f863fc483f80db050105ce0e281da82db1b3c35386ab062504be326857880d701ac23883d7025e13920b5c47b17920dbc53141698c9a361a0aec48b07c1053e86986271a71051e540833512c9050e4ce899f1bd22662095cf4f0202188a089ce2f1559037e005853101bd042e25e8446820f13d4106880081d711041c74067814a019a074c2d30052130c44540e78da60b4c2c58625020e3d3c18e821b0bde17cc2f588db0dda1d1c65082c281cb033c29a886681c725f419a8aae81570e0c05540e1871e00fa06fc8831046438435b873f0f6a092a06bc4910b2903562ba8a70808301042e840d380620cfa035c4b700d5032e1ea81de816f147405b40b1832a109a04ecdef01c60a12047c64d0ab101d654b8a930c9a037a027c6d502a212f4348404782860442001c003035a238a020c051019500ce35385ad0f8d003635386a10681002e7098aac800f173408880068007002c28a82090db2000c0198025038a00341bc87051fa60f6c1e98075010e098c238802f011d00360058515000600cc36c8025038a08240068041036207a42b485fd1952042c36a849507b60f4c09482b708e2012c08981c28067000c00582090db200cc15a82b306f205a402780470e0a05cc03a8c350c420e0c0704047800600cc15986d9056a0de40b48209008e1d5c3768074808f08240018033056a1b641bc82b302d232748a6815d11f900ce001800b0a2a082436c8033008e17f465481470362027405840c3896a0f4c1ec805e81631b5425a86910b0a05443d880b10b6a044c1f885cd07b600d2058c621224e0f4c2e7409d808e053c001405f87b60f4c0734053a7a20682023c033000615840058515041206b4023861502ea0e7418c86891bb619ac89e4047808e06b4104856109ee002c28a8ebb02ca089c8cc818f0073025c39a86f48007002c28a8033000615a401c8271038a32a40d58494807315a4005851504121b640e285fd1952042c24a83db07a604a4073816b118a08c2001c2090db2000c13880e91292)))) (q (q (ReplayFast.packedGroup 6 0x154405854f08e1019e000801f04a604f48bf80ab0a92048c033911b0cb6023c40c80610c9a018a047c1e90245007e00f808f027a009a04cc22f1d3d023e047801f04a6009a047c01f03be026c011c023085e12440f2808f013102760ef8023092202d40f8409b803e079421781df0922009c4c881f103c202d200fc001003e026c0ff8353013a1a3a04dc001003e37bc0538def07060e1c185823503961a1c05140818aa21c1436a8001118a453404087f9040e171404d8035095e0fc41a6830f0a1d00fe11b80e30c9a1bda00fc01f0166000401f8001003e0524053c19301e900e615b8035014e478401c40d18d4e1a842db80fc800f081c00e8383000d007e00f80b30002034412980010b6a381c36a87050aa2446c3fc80ef05ba08641558f4f063614145c68fa881df16d45fe8391006a1aac1f885850a11034606886210aa2090c06980a881a31b548bf8015003a446c02585b903fe0b74070807504e230d47b1831f00e606e203ac45908c21bd403980768097007407d805b006a012c1e88075034a13fc18c80e50326028a03ac0e51cbe028a01fcc9d01c1007e01f801f04a602cc03a4081893e000c0a78f85074a404203ac5471b7204e40758075002623c40718883105a1fd40408335074e2a92040c49f015a050c0c281211f0900fe00f80b304a6151c6dc85b50002381c369911b0ff2020415b81bf007d020607582430c1e160405b808101de3bb420980d0807f094c2a38db90b6a0004703911b0ff2175c01a810d007e160405b837301de004c489400595f62cb4320800481eb0e7407a400781c2001a07dc0fb022103562b980d480ab188437d820706f2172408880550d3640542e840a98df600d410382ae803b007410380a911f9007e05985490426042c8bf801f0c42446c0af810680eb03ac587857500e902066dc854b0b0203bc00980808217152410985dd22fe188418a81078ff245fc31084a103b902ce00080b31322041c07b85b5096a1b5408782b702161a2c0278134821f041c2da84b5033a02441f883c90de61b549f5839f01ea374446d410b820e264407b911b0b6a12d42eb82b723c2042c26c81350b8e054402d84b30bde0e743a3410b927a00e424f80350f9207fc001814e820f264407c40fd8daa0adc390803481f3188437d880b01ee00d40a8805b0882087a07bc20707b60de2070c5b903fe1732059c0b30002160405b80e10da6153c2a98e6f01fa433c07b82730006061a07bc5b5180e17140ff8677012223a2070c0b3016e03842c086210aa61cac8678013030d03d612680f481c302cc2a740b78d2e0dda059c00104a618c40ea822b0376063a03fc07f0bb1025e14b80e080ff45d46c9405b8daa06b2022c5750017124404c40018002238c00581c50002025c059834f028e004c02d80450d6e0c8403f86451541016e1a780130db2016c37b83e30d6e051c441832100fe208c27e823b154d02ce000809700160d3c35b80130db202cc02280f88167052c2a685891e89025e000814701c6190c35b8013048e05fc1908671008b1454000800b0a6223c42b0809702c90006000800b008a066c01340458002002c01382450d9e1b9c3728163027a1454307861b041210bc0f2804503e2014e2bb8226808b1934720884710921f6c38e893b075a2b7a000c00b038a0002002cab114420a0c58440018016014c0028097027203dc21c8a990002014c002800b012e04e407b84390089025e2da8da1069618a425a80cf0466024491581350bae23740e7807723d208c2029c005001605cc09c80f708722a64022800182fa014c0004045838e158c02240539442025c57d404580f62e2201cc2df0215001607b800b036600e405b813908722c3c54c81c7020e02cc0be8001000a014c2cc85a306123e1c2bb810f008a33e2002c3090a9a01ec0028f7102aa09540e78f66820f04e421c8563092e108c184854d00f623bc7c28f7d080e3a3a05bcbab12fe2c3c05b8a2080a7014c37a403981ee002c2b08107038e01ec0a5817d1532288401c8afa8297071c24b83d5222a3f7c00b41078016158422f80f7161e2eac5588ad914421acc13c8b1881ef002c0e2800b027a094c0b1819b038e370407b85e722fd03de03981d281b714fc31484b522121ec2067c53f001d02ce0598992808b0c2402283cb037901fe19a836d00fd02ce4eb8139087202cc299896280eb152c6dc81390872160c7c3404597ce331c4eb8d91199900865968b0f164e01d4558400b808a036c010802701ee011435780130a6e220c41286d51e8e033c010802502fe002c3fb40cf808a033c07140f7808a14dc00980f700b61adc36f882b10461ff487087d702960c1461d92d907ce15d41b9810703d5052e02280f70042009412386b70a6e004c0bf80f98642002e0a3863f001503de06780450a6e01840098292808b01140108b2080b71b4c7d186191d760ee402d88e681df10e409c81aa808b008455880cf00422cb454c8027004a288458c857306da01144bf858f02361fbc3ad81991b1205c43af8ad8818b031463940cf819e0084075cb2101b72aa419a8976819f033c29b80130922036c3218f750ae62a3a06dc0cf01b61b542488665004203bc25a80eb0006127c5d281cf25861f24153805f02961f1c1a740ef8a6e004c0a5869505b6051c478836d1106) (q (ReplayFast.packedGroup 6 0xb4c006812b0432094c915800700360af42f7801d0d461bcc3fc852d0612036426e401d80020b4c00a800d0256086410d801b000e1b4c459846301ce16cc1c782d30385005e0038001002a0b4c006812b0432094c915801b057a14542a68855098e056c267802d1d62365c3bc860f09d61adc0114015802e000400a83e505a6460409381e30d9e2154003801d0a520cdc0bc401d87ca0b4c8c0812703c6004c35a811510aa1b7c41287cd02a60cdc2364017800200541f282d32302049c0f186cf004a000400a83e505a6460409381e30d9e001c00d802e802b000400d801f001a04540048015002e1abc00986b70442007436f88250f9a228c10b401d80fa157411c4017802a0004004801b003e005c050801c802b000400a800d04020b4c0eb86990eae009a017c621057a13ac59686370491009e00481cc80471b7c41386af08aa037441c401f801a000400a8201003e002416981db0d3243a40e6401f85a6159c3c881d6803b2d4457d8b09161e2a64255870c803708141f2401780021b3c169918103ae08041f2401587ca0002006d1810001001e0048000800b1a6c0064001803e00140cd8027038a007c002819b0002001c00b8949040e009c24486fb0b6a091c00a813900720d3405f821b0cbd00564a482071b42005402d8134802f001400f819b004e0714003801f000a066c30c860f004e00042da8247002e04e400d801d01c2182c103806700710076421860f004e0f142e28003165a2bec21c816b0c8220743fb87d31612132434684ad093a34b200dc139004e158c00e86f522361d2c042843901be23c200bc0cf0c5236841a585c5026a00bc0204005803e001448c8027038a007c0028919000e1b4c00085b50b8e0ee44a48207004e02ac18a80150612153400b8034802b086c2da85c70eae08740f988dd00350016003801f0c36009c0e280070c36009c000801f015618642da86d3002a0c242a68017000a182c10392c30ff2008c01981c7073a02bc0c740238c32182c96187f90be6128401b40058b8a000c4098004802f158c00e82cb0de9005601380ab0c321b4c2b0875701ee1a8c00a8017017a171427180910876006e07a8076802f1a9497e828f005e188a00ac6a50da609cc1ea8017033a04d40959039020217bc13387470639001e00f8001000e066c00a40078002007c00383151232009c24480550036008c0e2831512320c242a680358ff21284127403380860c62011c757007e196c40c401b9232009c244856301961bd4184854d007e196c73940078002007c0038015804e071c0724007803e04f400387730cb607140f881e5085e0f9c3268078800f001c0f8801f02c6082425581e507ce1b141068437027a10bc09c86cf0dce145430780010c9a00541e283cb01c208b42b1845f087e006c0fb85c1004600cc1b9888518463604189863b058e079c55640338632062410f402383e204fc02986fe803717342d586a9001a0a5432d817b051e2d0c82f8fe31f020d2405840158c9a12ac1f386c51242201405c87d10f9615f424987b70ffa43843eb8425007a37fc71a84f2800f007c0b186cf0dce04f400080150046038407d8175000e006c9618032803703842e685d100d61aa4600801b0c45001e09e81630ac61bd4003911b00e5008e0b186cf0dce04f42e288c50046327407d8175006701cc2f3402382c6158c37a807500e609c461a8174803f000400f86fb0046009c24480330daa0c5401a85b50b8e011c24f81a90f922ff402f83170101011e10e82430aa2013c0544035803e000418a86fb0046009c244803300aa03e42a880d3006a090c04d401f8002008c0138033003e009431085b5008e038430582072586012c24f81a900e21f242a88bfd006a0fc401b40718002007c0198023004e0094023860b040e012c07086210b6a15a42ff8129006a019e1f883be8097248c0e084a6808f008c00f80250c4216d401985c5118a011c001849f029e1f245fe805f0862327404040478ad609cc2a88705184d008e01986d50dca186c0198991027a011c01181de808f0004023861b003e00cc00a80670b82012a034c05b181e4b0c24f839505f606a43e480690f2e01c44e789dd079601ea025c0330002038407d805b003e00540338207006a12ec4c88c0f2586464c09e917f0096127c36a819503521f2403483870f2e023c0e08224811f12ec2c2851280f73f740d08fb480d30e5417d8319073e13fc1308105029a37ac034837f013101a67bc827f1fb9019e07085cd0ba202940684047803e00cc4c8813d0002171402381df041201a411682e9044d011e2e2801f0002027c072403380ce009c36792ed00ce077c013813d085e1b3c0f881e500661ba428a85750866212c3fa8de9045a032c2a4403380ce0794013813d085e1b3c0f88001003e0f9c04e8033180e446c03d81170b8a0f4c3d98047056e0c4a03dc0e10d9e15a42ff813303ad01ae070819304d5019e00f806700020094047806b0146127c2a381c100f6029c4a48207049d029e00f806700d6000405180250c1e03ac6dc80b70526061a051c0ab1b72151c00e911b18dd01ae00f80670002009407585530a9e02dc2c0806b093e061c861849101c501ae2b48bff00d5023e00f80670002023c6dc8547004a015431083150ff243e404dc49f049d023e01286210df6) (ReplayFast.packedGroup 6 0x25d2032c057006b187c01a405f8796057202dc6130b3d015e4be805715d20cac02d405792fa015c02dc0011589015e1938009155d0156325802880a7187c0fd401980320024029801c80330064029c61f00a6169c37540538c3e3c8402986e30429014e30f8210809f00240008cac809b0064004801c808737fc42d84c0805f00bc0008005157d00e60008ab8805f00bc004801d006b1b9434d8699000a07ec26686ea805f0004021802f000a090c5d4904b025900be01a802f0d661ac40218019000a000401c8bb10522014c2ba848b090e160c73340398002013201ac001156d00be0218019006a00e40278331005e014e000829102322eca017c02f0031013e00c80050002306c14881fa8073010c01a85230aea163c3f787cd000218cc0278c19023200e2027c5230aea163c3f787cd0c661b043e1800106620e5c752863d155a013608c8ab8808700140e6403f80020c9201cc325175900d601c8001006a00fc4d583eb05c900fe00080350dd6145400289b3052226bc2ba848b1f5a00a43f690e1136e00043258f89137245bc4da4035807200be0fd80058002001401f802f1376271c375820f0dca1b2c4d78515135a1a6c35a89b507ce07f44028577136100be0028035007e00bc4b186e50d36171c1e286cb12be271c4ad83e70d6a083c4ac86eb0a2a20142bb895c805f0014021804f138e083c37286cb005e27444e689cb0d6212ac026898506e2274c6ae82fd03910136026804e805f013c2b1802e8087010c027c0050073006400480388087010c026c6e50d361a6436586eb138e001420285c92586009437a815f0b42165c062804b8aee25d2021c03f000a010c4c989c70dd6083c37286cb131214544c386b5131a0f9c1e588050aee262a021c043007e0014358897f041e25c2021c64506e200fc002881d0fa625fc4e3820f12e618cc4b8403f8db2006400486d90072001600289c7007e00760008141003900fe00289c700120062002c043007e00040028141158d00160048004808700fc0028327065e0024558403f806a000401f8a0f041e00fc8b686eb0a2a00040218aba808f047408d8bb0807f00d4107800500121b9435a86eb0a2a45b41938a0d1556009401f8aa2800b00d400080190dd6083c37286cb0a2a1ad4023832b14262b7c5728add000a0ce41f384ab04c9011e0008abb141e010e560804195720ce41f387cb0fae0ec455e403f89560ce40a283e704c900e60008141134e0b8c4dd4035806a00e201ec001175100e60e28018806b1e843724033991219343258b22806304e409b8057225500be3c886e4805b285c551811b12e100ae320813a805315d412f83a2804b2a941938972804712d42a086cd0f52243c1e981b4804300041c6401f84ae2f3c20e84031d4500765638b4d1561006e5da8bb1002a2eca00cc00100dd005e25585190175005628b85750eee0e8a009c5ed07ed003600c8029026d001e541832b150d001655a814515bd000e1b780d480030004001808d00ee031c04380190a2219ea001c001000a004c00c80c70006001c00682d30da603a42da88b30b5e025c28081d107ca141428880cd004a197c20485c50db9004e0008003000a001c16986d301d214340cb400d84a6001e1698001019a031c01488cd098615ea002c00300020c3436792ed0006000418680c7000a066c0e840058006000418680c7019a2334467817502da00147cb838e8007000400182530012001a001c0090002001c0018001018e033446680890ebe021c01586d9027a24648bf819b1322003447e883103ee17042e2806d002606541ce868900d2223c42988bb112e113444f83610305004e6d58000801b031c25380cd0cba0064045802b04160afc45b88af117622a4114864f092241aa001c0010006001e4478853066a22fa001c0010052006400181c5026a031c06688cd119e0a8c044875f22fe09ec28a8853112e229443c875d113d000e00080c7019a23344678319003202243af802b1b56001c075839d106243e410588c11136000c0128020800f00046d5917f02461522000c00105a6001c36a800d002a1bb437982f507ca006c97682010012005c00e80131f46186401289c91746013421540138002001c00a86f30daa0b4c35082f5001a1bb41f28201002e007402b800925da006c88d82bd0ef213ac009872501ce04b41f8801f08920c6a00fc00105a6001c36a801507ca1a8417a8057001a1bb488d86f30402005c00e800925da006c15e877909d6004c39280e7024e04b41f891950e6617140d292990f660194239877104ea020c17d821b0bde0e3c40c872d08fa0e6c0db9321137d00760ad853f01e5005e0008007001a005436a82d305ea0f9402b92ed2236005c3828b46802f00040048855039900560068007000216d410183e4801b000400d80072302003416986d50dda11cc00483e500ae446c00a813d04021bcc01880250b16056c079853f0399005615e865b0ee21de440c801507361cb48d1835c802b1bb465c8b6a801b000400383e5018208040688202800f000400a8007001a006c7d18619002e1bb45d1804d0d0a12141a34017802a0004169800d1f4622cc16082f4801b0054000800d000e006c15e922b04a6005c00e87250ef2004c275401d802a16d400082d3001a005c45982c10b8d005e00b8001002a))) (q (ReplayFast.packedGroup 6 0x2c28a86bf00022afc02b864d024a2af200ac0011535004e4c8804c802314e406b40038012002c8bf8a9b0016259c0088003204a17d48bf8025028a0f9c29383f71f6e0eac7be400b8dd6187c02b801b22fe17d437380030022004c812811700161a643ab81c505ce04e455d83e71efa149c007400b802245fc0058017157d002e2fa801122fe26bc6228539001615cc62140138022004c359917f002a005c00f802900221934375860f0dce1ad48bf8023005500a61b68241038a2d3a011c6650c8604243c88563169d007e8bf86e70006004c00883e70c9a199435986eb0c1e1ad434d869d0b9a07dc011801f005200ac31d80ed179630fa015cd810fee0cea014c011002e1b9c34f917f06de00a40158373008631540e28a5280570e7c130835480530d8412c81c515a1008e32687d10f961f543fe871d21c21e346ca8dff0d260dcc177839f0dde213200ac0130bea45fc55d40138dce1a6c008866505ce193400992c30b99004e81285f50026005200fc5191e49006e193800e8027000c373869d204a1bac2fa917f0026032401b865d05360a64253803b038a1d2418082ff027205647ab401587ee005485b90ab08023bc200ac0152146102c768401587fa105c76e4011a04a004458d86eb204a187c59285f5204a2c3424886eb204a187c28f80330051004637380110d321d5a008c011204a1bac30f8b2480234094008864115ea39843734011838a004400190250bea2c0c586801506de287200ac5190819004600490251555000e373869f204a045417a8003003e004400d8bed0c6a008c0e28aa902260052011c0030dce1a7c08a82f5204a00440c0401b8022000c373869f022a0bd434c9025030243e40088003204a006c660811f13a1006e00880030dce1a7c08a82f5204a06040e2801f00360c9c4ef805f13f50046375861f0006409408a86e70d3a09ec63d869f05ea00445548bfb17c230246718aac80230454373869d0006409413d85f500c631ec487801f0036004408d89f5140a27ec4e88ce31405004653b8a6914ea29ec4af848f0962004200fc0030dce1a7c08a82f50d3a40942fa8bf70d66007c675890f04f631ec5398d131996018c1b786351a36123c018401f8dce1a7c08a82f50bea40940018bf7023e27aa001c6350bea409408a86e70d3a1bac34f82f50046000c57e84e1022e09ec63d849f0b8a231455282ed003d000e01186e70d3e045417a8003032a00b400181150dce1a7463d827b0d3e0bd435a86eb0c3e015c326801715522bcc58886b306de19040b040038056008c373869f022a0bd4375860f0d6a1a742fa8a1704f631ec50d8a0d142a000c31a80568057008c00d86e70d3e045417a869d121e2a8c19389708047008c01581c50dce1a7c08a82f5141a047400740238bea008c01586e70d3e045417a8aa48047008c015c11f001d008e373869f022a0bd455485750a2e12ac00d86e70d6a40948bf8023047a13c2011c13f0f860dcc183878b04460e7a00dd17f0056006c0118121023e254a011c02b008a45fc0118a4e8057011c02286350bea45fc0e2802b186e310400b8b008057071431a8047003617d48bf811f135e00ac4d94047808a006c812917f187a047c4da404580361acc31a81150dce1a7481285f522fe243c13d8c7b008a311c5288c2f18b6314c626836f0c82123c0fc40458dce1a7408a917f18f609ec487801b0c6a1ad437585f5157e1acc0228c4914aa30cc0308c5106de12c487b8c5c808b183c00180171851000e32686b30c82123c0b4800322ad006e31a86e70d3e045417a86eb0c1e1ad434e90250bea45fc5db8bbb0c9a006c13d8c7b15522ebc5cd879c80370454011801a806319042c8402b823e45fc02a89b880371b9c34f82f5204a1bac2fa917f14722edc0e2861f1776193400d40238dce1a7c08a82f522fe011c4b3917f0dce1a7c08a82f5008e04844d64019820601240cf8030802f147c02240118a460b12007c00f002e259c1b080110dda25aa00bc00f004600244b6836b06be25342af896a8023003c011836f0ee62532007c04d002225bc0078973002e186c4bc83f707ce008c2b184351265005e72189730046006402b897902be0f9c309864d0cb642f2008c0230032015c00789730022005c4b840118046006402b86410d821234025809312f21b2c30d8b90801f008c00c805710a600ac25a853f001e18a41a5896f07a61234320805312fe1b344e3860f0c3616fc4bc85570c9a1afc008896b22ae0df42b780db12d1014e36c804c805701344b886b10046006402b802b0046271c30d89790032015c0298483091a25bc2b184e90ade1afc09740538046271c30d89790c1e00640b48056805718ec4bd402380a625dc02680230922186c4bc802b0c1e14544bd85b1102a1fd4033858c8047008c0fd804c80a7008c026805300ad00ae0118971009a25dc01580571b16187c4b986e90956145c34d81a70b8e1f34397402b805625cc026902512f2008c4b8897700ab145c022402b8bea0132011c04d12ee214c034805512e6150422b8d8b12de127c05680570c8239947318023129a00ac4b6800912ce40941b7805d12f10156026806500d225dc248805512f5008e2a090250f52030c0114069809a25dc28f897308ae25bc28a8d8b00ae1904056902512f21afc04980678ae6) (q (ReplayFast.packedGroup 4 0x6417a80f105b21db2006c0150071001e003856d001e19bc00c80030012025407881cd02621522003c009000d000e00c80090002000c003c0050719000e000804d0006066c007800d0756001c337801b0bcd00360ac92c301e1001e915809480070134000912b00120e34337819b000e1514001804f012a003a003c001001244ac656804d001219bc00d800122560e340cd800d0ee6001a006c2f705b2055c078800e800f0024000912b0316068c006838100a2016448b8189001e0e347a4823f06b2001a00cc04f000b001400c8026800b007400240198002419c00c401d85aa0bcc2e2804d0012000400c906701fe0732001c00307560ebc26f4003809a158400185690399006e376801b000232b4396401b8dda008200cc00905aa45e400c8728802f003c55f832b15c5002e007800b0012000455e8ae10656003a00ac32b15b90046007800b80160c9c00a804d155a006c02b80110fe61c7402d8016803700d4026401580160c9c0268015002f390c555401580160c9c0268aa903362a9401e80030a8a2a8c25585150d9205141f384f30fb21f3419c81c51419002e005801d0002390c560400b802a007400b801f0336006c000803f001614540208aba803f1514001803e8037000400b803d038a283a00bc01d005e187c00e8015007a) (ReplayFast.packedGroup 1 0x88001001e000c0048017000e004c006852f000a045403f800a800b19bc0048005071a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39498 : (runProg 6 (evenMask 217) (s39498,get4 s39498 0) p39498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h79 h80 h84 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39498 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7518,(R u1 Z4 1)⟩,⟨(R u114 Z899 114),(R Z4887 u76 76),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1822 36),Z5398,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z6448,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,Z7732,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5057 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1998,(R Z5568 u117 117),Z1998,Z1998⟩,⟨(R (R Z2928 u118 118) u128 128),Z6726,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4356 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),(R (R Z5150 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2225,Z5772,Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,(R Z4768 u76 76),Z620,Z620⟩,⟨Z1574,(R Z5269 u109 109),Z1574,Z1574⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6068,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3545,Z7157,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,Z7599,(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z4919 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1838 36),Z5438,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6512,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z288,(R (R Z4154 u20 20) u84 84),Z7801,Z288⟩,⟨Z1197,(R (R Z5077 u20 20) u84 84),Z1197,Z1197⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5613 u117 117),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2958 121),Z6798,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R Z1392 u92 92),(R (R Z5176 u20 20) u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2248,(R Z5820 u109 109),Z2248,Z2248⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z680 80),(R Z4794 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,(R Z5303 u117 117),Z1659,Z1659⟩,⟨Z2491,Z6148,Z2491,Z2491⟩,⟨Z3610,Z7232,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7622,(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),Z4942,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5470,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u62 Z2786 62),Z6608,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4192,Z7839,(R u7 Z315 7)⟩,⟨Z1232,(R (R Z5097 u20 20) u84 84),Z1232,Z1232⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6850,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z499,Z4665,Z499,Z499⟩,⟨Z1450,Z5205,Z1450,Z1450⟩,⟨Z2271,Z5878,Z2271,Z2271⟩,⟨Z3413,Z7003,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4822 u76 76) u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1704 65),Z5330,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2590 114),Z6232,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3672,Z7288,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3996 u76 76),Z7673,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z4976,Z1103,Z1103⟩,⟨Z1968,(R Z5513 u109 109),Z1968,Z1968⟩,⟨(R (R Z2876 u103 103) u127 127),Z6672,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4262,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u122 122),Z5744,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3105,Z6870,Z3105,Z3105⟩⟩,⟨⟨(R u28 Z554 28),(R Z4748 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1507 62),Z5232,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2386 126),Z5996,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7050,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4864 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1766 36),Z5368,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2634,Z6356,Z2634,Z2634⟩,⟨Z3735,Z7378,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,Z7546,(R u1 Z12 1)⟩,⟨(R u114 Z910 114),(R (R Z4899 u76 76) u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1826 36),Z5409,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2663,Z6468,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4123 u20 20) u84 84),Z7772,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2036 36),(R Z5581 u117 117),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2935 57),Z6741,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4390 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,(R (R Z5155 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2236,(R Z5784 u117 117),Z2236,Z2236⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨Z625,(R Z4775 u76 76),Z625,Z625⟩,⟨Z1590,Z5274,Z1590,Z1590⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6088,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3551,Z7176,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,Z7604,(R u65 Z28 65)⟩,⟨Z1032,Z4924,Z1032,Z1032⟩,⟨Z1874,Z5455,Z1874,Z1874⟩,⟨Z2729,Z6528,Z2729,Z2729⟩⟩,⟨⟨Z292,(R (R Z4164 u20 20) u84 84),Z7813,Z292⟩,⟨Z1206,(R (R Z5081 u20 20) u84 84),Z1206,Z1206⟩,⟨Z2083,(R Z5627 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6802,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4592 u109 109),Z473,Z473⟩,⟨(R u28 Z1398 28),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2252,(R Z5830 u109 109),Z2252,Z2252⟩,⟨Z3357,Z6955,Z3357,Z3357⟩⟩,⟨⟨Z687,(R Z4800 u76 76),Z687,Z687⟩,⟨(R u1 Z1674 1),(R Z5308 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2501 u128 128),Z6172,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3627,Z7259,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z7634,(R u65 Z62 65)⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1928,Z5478,Z1928,Z1928⟩,⟨Z2826,Z6624,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),Z4212,Z7846,(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5102 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z5718,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3034 57),Z6857,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R Z4716 u117 117),Z515,Z515⟩,⟨Z1464,Z5211,Z1464,Z1464⟩,⟨(R (R Z2290 u76 76) u100 100),Z5922,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3425,Z7023,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4836 u76 76),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1717,Z5338,Z1717,Z1717⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6248,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3689,Z7326,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4016 u76 76),Z7677,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),Z5007,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u118 118),(R Z5534 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2888,Z6680,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4280,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u28 Z1291 28),(R (R Z5124 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5754,Z2198,Z2198⟩,⟨(R (R Z3121 u92 92) u122 122),Z6875,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z561,(R (R (R Z4753 u20 20) u76 76) u84 84),Z561,Z561⟩,⟨(R u62 Z1515 62),Z5240,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2393 126),Z6012,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4869 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1776,(R Z5374 u109 109),Z1776,Z1776⟩,⟨Z2642,Z6400,Z2642,Z2642⟩,⟨Z3754,Z7385,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,Z7557,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R Z4907 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1830 36),(R Z5423 u109 109),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2671,Z6480,Z2671,Z2671⟩⟩,⟨⟨Z259,(R (R Z4130 u20 20) u84 84),Z7782,Z259⟩,⟨(R u71 Z1167 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2047 36),Z5601,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4453 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1384,Z1384⟩,⟨Z2240,(R Z5794 u109 109),Z2240,Z2240⟩,⟨Z3322,Z6899,Z3322,Z3322⟩⟩,⟨⟨(R Z650 u109 109),(R Z4781 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5285 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6104,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3585,Z7209,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7608,(R u65 Z32 65)⟩,⟨Z1046,Z4932,Z1046,Z1046⟩,⟨Z1888,(R Z5460 u117 117),Z1888,Z1888⟩,⟨(R Z2740 u61 61),Z6577,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z296,(R (R (R Z4173 u20 20) u84 84) u117 117),Z7825,Z296⟩,⟨Z1217,(R (R Z5086 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u57 Z2095 57),(R Z5634 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6812,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z485,Z4614,Z485,Z485⟩,⟨(R u28 Z1406 28),Z5195,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u36 Z2256 36),Z5844,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3378,Z6973,Z3378,Z3378⟩⟩,⟨⟨Z696,(R (R Z4805 u76 76) u109 109),Z696,Z696⟩,⟨Z1680,Z5317,Z1680,Z1680⟩,⟨(R u57 Z2524 57),Z6192,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,Z7264,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7654,(R u65 Z66 65)⟩,⟨Z1080,Z4961,Z1080,Z1080⟩,⟨(R Z1949 u46 46),(R Z5485 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2838,Z6640,Z2838,Z2838⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4228,Z7851,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u57 Z1254 57),(R (R Z5108 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2167,(R Z5727 u109 109),Z2167,Z2167⟩,⟨(R u121 Z3058 121),Z6862,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R Z4735 u76 76),Z535,Z535⟩,⟨(R Z1472 u61 61),(R Z5218 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5956,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3441,Z7031,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4854 u76 76),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u114 Z1744 114),Z5345,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2613,Z6268,Z2613,Z2613⟩,⟨Z3712,Z7334,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4038 u76 76),Z7699,(R Z162 u20 20)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5021 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z5544,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2902 u64 64),Z6696,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4316,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1322,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1322,Z1322⟩,⟨Z2212,(R Z5761 u109 109),Z2212,Z2212⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6880,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4758 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨(R u62 Z1520 62),Z5245,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,Z6028,Z2402,Z2402⟩,⟨Z3517,Z7124,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4874 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5379,Z1805,Z1805⟩,⟨Z2647,Z6420,Z2647,Z2647⟩,⟨Z3760,Z7396,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7573,(R u65 Z20 65)⟩,⟨Z958,(R (R Z4912 u20 20) u84 84),Z958,Z958⟩,⟨(R u36 Z1834 36),Z5433,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u114 Z2693 114),Z6500,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z268,(R (R Z4138 u20 20) u84 84),Z7786,Z268⟩,⟨(R u71 Z1174 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z5608,Z2071,Z2071⟩,⟨(R u121 Z2954 121),Z6760,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z450,Z4528,Z450,Z450⟩,⟨(R Z1388 u92 92),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2244 36),Z5800,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3326,Z6909,Z3326,Z3326⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4788 u76 76),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1608,(R Z5290 u109 109),Z1608,Z1608⟩,⟨(R u80 Z2484 80),Z6124,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3596,Z7223,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7618,(R u1 Z36 1)⟩,⟨Z1051,Z4937,Z1051,Z1051⟩,⟨Z1897,(R Z5465 u109 109),Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6592,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4178 u20 20) u84 84),Z7830,(R u7 Z305 7)⟩,⟨Z1228,(R (R Z5092 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z5644,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6824,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4636 u109 109) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5200 u109 109),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u36 Z2260 36),Z5850,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3386,Z6983,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4810 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5323 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6213,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3663,Z7275,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u76 76),Z7662,(R u65 Z70 65)⟩,⟨Z1090,Z4969,Z1090,Z1090⟩,⟨Z1957,(R Z5499 u117 117),Z1957,Z1957⟩,⟨Z2858,Z6656,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),Z4246,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z5733,Z2177,Z2177⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4741 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1497 u94 94),(R Z5227 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5976,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,Z7044,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R Z4859 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1757 114),Z5363,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2626,Z6284,Z2626,Z2626⟩,⟨Z3718,Z7364,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4052 u20 20) u84 84),Z7719,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R Z5047 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z6712,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),Z4336,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5145 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2219,(R Z5766 u109 109),Z2219,Z2219⟩,⟨(R u63 Z3229 63),Z6885,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z609,(R (R (R Z4763 u20 20) u76 76) u84 84),Z609,Z609⟩,⟨(R u63 Z1560 63),Z5263,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2415 63),Z6048,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3524,Z7147,Z3524,Z3524⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4881 u76 76) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5390 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2655,Z6432,Z2655,Z2655⟩,⟨Z3786,Z7508,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7520,(R u1 Z5 1)⟩,⟨Z907,(R (R Z4894 u76 76) u117 117),Z907,Z907⟩,⟨(R u36 Z1823 36),(R Z5399 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2660,Z6452,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4108 u117 117),Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R Z2929 u128 128),Z6731,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4362,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R (R Z5152 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,(R Z5779 u117 117),Z2226,Z2226⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R Z4769 u76 76),Z621,Z621⟩,⟨Z1580,Z5270,Z1580,Z1580⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6076,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3546,Z7158,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z7601,(R u65 Z25 65)⟩,⟨(R Z968 u84 84),Z4921,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u36 Z1839 36),(R Z5439 u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2720,Z6516,Z2720,Z2720⟩⟩,⟨⟨Z289,(R (R Z4156 u20 20) u84 84),Z7802,Z289⟩,⟨Z1198,(R (R Z5078 u20 20) u84 84),Z1198,Z1198⟩,⟨(R (R Z2079 u100 100) u103 103),Z5615,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2959 121),Z6799,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z461,Z4564,Z461,Z461⟩,⟨Z1393,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1393,Z1393⟩,⟨Z2249,(R Z5821 u109 109),Z2249,Z2249⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4795 u76 76) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1663 1),Z5304,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2493 80),Z6152,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3611,Z7233,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7623,(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R Z4944 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1924,(R Z5473 u109 109),Z1924,Z1924⟩,⟨(R u62 Z2787 62),Z6612,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4196,Z7843,(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2151,(R Z5713 u117 117),Z2151,Z2151⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6851,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z500,Z4667,Z500,Z500⟩,⟨Z1455,Z5206,Z1455,Z1455⟩,⟨Z2274,Z5898,Z2274,Z2274⟩,⟨Z3415,Z7010,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z799 80),(R Z4824 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1706,Z5333,Z1706,Z1706⟩,⟨(R u114 Z2596 114),Z6240,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3675,Z7291,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4000 u76 76),Z7674,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨(R Z1971 u118 118),Z5516,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6673,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4264,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),(R (R Z5120 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),(R Z5747 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6871,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z555,(R Z4749 u76 76),Z555,Z555⟩,⟨(R u62 Z1509 62),Z5236,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2388 126),Z6000,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R Z4865 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1768 36),(R Z5369 u117 117),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2635,Z6360,Z2635,Z2635⟩,⟨Z3737,Z7382,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,Z7547,(R u1 Z13 1)⟩,⟨(R Z911 u84 84),(R (R Z4904 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u36 Z1827 36),(R Z5413 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2664,Z6469,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4124 u20 20) u84 84),Z7776,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2041 36),(R Z5582 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2939 57),Z6742,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1378,Z1378⟩,⟨Z2237,(R Z5791 u109 109),Z2237,Z2237⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩,⟨⟨Z631,(R (R Z4776 u76 76) u109 109),Z631,Z631⟩,⟨(R Z1600 u79 79),Z5275,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2454,Z6092,Z2454,Z2454⟩,⟨Z3566,Z7182,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z7605,(R u65 Z29 65)⟩,⟨Z1034,Z4926,Z1034,Z1034⟩,⟨Z1876,(R Z5456 u109 109),Z1876,Z1876⟩,⟨Z2731,Z6532,Z2731,Z2731⟩⟩,⟨⟨Z293,(R (R Z4170 u20 20) u84 84),Z7814,Z293⟩,⟨(R Z1207 u20 20),(R (R Z5083 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6809,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4596,Z476,Z476⟩,⟨(R u28 Z1400 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u36 Z2253 36),(R (R Z5832 u109 109) u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3372,Z6957,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z689 80),(R Z4802 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1675 1),Z5310,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6180,Z2507,Z2507⟩,⟨Z3644,Z7261,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7637,(R u65 Z63 65)⟩,⟨Z1077,Z4950,Z1077,Z1077⟩,⟨Z1931,(R Z5481 u109 109),Z1931,Z1931⟩,⟨(R u63 Z2827 63),Z6628,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4216,Z7847,(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5104 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z5720,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3046 121),Z6858,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,Z4724,Z517,Z517⟩,⟨(R Z1469 u61 61),Z5212,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2291 u76 76),Z5930,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3427,Z7024,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4849 u76 76),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u36 Z1723 36),Z5341,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6252,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3707,Z7327,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4018 u76 76) u109 109),Z7681,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5016,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1976 u118 118),Z5535,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2897,Z6684,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),Z4306,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1300 28),(R (R Z5125 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2204,Z5756,Z2204,Z2204⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6876,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1516 62),Z5242,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2394 126),Z6016,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4871 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,Z5375,Z1777,Z1777⟩,⟨Z2643,Z6404,Z2643,Z2643⟩,⟨Z3756,Z7386,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,Z7565,(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R Z4908 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1831 36),(R Z5427 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2672 36),Z6484,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z261,(R (R Z4132 u20 20) u84 84),Z7783,Z261⟩,⟨(R u71 Z1169 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2049 36),Z5603,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2946 57),Z6755,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4464,Z436,Z436⟩,⟨Z1385,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1385,Z1385⟩,⟨Z2241,Z5797,Z2241,Z2241⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4782 u76 76),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5287 u109 109),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6108,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3589,Z7218,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,Z7612,(R u65 Z33 65)⟩,⟨Z1047,(R Z4933 u117 117),Z1047,Z1047⟩,⟨Z1893,Z5461,Z1893,Z1893⟩,⟨(R Z2741 u61 61),Z6580,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z297,(R (R (R Z4174 u20 20) u84 84) u117 117),Z7827,Z297⟩,⟨Z1222,(R (R Z5088 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z5635,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6813,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z486,(R Z4624 u109 109),Z486,Z486⟩,⟨(R u28 Z1407 28),Z5197,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2257 36),Z5845,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),(R Z4806 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),Z5318,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2525 57),Z6200,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,Z7266,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7656,(R u65 Z67 65)⟩,⟨Z1082,(R Z4962 u117 117),Z1082,Z1082⟩,⟨(R Z1950 u46 46),Z5489,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 Z2839 63),Z6644,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z334,Z4236,Z334,Z334⟩,⟨(R u121 Z1265 121),(R (R Z5110 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,(R (R Z5728 u109 109) u117 117),Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6863,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4736 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1487,Z5219,Z1487,Z1487⟩,⟨Z2308,Z5960,Z2308,Z2308⟩,⟨Z3443,Z7036,Z3443,Z3443⟩⟩,⟨⟨Z811,(R (R Z4855 u76 76) u117 117),Z811,Z811⟩,⟨(R u114 Z1746 114),Z5347,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2620,Z6272,Z2620,Z2620⟩,⟨Z3713,Z7337,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4042 u76 76),Z7706,(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,Z5024,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5549,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2904 u64 64),Z6700,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4328,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5141 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2213,(R Z5763 u109 109),Z2213,Z2213⟩,⟨(R u126 Z3198 126),Z6881,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z602,(R (R (R Z4759 u20 20) u76 76) u84 84),Z602,Z602⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R u63 Z2404 63),Z6032,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,Z7139,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4876 u76 76) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5380,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2649,Z6424,Z2649,Z2649⟩,⟨Z3761,Z7495,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z7576,(R u65 Z21 65)⟩,⟨Z961,(R (R Z4914 u20 20) u84 84),Z961,Z961⟩,⟨(R u36 Z1835 36),Z5434,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u114 Z2694 114),Z6504,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z269,(R (R Z4140 u20 20) u84 84),Z7791,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5073 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,(R Z5609 u109 109),Z2072,Z2072⟩,⟨(R u121 Z2955 121),Z6761,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,(R Z4540 u117 117),Z452,Z452⟩,⟨(R Z1389 u92 92),(R (R Z5173 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2245,Z5808,Z2245,Z2245⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩,⟨⟨(R Z677 u46 46),(R Z4789 u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1611 28),Z5293,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2485,Z6128,Z2485,Z2485⟩,⟨Z3606,Z7224,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,Z7619,(R u1 Z37 1)⟩,⟨Z1054,Z4938,Z1054,Z1054⟩,⟨(R (R Z1919 u103 103) u109 109),Z5466,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u62 Z2774 62),Z6596,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4180 u20 20) u84 84),Z7831,(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R (R Z5093 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5647 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z6833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4640 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5201,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2261,(R Z5864 u117 117),Z2261,Z2261⟩,⟨Z3388,Z6986,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z4811 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6216,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7278,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u76 76),Z7667,(R u65 Z71 65)⟩,⟨Z1092,Z4972,Z1092,Z1092⟩,⟨Z1961,Z5500,Z1961,Z1961⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6660,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R Z5116 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z5734 u117 117),Z2180,Z2180⟩,⟨(R u28 Z3080 28),Z6867,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z548,(R Z4742 u76 76),Z548,Z548⟩,⟨(R Z1498 u94 94),Z5228,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5980,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,Z7047,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4860 u76 76) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1758 114),Z5364,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2629,Z6288,Z2629,Z2629⟩,⟨Z3719,Z7371,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4056,Z7720,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1139 7),Z5048,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z5563 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,Z6713,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z398 1),(R Z4338 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5146 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2220,Z5769,Z2220,Z2220⟩,⟨(R u63 Z3230 63),Z6887,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z611,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z611,Z611⟩,⟨(R u63 Z1563 63),(R Z5264 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2417 63),Z6052,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3527,Z7153,Z3527,Z3527⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z4884 u76 76),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1819 36),(R Z5392 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,Z6436,Z2656,Z2656⟩,⟨Z3787,Z7510,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,Z7533,(R u1 Z6 1)⟩,⟨(R u114 Z908 114),(R Z4895 u76 76),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1824 36),Z5400,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2661,Z6460,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,Z7770,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2031 36),(R Z5577 u117 117),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6739,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4364,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1352,Z1352⟩,⟨Z2230,Z5780,Z2230,Z2230⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6893,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R Z4773 u76 76),Z623,Z623⟩,⟨Z1581,Z5272,Z1581,Z1581⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6080,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3547,Z7163,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,Z7602,(R u65 Z26 65)⟩,⟨Z969,Z4922,Z969,Z969⟩,⟨(R u36 Z1842 36),Z5440,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2722,Z6520,Z2722,Z2722⟩⟩,⟨⟨Z290,(R (R (R Z4160 u20 20) u84 84) u109 109),Z7808,Z290⟩,⟨(R Z1203 u20 20),(R (R Z5079 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u103 103),Z5623,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2960 121),Z6800,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z462,Z4584,Z462,Z462⟩,⟨(R u28 Z1395 28),(R (R Z5184 u20 20) u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2250 36),(R (R Z5828 u109 109) u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3353,Z6950,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4796 u76 76),Z683,Z683⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2495 80),Z6160,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7624,(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),Z4945,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1925,Z5474,Z1925,Z1925⟩,⟨(R u62 Z2792 62),Z6616,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4197,Z7844,(R u7 Z317 7)⟩,⟨(R Z1234 u84 84),(R (R Z5099 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2157 u46 46),Z5714,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3032 57),Z6852,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4702,Z503,Z503⟩,⟨Z1459,Z5208,Z1459,Z1459⟩,⟨Z2280,Z5910,Z2280,Z2280⟩,⟨Z3422,Z7016,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z800 80),(R Z4828 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨(R u114 Z2602 114),Z6244,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3677,Z7314,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),Z7675,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨(R Z1973 u118 118),(R Z5517 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2878,Z6676,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),Z4274,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,(R (R Z5122 u20 20) u84 84),Z1282,Z1282⟩,⟨(R Z2188 u122 122),(R Z5748 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6873,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1510 62),Z5237,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2390 126),Z6004,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4866 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1771 36),Z5370,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2637,Z6368,Z2637,Z2637⟩,⟨Z3738,Z7383,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7548,(R u1 Z14 1)⟩,⟨Z917,(R (R Z4905 u20 20) u84 84),Z917,Z917⟩,⟨(R u36 Z1828 36),Z5418,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2665,Z6472,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4126 u20 20) u84 84),Z7777,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5064 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2042 36),Z5598,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2940 57),Z6743,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z5160 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2238,(R (R Z5792 u109 109) u117 117),Z2238,Z2238⟩,⟨Z3320,Z6897,Z3320,Z3320⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4779 u76 76),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5277 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6096,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3570,Z7183,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,Z7606,(R u65 Z30 65)⟩,⟨Z1038,Z4927,Z1038,Z1038⟩,⟨Z1879,Z5457,Z1879,Z1879⟩,⟨Z2735,Z6572,Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R Z4171 u20 20) u84 84),Z7823,Z294⟩,⟨Z1210,(R (R (R Z5084 u20 20) u84 84) u117 117),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z5629 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6810,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z483,Z4603,Z483,Z483⟩,⟨(R u28 Z1401 28),(R (R Z5190 u20 20) u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2254,(R (R Z5833 u109 109) u117 117),Z2254,Z2254⟩,⟨Z3373,Z6963,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z691 80),(R Z4803 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1677 1),Z5314,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7262,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,Z7639,(R u65 Z64 65)⟩,⟨Z1078,Z4952,Z1078,Z1078⟩,⟨Z1937,(R Z5483 u109 109),Z1937,Z1937⟩,⟨(R u63 Z2830 63),Z6632,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4220,Z7848,(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5105 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z5723,Z2164,Z2164⟩,⟨(R u121 Z3047 121),Z6859,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,(R (R (R Z4733 u20 20) u76 76) u84 84),Z518,Z518⟩,⟨(R Z1470 u61 61),(R Z5214 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5942,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3428,Z7025,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4850 u76 76),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u36 Z1727 36),Z5342,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6260,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3708,Z7329,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u76 76),Z7682,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5018,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),(R Z5538 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2899 u64 64),Z6688,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4308,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1302 28),(R (R Z5138 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,(R Z5757 u117 117),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6878,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1518 62),(R Z5243 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2396 u109 109),Z6020,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3505,Z7114,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4872 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5377,Z1782,Z1782⟩,⟨Z2645,Z6408,Z2645,Z2645⟩,⟨Z3758,Z7392,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7569,(R u1 Z18 1)⟩,⟨Z943,(R (R Z4910 u20 20) u84 84),Z943,Z943⟩,⟨(R u36 Z1832 36),Z5428,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2674 36),Z6488,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z264,(R (R Z4134 u20 20) u84 84),Z7784,Z264⟩,⟨(R u71 Z1171 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,(R Z5604 u117 117),Z2054,Z2054⟩,⟨(R u57 Z2947 57),Z6758,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4516,Z440,Z440⟩,⟨Z1386,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1386,Z1386⟩,⟨Z2242,(R Z5798 u117 117),Z2242,Z2242⟩,⟨Z3324,Z6901,Z3324,Z3324⟩⟩,⟨⟨Z652,(R Z4784 u76 76),Z652,Z652⟩,⟨Z1606,(R (R Z5288 u109 109) u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6116,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7613,(R u65 Z34 65)⟩,⟨Z1048,Z4934,Z1048,Z1048⟩,⟨Z1894,Z5462,Z1894,Z1894⟩,⟨(R Z2743 u61 61),Z6584,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z298,(R (R (R Z4175 u20 20) u84 84) u117 117),Z7828,Z298⟩,⟨Z1223,(R (R Z5089 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u121 Z2112 121),Z5636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨(R Z487 u76 76),(R Z4630 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1410 28),Z5198,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,(R Z5847 u117 117),Z2258,Z2258⟩,⟨Z3384,Z6978,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R Z4808 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5320,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6208,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3653,Z7267,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u76 76),Z7659,(R u65 Z68 65)⟩,⟨Z1088,Z4963,Z1088,Z1088⟩,⟨Z1951,(R Z5490 u117 117),Z1951,Z1951⟩,⟨(R u63 Z2842 63),Z6648,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,(R Z5729 u109 109),Z2173,Z2173⟩,⟨(R u121 Z3060 121),Z6864,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4737 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1495 u94 94),Z5222,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R Z4856 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1755 114),(R Z5348 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2622,Z6276,Z2622,Z2622⟩,⟨Z3715,Z7340,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4044 u76 76),Z7712,(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R Z5031 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5559 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2910,Z6704,Z2910,Z2910⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5143 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2214,(R (R Z5764 u109 109) u117 117),Z2214,Z2214⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6882,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z603,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z603,Z603⟩,⟨Z1554,(R Z5260 u109 109),Z1554,Z1554⟩,⟨(R u63 Z2407 63),Z6036,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩,⟨⟨Z859,(R (R Z4878 u76 76) u109 109),Z859,Z859⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5382 u109 109),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2651,Z6428,Z2651,Z2651⟩,⟨Z3762,Z7503,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,Z7582,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z4916 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1836 36),(R Z5435 u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2697,Z6508,Z2697,Z2697⟩⟩,⟨⟨Z270,(R (R Z4150 u20 20) u84 84),Z7798,Z270⟩,⟨Z1177,(R (R Z5074 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2076,Z5610,Z2076,Z2076⟩,⟨(R u121 Z2956 121),Z6773,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,Z4548,Z453,Z453⟩,⟨(R Z1390 u92 92),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2246,(R Z5818 u109 109),Z2246,Z2246⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4790 u76 76),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u80 Z1640 80),(R Z5294 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2487 80),Z6136,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3608,Z7225,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z7620,(R u1 Z38 1)⟩,⟨Z1060,Z4939,Z1060,Z1060⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5468,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z6600,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4182 u20 20) u84 84),Z7832,(R u7 Z308 7)⟩,⟨(R Z1230 u84 84),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5648 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4644 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5203,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u36 Z2262 36),Z5866,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3390,Z6988,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z4816 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5327,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6220,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z7284,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z87,(R Z3992 u76 76),Z7668,Z87⟩,⟨Z1098,Z4974,Z1098,Z1098⟩,⟨Z1963,(R Z5503 u117 117),Z1963,Z1963⟩,⟨(R (R Z2874 u103 103) u117 117),Z6664,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4256,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5117 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),Z5735,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u28 Z3091 28),Z6868,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4743 u76 76) u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1499,Z5230,Z1499,Z1499⟩,⟨(R (R Z2319 u46 46) u61 61),Z5984,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,Z7048,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z827 1),(R Z4861 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1760 u100 100),(R Z5365 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2631,Z6292,Z2631,Z2631⟩,⟨Z3722,Z7372,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4058,Z7722,Z194⟩,⟨(R u7 Z1141 7),(R Z5051 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z5564 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6723,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4340 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1342 28),(R (R Z5148 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2222,(R Z5770 u117 117),Z2222,Z2222⟩,⟨(R u63 Z3231 63),Z6888,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z615,(R (R (R Z4765 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨(R u63 Z1566 63),Z5265,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2420 63),Z6056,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3531,Z7154,Z3531,Z3531⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z4885 u76 76) u117 117),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u36 Z1820 36),(R (R Z5393 u109 109) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2657,Z6440,Z2657,Z2657⟩,⟨Z3789,Z7513,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7540,(R u1 Z7 1)⟩,⟨(R u114 Z909 114),(R (R Z4898 u76 76) u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1825 36),Z5401,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2662,Z6464,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4121 u20 20) u84 84),Z7771,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,Z5578,Z2033,Z2033⟩,⟨(R u57 Z2933 57),Z6740,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5154 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2233,(R Z5783 u117 117),Z2233,Z2233⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩,⟨⟨Z624,(R Z4774 u76 76),Z624,Z624⟩,⟨Z1584,(R Z5273 u117 117),Z1584,Z1584⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6084,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3550,Z7167,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,Z7603,(R u65 Z27 65)⟩,⟨Z1023,Z4923,Z1023,Z1023⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨Z2723,Z6524,Z2723,Z2723⟩⟩,⟨⟨Z291,(R (R Z4162 u20 20) u84 84),Z7810,Z291⟩,⟨(R Z1205 u20 20),(R (R (R Z5080 u20 20) u84 84) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5625 u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6801,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R Z4590 u109 109),Z472,Z472⟩,⟨(R u28 Z1397 28),(R (R Z5185 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u36 Z2251 36),(R Z5829 u109 109),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨Z685,(R Z4797 u76 76),Z685,Z685⟩,⟨(R u1 Z1672 1),(R Z5307 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2498 80),Z6168,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3620,Z7258,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7627,(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),Z4947,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1927,Z5476,Z1927,Z1927⟩,⟨Z2825,Z6620,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4200,Z7845,(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5100 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5715,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3033 57),Z6856,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R Z4712 u117 117),Z514,Z514⟩,⟨Z1461,Z5209,Z1461,Z1461⟩,⟨(R Z2289 u100 100),Z5918,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3424,Z7022,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z804 80),(R Z4829 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1714 36),Z5337,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6245,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3682,Z7320,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4014 u76 76),Z7676,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z4989,Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5518,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2885,Z6677,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z364 71),Z4278,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1288,Z1288⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6874,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4752 u20 20) u76 76) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1513 62),(R Z5239 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2391 126),Z6008,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,Z7091,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4868 u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1773 36),Z5371,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2638,Z6392,Z2638,Z2638⟩,⟨Z3739,Z7384,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z7552,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z4906 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1829 36),Z5420,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2666,Z6476,Z2666,Z2666⟩⟩,⟨⟨Z247,(R (R Z4128 u20 20) u84 84),Z7778,Z247⟩,⟨(R u71 Z1165 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,(R Z5600 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z6744,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4438 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R (R Z5163 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2239,(R Z5793 u109 109),Z2239,Z2239⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4780 u76 76) u117 117),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5283,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6100,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3581,Z7185,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7607,(R u65 Z31 65)⟩,⟨Z1044,(R Z4929 u109 109),Z1044,Z1044⟩,⟨Z1885,Z5459,Z1885,Z1885⟩,⟨Z2738,Z6576,Z2738,Z2738⟩⟩,⟨⟨Z295,(R (R Z4172 u20 20) u84 84),Z7824,Z295⟩,⟨Z1212,(R (R Z5085 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u57 Z2091 57),(R Z5630 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6811,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,(R Z4608 u117 117),Z484,Z484⟩,⟨(R u28 Z1404 28),Z5194,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2255,(R Z5843 u117 117),Z2255,Z2255⟩,⟨Z3375,Z6965,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z693 80),(R Z4804 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1678 1),Z5316,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2521 57),Z6188,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,Z7263,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u76 76),Z7641,(R u65 Z65 65)⟩,⟨Z1079,Z4956,Z1079,Z1079⟩,⟨(R Z1945 u46 46),(R (R Z5484 u109 109) u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 Z2836 63),Z6636,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4224 u109 109),Z7849,(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2166,(R Z5725 u109 109),Z2166,Z2166⟩,⟨(R u121 Z3048 121),Z6861,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,(R Z4734 u76 76),Z519,Z519⟩,⟨(R Z1471 u61 61),Z5215,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5950,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3433,Z7026,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4852 u76 76),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1743,(R Z5344 u109 109),Z1743,Z1743⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6264,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3710,Z7330,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u76 76),Z7683,Z141⟩,⟨(R (R Z1127 u94 94) u118 118),Z5019,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5540,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2900 u64 64),Z6692,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4313,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1313,(R (R Z5139 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨(R u62 Z3192 62),Z6879,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z568 u16 16),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z568 u16 16),(R Z568 u16 16)⟩,⟨(R u62 Z1519 62),Z5244,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨Z3506,Z7122,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R Z4873 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z5378 u117 117),Z1791,Z1791⟩,⟨Z2646,Z6416,Z2646,Z2646⟩,⟨Z3759,Z7394,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z7572,(R u65 Z19 65)⟩,⟨Z954,(R (R Z4911 u20 20) u84 84),Z954,Z954⟩,⟨(R u36 Z1833 36),Z5432,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2683 36),Z6492,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z267,(R (R Z4136 u20 20) u84 84),Z7785,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5070 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z5606,Z2070,Z2070⟩,⟨(R (R u57 Z2948 57) u61 61),Z6759,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z441,(R Z4524 u109 109),Z441,Z441⟩,⟨Z1387,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1387,Z1387⟩,⟨Z2243,Z5799,Z2243,Z2243⟩,⟨Z3325,Z6905,Z3325,Z3325⟩⟩,⟨⟨Z657,(R Z4785 u76 76),Z657,Z657⟩,⟨(R u28 Z1607 28),(R Z5289 u109 109),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2481,Z6120,Z2481,Z2481⟩,⟨Z3595,Z7221,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7615,Z35⟩,⟨Z1049,Z4935,Z1049,Z1049⟩,⟨Z1895,Z5464,Z1895,Z1895⟩,⟨(R Z2744 u61 61),Z6588,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7829,(R u7 Z304 7)⟩,⟨Z1224,(R (R Z5091 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R Z5643 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6823,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4632 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1413 28),Z5199,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u36 Z2259 36),(R Z5848 u117 117),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3385,Z6980,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4809 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6212,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3656,Z7274,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u76 76),Z7661,(R u65 Z69 65)⟩,⟨Z1089,Z4966,Z1089,Z1089⟩,⟨Z1954,Z5492,Z1954,Z1954⟩,⟨Z2848,Z6652,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),Z4244,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R (R Z5112 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,(R Z5730 u109 109),Z2175,Z2175⟩,⟨(R Z3069 u127 127),Z6865,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4740 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1496 u94 94),Z5224,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2313,Z5968,Z2313,Z2313⟩,⟨Z3446,Z7040,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4857 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5350,Z1756,Z1756⟩,⟨Z2623,Z6280,Z2623,Z2623⟩,⟨Z3716,Z7347,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4050 u20 20) u84 84),Z7718,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),Z5037,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5561 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2911,Z6708,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z389 1),Z4334,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2217,(R Z5765 u109 109),Z2217,Z2217⟩,⟨(R u63 Z3228 63),Z6884,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z606,(R (R (R Z4761 u20 20) u76 76) u84 84),Z606,Z606⟩,⟨(R u63 Z1557 63),Z5261,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2413 63),Z6040,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3522,Z7146,Z3522,Z3522⟩⟩,⟨⟨Z864,(R (R (R Z4879 u76 76) u109 109) u117 117),Z864,Z864⟩,⟨(R (R Z1816 u100 100) u103 103),Z5385,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2652,Z6429,Z2652,Z2652⟩,⟨Z3763,Z7506,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,Z7598,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1837 36),Z5436,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u114 Z2703 114),Z6509,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z287,(R (R Z4152 u20 20) u84 84),Z7799,Z287⟩,⟨Z1182,(R (R Z5075 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2077 u100 100) u103 103),Z5612,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2957 121),Z6774,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,Z4554,Z456,Z456⟩,⟨(R Z1391 u92 92),(R (R Z5175 u20 20) u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2247 36),(R (R Z5819 u109 109) u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z679 80),(R Z4792 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5296,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u80 Z2489 80),Z6144,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3609,Z7229,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7621,(R u1 Z39 1)⟩,⟨Z1070,Z4941,Z1070,Z1070⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5469 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),Z6604,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4184 u20 20) u84 84),Z7838,(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R (R Z5095 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2131 u109 109),Z5710,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6849,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,(R Z4660 u117 117),Z493,Z493⟩,⟨Z1447,(R Z5204 u117 117),Z1447,Z1447⟩,⟨Z2269,(R Z5869 u117 117),Z2269,Z2269⟩,⟨Z3412,Z6990,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4818 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5329,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2589 114),Z6224,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3670,Z7287,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3994 u76 76),Z7672,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,(R Z4975 u117 117),Z1101,Z1101⟩,⟨Z1965,(R Z5504 u117 117),Z1965,Z1965⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6668,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4260,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R (R Z5118 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u122 122),Z5736,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3092 u64 64),Z6869,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z550,(R Z4746 u76 76),Z550,Z550⟩,⟨(R u62 Z1504 62),(R Z5231 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5988,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R Z4863 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨Z3733,Z7377,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4064,Z7731,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5052 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5567,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6725,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4344,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1346 28),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,Z5771,Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4766 u20 20) u76 76) u84 84),Z618,Z618⟩,⟨(R u63 Z1569 63),Z5266,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2423,Z6060,Z2423,Z2423⟩,⟨Z3534,Z7155,Z3534,Z3534⟩⟩,⟨⟨(R u114 Z897 114),(R Z4886 u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1821 36),(R Z5395 u109 109),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2658,Z6444,Z2658,Z2658⟩,⟨Z3801,Z7516,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39498 ok39498)
