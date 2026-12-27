import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s22165 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1130496975025029142) (lf 286739) (lf 286739)) (node (lf 101717107859607) (lf 828755801064947750) (lf 101717107859607) (lf 101717107859607)) (lf 15772442787) (lf 3490145)) (node (node (lf 14161207443) (lf 1130511271360757822) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 1071971072872398928) (lf 15235375299) (lf 15235375299)) (lf 69826438324327) (lf 8265096193911231774748)) (node (node (lf 123158188490896) (lf 6051198665889813790732) (lf 123158188490896) (lf 123158188490896)) (lf 14966989007) (lf 1040503) (lf 136350985551916)) (node (node (lf 103915728511117) (lf 7674755343157132083220) (lf 103915728511117) (lf 103915728511117)) (lf 122610245001371) (lf 3293455) (lf 8634112170965712289876))) (node (node (node (lf 11074117765) (lf 1130511268944838682) (lf 11074117765) (lf 11074117765)) (node (lf 16644513974) (lf 7674755353052736733222) (lf 16644513974) (lf 16644513974)) (lf 13208400242012121219142) (lf 3252619)) (node (node (lf 450583) (lf 1130525565817438282) (lf 450583) (lf 450583)) (node (lf 6912860231) (lf 972891882009526342) (lf 6912860231) (lf 6912860231)) (lf 140203773485263) (lf 125355869110316)) (node (node (lf 15235113123) (lf 828752500785184780) (lf 15235113123) (lf 15235113123)) (lf 1728595) (lf 16712130777) (lf 128655075131446)) (node (node (lf 4228243499) (lf 972874286601994262) (lf 4228243499) (lf 4228243499)) (lf 761885) (lf 3195179) (lf 9372063008604333998182))) (node (node (node (lf 94568470126724) (lf 1130500274633703462) (lf 94568470126724) (lf 94568470126724)) (node (lf 140200686117047) (lf 972888581595545642) (lf 140200686117047) (lf 140200686117047)) (lf 16644882660) (lf 3539325)) (node (node (lf 119857237680274) (lf 909811792090447880) (lf 119857237680274) (lf 119857237680274)) (lf 12175328519692063694914) (lf 974931) (lf 1917034)) (node (node (lf 100067236438178) (lf 118759604977676) (lf 100067236438178) (lf 100067236438178)) (lf 117112149942421) (lf 1941725) (lf 123159530176596)) (node (node (lf 11215908654132681342992) (lf 8781559988681230073878) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 105785658228184424664121374) (lf 3211583) (lf 138002668584968))) (node (node (node (lf 5436219409) (lf 1130514568553513002) (lf 5436219409) (lf 5436219409)) (node (lf 12953575601) (lf 118760007991358) (lf 12953575601) (lf 12953575601)) (lf 9224435015574619766954) (lf 7822239228152575868956)) (node (node (lf 14832345229) (lf 114361557975048) (lf 14832345229) (lf 14832345229)) (lf 7315529741) (lf 2056419) (lf 139653010145376)) (node (node (lf 1417261) (lf 7453250299084138692628) (lf 1417261) (lf 1417261)) (lf 16644833497) (lf 1148555360443547838) (lf 128658162139236)) (node (node (lf 100067571941522) (lf 972888580521803802) (lf 100067571941522) (lf 100067571941522)) (lf 15101321433) (lf 3391821) (lf 1130534357749841932)))) (node (node (node (node (lf 1597573) (lf 1130512368188047382) (lf 1597573) (lf 1597573)) (node (lf 135802505322647) (lf 972874287675736102) (lf 135802505322647) (lf 135802505322647)) (lf 1603340847750594596) (lf 3457381)) (node (node (lf 237589) (lf 1130517868430622782) (lf 237589) (lf 237589)) (node (lf 827461) (lf 7453367415764194721854) (lf 827461) (lf 827461)) (lf 13503516619794991923246) (lf 9150539909450900865052)) (node (node (lf 2885984291) (lf 828743704692031500) (lf 2885984291) (lf 2885984291)) (lf 16040714443) (lf 17114800375) (lf 8634085127377715462188)) (node (node (lf 6936768500368374268044) (lf 972891878654083092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9224362949183415074970) (lf 3195163) (lf 9372062998708729348180))) (node (node (node (lf 13221798021) (lf 1130517866014703642) (lf 13221798021) (lf 13221798021)) (node (lf 12953559197) (lf 972891879862042662) (lf 12953559197) (lf 12953559197)) (lf 16577847527) (lf 3449251)) (node (node (lf 1491095) (lf 138004682965102) (lf 1491095) (lf 1491095)) (node (lf 126457663250626) (lf 999917878491463760) (lf 126457663250626) (lf 126457663250626)) (lf 9372022478413690945710) (lf 1490998)) (node (node (lf 10773348923200854310916) (lf 7453232280287582666764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14698586323) (lf 2056315) (lf 8486457137089800208438)) (node (node (lf 7449600047) (lf 936849887629803542) (lf 7449600047) (lf 7449600047)) (lf 15101305045) (lf 3326251) (lf 137998775795720))) (node (node (node (lf 647199) (lf 1130511269750145062) (lf 647199) (lf 647199)) (node (lf 139650863194294) (lf 936849889374634032) (lf 139650863194294) (lf 139650863194294)) (lf 61030076801067) (lf 3506559)) (node (node (lf 1279072873654468628) (lf 101166210138120) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 119860593516738) (lf 1007667) (lf 123159530176596)) (node (node (lf 1035927981531652258) (lf 7674755338759085572108) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9003002018649834406036) (lf 2089087) (lf 136353669906516)) (node (node (lf 106114751783085) (lf 7453232287984164061210) (lf 106114751783085) (lf 106114751783085)) (lf 123160269373646) (lf 3350935) (lf 1103463281961631756))) (node (node (node (lf 1450129) (lf 138001058758704) (lf 1450129) (lf 1450129)) (node (lf 12953526449) (lf 118760410644548) (lf 12953526449) (lf 12953526449)) (lf 893035) (lf 119857237147676)) (node (node (lf 4228112411) (lf 118760006991880) (lf 4228112411) (lf 4228112411)) (lf 5436465227) (lf 1859763) (lf 136354877866086)) (node (node (lf 24741897609229) (lf 972874286467776532) (lf 24741897609229) (lf 24741897609229)) (lf 52233044189211) (lf 3227907) (lf 139653412798566)) (node (node (lf 20669825044) (lf 828755800930730020) (lf 20669825044) (lf 20669825044)) (lf 15101272273) (lf 3473749) (lf 1130500273425743892)))) (node (node (node (node (lf 106663500726404) (lf 138003206029334) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651925142) (lf 936849888703545382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676933) (lf 3441003)) (node (node (lf 117108525670547) (lf 1130525565414785092) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182341) (lf 972888582937722942) (lf 125908377182341) (lf 125908377182341)) (lf 16040943847) (lf 8412724189696705167388)) (node (node (lf 11208532131) (lf 7453151215494289850380) (lf 11208532131) (lf 11208532131)) (lf 8781650092566125297862) (lf 17114783927) (lf 9150638997438796218412)) (node (node (lf 8707709974640019669132) (lf 7453223278585886048278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6241869909) (lf 3391773) (lf 9371999951612480929882))) (node (node (node (lf 3020136461) (lf 1130496975964553252) (lf 3020136461) (lf 3020136461)) (node (lf 69823350956087) (lf 972874287944171562) (lf 69823350956087) (lf 69823350956087)) (lf 15503777959) (lf 3187075)) (node (node (lf 50029725442067) (lf 909804095508938760) (lf 50029725442067) (lf 50029725442067)) (lf 5436399685) (lf 1958065) (lf 126456051843126)) (node (node (lf 125355869642914) (lf 828759097855049740) (lf 125355869642914) (lf 125355869642914)) (lf 14698569875) (lf 2089211) (lf 116561118134336)) (node (node (lf 16040468655) (lf 7305766419586253045782) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3375413) (lf 138000118136840))) (node (node (node (lf 1695919) (lf 1130517866820010022) (lf 1695919) (lf 1695919)) (node (lf 175926223028272) (lf 7453376415266868084784) (lf 175926223028272) (lf 175926223028272)) (lf 109412288167125515646877738) (lf 116558702215196)) (node (node (lf 12684861595) (lf 118758664650760) (lf 12684861595) (lf 12684861595)) (lf 1053962173398212802) (lf 2023669) (lf 136353669906516)) (node (node (lf 1342130966160048171) (lf 972891878117212172) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 6375923735) (lf 14093884496544902529086) (lf 128657491050586)) (node (node (lf 12953460909) (lf 882806692369694746) (lf 12953460909) (lf 12953460909)) (lf 139652943790286) (lf 3547567) (lf 1130494775330652172))) (node (node (node (lf 1812111379) (lf 1130525564072607792) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 118760544862278) (lf 13356277955) (lf 13356277955)) (lf 892973) (lf 128653330300956)) (node (node (lf 6375858207) (lf 936859778536783880) (lf 6375858207) (lf 6375858207)) (lf 5302214727) (lf 2007269) (lf 100067101294636)) (node (node (lf 103915728511147) (lf 909828289731313684) (lf 103915728511147) (lf 103915728511147)) (lf 52232909840411) (lf 3514795) (lf 8634031095177303195712)) (node (node (lf 34638307581975) (lf 972874287541518372) (lf 34638307581975) (lf 34638307581975)) (lf 7181475939) (lf 3408215) (lf 1103492969312894996)))) (node (node (node (node (lf 2483101701) (lf 1130496975293464602) (lf 2483101701) (lf 2483101701)) (node (lf 136902151184567) (lf 972881984257245222) (lf 136902151184567) (lf 136902151184567)) (lf 1892455) (lf 3342703)) (node (node (lf 116558702747794) (lf 1130525565549002822) (lf 116558702747794) (lf 116558702747794)) (node (lf 1026937276495052932) (lf 972888583340376132) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114718439) (lf 1409068)) (node (node (lf 11476983971) (lf 8781316788803793485836) (lf 11476983971) (lf 11476983971)) (lf 663569) (lf 25233924214) (lf 119858981978166)) (node (node (lf 3288719399) (lf 7453250300183650320406) (lf 3288719399) (lf 3288719399)) (lf 794717) (lf 3227943) (lf 9150639026026098540640))) (node (node (node (lf 774704907479523460) (lf 1130514568150859812) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11732696719620923834398) (lf 7453367404769078444074) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1892581) (lf 3416479)) (node (node (lf 1270064574955216914) (lf 118757188075528) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 180325276237892) (lf 1712305) (lf 1785946)) (node (node (lf 1324087980348203042) (lf 882806691430170636) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 12544200348022960848916) (lf 208915397443676) (lf 126456722931776)) (node (node (lf 12819226791) (lf 972886381230080022) (lf 12819226791) (lf 12819226791)) (lf 69825498701855) (lf 3506485) (lf 138001863180296))) (node (node (node (lf 3288473613) (lf 1130500274902138922) (lf 3288473613) (lf 3288473613)) (node (lf 106115691421873) (lf 882809992917844030) (lf 106115691421873) (lf 106115691421873)) (lf 129207851638955) (lf 139648446742556)) (node (node (lf 10537312397) (lf 104465953177608) (lf 10537312397) (lf 10537312397)) (lf 5436432397) (lf 2056439) (lf 125359358771296)) (node (node (lf 95669055742114) (lf 7453223277486374420500) (lf 95669055742114) (lf 95669055742114)) (lf 136354476007636) (lf 140204310257855) (lf 126458870415456)) (node (node (lf 1466419) (lf 118759605092378) (lf 1466419) (lf 1466419)) (lf 193520556802128) (lf 3490121) (lf 1130512367516958732))) (node (node (node (lf 12013707411) (lf 134703731900490) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 118760813297738) (lf 13624729795) (lf 13624729795)) (lf 1941733) (lf 8043645193033766928412)) (node (node (lf 15101075601) (lf 122060286967816) (lf 15101075601) (lf 15101075601)) (lf 7449731143) (lf 8121147495) (lf 119858310889516)) (node (node (lf 130303739125901) (lf 7453340371076686266388) (lf 130303739125901) (lf 130303739125901)) (lf 122610379350219) (lf 3162383) (lf 9371927890719907987540)) (node (node (lf 105015777091763) (lf 7453340379872779288612) (lf 105015777091763) (lf 105015777091763)) (lf 15369789603) (lf 3277151) (lf 1130525562193559572))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130500273559961622) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 105015642841255) (lf 7453250308979743342630) (lf 105015642841255) (lf 105015642841255)) (lf 8634112179769926238370) (lf 3514795)) (node (node (lf 12013756563) (lf 1130512370872401982) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 122060287705182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438324303) (lf 8412670146501176623132)) (node (node (lf 15033958544) (lf 6124985642184786214924) (lf 15033958544) (lf 15033958544)) (lf 16040730831) (lf 974951) (lf 139649520484396)) (node (node (lf 130304007577741) (lf 972888580119150612) (lf 130304007577741) (lf 130304007577741)) (lf 9224371956933029675210) (lf 3326223) (lf 9150621005030519259220))) (node (node (node (lf 13221601413) (lf 1130512368456482842) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 972888581327110182) (lf 136352328261814) (lf 136352328261814)) (lf 16040911075) (lf 3375481)) (node (node (lf 12215050386) (lf 1130534361910591562) (lf 12215050386) (lf 12215050386)) (node (lf 843847) (lf 999917877820375110) (lf 843847) (lf 843847)) (lf 140203773485231) (lf 126455380754476)) (node (node (lf 8338730055520019054755) (lf 7453223273088327909388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 696403) (lf 16712130745) (lf 136351656640566)) (node (node (lf 7449468971) (lf 855785094336987158) (lf 7449468971) (lf 7449468971)) (lf 15101305051) (lf 3244331) (lf 9372063010803357253738))) (node (node (node (lf 253969) (lf 134702523793446) (lf 253969) (lf 253969)) (node (lf 140200686117039) (lf 8191264189316566958122) (lf 140200686117039) (lf 140200686117039)) (lf 1925227) (lf 3359103)) (node (node (lf 14631002258) (lf 101166075904008) (lf 14631002258) (lf 14631002258)) (lf 129206509461699) (lf 974899) (lf 2031736)) (node (node (lf 126455515504802) (lf 7453340366678639755276) (lf 126455515504802) (lf 126455515504802)) (lf 121510599237829) (lf 1941693) (lf 125358553464916)) (node (node (lf 1369121227842879504) (lf 972891878788300822) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 140202833862875) (lf 3244351) (lf 16846094344))) (node (node (node (lf 1187981) (lf 1130517867088445482) (lf 1187981) (lf 1187981)) (node (lf 106115557171377) (lf 891820490707484740) (lf 106115557171377) (lf 106115557171377)) (lf 9224444022773874507946) (lf 8486322014807327686684)) (node (node (lf 103914386137229) (lf 14497021960) (lf 103914386137229) (lf 103914386137229)) (lf 12249124504285802479684) (lf 2056403) (lf 126459138850916)) (node (node (lf 26941055131685) (lf 972870987932844052) (lf 26941055131685) (lf 26941055131685)) (lf 136354476007636) (lf 1148555359906676926) (lf 139653278580836)) (node (node (lf 20669939748) (lf 8191264180520473935898) (lf 20669939748) (lf 20669939748)) (lf 15101321425) (lf 3457357) (lf 1130485979774369812)))) (node (node (node (node (lf 1335443) (lf 1103492969447112726) (lf 1335443) (lf 1335443)) (node (lf 135801968320663) (lf 882806693175001126) (lf 135801968320663) (lf 135801968320663)) (lf 1603340847750348836) (lf 3506533)) (node (node (lf 5704491029) (lf 1130525565012131902) (lf 5704491029) (lf 5704491029)) (node (lf 6778691653) (lf 972885284402790462) (lf 6778691653) (lf 6778691653)) (lf 13503584176538449985582) (lf 9371900838335818137628)) (node (node (lf 2886000675) (lf 7010429357724455305228) (lf 2886000675) (lf 2886000675)) (lf 14966972615) (lf 16712130791) (lf 9371954890327439704108)) (node (node (lf 8707709976289488486564) (lf 999917874464931860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9224371956382669815962) (lf 3244315) (lf 9150593986731289870426))) (node (node (node (lf 882795696851353733) (lf 1130525562596212762) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12684992669) (lf 8191291208715307974694) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 3473785)) (node (node (lf 1543675913) (lf 1130534363252768862) (lf 1543675913) (lf 1543675913)) (lf 15436669122) (lf 1958125) (lf 116560447045686)) (node (node (lf 125905692565667) (lf 828755799320117260) (lf 125905692565667) (lf 125905692565667)) (lf 14295916739) (lf 1040507) (lf 8634058111277509328950)) (node (node (lf 11879702699) (lf 118759605059606) (lf 11879702699) (lf 11879702699)) (lf 15101304989) (lf 3178801) (lf 137999044263944))) (node (node (node (lf 1216014783430770704) (lf 1130512369261789222) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 139650863194286) (lf 118759605272624) (lf 139650863194286) (lf 139650863194286)) (lf 61030076604459) (lf 94568469331996)) (node (node (lf 1279072873654419468) (lf 909818389160312840) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 128656686538946) (lf 811059) (lf 125358553464916)) (node (node (lf 1400875) (lf 972888579582279692) (lf 1400875) (lf 1400875)) (lf 9002984002601856041108) (lf 69826975227967) (lf 139652204838996)) (node (node (lf 11879702701) (lf 7453250302382673575962) (lf 11879702701) (lf 11879702701)) (lf 139653010940122) (lf 3408193) (lf 1130484879725854732))) (node (node (node (lf 1712273) (lf 1130512369932877872) (lf 1712273) (lf 1712273)) (node (lf 869299194305118384) (lf 999906881764573252) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315742765) (lf 123155772080156)) (node (node (lf 6375596059) (lf 118760409694216) (lf 6375596059) (lf 6375596059)) (lf 5436465223) (lf 1728691) (lf 139653412798566)) (node (node (lf 26941055082509) (lf 855785094202769428) (lf 26941055082509) (lf 26941055082509)) (lf 51133398212635) (lf 3252619) (lf 136355146301546)) (node (node (lf 1499191) (lf 7453250307880231714852) (lf 1499191) (lf 1499191)) (lf 1013431976714764496) (lf 3490133) (lf 138001058529300)))) (node (node (node (node (lf 1089541) (lf 1130525562327777302) (lf 1089541) (lf 1089541)) (node (lf 9076626847213796245654) (lf 118759605190694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676901) (lf 3260783)) (node (node (lf 117108525670533) (lf 1130534361507938372) (lf 117108525670533) (lf 117108525670533)) (node (lf 125358554259650) (lf 8191264200311683235902) (lf 125358554259650) (lf 125358554259650)) (lf 17114718443) (lf 8634103132980131954716)) (node (node (lf 11476967587) (lf 7674512144379207122956) (lf 11476967587) (lf 11476967587)) (lf 1712209) (lf 16577781943) (lf 9371999926323713490988)) (node (node (lf 8707709976289488437388) (lf 972867689532129302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 761947) (lf 3195173) (lf 9372063002007264231514))) (node (node (node (lf 9887652997286160605188) (lf 101166076616740) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 69823350956079) (lf 909828291207708714) (lf 69823350956079) (lf 69823350956079)) (lf 131407143526599) (lf 3219847)) (node (node (lf 1270031589472165906) (lf 118756651139080) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4765294601) (lf 16040730801) (lf 139650191573046)) (node (node (lf 1026915284114751620) (lf 7453277316283856453644) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 981901281160872082) (lf 2056427) (lf 119859653066816)) (node (node (lf 11745452199) (lf 7453340372176197894166) (lf 11745452199) (lf 11745452199)) (lf 6510338139) (lf 3391797) (lf 138000520839176))) (node (node (node (lf 13825851536) (lf 138003206160422) (lf 13825851536) (lf 13825851536)) (node (lf 21475369022) (lf 972886382974910512) (lf 21475369022) (lf 21475369022)) (lf 131407411962059) (lf 119857237147676)) (node (node (lf 14832345243) (lf 101166881308680) (lf 14832345243) (lf 14832345243)) (lf 5436432453) (lf 2007267) (lf 139652204838996)) (node (node (lf 1342130966160039970) (lf 7453160227091591118868) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 1540295950055653446) (lf 14093884496544902398014) (lf 136354072559706)) (node (node (lf 11879686289) (lf 891813891624452122) (lf 11879686289) (lf 11879686289)) (lf 1843297) (lf 3408201) (lf 1130496974353940492))) (node (node (node (lf 1812127763) (lf 1130534360165761072) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 999907981276201030) (lf 13624713411) (lf 13624713411)) (lf 1941739) (lf 136349911810076)) (node (node (lf 12953297041) (lf 118760812396552) (lf 12953297041) (lf 12953297041)) (lf 6375989323) (lf 2007253) (lf 8633895976193365557292)) (node (node (lf 97318390292621) (lf 936849887495585812) (lf 97318390292621) (lf 97318390292621)) (lf 50033349713947) (lf 3178765) (lf 8265123246295321624660)) (node (node (lf 65425170161703) (lf 882806693040783396) (lf 65425170161703) (lf 65425170161703)) (lf 7181492323) (lf 3424599) (lf 1130514567077117972)))) (node (node (node (node (lf 1409392645) (lf 1130500273828397082) (lf 1409392645) (lf 1409392645)) (node (lf 12886417590) (lf 7453367402570055188518) (lf 12886417590) (lf 12886417590)) (lf 61029808365607) (lf 3482023)) (node (node (lf 116558232961156) (lf 1130534361642156102) (lf 116558232961156) (lf 116558232961156)) (node (lf 125358554259588) (lf 972891881875308612) (lf 125358554259588) (lf 125358554259588)) (lf 17114718415) (lf 116559775957036)) (node (node (lf 12013854883) (lf 7453160222693544607756) (lf 12013854883) (lf 12013854883)) (lf 15101206735) (lf 25233924214) (lf 123157516910646)) (node (node (lf 4228259887) (lf 972870988067061782) (lf 4228259887) (lf 4228259887)) (lf 6510321693) (lf 3309863) (lf 9372063005305799114848))) (node (node (node (lf 85771571798148) (lf 1130525563267301412) (lf 85771571798148) (lf 85771571798148)) (node (lf 96114251527134608588390430) (lf 7453376411968333201450) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16711999717) (lf 3441021)) (node (node (lf 120407060603027) (lf 909809593067159560) (lf 120407060603027) (lf 120407060603027)) (lf 1663051) (lf 130857723101360) (lf 1835104)) (node (node (lf 1324114368627269666) (lf 891813890684928012) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1531274456545656852) (lf 2056429) (lf 128655746220096)) (node (node (lf 16040452263) (lf 7674755344256643710998) (lf 16040452263) (lf 16040452263)) (lf 6376087631) (lf 3522869) (lf 138001997414408))) (node (node (node (lf 5435957261) (lf 138001058709546) (lf 5435957261) (lf 5435957261)) (node (lf 12953575613) (lf 891817192172601406) (lf 12953575613) (lf 12953575613)) (lf 9224444023324234498250) (lf 7822194192156302082076)) (node (node (lf 12684861589) (lf 107764488110088) (lf 12684861589) (lf 12684861589)) (lf 7315480645) (lf 2023651) (lf 126458870415456)) (node (node (lf 128654538801323) (lf 972867689397911572) (lf 128654538801323) (lf 128654538801323)) (lf 15034163412) (lf 140203773386943) (lf 128657893703776)) (node (node (lf 450611) (lf 7453340374375221149722) (lf 450611) (lf 450611)) (lf 123710025212113) (lf 3195211) (lf 1130514566540247052))) (node (node (node (lf 14161191059) (lf 138002266783818) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 999910180299456586) (lf 14161600707) (lf 14161600707)) (lf 1941677) (lf 8412580074508629049372)) (node (node (lf 12886179984) (lf 130856380121096) (lf 12886179984) (lf 12886179984)) (lf 7449862223) (lf 991351) (lf 123156845821996)) (node (node (lf 103915728511141) (lf 972885281584218132) (lf 103915728511141) (lf 103915728511141)) (lf 122610379350171) (lf 3211535) (lf 8634085149367948017748)) (node (node (lf 105015777091751) (lf 972886382169604132) (lf 105015777091751) (lf 105015777091751)) (lf 15772475619) (lf 3318163) (lf 1130534358286712852))))) (node (node (node (node (node (lf 1204357) (lf 138001058545686) (lf 1204357) (lf 1204357)) (node (lf 100617327796375) (lf 828759099599880230) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3391845)) (node (node (lf 14161240211) (lf 1103492972131467326) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 130856380727406) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 8486457122796149047324)) (node (node (lf 1335331) (lf 6272559594774731063308) (lf 1335331) (lf 1335331)) (lf 13893198023) (lf 7986798647) (lf 8634031084182186917932)) (node (node (lf 103915460010125) (lf 8191264177221939052564) (lf 103915460010125) (lf 103915460010125)) (lf 9224371956933029675162) (lf 3408153) (lf 9150639019429028773972))) (node (node (node (lf 11074183301) (lf 1103492969715548186) (lf 11074183301) (lf 11074183301)) (node (lf 16644571321) (lf 8191264187117543702566) (lf 16644571321) (lf 16644571321)) (lf 15504007367) (lf 3408249)) (node (node (lf 1237138) (lf 1130525566220091472) (lf 1237138) (lf 1237138)) (node (lf 56630151012419) (lf 1071975471858434118) (lf 56630151012419) (lf 56630151012419)) (lf 140203773452495) (lf 136350985551916)) (node (node (lf 1351717) (lf 972867688861040652) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 16711884985) (lf 139650191573046)) (node (node (lf 4228243495) (lf 891813891356016662) (lf 4228243495) (lf 4228243495)) (lf 14832853205) (lf 3260715) (lf 137998104625160))) (node (node (node (lf 647185) (lf 138001058676774) (lf 647185) (lf 647185)) (node (lf 140200551833775) (lf 8781559999676346351658) (lf 140200551833775) (lf 140200551833775)) (lf 61030211084331) (lf 3383707)) (node (node (lf 1286173) (lf 909817289648668680) (lf 1286173) (lf 1286173)) (lf 129207314800843) (lf 1007715) (lf 2080894)) (node (node (lf 126456052375714) (lf 972885281047347212) (lf 126456052375714) (lf 126456052375714)) (lf 119311307415701) (lf 1810621) (lf 126458065109076)) (node (node (lf 11215908654132681342992) (lf 999917874599149590) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140202833862863) (lf 3277119) (lf 138003608223752))) (node (node (node (lf 11879456909) (lf 1130525563669954602) (lf 11879456909) (lf 11879456909)) (node (lf 12953559225) (lf 909834889216999492) (lf 12953559225) (lf 12953559225)) (lf 1941613) (lf 105563585773596)) (node (node (lf 8117414155484147122316) (lf 122058139484168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12249124504285802430476) (lf 2056371) (lf 128658162139236)) (node (node (lf 26941055131661) (lf 828759098391920660) (lf 26941055131661) (lf 26941055131661)) (lf 1794139) (lf 3187075) (lf 128658296356966)) (node (node (lf 20669939732) (lf 828753601907441700) (lf 20669939732) (lf 20669939732)) (lf 15101305049) (lf 3490125) (lf 1130494775867523092)))) (node (node (node (node (lf 1597587) (lf 1130514567211335702) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 891813892429758502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789637) (lf 3457383)) (node (node (lf 696341) (lf 1130534361105285182) (lf 696341) (lf 696341)) (node (lf 6778691653) (lf 972886383914434622) (lf 6778691653) (lf 6778691653)) (lf 13503584176538181550126) (lf 8412697168098940895260)) (node (node (lf 3422904355) (lf 7231790286609372577804) (lf 3422904355) (lf 3422904355)) (lf 16040714439) (lf 16712130743) (lf 8634103141776224976940)) (node (node (lf 8707655931444491223180) (lf 7453178242589612261398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1810525) (lf 3277083) (lf 9371954915616207143002))) (node (node (node (lf 139273) (lf 1130534358689366042) (lf 139273) (lf 139273)) (node (lf 105565801250972) (lf 828759099868315690) (lf 105565801250972) (lf 105565801250972)) (lf 16040911015) (lf 3506553)) (node (node (lf 18790662164) (lf 666609712007053320) (lf 18790662164) (lf 18790662164)) (lf 15436726471) (lf 16040960177) (lf 119858981978166)) (node (node (lf 125905692565637) (lf 7453250294686092181516) (lf 125905692565637) (lf 125905692565637)) (lf 14295916691) (lf 1007723) (lf 9371954895824997842998)) (node (node (lf 11879702695) (lf 999900282413105174) (lf 11879702695) (lf 11879702695)) (lf 14832803997) (lf 3211569) (lf 137999715434504))) (node (node (node (lf 1433745) (lf 1103492970520854566) (lf 1433745) (lf 1433745)) (node (lf 139650796011694) (lf 7453340386469849055280) (lf 139650796011694) (lf 139650796011694)) (lf 58830516477995) (lf 100066027552796)) (node (node (lf 10537361557) (lf 118758396182536) (lf 10537361557) (lf 10537361557)) (lf 128657491869899) (lf 679987) (lf 126458065109076)) (node (node (lf 1342097980676988962) (lf 8191264172823892541452) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9003002017000365523092) (lf 69826438225983) (lf 123159932829786)) (node (node (lf 12953460911) (lf 7453277323980437848090) (lf 12953460911) (lf 12953460911)) (lf 1144037465621479630) (lf 3440961) (lf 1130488178260787212))) (node (node (node (lf 14027202705) (lf 1130514568956166192) (lf 14027202705) (lf 14027202705)) (node (lf 1597507) (lf 909835988728627270) (lf 1597507) (lf 1597507)) (lf 893029) (lf 125354795368476)) (node (node (lf 4228112407) (lf 936857579513495560) (lf 4228112407) (lf 4228112407)) (lf 6376005711) (lf 9224480056518695862450) (lf 136355146301546)) (node (node (lf 59926672416805) (lf 882806691967041556) (lf 59926672416805) (lf 59926672416805)) (lf 52232909905995) (lf 3318163) (lf 139653681234026)) (node (node (lf 34638307680295) (lf 972870989006585892) (lf 34638307680295) (lf 34638307680295)) (lf 1859683) (lf 3539285) (lf 1130507970007253012)))) (node (node (node (node (lf 872488965) (lf 1130534358420930582) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651826838) (lf 1071957877524906022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369543845) (lf 3285391)) (node (node (lf 85771907383428) (lf 1130514570432561222) (lf 85771907383428) (lf 85771907383428)) (node (lf 116561454579844) (lf 972891881472655422) (lf 116561454579844) (lf 116561454579844)) (lf 16040943823) (lf 9371972895929856196636)) (node (node (lf 12013838499) (lf 972858892767887372) (lf 12013838499) (lf 12013838499)) (lf 663631) (lf 1144050661371723958) (lf 9372062976718496792620)) (node (node (lf 1433647) (lf 828753600967917590) (lf 1433647) (lf 1433647)) (lf 6241869853) (lf 3162407) (lf 8634103170363527299168))) (node (node (node (lf 95118293082253) (lf 138001058660388) (lf 95118293082253) (lf 95118293082253)) (node (lf 69823350956063) (lf 118759605223466) (lf 69823350956063) (lf 69823350956063)) (lf 135805726941383) (lf 3375485)) (node (node (lf 10404368998033204142098) (lf 101165002031112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 5436399625) (lf 1941713) (lf 1572928)) (node (node (lf 125355399856260) (lf 972874285930905612) (lf 125355399856260) (lf 125355399856260)) (lf 1531274456545771588) (lf 2056411) (lf 123158187999296)) (node (node (lf 12819226795) (lf 972881983183503382) (lf 12819226795) (lf 12819226795)) (lf 69825498701915) (lf 3424565) (lf 16845832200))) (node (node (node (lf 1187857) (lf 1130525563401519142) (lf 1187857) (lf 1187857)) (node (lf 21475369008) (lf 972888581998198832) (lf 21475369008) (lf 21475369008)) (lf 131407411962027) (lf 123155772080156)) (node (node (lf 103914386186389) (lf 909823886718533640) (lf 103914386186389) (lf 103914386186389)) (lf 6241787979) (lf 2007251) (lf 128657491050586)) (node (node (lf 129204361732267) (lf 7453178241490100633620) (lf 129204361732267) (lf 129204361732267)) (lf 1540295950055653398) (lf 140204310388959) (lf 139652607492186)) (node (node (lf 12953460881) (lf 909828290133966874) (lf 12953460881) (lf 12953460881)) (lf 1585320401457348688) (lf 3424585) (lf 1130500272888872972))) (node (node (node (lf 10134659219) (lf 108864000188486) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 1071965575314260038) (lf 14161584323) (lf 14161584323)) (lf 15906726117) (lf 139648446742556)) (node (node (lf 15100780689) (lf 999910174259494920) (lf 15100780689) (lf 15100780689)) (lf 7449731147) (lf 2023543) (lf 105564659515436)) (node (node (lf 103915460059301) (lf 118759605043220) (lf 103915460059301) (lf 103915460059301)) (lf 104576584825608357357961290) (lf 3195149) (lf 8634058127770183745620)) (node (node (lf 65425170161687) (lf 909828290805055524) (lf 65425170161687) (lf 65425170161687)) (lf 15772459235) (lf 3391835) (lf 1130517865612050452)))) (node (node (node (node (lf 2483134469) (lf 138001058578458) (lf 2483134469) (lf 2483134469)) (node (lf 136352328261814) (lf 7453376409769309945894) (lf 136352328261814) (lf 136352328261814)) (lf 65428391780391) (lf 3359091)) (node (node (lf 116558702747780) (lf 1103496271471706186) (lf 116558702747780) (lf 116558702747780)) (node (lf 1630279) (lf 999917877686157380) (lf 1630279) (lf 1630279)) (lf 17114718383) (lf 119858310889516)) (node (node (lf 15235080355) (lf 972859992279531532) (lf 15235080355) (lf 15235080355)) (lf 15101206673) (lf 25233924214) (lf 125356540198966)) (node (node (lf 7449485359) (lf 828759098526138390) (lf 7449485359) (lf 7449485359)) (lf 761941) (lf 3326247) (lf 9371981942711529554020))) (node (node (node (lf 94567664820356) (lf 1130534359360454692) (lf 94567664820356) (lf 94567664820356)) (node (lf 11732696719070564040734) (lf 972886382572257322) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 2040039) (lf 3473789)) (node (node (lf 10470252690) (lf 118757322309640) (lf 10470252690) (lf 10470252690)) (lf 6107521091) (lf 1007735) (lf 1867876)) (node (node (lf 1324114369164197927) (lf 909828289194442764) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 119311307530437) (lf 2056381) (lf 136352327729216)) (node (node (lf 16040583343) (lf 972888580253368342) (lf 16040583343) (lf 16040583343)) (lf 8523604059) (lf 3359031) (lf 134703730999304))) (node (node (node (lf 3288473609) (lf 1130507971483648042) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 909831590682116158) (lf 106115691389105) (lf 106115691389105)) (lf 9224444023324234498218) (lf 8043555121041219354652)) (node (node (lf 14832345237) (lf 108863999754248) (lf 14832345237) (lf 14832345237)) (lf 5033730061) (lf 2023635) (lf 128657893703776)) (node (node (lf 128654404575394) (lf 828753600833699860) (lf 128654404575394) (lf 128654404575394)) (lf 136354476007636) (lf 1148555360443678942) (lf 136354475212896)) (node (node (lf 12282388643) (lf 972886381498515482) (lf 12282388643) (lf 12282388643)) (lf 15101321437) (lf 3260747) (lf 1130517865075179532))) (node (node (node (lf 10403111059) (lf 138002669437008) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 118761215950928) (lf 15235342531) (lf 15235342531)) (lf 15906676909) (lf 8633941003393546321948)) (node (node (lf 15033663632) (lf 5534689831825006821388) (lf 15033663632) (lf 15033663632)) (lf 14027448523) (lf 8121147447) (lf 126455380754476)) (node (node (lf 97318390243469) (lf 7453376399873705295892) (lf 97318390243469) (lf 97318390243469)) (lf 122610245066955) (lf 3244303) (lf 9150593983432754987092)) (node (node (lf 105015777091735) (lf 972891879727824932) (lf 105015777091735) (lf 105015777091735)) (lf 15504007331) (lf 3408225) (lf 1130488178931875862))))) (node (node (node (node (node (lf 1335429) (lf 1130507970141470742) (lf 1335429) (lf 1335429)) (node (lf 105015642742935) (lf 7453277330577507614758) (lf 105015642742935) (lf 105015642742935)) (lf 1603340847750594628) (lf 3424613)) (node (node (lf 1220629) (lf 1130514569895690302) (lf 1220629) (lf 1220629)) (node (lf 696389) (lf 1071978769453793374) (lf 696389) (lf 696389)) (lf 69826438291503) (lf 8634031075386093895708)) (node (node (lf 2617548835) (lf 6493920523659648335884) (lf 2617548835) (lf 2617548835)) (lf 14966972619) (lf 974903) (lf 8634058105779951190060)) (node (node (lf 130303739076749) (lf 8781559987581718446100) (lf 130303739076749) (lf 130303739076749)) (lf 9224371956933029609626) (lf 3162395) (lf 9371999948313946046548))) (node (node (node (lf 13221666949) (lf 1130514567479771162) (lf 13221666949) (lf 13221666949)) (node (lf 12953559213) (lf 8781559997477323096102) (lf 12953559213) (lf 12953559213)) (lf 15504007335) (lf 3424633)) (node (node (lf 12215050386) (lf 1130534362313244752) (lf 12215050386) (lf 12215050386)) (node (lf 13826056386) (lf 972891882277961802) (lf 13826056386) (lf 13826056386)) (lf 140203773452463) (lf 139649520484396)) (node (node (lf 6778363941) (lf 828753600296828940) (lf 6778363941) (lf 6778363941)) (lf 745555) (lf 1121531563521802424) (lf 8265096208204882935862)) (node (node (lf 7449468967) (lf 909828289865531414) (lf 7449468967) (lf 7449468967)) (lf 14832853149) (lf 3309867) (lf 137998641561608))) (node (node (node (lf 385055) (lf 1130507971215212582) (lf 385055) (lf 385055)) (node (lf 105565935550638) (lf 909828291610361904) (lf 105565935550638) (lf 105565935550638)) (lf 59930564976683) (lf 3408255)) (node (node (lf 15944730714125) (lf 118758261948424) (lf 15944730714125) (lf 15944730714125)) (lf 129207314768067) (lf 1007699) (lf 119860995244116)) (node (node (lf 126456052433063) (lf 972886380558991372) (lf 126456052433063) (lf 126456052433063)) (lf 9003002018649834406084) (lf 1126034063100707004) (lf 128657088397396)) (node (node (lf 1369129474381430800) (lf 7453223280784909303834) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 140202699612367) (lf 3309887) (lf 138004682096648))) (node (node (node (lf 14026940557) (lf 1130534359763107882) (lf 14026940557) (lf 14026940557)) (node (lf 12953559217) (lf 936856486981271620) (lf 12953559217) (lf 12953559217)) (lf 7315742821) (lf 116558702215196)) (node (node (lf 2080595991) (lf 909831583300042760) (lf 2080595991) (lf 2080595991)) (lf 1695823) (lf 1859795) (lf 139653278580836)) (node (node (lf 59926672416811) (lf 7453277320681902964756) (lf 59926672416811) (lf 59926672416811)) (lf 52233044189259) (lf 3195139) (lf 136354877866086)) (node (node (lf 169328146415636) (lf 7453232293481722200100) (lf 169328146415636) (lf 169328146415636)) (lf 15101305041) (lf 3391829) (lf 1130496974890811412)))) (node (node (node (node (lf 1597603) (lf 1130517865746268182) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925158) (lf 909828290939273254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789605) (lf 3391851)) (node (node (lf 5704491029) (lf 134704671522884) (lf 5704491029) (lf 5704491029)) (node (lf 125908377182403) (lf 7674755366246876266558) (lf 125908377182403) (lf 125908377182403)) (lf 110621361574202983892762670) (lf 8634058096983858167836)) (node (node (lf 6644129827) (lf 7305577262904345001996) (lf 6644129827) (lf 6644129827)) (lf 16040845519) (lf 17114783975) (lf 9371981911925203976236)) (node (node (lf 8707709976289488486540) (lf 828752501456273430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321755) (lf 3293467) (lf 9371981937213971415130))) (node (node (node (lf 1155085) (lf 1130494776941264932) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 7453277332776530870314) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3539321)) (node (node (lf 1269787) (lf 101164465094664) (lf 1269787) (lf 1269787)) (lf 126457663250626) (lf 1958097) (lf 123157516910646)) (node (node (lf 94569074278532) (lf 972870987395973132) (lf 94569074278532) (lf 94569074278532)) (lf 14698569923) (lf 1007707) (lf 9371981917422762115126)) (node (node (lf 12819243183) (lf 1071957876451164182) (lf 12819243183) (lf 12819243183)) (lf 1008927827197329564) (lf 3309873) (lf 137999849668616))) (node (node (node (lf 1695889) (lf 1130514568285077542) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 972881984928333872) (lf 1581121) (lf 1581121)) (lf 109412288176133265261609034) (lf 1277980)) (node (node (lf 10537361549) (lf 909820588183601160) (lf 10537361549) (lf 10537361549)) (lf 128657491845314) (lf 13651140118577370775602) (lf 128657088397396)) (node (node (lf 10994736874783114616866) (lf 8781559983183671934988) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9003002018649834291348) (lf 14093884496544902529118) (lf 125358956118106)) (node (node (lf 106114751766673) (lf 972874286870429722) (lf 106114751766673) (lf 106114751766673)) (lf 139653010940110) (lf 3522881) (lf 1130493675819008012))) (node (node (node (lf 1204243) (lf 1130517867491098672) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 936857586492899398) (lf 5033746499) (lf 5033746499)) (lf 7315693613) (lf 126454307012636)) (node (node (lf 6375596055) (lf 118760543928328) (lf 6375596055) (lf 6375596055)) (lf 7449747535) (lf 2040053) (lf 139654620758136)) (node (node (lf 97318390292645) (lf 891813891221798932) (lf 97318390292645) (lf 97318390292645)) (lf 52232909905947) (lf 3449251) (lf 139654620758136)) (node (node (lf 34638307680279) (lf 828759099465662500) (lf 34638307680279) (lf 34638307680279)) (lf 6913040483) (lf 3359063) (lf 1130512368053829652)))) (node (node (node (node (lf 1409359877) (lf 1130494776270176282) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 7453340380972290916390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003074083391570215076) (lf 3309935)) (node (node (lf 954848892909928580) (lf 1130517868967493702) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125357547602052) (lf 972886384317087812) (lf 125357547602052) (lf 125357547602052)) (lf 16040943791) (lf 9371999917527620468764)) (node (node (lf 15235063971) (lf 8191020978444014092300) (lf 15235063971) (lf 15235063971)) (lf 794705) (lf 2039929) (lf 116560447045686)) (node (node (lf 3288719403) (lf 7453232285785140805654) (lf 3288719403) (lf 3288719403)) (lf 6510321749) (lf 3211559) (lf 9150621011627589025888))) (node (node (node (lf 95118293049477) (lf 1130512369127571492) (lf 95118293049477) (lf 95118293049477)) (node (lf 11732417495893667069982) (lf 7453340383171314171946) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 1270064574955225115) (lf 909808493555515400) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 5436383241) (lf 1941681) (lf 1736788)) (node (node (lf 125355869642884) (lf 855785093665898508) (lf 125355869642884) (lf 125355869642884)) (lf 1531274456545771540) (lf 893021) (lf 125357211287616)) (node (node (lf 16040452267) (lf 972885281718435862) (lf 16040452267) (lf 16040452267)) (lf 8523620447) (lf 3473717) (lf 138001460477960))) (node (node (node (lf 1140957193) (lf 1130534359494672422) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421881) (lf 972891880533131312) (lf 106115691421881) (lf 106115691421881)) (lf 131407411765419) (lf 136349911810076)) (node (node (lf 103914386186381) (lf 118759067353096) (lf 103914386186381) (lf 103914386186381)) (lf 7315529803) (lf 2007219) (lf 136354072559706)) (node (node (lf 129204227498147) (lf 828752501322055700) (lf 129204227498147) (lf 129204227498147)) (lf 136904298930389) (lf 140204310388927) (lf 125359358771296)) (node (node (lf 864788446912544912) (lf 936849887898239002) (lf 864788446912544912) (lf 864788446912544912)) (lf 193520556818524) (lf 3457353) (lf 138001058463756))) (node (node (node (lf 10403094675) (lf 138001998348358) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 936859785516154954) (lf 15235326147) (lf 15235326147)) (lf 15906726061) (lf 7822284264148849655836)) (node (node (lf 15101075613) (lf 118761215098888) (lf 15101075613) (lf 15101075613)) (lf 6375989319) (lf 8523817079) (lf 116559775957036)) (node (node (lf 95119232770189) (lf 999900282278887444) (lf 95119232770189) (lf 95119232770189)) (lf 104576584825608357357961242) (lf 3293453) (lf 9150566961834990714964)) (node (node (lf 11437512784544503578646) (lf 118759605174308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789635) (lf 3440987) (lf 118757188919316)))) (node (node (node (node (lf 10000375941) (lf 1130507970409906202) (lf 10000375941) (lf 10000375941)) (node (lf 136352328261814) (lf 972886382303821862) (lf 136352328261814) (lf 136352328261814)) (lf 61029808136231) (lf 3506547)) (node (node (lf 253975) (lf 1130517869235929162) (lf 253975) (lf 253975)) (node (lf 5302181955) (lf 1071975471724216388) (lf 5302181955) (lf 5302181955)) (lf 140203773485287) (lf 123156845821996)) (node (node (lf 12013887651) (lf 7453178237092054122508) (lf 12013887651) (lf 12013887651)) (lf 123159329751184) (lf 3080313) (lf 126456051843126)) (node (node (lf 3154468903) (lf 7453277321781414592534) (lf 3154468903) (lf 3154468903)) (lf 6241820701) (lf 3162411) (lf 9371999957110039068772))) (node (node (node (lf 94568470151309) (lf 1130496976098770982) (lf 94568470151309) (lf 94568470151309)) (node (lf 106115691372719) (lf 7674755355251759988778) (lf 106115691372719) (lf 106115691372719)) (lf 2040037) (lf 3506557)) (node (node (lf 14631010459) (lf 101165404733448) (lf 14631010459) (lf 14631010459)) (lf 7181393995) (lf 974947) (lf 1884262)) (node (node (lf 10847144912193109418018) (lf 936849886958714892) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 119311307530389) (lf 2007229) (lf 119860995244116)) (node (node (lf 1450033) (lf 8191264178321450680342) (lf 1450033) (lf 1450033)) (lf 8523603999) (lf 3162431) (lf 138002265882632))) (node (node (node (lf 5435957257) (lf 1130512369530224682) (lf 5435957257) (lf 5435957257)) (node (lf 12953575609) (lf 936853188446388286) (lf 12953575609) (lf 12953575609)) (lf 9224444023324234301610) (lf 100066027552796)) (node (node (lf 12684861581) (lf 111063023042568) (lf 12684861581) (lf 12684861581)) (lf 5436383245) (lf 2023603) (lf 136354475212896)) (node (node (lf 128654538793122) (lf 7453232284685629177876) (lf 128654538793122) (lf 128654538793122)) (lf 16644776148) (lf 1148555360443678910) (lf 139653010145376)) (node (node (lf 12282388627) (lf 7674755346455666966554) (lf 12282388627) (lf 12282388627)) (lf 123710025179345) (lf 3342667) (lf 1130525561656688652))) (node (node (node (lf 12013723795) (lf 138004682702958) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 999913478834339920) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 8043735265026314502172)) (node (node (lf 15033958556) (lf 5682263784414951669772) (lf 15033958556) (lf 15033958556)) (lf 14027448519) (lf 8523800679) (lf 128654404042796)) (node (node (lf 130304007577765) (lf 972886381095862292) (lf 130304007577765) (lf 130304007577765)) (lf 122610245066907) (lf 3260687) (lf 9371954912317672259668)) (node (node (lf 135802505339063) (lf 999917875538673700) (lf 135802505339063) (lf 135802505339063)) (lf 15772442819) (lf 3440993) (lf 1130494776001740822))))))
set_option maxRecDepth 524288 in
private def p22165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fee03a80a497f314cc0b9815a97ef08dc0598bf58b8e2fce2fd858e97e3044c0974bef8af6012a5adc04b16b602ca5f6c5cd04a92fae299816f02b92fa628b82248fd702ac3f54be78a622f960d7824a97b314cc5ec4be38c2a16925f0c52504492f7e13882a697bb169c2fd857697b72d5c40d45cd8c4e17325ecc1190366057a5ebc089011a1a1a5eac51b17a714e431286390c6d15c62b885ea97a317fc1eb4bcf89ee146a5e6cb57164e2da4005800516c604ba5e5c431028d17d631c85f4979314cc36046278c52189a5e3c5810095201e40f8b41100d20164028ae9968220722f3c6390bcd167e2cf8ae903812f1612e881c97872d0c11881c6978314cc0ae800b164d2c5e0318b3a8c8719143218b16977f20642258826959f2b3c3d54bbd8606014a5ddc86506a2217a5dcc53103fa09325dbc077164d2e9e1688b9785fa12ea5acc04b16b21682418c6310b3d1f4e4188b970fa515ae29a853310c22bcc42f4565833a012c2be856b0b3215e42b285ab174d21fe0da853302b6057c0b0810510fd2e9e2988ba716852ed6085841f027d2ece3108598976320043f380ab0f612ebe02e80590f4920c60b5816510612eb60fe80a8975714d429987bf15e61eea5d4c3e909752e9e0f58249174b093c0e34ba38a6a14c41a883d110a92e86030804a973f01ac5cec3e902052c5658a851a97332e642ba4b9b8b422e665be81c2972f058c3e74b458a62139426c8b45042609325cac84f083e225259ecb3d03852e4e0f58b428c6b133c29c86350c392e4644b8b6111492e3e0108038971b165c5c5c6330b412dd65ba859896c30c2c5b04b8985fa2e025c3c2f505f222525c2c57d00952e0e085813a970314d429982cc96c314d429883d090d306d40af47d795e622622d7c5af16c62d3c5b087d710b520d64118af3104d1f5e434883d0b5e2d845b181b90a62092c12682070fae20140b281a3106a039c02c8165049e068c5c0805305ce2cfa5c0c53b00d612ea41ac24f103a2c9c5a9800500160314097883500b200745bfc033038215d45bec6330b5921a65b0886896e30bf40294b6183722d122d7c1b916c204445b885ae96eb18842be45af8372018c5b08111107a14c4125824d00a6093c1038b6916ea05840a18b7d10d206741738431100a16bc02e8b3e8b5f0b9c3dd85af06020d443e245af833a2ddc59f456d8ada16ba5bec80501ce20725bdcac709752de65bc882b01de1ff25bcc0e701d6204a5bbc06100ba1f025bac11116e700840974b6183722d8441e85310496093412781fb040e018c0298b6916e6216c4028869103a068c07382e7167e01743da4b7390d22dcc41a4b3b81b22cea5b9c16310b52dc60fd814096df18542c64b6d8a621b145b5c4810d7d2d86299811902bd2cce298825d03f60922598c1eb049e2d9a43fc1990a62012c59f857d049e15ac124859903d604e241ecb33107a1f1c5b08b3101f603643fd887f015607f440a4b69819e2d4a5b3c1c115d604e241ec83d16ae2d8a5b2c6330b112d8e29e853b0a66063c0c981b516bd2d8641e853d0a7614cc298804d0496073c031818f03262d7e089815e96bb0c1c1e84b5b8b122d66319857a96af14c40d78b5584c2092a41ec83d10fd2d4e29a80be907b20f45a2c53104be092a41ec531107a2d125a8c075014520f60268b4f10ce1a640d7887302c620f40b287e1004200e40fe881501b21fec05587c6969f14cc5a34b4d8ada166a307c6390c1d2d2e0fe80a29693166c025856d0b012d0629a8b40968f06d40ad4137958e22aa098c131000e04da5a2c25f04912d0e0858138968301f40614b3f83822cf602585ab0c6215e259dc01f00712ce629a853305ee0bcc44d8af311452cde026824c966b04440a04b338a620924598c25f10fd2cbe1a2809a95732ae428c4b2d84e20aaa595c0091653003c0974b278a6a030a592c30b07a12aee27b8aba96470c2c1f54b218a6206f41254b1f8932157a08dc11b023a13b258ec337163717ac28e85718ae218b2585c39916152c661cd83d6962f13dc2a94b158c4a16ce31c85b28adf15bc31385189627189c2b785cd04a12c4618984ba961f143427782190a4d16f632285bc961b11cc2a345b587aa179c31c85fc8aa714ac2a9411783ca14e408b85b496170c5c1ea4b0985462a92583c5310a12157a582c06903ad17be32285ee96032c042764b038c5216d2255c4ab0a8d2c06005800d08052bfe114854695fb06d40ac4afb8a320f542ffc6270c5217fa57cc32306692bde002800d052905d6089817502b12bd603c809495a709e45694af3860a09e41684af180ea0252577c095001604d2576c1c315d71654574c6310b552b9e02783c895cb14c4571c2270a8d2b8602780fc85530aa4217c425085e13b256fc5390c0e045e314863a822b045408b84ec95bb0c141534adb860e0b4256cc30f00a52b5e18083c895ab13bc284852695a70c141644ad187ce151a567c7bf06e21f12566c0fd07ba151a565c27315892b2613882a8958f0f8c18083cc958b0bf416446358c8a18d2561c1b702b52b0608c8158957f146c20486250c0b18e43024abd89ee14ac21b847f1577146c2a88ab98c462ade3228642956b13ec28e4ab389fa1472558c32b065a0042557c119036605221bac38f0a5e0ecc1938374955b0c5c555c2a30571) (ReplayFast.packedGroup 6 0x15cc087853303562fe40ad815f0fbe0584082801503df00cc15e80b18162000a087c10f02ce07bc1b4836f0a6a14cc22285af18520ad45dc8888888b059c08781ef06d20dbc0d6885b088a14cc29a8af3056a2232222c889166621f21b7c0eb06de06b43ed85350a660dbc02882d1001e06b40d08b39009621842bf85810a9a18542fd85c50c2e08f424681eb083205121b7c44500be0dbc6174445834211245c4844490c314ec5888c2e88932ce402585810bf6185c2bf86150b8a22042a6823d03d6123420c814686d307bc43081ef06d2220c02e805f183a2d5c2244883821e059c1b4885d034614cc29a81ef15e62ce4075804b0afa18842cc88a311060ad44498bb985fa0b32441c85d1106212c2b2886a9147059c59c80eb021e0da442e81a3009615f431085990a6614d40f78af310b6228c299853515e614c415a88779106092c12e88769147225c449c1a30a622144444810b083e09340f5813e911b2d5c441436982ce07bc1b4836f8a9a0dba1b4c5330a6a2bcc1b4888784e60b3a440c5330a6a2bcc44d82b5114e216e17e806d00a50dbe29886c4821f043c0f785350a66216c1b78051036a0b446148273056622021b7c85b03de14d4299836e90bb20f4446485b821e14cc29a81ef15e6217442d81ef10c314d4299886090b72eec4008bb910b5043e0f785350a66043c430c05105991f6e02e805f08932e2443744458a7612ea1b4c89b0566224a087c1ef02ce11242228bd9167203ac087804b0b0217ec30b88670a9a123420c85350a660da40a1444980aa017402b805f185a014c17e886f17f21f72222c1670a6614d40f7844506de15340b38b3901d608bc423804b0b0217ec30b8c27107e107c24644458a6a14cc433836f82be0da600782ce83df0dc40b38b3901d6228c3ed8bcb10c207bc44381b9035e302461c41ef86e22f2c43087db032a059c451836906de2ce407585290a6214cc2a6876d088a112460c81ad10da0174025857f0c2a171411e81eb03de308a60cc16706e2228c2a68bcb10c21f6c0ca80eb109e042c60c81eb03e2308e0548c2a983308f42e186210b3204e25e5c167167203ac3ed819506e206ac436805d17b2228c0da88870a9a01445e58419055a2e525e5c04b0b0217ec30b848c8fb72f2c3ed8c429813017462347db82ce0dc445187db10c2068c5e58b3901d63024025805d097221b2604c16706e2228c3ed886103462f2c298857d0c4216646048887049a07ac5a18c35109d30262bf86150b8a0bfc44a88a3034603ac2a6823d18462e060f580a88fb70dc45c0805d00ae21b45fc87da9797059c1b888a3167203ac44f805f17960654025857f0c2a171460c88611812221c0dc81af1873213c2b2886c981314ec60481ad097530261b88c091145306629d81ab09752f2e0b38bcb183130d65ab85ae983314ec029806909752e4e5c9824c97970dc444f805f02ce228c59c80eb0a620c4414e8b8110c2068c025857d0afe188430a85990b8a2f2c614824d03d62d0c42781fb10f52f2e1b888a3034603ac2a6823d03d62f2c604c0eb034630625c0c16706e2228c59c80eb0a6214cc5ec815f109e002c08281a7009615f43108599027207ac051824d185607c444341678a6a14cc61a81668ad70c245c04167895e15ac450836b06e614a4452805f05d230e40ca81b1037606f40db887110aa222c432810b01d2012c2bd857d0c6618842d08599167a054c5a18167089a302261cc56b114a30e42988533095215ac15a842b113130e62b588a5061a0ad444c41c7838e2d0a602cb5710e115ae257856a8fab017402b87d48ad730e40de805106e214d42998c05187206ec0d8819500a20da41b7837101d614d4299856b059a14a444f886d109e017c176810b00962d242bc857b0afa18c431986210b5616842cc81c302a604e423583f3181115ae61c81b706e215aa623cb5710d930e661c8c458606310e0358052987314d42998c3506e214c4299889f187212a415a842b112930e61b8889f061a0ad444a456b987215aa620c1630d3130fe0338192987b14cc0db815f001e14d418482d0987710645a44c3986e214d42998c35186f0ad444f4c3586120b32619c431055930c64558351102930be5c488a69847228c450854d18453076445888906e23072616c86510c60dc45c488608b07160c025454b872a14a4298853308960dcc086c76d02a2054c2a5810c9857204c1b8880c984b043c6124c298a6a14cc441888b15e60dc44434c278ad60dc44324c2590ba068c4464c238a6a14c43aa837118430d444064c0f97922efc41641f588960b02087c1a1181d0436087810d08e218d20f7c1f503de18d25c3cb8711360bc44514c1f8af2012a60ecb89110d306e40c885782162d2241ac5350a660bcc17b8834908f215c0d381a9108d215e42b81a511191f5e3eb88a0983314d429485310a6615343aa823d0eda0dc41b78369089211144278c0983e607b431a4b49969204ea575cc090095071e57581c6981714d42988c0b04621d5260bc5350e65305613883450529304e01280949823007c01d4c0f8352219a606c42d09512ce617d8b3896eb2dd409e4c0b8a6a1c62604c57f180f18542e24c05859a221a601c6310b56071a600c531035e09325ffc5fb0b4d2fae0898bea97ef03a45fb4bfd8226063a5a5c0751695)) (q (ReplayFast.packedGroup 6 0x1f92392c167003214d429988530e4a2bcc1688823001a030a392c8530962059c29a84e509b214c43ed8b410fca085c1e881ab168214c43fd88010fae213c406854d03e21c92400c535018601dc5a08bc908961f9e3f380ab10011fee29a80c300ee2d043fd47db8fb62122429c1670a6a14c41e88167003214d4299885305a200341398b2710b70acc410485389b212c40b38bc909ca0ad44298b410fca085c0d587cd10b6112c433cc211141216e5a08c3090a70064414884900da20ba424c019181d059e5e485350a660144433816717b2216c42488530896225c44a82ff113d216e02884b117b2224c5a0836f053a226442d88919122229244cc4b90621224e00c8bc9105220b442d8bbe82cf0064433836f00a212c429a853302ce22645a080c3001601dc0af8893112f2bcc42d8896913320a417f882286df014400c8bc90a6a14cc180836f060e20a444f80c30896002c0af886282cf219c028801902ce216c41488a5168222461a8880e82cf006444484b1108e014429a853302ce2d04061800b00ee20fe0af88928f9b1364270829d086e219441f889082cf0b9c0288019179214cc4168817177e05b40af87cd020a015c0b34867856a12c402885350a66219c5a080c3001601dc0af889315e61fbe40480ab0fdd224e5e48bb10ff6112c3f9486780322f2429a8533104620b45798bbf104e05b416c87cc9027112c40047fb902a02ac3fd47f3901a02ac3f947e196d21f823fcc81301561fe241fc867083e20fa448c53110ce20fc400854d03e21cba445c019061e0c24445882711422d04610488d9682200429a80c300ee02ac3f3488b857e2f22444c0ed01e2204c5a0882a910706f45de40198032220629a86b890fb031407d48779816305a3ebc5350a661f5a09bc5350a6204da222c2e7187a106c22241c7837a09340f5824b049e071a437c10502ba21ae0b08b3c90c3012c2be86210b3215e431885ab17851e3e2a6841f0f1d217e438835110052176062803a90ab0144299815f02b604140b08b669093212445382ff1135214e43182ff10bd2126181830d112d07d613781f4908314d42988755076e1d322e2c5350a62171241dc3b70ea920e65ba804a906f067c5a145db8c66176a417c1ab00a51f9603480528fbb01a43b247db835614cc0ad87d983a6014a3e8c029052d1d9613480fa8b8b15343aa4449801a0b3a087c4af10b9006608785350a6200641e843698a6a14cc1684019821e14ec180830f097614c40288019021e0c2c43b810f061e0c0429d84bb0a62014400c810f06020ad4444824b04ba21f200cc10f0a6a14c400c805f06d22b1c1d88b9086d3043c00c805700be01743b285c500aa14d429984490f9e0b341b447cf835a014a224c10f060e11221b4c5350a6212c4563889f114e112c1b447658a6a14c4563886e8b8b14d42988ac70fba05b443144498032017c02b805d021e14cc180836f113e21bc3ee816d10c6112c360410d8b4204321b4c29d09c21364299836910a1006629a810f0a622d7408785350a62006417383d0803300640d080e9021e14d4298804b0af618cc2d084490b8a04343e845c58892043c29a85310b8a0f422a5c5310a66152a2e2c30b061e226a224c10f0a6a14c41e88019034203a4025857b0c661684224810d021e0c0461b410d834214a4298853306e60dac225810c8b2b2e5442b454b83763032224c10f056a14d429883d106df0c0418788a68033043c00c85350a622d7200cc10f06de152c08785350a6200645ec85c517b21652058c2b510c5006622481a901d2043c3b280b100321f3a3e8cb2511291f3e08780e90352012c29a85310f9e14d4298853302b6058459285790c6216ac0d481c310d500660d480e9009615f43108599053a00644278b95027a07ac0f880a91019006602585350a6209bc0f780190f9f01441e840198af618cc2b3853302be001c0058105022620bc00c800300e20acc3f28853165e21220f7c5350a6214cc20f83d100a2057c0828b488163012c087853303562fac0b6815b02be058408280b116c222542bd86330ace15e43188573106e1f6400c81ee8163012c2bd86330ace15e431885730f9e00640b3884f0fa209bc05847cf8af618cc2b385790c6215cc41c87cf04de0054058c0b100651d9629a85310b2a1716592885e8b2b14d429882b5158e218a224c10f06de11222a5cb61170d112629a853108922c9444d44498a6a14c415a88a9114e0c041ef83cc888b111444a82e9095e225a222c2f105d612bc44f441d83360694420441b8a6214cc0db842b09510dbe29a8531061e0f420b3c41f1691043e08781670a6614d4579889905660ad44488acb1149059e087816700ba21c402f84b911490da621b82bd883e1d920b6c1ab17f1059e0b3810f115622840b6888b057a21942258bc8857b14c42998bd9036a2d3c42a815f049a092c0b081a7020a07ac12781390b2a18c42d581c1180905b60b3810f11560bd407481a9009615ec31985890b4205b45ec88650896152c0a98001016505b60b3810f11560bd407481a9009615ec31985a110aa05b4432844b0216054a0b6c10f10aa059c45582f501d206a4025836b06e60af443881a9009615f431085990a5214cc59e816102ba04140898b49027220ec20e841b03da05b431a42bd8af618cc2b385790c62) (q (ReplayFast.packedGroup 6 0x11c15e436f85d22e821b6c2bf0df10af620e80e900321ebc3e087b10f660184174810b009615ec31985890b4205340b0816502c61e943d68021162e018c3d3803900e20314059416d80321eaa023c047026f00643db4047808e06ac0b6813703de0064087c10f0f7d07be03682ff00a504de02381ab02da12c400c87bf021e04dc0e3c06d02cf0c04029413789b2138421b80190a6a14c43d787c70f762b3c3c787c4821f00643e082d90f4902c632f82310cc9011e02184b1003214d427084d90a661ebc3df87c708961d445678b61086e0af43dd40438f6200660588b5702ce02c400c8bd90086120c5b48b63008e1a645e687d2808f006405884830b5e010c0dc8b530a62092c12680f300a60c3c103810f100603bc43840438162006429881b9049a081c5ec810f16f207bc4244019816214d4299813700322d04061800d05a201445a24019826e0db40878043008e02c400c85350a6214cc40b881b038e20640da824b049a057c12781eb001e215416841c786da006440d88170a6614d409b8af301622f2427084d9038e20f421b8b6c838f043c0218047016214c40e34137816214d429981370186002c4348535026e030c002800b06da02c45e4844908362da45b18699025e1f4a09bc36d021e010c02380b1003214c42998817103604dc5a781b502be0584125824d020a2cc209bc019021e010c02380b10a6221240e38818821f02c4087836f026e120c2b585ae86df111c0584137821e14d4299813701860034168805106dd04de087836d0a6614d457980b10032205c411881b033204dc41e82f9083e21fc60d4447888e2d5c3ea410f821e11345db80b10a6206e412681fb0fd602c429881b9049a07ec00c880489072d5c058444d8162043c29881b9049a07ec00c881c821f02c427284d9021e111c5a087d517ce300412e8212888f0174058801917b5043e058810f032a111c5a08b44888f02c429881950496006440b8199178a206a087c44701622f24298810f107a120c362410f821e11260588b41037a2d12223cbc906da02c4087836f036a06f420d883d111a112c2b2884e86df2d045a280b0821f0db4058822f0032206c413881706de0bd4174810f10510dbe00c80b10a62012c43f857d1092206431081bd0b322e4a1b6c0b10032139426c8531035e092c126825d15d2084a058c0190162201c40f85350e4907be187854a82cf15ac299853515e6006429d81671046030c0068ba682cf14cc29a81670892030a0b3c01903de14ec5cb40b18a6614d40588af30032059c4118b41018601dc3f74167816214cc29a81671682030c00682d1056a0bf4183889082cf00640b381ef86d209cc42d416780320bf43ed41378a6614d4579801906120da40068273164e2084159882281630db409b8bd9109214d4061807716821fcc1b6813717b2212429a80c300ee00345a080b117922f640b3844b1761059e44d8431055504de058836d02ce006429a8531108e07bc5a0813701da22245928808826f059c1b680b1108e07bc29a80c300ee2d043f9836d108e059c05881ef06de111c17982f505d204dc4534447978214d406180770faa2d04435880301561fa21b7c8010ff507be00c882d1092206c4138823102e0bd40f78b61111107be02e80190a66012c2bc857d0c6218842d5859903de1ff40f8886f027107be02e8533014a002c0ae8161038502c61b681ef17b2212429a80c300ee2d0422387f30a6a14c41e88bc906020dbc05882d908961f82223c8490a6a030c03b8b4117921fcc223844d089630c2226c35110c9111e4098814883721b442c844b10e507be00c81ef1112203c15a836e83df059c1b6884703de14d4061807700162d04298841b07a20db4423816703de2d0429a80c3001601dc20d87ff06da059c42381ef1682139426c82170faa0a745c3844710be21ac5e0444783de2d043ea85350186002c03b841b053a2e1c3f187cd0b2a1fea20dc53300a220fa0f7c29d09b2138421b8b87003214d4298853b105a212440b81ef16f622220f7c41f0032206c02e853103de20ac2a686ea86db1f5c2a587d7101e1f5c29a853107a2059c3eb87ed06da14d4061800d0836212c21582ae8837059c3eb87ed06da2d043ea8535018601dc20d81b7001a10743f387ef055e1fcc0858c3b05e61fe220dc5310a6612a421587ee86db107400c85350a62209c40b83d10032208c20d881902162f24223844d1036017429a85290a62222441588351692012c430857d0c4216645a1850503da1d541b683670c691fb63eb854b0fae1fb45a0880f02ce1f5429a80c300ee1fd40db87e30fe5203e00c85350a620f4444447d596d21f523f1c26f05e210745a0804b0af615f431986210ace166444687e30fff2e8c3ff47e38a6a030c03b806f1682042c00180170fc620360f88b428feb14d4061800b168214c429984a900a6057c20c8055095e0f4420e80191112219c17882b510c6215c42847ed803212bc3edc2b510511f5e29a830d0fae2d0406180770fde014429a87d70186002c3ed87df885a050a3edc5350fae030c03b8b4106061f7c3ed87f28fbf203c05587f48fb70c3c3eb8b4109ca136410b8b53111621dc16c8b6901ee21043ef47d780320c0c1868829056a208a0b3c0190a6a059c40f88070e4b030c03b80ab0fd9059e0b38725035a) (ReplayFast.packedGroup 6 0x164631c85908ba318c460f45cf8ba2173a2ddc5d10b75180630186008bd7180c2f545e58c0617922ecc6030bb1183630d860c8bc7186c2f145d78c36175a304c61b0c11159e32285668b93172430c45fb8bf6185a2fcc6150bf1000e31980028b2718cc2c945398c8214e231dc63f0a7118de31b85388c3f18f429c461d8c7614e2267c61f099d159e30e84ce8007159c00147a581d2068411b478f836a124c0af472d85fe30ca392c531163d1c860128af488bb14cc22e45638a62158a2afc5310abd1576298855c8ac314c42b0434989e60d221c2c535070911862998460870f14d41c343898a6a0e221c1c5350705105e2788416869f13cc1a7434b89e60d2a1a3c4f3068d0d36279834c88bf14cc22f44638a66118a22dc53308b5149e27785268e3303a444446ad80322eaa31ac27915b9188600c87c28bbf00643e045c780321efa2e2c0190f7516fe00c87b88b4f00643d745a180321eb22cfc0190f49166e2cf814e8b33058409740a381460014037857a8b1b0ffc0084587844e062a2bdc06310ba0e2a025c0a9009515a60a785a10b4e18cc2fd85ad0aee0704019824f10f90e2e074838b016508ee5be85a084730f8c56b404b8476012c50b8a4d13b628dc47389b30332042c02e80e701562a444bc806304711126031803a8777058401e423981b22cec1b681611526053c2d086330af616b422481c1151e093c1f480fe809708ec0258a071406232c4e4899701d201cc11c80b9016603140cd80630afa15a41dd8a248ad31684319857b0ad115f60a98151021205845c789e68473066c2c686150b4a054c0a88105021205845b989e6816f01cc074805d033602dc05c80b3018a08e4512806307770db45114239877a0eec575823c816f163430a85a502a202ac0b08b1712bd012e11d81a50afa07c44c6899f11762664074805d0216054c2d085a70c6617ec2bd85c10b1e012c17380b706ca161c4df80e900c608e412780fb0b2b031406c80b300e2254a11cc1a5047215241e683e11379161e02e804b08920bec4dd84af138102de05c80b700de01c40628953003e02522bfc161029d15f60d285871332233c03180ab12c215ae06c8c1086db0f8407e423b8afa0db411d857f140e280c46589c91252066c02e80e9002a05940a885a10b4e18cc2fd857b0b5a15dc01980c50ad228942b5824f01fe0f84511456b833607122b4c05d0336165211dc57d0ad615f41b680e90476281c50188cb1252066c02e801502ca05442d085a70c6617ec2e08577046e08f401983bd049e03145118a25054b0f8407f423b81d2069411d88d5145e267c499810b00e6015c00a81530b46168431086330ad216642bd8003027e012c13682a508320b9c1578a508477069411d8587821616060a985a30c4216645a1423b834a03a41b28999119e0174520823b0b0228cc52185870ac2142410f458780ba03a40d28a410b0e0fa451f82ed10720d4420c8a3b056e0aac1388a38847706940748365049e08ec521858187c218d41e4423b834a03a41de823b0b8e17ec2c085958776012a2c3c3bd07661cb22beca17149a28dc4738943033215f21b6c59b06da15ae4e489cd123e272c0d285c486db166c074859501d206941b68a2f133e042c03980b90717161c0a9436d834a03a41b6824f0ad601741b785df015629041c586350cbe152411d8c030b7d199629283608cbf0f841e7463585ce0c2c18788391476107c522458995c20f3a1c5c9610d5a0e2c1c383310652037404c456b81d222ec11b807317ea02e21b6c36d034a03a42ef80730ad6233c02e8a4107c203fc08180c500d602d451f85890c6615ec18a804a8ad70694074856a8bbf06944cc891b0b8b2d0c0b28b8d02a1170e24985628b37166c4e481f11319166e074857f0b2b281c50189971252066c0398165017205442c3cbe30b1915fe0d281f1133e22ec4cc891b0afb017408581650af32e6c0a945758bf6171a1b7c1a501d208dc1b78b428ad72d0c05c8bf30b3514a62a2826a889b06940748b43047a0dbe2cc86210b850db6390836d070e1c621b6c54108c2139c1c587188633283c179c1f1134d05b62e485de821f2d5c00d40478c62161a00dc10f008e00643df87b716a603340628b691682006429a85310f661ea45d787a50f4e066c076801b02da00cc2ba86330af60dbc02587c105e62b1c3e2416d803205840b28bc10f61043e023801916d212e4087410d80321ed2023c16d026e15ac086836d0632011a1b6c0190a6a14c429d87c716f6113218ccbd90632018c00c87b30a7a14d429d81bb06da04443d6818b02c61be456c8ace86db06ec3ef431980321ecc3df853d0a6a14ec299818f0f4a05941b686fe821b011c5ec84b1184a15ac07480190a6a14c429987bf0f8e11342258ac70ea204345b086330af614a400c83190f8115ae0238bd90085159608881348a97013c1e84529970e012a241cb5902a5011e0b68047026d0af60db84a8808f0af4023853b0a6a14c45bd848286d70dcc1b5863489070af4222844d80322b3c2e287c4888b00643e3441d860212ea15ec53b0a7a011c29982bd036e056c0af81130326018c20e80e9088a014c1818447036e14cc0ad816116ee2cf215ec019057a1efa224c06105da012a15ec2bd0a6a14c45638019159e2202223c0190f65106e2bf804a857b)))) (q (q (ReplayFast.packedGroup 6 0xcc0b082df0c2a286c00581150682026a401c1a110fa18da400c26900d206323ffc069139201c40558a0f132e288c1348765020603141f483e11442289407582ed0ffe2eb450b47ff83422d6a3fec1a109050c6618c8a5c8c3709a407f861b15a1160613385468147042c2c080a28c5307ac31447fb8fea09da3fcc2ff055d1fd60c1803c8fe7039411581d6842b239c10a88b68fe3126c2ae47ed835e01a43f647ef80d203ea3f6c26103ad1fae25c84b112920bbc4a747e9801602523f3c2690eca040c1d580e502f604c421f82248fc71f8c49e426d924609b44ac47e384da25c23f0c4a10ab915fe2bf8bee8c6711cc31947db88e6124c22f4579833e042c5c28bb30af11f5e0758a7a8aff075c5c5857e8fab09a44ea47d3871601c44b847cd80a20c7a3e3c36501711f161f181008f87093c13487a503d62d4418c404783ae060c2a340018342011c41887c10002054a3ddc06500421eea3e0c0e901651efe25c8a20838f06bc0e347bb82fa00f2025c49500a5000e001804b148d1ee62e4859c8097000c0258a328f6f0d9411c47b386160aba31fc30b055918ce1fa84608097000c02589d48b370c2c15340038006166c319463782d218da319c25f17c22952318c01500ae18ca2cdc6310b361ecc4e5891f0216059402c863e8f67000c02588cf0f662eb44cc47b384be02ac4b08a41173e28fc15b82b5147228ec0138c148b37000c2cd87b311a91ed617f82a68f672eb400f899f0156259a3d6c06301f51eae17f831e8b8312d42a3459b8006166c46785c1175a02ac4cc4185830e06142a347a7887e04c2390c00f052d190627785468b37000c02588c1003e25545d680ab131915a63d68246831b036407d404b8096166c31880030ad20134035805d02161e9c390805d0216065c12f8b4b031a252448d80e70496091c0f58837169a2f1c17682ef0c822532390c10b0f561c8449e47ab82161c8448880ab175a246a390c05d031915e609c81eb048d15a6025859b0c62000c2bc805d0216065c2b4893d0216097c5a581031236039c4a583e907c225244a682ed178e2d3405081388c83156c4a745798006012c2cd8631021615a44888579127a02ac0fe891a8af318c4085859b000615a402587ab127915a602e819702ca00542b444498ab60932150c0210075012e2cd86310006012c031805d003221e4390844913e9012e031825f020603ec1d580d901be15e45d682a10042012a150c063003202ac40582a08097018c00c87f1009515e6031825f01f6036402e8579015619040b18bad132115e602e810b0af225623d8c30d1591186e277821e8b3718c430d859b00b222c22cdc10b032e22c40b2859a8c37000c30d806111e21ec446f404b8096151a3d8c06304be1ebe08183e911e51eb60de855c8b37053c2cd85a3049e2ecc09c81eb0436237a3d5c25f04351ea643d88790a8d1e9e49e818d82ca18fa0c4c18d0a860622390c10b0af3065c0b185788c37186c31840398042018c0c280df0071186e031864102c2058c46280210072037c07087bd0b8e186a332c063007919160de82468c83042c31fc1970af118f60108067007518e6033803c8c6f0074084863380662f740a746318006283c12f82250a4a288a2f2c06b01f909de06f80e10a8d09d613b827509d9112605b80df01c20a862a38021009502de01084488097061c01e40038036012c05b8003054116060f585808b33104c098457d804a1c84578821684db031c10a401780b200740b58b7e8007006c02580b70afa272c00b892d000609b451b431580d60c7a136c05901d206641368b4d178e0b9c18a8a3f00d60c7c1f18a4305f612bc522429f8bca18ea136c0e9033207ac09c813d0002041c4f5829f00b206641368b5a87772d94059429f818a031c3188960800728dc106899903d603a402c81991482000c41c829f0cc9000e0f58059033203a403988cf0156258400a8003020e27ac0128a41020a166420c801500b20eec1278633018a2e640194633982603fc00683e10556290c1a88a3a8777005402c8b3f16fe0a7c06283bb01fd18c603a8c128c53168c5d98836802f02dc00d804b002e0a8230dc5470826061c09842a183d628bc0858a4d0342160200bc0b70036012c2be89cb119e066402e8063146e03a40f5801f12c201c400b810713d628cc52082a110720a7c08183bb84320d82150c02100c6017413683bb16790a7e1f083e914860bb451f426d85ce106415082ad1475005e00f8961002e01740cc80038272165c5a68bc705ce000c136829f054e28ea2e0c961003f007c06c84488afb02dc00d857d0095163e0a98b8b0b8115f60f5810b0332160210ac0710715083610684df042902de50b8a03140e068405b892902ca01645cd8150816f285c5018a070036012c0f588cb139203a42be80b701b2257a05bc9c901d202dc2bec063034203ec2be824f0b4a301c11b40b7939201c403180b7132e017407481a1018a03840598bf70b1e2d94127857517de040c052823d05ce00340408549054e0e245118a1d07a20fa417b82b51455166e0cb859a871706841c546198a562aea30bc02515dd1856012812e88a314b4228444f8a5a113a2a7c52b0a9d0dde29783768aa314ac2a845c38a62170a2f9c6290be5175631485d48c0f18a430346038c7218da2f0c6390bc1) (q (ReplayFast.packedGroup 6 0x18ec1eb484789f62f52267c4cf0bd60cd2420c39d17a920fe1e48562907b2c540f246098c1216da41ac1db01120792418c1db03c920b619b85ed83ca16ec2f64423884613b2415c61f0c12101a414c7650669209e24984ba904b25d44ec80c71281208e0d98119028520860d6881c8d970a24365481f823e0484276481d8222050a40dc06904d2075a40cca69056e29f240bc973056e25b240ac30d0559204e0d5816f101f044c0ac480b835e098412346438c86188a404c2d905a62432403cbd31565118e1648462900b086c293480380d6018c4894801804a026a3ffc1af048d1fee0d781d68c77180431d448b8896122a3fac1b500a51fce0148415026908ee01480108383065c0e0823b02991fae0cb810902c6053a3f3c07d014d1f1618287c48fc706d4123432386460cda324c3d70c0219223eec3a90a8d1f661d48346813b01dc05e4099813a001404c45f58bea17f41eb47d786520d1a3eac1b702e91f4e1ab861a8f8b09e415747c38c0e18423dfc5350a8d1ef623c85468f5f13bc14dc22b08f6151a149c29300120a6a3d4c02304e60a523b2c5eb0c7518de1da8629871e0f5a30dc3a506520d222e8c3290699173609281e28b4713340f2459587ea116a1eac5fd07a9163e0da824a8b1b0fe41fb80108aff0ca41c1457d83961f622bcc49d093612ca2b9c49d00a515ae2e68252896703d402944ad83a212ea241c4930abd10d61808433863a014a179c2f50ba10856031805283ff001409741ef804600ea0c6c0250269060e03587c4830301ac0b340a387f6116a023c077019a02f2001c0bd017e02141c14001800600045198a4104d22f8200cc023007900060018001008e01540c6805f00ae07fc00c89d50032028c0f7893c814700640518a5d14f20bcc5ce40a3835e0984029831b020500661348019173a278200cc2690032028c0c08b9d129506060cf810b162e03640b081830302053c314861a8147085408183e91296067c5d680a3152108565ce857a83ff252453b889d003209a40ff89bb015626045538b1701b2060c0c080ff07ca151a0ffc9df033e2eb40518a8e831b23040c684b9000506360ff8047031a000a0ffc8f3008e000400188df11e2016c1348055042a03ec08181af16ae0eac12583e1048e07fc2ae88b101be1ef42568546831b237c02a826911e2016c0c688b0842b0154085826901f6031410a440388021632136c3650791082618083ce82ff10cc21a84ec80e715241e840478afa0064000819f0006011c03989550faa209403480fb018a036406e80db02fe247c31b89c680e701a405589d5131a2784134810307d20f844ef89e300e62eb44ed407385da067c08580f10905011e00184b9000600042be804700d201cc0d7826101f6037406d824b041209b21c5c40309d909b60348261020606bc3d48a7907c2091c28884ad0ab90826023806904c203ec06d80dd01b203140d78019033e042c5a584b301ce15fc13081af00d203ec02380d9018a067c085856a80e708240348019033e03ec06280d901ba036c039888502fe15ca039c069033e042c07487fd0716054c03985a3176609b40d8856b83ae058431887ea8967246c405863702fe2642136c26d16a207ac41b426d93760bbc4e04209833e042c134858f14b907be034856a808f01a402381ef04da15e40d782610206092c1f18247096608242ae457983de011c034810b14ba03a43fe82e705e615e402942f382160bcc3f141ef808e01a413481ef02060fa45d6857b930602ac4de41ef84d2042c2bc806901f6040c0f780c507d20f8c2bd8979130a25f407482f70ff915e603481b101f6040c06283e907c615e42bdc07107162a422bcc979130e261407482fb0ff9011e03480470af606bc1308103049606bc02982e7078a1f5c0d7857884db09b44d3457b808e042c52e87e3008e2974179810b00d203ec06287d285e7042c0cf81530b4a301c074824f046e07ac1798971014e01c4002857a84db02ac4b8404780d209a413681af01f6040c1d587f300d209a41368103035e03ec1d58019175a037c2ca880b008d165607380ab1302260c1f0857905da2612136c069033e042c2ca826d12f2250c06387e70ae509b60348765018a1f9c136459584d201a43d780230b2a2a3c15b8a888b2b067c08580e902a6168c2d280fb17662dbc3df80a30b291ebe13480690032067c08587af0f8622143fd87648f87042c07487fd05ce014a3dfc1f1106d1ebe0348019036203ec07080df0f5e22143fa85468f5f03a43fe857b00e2260417789868b330eb42a3457d8002067c085800300d215f42cc8069021623043df80c5042a09843d747bf8fba237a30ac5110ab915f600180690002067c085857d0b33171c46087bd0c2a03ec06280d901ba036c4588637118a05fe2a3817f0b31185613088e70b1f163c3e1457d8006000446f88c104d223c4034819f021603ec08180c5042a06bc5d688bb01ce23cc1f088f505da15fa2b9c9430c6e27e2136c38b04da01c431b891084fb09f413d84ec8003232c001800100be1efa000ca0f00061efc465800313921ffc4af8801125200541348069109e213400081af020603ec1d580c501b6151c2b989e702fe075a2b9c637034612b45134001900224a41348069109e213450b880313ce009410d82250a1a15f406280010ae6) (ReplayFast.packedGroup 6 0x73e1158035039e063a55fc32f059528fe1c9861c937b049c51f48a387d60f14259444f87e2113a444c52b0a5a1e1a2bcc5790ab91dfe1d683488ef3021c1a4407180e22fda2f9c889081117c627e88a286ef12740798052864f0c9c2f9837687230e443bf43558be20d52324c1db1379182e09386a68beb0e5c1c787788bb3176430545538c92154a1bac38f0bea0dd255dc1b7160d16162d985848be717cc1aa4ab98a122012386c4690e192a66143894595362a6416c8944899f0fcc2674a8f80a206dc41f456f860e0b321b3c3670add16d614383170b6a247a072ca8f00460392559c02916520a52523ca4707110cce005800f066527e604689f8954f14ac29687a295270c1c1654a1b943625ea53dc3b10ac107de0ed81f68bd30e7453d45e3864a0afc1438317066a0b8c2f185e88de711c423486f2952311c42348704951f19940724a89800e003c14a4a7b87320e4c3b944c197aa130441447918a5a1e4250dc46914351c2623484710e11261e26684c3130d1e2e297852d0ee91ca627e84f90e511e163c583250ef9168e3cd87990b461e5a3c1c3590f121e0c3c24a5d89ee13f427c872e94ab029410648f5801e00241fb88f494a30c1c18489f4949b0d841a34a47860e0f3a522c30f07911cae297852d0e55290e26484c317a9290602883c890ab09cc165429f853e2152389c46908e21c4a50ec31710a91c4623484710e21286e2388706937f0c8426689be91370ef444d4367979e25ec3118ab706ce28724dfc9bf0699045608a812e8f2314ac29787908bef14bc50d45f38be617da51fcbcf112b2afc31284cb112922262618888947714ac27b846d07322f5251cc1270d3d28de03284ba8f1b0e641c9878c94670e9419483470c3628be13989eb804e0a5a2b7c56f13d5231623c88c494570e8432a4a27874a0ca401480250699277e23c89de895b11e416682cf05fa0c2425689de944b11ec2564a239626146a510c39912f5287624084ff0a9d286e19288289147076c4514a1793220b321c8c391072e1e32503c08d1059280e23686028bdb17b419d4567876e153a282c1db0a0a159a210c3f3090210824fcc5ed12a927d6284855c918b277c4fa486384fe218a29cc1270a56231429c49f593c20b2a4efc00f0012277a4f0c051009e27824f5c3f30902113a4f3c1bf16211c3623684710e19278e26e838493c3075c4c849df850209cc47a4897852a105a340c08f105919de1ce83a107321a02304c3a10ced17360ed85cc83cf18240f3482d905a225a128c54d04a1264617e899093b711b45ea45bb85fa0b2a19cc5b90b7617ac29c84c7067127562888560939b11a45ea49cb876e21224e4cab1068e0d2413980910021271e1138640938301dc04a49bf810e07924dec08d03c926ee5f6851c936715f425d49ad8bd6182a4d3c50f086d225e28e8625066f16cc2f383368c23225c28f456f89ee15bc30848a78c0618743128b03114e146a3b2c7650671267e28487f08d1f023c34747838b461e0a4ccc81911c5265e004813493230c2425d498d839e064a2ffc5ff0a3d1086151842085170a2c57c498796360cd24c2c12d082d260e026815f001602f24c0c5090ac125f63ac84810ebd168e2408b08866f168c19b497b8a5613dc5ea47fd81d21ff24bcc05916fd08f60d0823c8fab150c3ea486781d6219a023c3a9008d25de0d787e4829b06840a641f585e207d24b8c1a3176904ce01481328c3f11dc30f496d80fa02922cac4750b2924a6213892882eb06d40ba496783662b024b0c2cd05960ca4139834c92bf0c3c4acc1b700a52556046832292a70d5c293494f84820dfa4a6c1ad028d252e005800502692526033803e827f042c09f494387520d223d0c50309f614043d040c3810a030a099c16f082a044c099493386520e1248dc4f7123524b6215886e8c2b092c30a8246925701a407d810303ae0a6e1d5829a9253136c26984e109ce046c491c1ad0285164e2c985968277107c09d491f87220c9419a491b9572153a31dc63b07b109b61ef826c91eb04bc20b48f1866613b2473c4dd09d6085a46ec10d0a8d2356273834c919f0eac1b14139820e04e2465c0cf007523162dd81e8918322d44b782b512e522ee45c897f056625ea45bc2650a8d22c60cf8b828c87190c5e748ab82d62cf2454cc410085229e26181e4914b16cc41848a38a32159c31148a18bb6165a44fc415031922761598a6686a7133426183528f7b13c43de489b89ee153a44cc25f0205225e31288958b66078a205c12708de102a449c8dd11230ad415b8a62911b0ad4539488b88fa151a444c60903c52216081822901f921fe47289ad015625da43ec5b303c921ee2a383ad052921e61e4856090ef0e9c2a34873820e04ee0d3813a90e300240078ab1069521be18682ae90db013c081486b84e60b221bfc5110abd030e1bf80c290cf0dc405c486581de2f1a431c28109d904fe0cf813e891316742e4848890c30a4401284168ad715ac28f485f81aa027242ec089011a1a0a203c6250c0a101a42dc49910b3143c2ae485588e20b8a427c46d109d214e1f88406905b1304261882c90a314441208560909f0a24203404786520f8c1f48385008e186a3eac3f50c661f5422d461f87ea055422e42e58c3e178c172484d80460102392c50f0e49212e0b5892a9093))) (q (ReplayFast.packedGroup 6 0x29a23cbc04d00a22a623c9c8130f1311e41fa84b108b907fe00581fe8b5f08a423c84f10b5e1cce2a383630c411846139801087b312ec18983d90b4517ae13985b193220b222d7c3a7071a00dc11484790b6e17ac33287910b6211e42db85eb0cca18442d78bcf0c5a180439983d68f0b1ccc48d4783859e0fdc39dc273082d16d6308873b0b69199633285948ee71e442d8c713108e16c239dc6430e670ed450d466588f20fd45a58639800e003c44b46118b461d722dac5b50ea517ae23c84ad13be0fd42f188970592001c02881588bc70fd423c845d08c212542dcc9df059116de0e881928b6b0ed42da45af8da216dc37645a796821be41da891a8b471c244bd44ff8a662d1c4544037806e038427f454f863e289227fc22908f213c42a385330a6a0434256825f0035133e13f82c882fb0294109403789e211e40be8036857b0eb452640e39562293201bc4f1057a00dc23c80e306c20eb41a384e30a8d0e461948a4c86d312c4590854713220da2071c037075a0af40718361069d05f606f8b2e806f00dc15e847909e205f420b84e101be2b02188c9c90a9d068658d882880e30684038417d806e11e42788039165d00f60dc8142806f00dc188803c81af12ec0de84a8807b0af41c8803d02fa11e4278841709ce0e9c06b80cf0709035e1d385351526035c1c44391806e0af423c83f5082e0c46010866485070a0c1db87410c2211c41ce8a4285070edc37d417386b22bc201ec17300420a0c01b843908f218e401e825180ca2d6a0b9c28302e617a427f4173857a10e401b817d05060c440b98479057a05f4141841701c2138427882510976037c2e04251859e037c5904173837e019425881d700a20abc1ac82510b460edc0b94251979e25f431787730b9e09441438a9e86230a0c01b829d87221e4438988470edd0a0e0be8037057a11e41fa8417004209e401e804f059109e61fa84790b2a11840898b4a82fb00dc15e847911e905de163859482e717a42da4037857a10e423c84f102c208ac13c803707562b0429984e10a6a105c167817702fa2c842e3801b008612ec2238445049216bc0cb87f9089607ac2d385c5021625c45c6814e806f0a741fa83f904f200dc141829d081e09e414e83f5059e0fe401a822b087211e40b9818b039612e425882ab07960c440294173806a08ac0b9815f036e2c7a14ec479057a105c0bb8aeb025609e401b843905060a72172ca61150615345424283874e004419880bb05062a4c1c4429d824a17a4017829d0bd617a4017829d12fa1dcc3c18610853b17a417285b90bc50a0e1d383850176004213cc22b08f213c4597847907ee0af420b817715d6049421c802f050609e413d8733053a17a439d84ce850713c423c82bd08720fdc20b812502ee2bac070822b0f7e17a4141873b8e7617a42dc897d0ee61e0e14389868e7717ac2f1c5e90b631e4c3c4879b0bc61e8a141c5e9005e0a0c19085b085070a0c166830905fa1cea2f5cb730b6916e6261879115de2f522d8c2e50c22078c2d885b9156e17ac4e4854f16360cd43b9473b8f8a0d643088783158e168a399c63f15e916de2f186d6899f17a417284cf0c222c6a27fc7310e6a1ccc2f1873a899f1e442db86110f321e5c3be878509fe133a2dbc1e30b6e175c18b82b885cb2ba458b861105c92dee20f86e896f30c5c36f42bd88720af25bbc51316eb2ce427647238e461cf25b9c3b70eb92cc659886a896db11e40ae8b4b0b292da61948af48beb1b8455686ea872317d41c84b6784262d8604084ec96bb01341254b5b967612ea5acca4b13ee058c51a4b4b88c2125c0ac40d781ae151a5a2c62b0bae1bf455686fa96872d0448d4b3983ba2ce2590cb210a8d2d0637e84810dfd2cee026804f09510af615e806300310af620a82bc95d72bac22e4b3983be0042599c301063d2cc611886b4964f06ec0a14b219642006a2a7c54f09fe1d9a172c7a3154e0b9215ec22b08f213c415e8b270f5209cc1d687bf059d2cbe560822502192c9e59383ad045611e4278822511b92ca61cc831707b12c9e15e8023045611e42788295001e0384594818b164e057c56081b500352ca60878546964f00d40814773876e1dca592ca7d14e20ad44714b1f831612ec3e6815e92fb2f3c48d862d0c022c2c4be4aef88d21db254cc31f097525f64be875a93931dac240876685cb11a418b82e490f7147c31686011615178e23485e2857b008c15e822b08f213c429983f50b2a117456087a902ae0eb41b089c8857b08ac23c8a9915de11e427881b7057a057c184800f0b1e006c43d4a99845611e4278853310ee1cfe21f853308ee13c411585990e7d25161d68ab1002202441a448cf928229e416c8a7c8e7f2bac22b822b09e211dc29984af0962151c1d588cf01c2064c20a8af108fe251458d891b15321cfa58bc611162d2bc6578875e919f14cc27884770456233c2a34b1b850e1d2258bc2870f111dce1de8772962b078413a409b804e026a391c2310e4516d63a487530b6a1d7239fc3bd0e7d2c4e2868b0296230eac3204b0980f201ec2764b0383be083a57ac3a707052bc6563874a95df12c40c54aeb88ee08ac27885330962151c070818e95d318443cd4add8a2a13b23bbc3b5158e1dda56cc10b0ff92b1e18b8ac6959f089452a4ac7850e2a6a560c3ab0a8d) (q (ReplayFast.packedGroup 6 0x18c6233885287ab14ac1ea43918a560e422f1c3a50fad0dae297836a812f009c57b80968b4714242ae81bd1301129e28784a70abd15ce27985c08a3b0e744aa4445804e0a521b3c0f903210b0e044883c84f3126c2b94255893a158a0e5c3c50fe107260d887e48323090c029412f832606440e4815e806b00d44c640e388ba259c21b407185fa0c7a01bc12f045601c423c84f1044a00dc0868ac0806f04bc01b822b04f2072c0958255025a0eb40714279825e08ac12a8037075a0a3c23c84f1082a064c2a382790a6a0b3c0874255887201c4112812f045611e427888dd00e20894097822b02c200dc23c80c5074e0eac28e812b04aa11140b7882105860d8c25885a2858721b41664255874e0eac28e847907ea2bac1b382550e7e0b0c40985b1862a12ea28ec22b08f2072c436886b0a39168e51a8a79142625044718a85033e042c22586308b430b3400d451d84aa0c44223c3f90c7111160c7815f009a01440db8a9886cf0e9c23c8aeb04aa204c2d841cb88f206440c9841703960fe41fa815e862306440c981cb02bd095639f859483af125c38c84ba825f10e436286c300e204bc46281d704aa1bec5b483b112362dac360425596860ec45b486ff0df21bf4234836683af075c3614043888e010c2cf41d7825e111427b852b0dfe1bdc2348840825f1b1436185a300e204bc23c81d7062209542ca4311892a178a12ac6b5058a13dc28e862f0b9e011c2f184bb037e09520ebc47907ea168420b81d706221e6c2f185948b47168c58d8445050e1bda2d1c5a30d85178e24b84b28b47168c222c6e10889168e5e786250bce1bdc0d0c39d15f104be21c81a1025e1dbc3898391108e0e643af43918a5a1db2097c12f08f20fd41c885e3082d0e460d0812f050a0e443b785a30ebe191c15d8b69076221ea323c51f0c4a178432345a38e2a1c2c387851f0c56175c556439183420a143c683d50dde147c313866507210f562978754872318ac2eb870b155a1c3a1b4c28f06560d320d0c43903410a7e248845c83431b0c0d083d5025e168c1c8836883430f54295812f050a1ab438087110de21d7418b829f07320aec30181a116d11bc6295876b0eba1d4c15f829e8d5b04bc1ea86f106d22da41d8897c86d31ab41b446fb8d821afc35c846b06cd1ab635687090eb61d341b387588de301c41ea847913c221521eac3d50d850a7e18b847107320a7a2f1c5a30bc50f562d1812f07aa1aec356c47114411996238861c8c8f0e6450e43d587ea11e41ea84170bc70e442d0c5e31026034a1eac285168a2f3a188c47903ae17aa13cc5330f7906861d883d4825f04bc3b78665025e168455387110d5a10e413c8311064206843a44311954e1c4435686030c8e2bd41d883108d5b0e741cc877c8c7311e431c46658b4201c446245f5826e12ea2dac7731515169e516884b13d1168635683f500e200dc23c85a115661e6c4c384af06b208943cc45a18d5a0fd4097807108f219942d080070f3616d422b8359044a2d6435245a188f21cec44b454f8a9e28c449a816913e1153e2a7816302d624ba2a7c92502ca27b227fc2310de10da62d386fa82e7111c00d84ff0b4104be28f817306d204bc13c84390b46153c2fa897c8dc30e7435b45f5876203441c3454f89e201c41b485a3025e09e429a85c1006e0d8c11288ce86d304bc2a7828388f2264439941738c5a180459486e0825f05cc007800913be04bc33241738b4601c423c84f102e616541b487d50cc905ce28f862b0bae0fd42a784790f0a0a0c2fa8ab3130e12bc0b945f588720fd423c8417050a17d2141c78500e20fd42a7847911ea04944c3847f0506246a4c3c5b50226117247ac3f508f2105c44b8af7004e0d64454c225105302943d147fb809a040a3c9c8410d6d1e162a7847913211dce54e854d153d153e03886ad0a9e04dc399801b0b4611e427882790a8e03443b947778356056a3b9c3cf070d1cce4ef82ca826f014409b42798bd209e238cc1ab03621172356c3f508f21e4c33289df0962225c22e85f7800e16e60d581588b470eac2d183ad074e0e3413cc43904f1168e1d683a700e2168c06985b88b6b12ec22e831f009a056214ec22314c109e614e85b50bee25f42a682788bef1c443a48b1b0bee1d4a2dcc79b0b7219922d7c9f7128205ac52545a38f26075a2a7cb5d0ff51116238897a879b12c42ca41d787ea11e420b84b10b2a117413981ab059204de02781d680e303dc114824f006e11e42788071075a151c29985350a9e05840e885b716c6063c095801b02be30f415d8991032a111422381370d5a0f3417c8baf0e322cfa2a7c4f108f208a41d685470a6a14cc2cf854f0b46111c021801b1322277c1684043969e1a640b280428b472d5c00d8b890bbe105416f85be8a9f14d429985a10f06006c13084ff088d01c6114847909e201c439943d982260572038c5af045200dc23c80f300e20744095818f0a9e0f640af454f80a206dc2a743d983a205543cd805280e316bc1d3838d00e2105423c80d30f220d8c3b983d90e221d74424863b06261dda1eccbcf0c5a18041ec847f04f31e142d140d384f21e6c2dc40718b5e034c06e80c504d2098412781ff10260d8c3df81eb13b228d44ba807114c11efe05387a391c625d405589aa8f3711e424a89910b291e664a08a7d05be) (ReplayFast.packedGroup 6 0x240c0d58905021607b409d890e83db0114028800d055d068e03e88ff008a053448381ab120a06b4481810b01d601440d2806f001a2e2c5b281530172110c225817f86ca0b44488414d829a240c484820101510536006814d05de0be448987b5121d053656480eb034a0114028800d054e243c20f8b81107103ae0228051009a01f447f808100fe00340758917115a053448782b514962ccc489414d8f961f2415440e980be244c57888ac808b01144858bad121102d6173800b061a0c3c184890f122e24441b8826f12ed011603e88ff00de01140bf8b6f016a0c3c184841b122d02d6022808100fe1f2c3e4842300a605fc5b78045016a01f447f80e90346240c037800d05d20f040a6891106061f1c56d414d801a01141e0886f121e02d403e88ff034a03a40d1890300fe020402982e90b0605b45e38bff02fe301c5b7806f00161f2c3e4826f05f6057c25489050a921554085823d029a13b43fe80b903e607b41f6846b06d50bee3e587c908860b041b2851309da115417d45138aaa0f421e0c045016a01f447f81a31206003402982e902fe2dbc03789170782106e4338910878323fc16583038886115c17dcad912090ba6174891705ee0bd6437890e85d321bc48782eb12260ba4178891085d30c745498493079d05fe02280b500fa23fc074808100fe06943e587c908360bd417582e9121e24440bf87c485eb011403e88ff01d2069405a841b05ce06a64018052816b015402f80530606244a022c07d11fe03a40d18903034a01bc00589190352015402f805312260bfc18082fd121e245c488841f0a9a0dc402286130bba0bec0fa844302be2412022c05f12260c0448b82fd12220dc40228b6f0bf202d41e080c507a62b820d4c919035201f447f81a501d2068c48182f5178e17ec5a6800d0a26245c2d2841f0556243a2d2c54d0346240c0d2800b05f6110c0af8905170204fa289c2f5001a1ecc48780a90346240c20f807d11fe069407481eb10710bd617c82f514f106a60d48513015106a620c891900fa23fc07481a31206020403f81a500161f2c3e484ed07f6057c482810b0352054c225891110ae003417382ca8353069403785a517162dbc5f780b905f20bd41b2890f15e624420d1c1a3035125de52682c08fbf002c0a141a9801605020d2c1a5032a002c0a081a50fbe24640d48ac68fbf06940ca800b0fbd06964818199120e2c6c0d2897712152c6e4818199120e0694485819516aa069c48c819f120a065400584a102bd07f607880a903fa242a475c0ef01d623aa58bc0a511f92c5600782aa891b15242464b1185de06a45c2476f921603b447e80e90edd017e02f88ac901320244884af5895e2462578c05d15652bae5ef890c95d3207c0af4ac980ba22b2563c75112152b062188142956712e44834aa787520d3254fc2f905ea243c31a8910953b12e44894a9b83d6050254cc4af122529f647e8207121529ee03f8b6094f324443e2890e949b110c0af4a4b856a244c1ef8914847709d411d48eb91fa1dbe4b688fe8b53029c47e41a3840224220cbc44b032e1fac0b185a9171617242d68bef034608d40e2475183f6242239cc2b511591c8e0cc8b49167a0414085816115fa241238fc0f101d2245c1c088fe884710a4211441d80a609e420e87f08e071c0c47582b515351c0e15882b311ed159629685648deb1ce4118871e89ff1bd427f87028cb71c8c3b746398112023432d45658a5e1d4214cc2d312210476007811d0c720a62245c4f10ac9068e0d1848a94870f9c18a437b86f602fa51cc2310e3528b604180bc94570de44254a21875619aa4b5c0ab12d5287600a897894370e8c1c449f1801e00340f049ed88f619024f4c3ad0452191a3a6c52d08d20e84301466b8a62151a1cac3950e9a0e6c3344395872a0e3c33549e1873228aa4c2c47d052226124e4c4ef09e60d7a4dec38107911b6623685f2899728e436c41e38996078a4c3c46f130d20ae1f7882a8d130234344459989e608ac2cc498d84262d9c0524987824e17ca101c4ed086e046c1014721800e1c82101c1b9040605020e4c30f0391028e1878307014525f6088818c92cf13dc23789bc92ab13cc29a83a50a8d24d627d83b315f524ce2a08545031d24be0138346853f0fec14f492982d60164576492580ee01ec1c248f5875a0d3246ec491014523560db815e919f0bfc156489580d60faa43ec39f0c0521ee584809490a7207c0ac484b860e21aa060c3650181210640f8afc90430a5c00680948faf0bf442a41c1800a1f5a084c10902c607023ebc00d052d102e007800d1629079e0f3840a8fab08ac23b8b10823304640d981408f3724a441084168f1b09cc549471588ea1c5217dc2fb091d161e23d85868f0b0e8c1e183848efb06ec0a3476d811a21f22f9c76d097e17ca3b6c8950a3518a61d986288ae315c455a476b810e250a3aec4e7070a0e241408a928e0314d4380475b860e0b223acc991092a116a3aac3a112f51d4e1d088468e9301ac5b8473f8236051239dc431159104860ad81590242116a38ac3f508b91c2e249845c8e130e9449945d38bce174a380c3a70c811bf623d8ae48df708bc53d46f98a2e0d8237bc45705951bc61d68afe86770e7c19d46e189261652356c8d5082d08f6074823c853f11cc14f444f88ce113a323c5310f79))))) (q (q (q (ReplayFast.packedGroup 6 0x2464024890f05fe03ac07487f5120a112c03689030176017c0cc8489116103ae024890f05fe02ec02f806d1206066456480eb10ae01140bf40eb8092243c05cc419119d011605d805f00da240c0cc8ac9008a02e441c40e992160bfc07889170c7e0f8c39283ce81cf012431a890e81772a7c48c8049121e01f621588148093011403e8049017501f602280e703d616a407480e700fa242c45680ef122e2424525889881cf01b448187391226039c02f8199027a16742e480e9095e246448a8045014a23f407789170602123432f40e9808a02ee05280ba81cf107c57a40bb91fa017c036890303322b2405d8919083e0be4050883881771ce454c40b983e22c5a03ec0ed01cd01b6456807d122601b4042c2b5121d01b603e891300da014439d8431121a1f1414c407d80fa1cb4487407d80da06cc48281b9121606ec48c819500be2b2417c807d010a24443eb82731596110c38a82970e3e00a45e3890117fe1faa042c06d036624140dd891900fa0be40dc890b00be2b2404281971201021608887f280fb22b4159890c80db01b44898b71122201b4489807d02ce245a03ec06d1226017c02284af122a246403e819d15920bcc2d5819d174a2e7a03ec08501de16a2036c07d00d9017e48380bb00be240c0d6807d886201f202fcab31226017c48380bb01722424075882f01d20b9c185830d1202245c48c810710e6069c5a68101169103ae4848ab31226017c48380bb017224140cf88b117662d34075805305ce0c2c5e38917020307f443288fc81d7017c0d881af1232242c3b78b1081d32acc4898907017620bc09983051011039e0f580a911f902ee48788ad097203aa05cca9d0962246405c8903083e243c20c87c512220b4c596890c81732a7420c806d035a01f205ac11b0285021607780f114f901f658a8ac080e70fd420b4045801a0534487807311fe011417382f705e2245c05a891080db1ce44874045810a240c0738917029a243c48a804500be2b2403e8913120e01441ef806d036206ac1e48919120a107c09f88a101d101160a6890f008a23f448a80e7122e01cc47f80b901da242c45680bb030203ae15a891281770f8402680510cbe0f2412180bb020102e602288fd01420504485891501ce245c07580b9123105060a6890f008a23f4042890303e20a8c0d280851072240a075c0851206053448781a5028903a603988ff029a243c1b2838103ea2442042c085036624140d281ad120e2b2402288fd0372242c076858302da06ec48c805101ce245c03988ff029a243c48a83e101d20f24488836503e9021603988ff010a0034002800b0f961f240a08143084e2dda074c307137902d61c082c880fb015402f80530602244a039c07301d624640d887e501d6246402288fd029a243c18780e880e7241c02288fd00e6240c05a81f1121607ac03e80eb1232112448b80e7829a243c022835111f902d648380b5121603ac48c804511fa05344878351122e245405cc30f0ab6197a05ac07d159203ac48c804511fa039c0a6890f034a002c05c8bef02a6176c1a88905122e245405a815f0886115c488826f05820d941f083c88173053448782e705d606a203ecac901d624640398903008a23f4073814d121e0694037800d00a206f40db890b120a07c403e815301720bdc1788365122e244416884a307a103ae0398903008a23f4073814d121e069420f82f901d6071c4838ac9034607c40f6890a838f03ac028814d121e01cc481804511fa039c03781ab035e241448581f106a225c40d18917122a165c02f8b65122609b405c40eb81d6011447e80a10347053448782f9008a23f407381a500e6240c0a2c41f107103ae0a6890f008a23f402a805f00a6244c18080e986a2245a039c00b00e603a45648923120d03a603980e9001605140d981b9120a242c0758152828b01cc3ef40e9829a243c17c82eb1232244c0dd8c4480e7002c03981b90ea20502059c55b0a9501ce0748419121610b448c842700e6053448782f9029a243c02288fd01ce01bc0d2891506a2245c5e3857517de2d9411b81450165054e0a6890f008a23f4073806f034a24541a88917178e15d45f78b650f821e940a2c0c5049e0a92039c14d121e246417c804511fa039c0d2806f001a002c0f58145120e2b240a0811917de2f1c028890516ca17ec05c836508c60b44488844b10ce123c0398916829b011447e800d029a03bc2cd8916829b011447e814d038e240c48481f11216068c0a9841903d606940f681f3120e097412341f38346054c20c804511fa05340f8890b15921c8a0f6c1af036a241c4828ac910ad071e21881528347003417382a682ff242c3fa890480db011447e81c700da242c3e781f11205054e00682aa829b0034155814d0616245c02288fd05ce03bc17f891300be06945e38b4d083210c409e8902829b00341534145835a002c54d40eb83d6051203ec58b17662032022c00d029a24640d182f5008a053448c81bb120601f40db8905170220da03ec045029a24640dd890300fa23fc0db8905021606c44838ac901d601440d2806f001a165c5d98b8b16ca2e140a980b905e2110c0bf41a3829a2464040807f0f961f24211414d81d6020403f81a50f961f240a68907034607b40f9842f121d07ce17c8bef00be2a720f6c1a30b2e01140a68907035a) (ReplayFast.packedGroup 6 0x131c26047dd811e0112263c4c70669154659885508faf089441247d58456083a3e7c7150c661284164437b8a220dea1bfc245093a0dfa3e5c3ab15fd026e03d809a8f930e8432841e389b613a427084e709e22fec0f147c7809a07ba387c4f90e1d1f0e23886a684af095c2a340438086006a3e0c2a1031d1de619087788df72c6437d82528f6b0e8c2a34101820202d222fc709060e1e92090c12108bd1e9619483a508c7118c03b83888cff0e4c33f423d844e08f20f8c4f30a6a0ca42764043821e010a0dac1b503e11e861978331059602f41c3479f8e9a172433f42ff925e0d220d9c2ff03651e3e428830f129d1dbe29687608edb0edc137476b966e03f23b2c00d01791d7611381408eb302a44d545858b0a2a4a3a8c81f02b9074e249847303a6120a071c509092627d423d84930906038c0da82028147028c22046f189e61bc239dc3210ed5074e0e980e28897112c2ae47398752186c1e189250415102e5208246839309840e442dd85ba102c16c82d31271102e53282df12790b7649f8a7705ba299a1c5c40b03c20e2a396c561148a157a391c285137e17c238fc38f126910de27384eb086d1c2e07c82788e071c94220467581f2014a032c065007d14fe1e18785157e0e1a267c949146e00fa245c229074e0504268826d090603cc0c843c18926170c2ae84db0781114e2888578880f124c1e1868908a6170c1e0c5110fc6101a14fc15f11aa06d42af4203839610d44d941d3836a14c409084cf1081038e3ed8675080d028e42d87250932143c298847307f60f0414f80a315a6133c16487f5134e038c101800903a6122c29f8c3f0975016e15f805a899f137426785a50fc10086020884d004201ca229c3a30786139c26d838308a61a2237bc253163208bc1d885c28d970fd420346898786157233ac3ff0eb519ce24984730b61199e23b85468c270d8430d4607893e21622ffc261125517f653d80a48bf70ea41af45f9897a131c58e45dd88da17222edc227041d17661d4866a8ba70e8c0a045d1874a17422e5c365059117262978a3e8ae315c40f945b788da20aa285c50b0a4d16ae1d483ea899b127c4d3448989f213f4358444f88b611840db8852867306d424440618672079426484cd0ec9016e31887c3089d016602c893f00c224c202cc05900b629220b1c163124116a62ae824c8b4b0df418384ce8b3b0ea41a745978abe0f42225c56108960faa0cfc31d0975053e30a85628217042c0cf814e880311dc200815708b9162e4b588d88b0f0c2437b40b1816219d21bdc0a5042d07262af81c90ac1030e061809d06f60d222c2c13f12c1160e1e1885a85732be42e982b88aff08ac3394575809e03ea1f7c3ef109d10de0d984368ad3124c2ae42d188da0b421ebc5fd0b96094c37d83d68acf1bec2b545138c661c5418482c88a03151417f8b22835b050c41181ad0311042633a808f0e95017602e810889cb225407d44d781121a22269c4e903c513165168b01017912fe2a28543082e01cc3ae44a5811202343334497844e0892246c15f031106ee4c1818882932abc0a481bb0e29122626f84d709ca13ac5744463817a0e22225c06b110511262808566884f11cc3ac4035845200d2040c3a901010536269814c82db14cc0b64207840e05fa021cb630085106e29987d4881307442c3440788e61c2a1fec5170f410c0e23d8302878f0e942bf43c188e623721c0c06703dd0dd60ef8b66825f089c097436b88e62d2a1a6c47b06210cee23c8896861b090c54741d788e6075a181c2270b6d0c06138827b06990bee22d8461061a256217ac06303dd09f603188ca8417025404c80270bc5081600680a7040a082c13e42f3845616e2178c02304e60a5a177c0591155096612c854681db1c0c0768a9685d7224c53742e987520d5c1f5414d89b613a4270814c85cf17fc58c42d18c3a2f5430384bf109d0b0609a81928553176455642a588f6166214cc9e9006d09be5e88ab484db0f1c3f8423d88f6074409a85b6839f1e3c0e7423797aa14642628406842700dc220408186ae0d2203ac357014a01d40408942841f13c4445420188f62b8a0fec3ef08da2b7c42741f589e61f72076c0ed154103c611380f083e7023c19d400380060e1a0f8c3fb07fa057a0f6c3e9062902b605080ac83c7084410981b9016901ce23a8072838f11bc09386050b66078c2044135826204d423d8bfc837b143c1e284a50ab900be01781650b4d06ce13e82a68363013407d41ab850e1b2a0d4c063007d0696249894e8347143c2b041978ad215820bfc1b9048d05b623b89c682a711b4234879e8173089c05c40ad811202b42c28830829b09f4155414588c20c2443541418a662c32025c497009504fe0068009012904f6183805282670ecc1ba411b935225cc05588e082031374275821081e3074413540ef91f223ec2a688e881db1c0c15b88ee81d7076c16140e988fa105a073c361069102ee0ed876d0c4a2ad205cc47b12a9021627484db041d01b60de805280bf008c3084049822208ea022c045009e22b440182b7121a2f7c04240458092243c022805f061623ac48b405f8172244c024890f115a0adc57540458172244c4568045056e2432022c049121e09c405d8049121e017c036890315920aac20c80450e46242a05cc4af0092243c05c80e71222)) (q (ReplayFast.packedGroup 6 0x78442d8857085208742ca85710cfe2b2c3d4893714be0b845ea4079844601cc1478513044601cc14783f50062261428b81070492055c0bf8079079608745308a830e6a0ecc41d40798446004455883f50a6613c428b8943161201e428a84230b2a15d4164417f8a2e0d84111803100e6041c27d84750a6614643118ab7112607d40b884bb029311fc263413b8a8a064a083c22307ea041c3bc817f0999041e111855100e62a240a4847507ea1ec432485490886145c2498407043a0d644fb8a1314e22a1408382f90276069c20f87b9091d1926111803100e618cc11181550a97124c2a582730b291546111844f0062088c039828f0f9e05542a5c4930a961652018c4390061131e2a886c48983124c44b4031844601cc1428031098e297428c86250bce1a6c3e084c10c911a6e11180730062131c52e85190c4a179c14286118a6e2be427fc4710d35137e2588896898f124c44b844f880e03fa018c22308ea128c1118073051e11d41fa84f1006214cc27584df089e0b24028804f10a6213a018c5170446131c039821d07ea14cc27887c70061131e111807308ea124c44b84a3845a2552230c4c70c0502c623a807307ea2a2457b887d094611840ac8610806309241118073109a250453084ff006202c23e3c33d15b904be09787c702bd215e28a8856913300fc59d84ce86330c642388a91123e11a438347138e26211a44bc59508ea224c25d813710d5224e2578acb0b290a761af829c85cf0ed4173489189ee14ac282888317a9223627b852b17aa222e23688828c0b11a4302478987460e122dcc5b90f11220e23886a090fb1c542ca815900a221aa42dc53310b521e6298842290b711d41fa885a90ef12bc076487389da048c55848378c7a24ca3afc4930ebe1f6a085c837171a042a34ec65700621a92314c69f0c521a72413c47b0ab2156c10145b788e6209a253c243094d0a3614685b686d30ea41b445f98a5a17e43a3486f89260fd438a859510ce0b14026831f03ad219e407844702b1219612f887890b7215c20b449f893e16aa42cc3090ab9084628880a5042118ce3e782730c651fce3f980bc89432b0c5a3855e88c3002400384a309420564164846086332f5428c8795073a1894313831890af09d4478484f809611723afc3790ab9152e3ad814e893f152c07d417f893e143c0bf855e83a7124c0e9855c8e6b1d7c51c87348cc32cec0cf4403880607c22b8c0b1046215c432d46098d16198430447b18f8a1ec422d46698cd222ca254c4a9097504863e2812107ff003c1ff45018a020ab23dac84f15151d2e1ef8708846f12f411b47318a6a21da1ffc3ff06d51c5e22b815c84631d2c39882310e2d19861188660855f14d43da4121855e21bc3e2805102410dae239836b08b5213e47482b3151921065238384907311e420b458b8b16268a40fc415088119a640f895085ef19a437642ed85ee0bb4476483591ae295c15a8a52905702ac4c548258472158a40fc2b5128d1df63be88c88f3f02ac4d2479387522b8a308c0730c2218ca3beca0d056a28423bcc6350856165239dc8c713fa0ad44fd4723852603b2382cad10bc91be64f2892702d22802377c8cd143e0ad451446d7809a03f2324c97b0da5171637783bd0dad0ac62ef85bf05621712175c2eb0c92227447046d586a229d2356c63f102a27d2334c2bf0dad17262e48a688cbb0284355464991220ac446d45cd911a29fa2e4c8e3056629c215cc2870571163629a83a7041d14fe1d083930cb914761d083930cd114161d0866c88d714441d183c30d12000c18482cb0eca14fa233c5110d110fb61ce8722873f14743824321850a0fb420b431988d21e7a16ac5450a861ab2111c2230d81094e2e486d484471aa411184fd0a3218942d988350c9d088e27e85190c4a16cc2e684fd0a3218942d982230c921ada111c467073e145c111858d08721ad41d5864709fa146431285b30c4614b435f83f31062141439d8479087202a412983e9129a1df425d42538a5a13f428c862507e60eac3118505064216cc41880870c5e173c1f483e101a2094c08d8385045e1a643c1831908d60b54403458d87560fc2233c6f90ffa119a049c0930122163237cc39f075a10e437c84fd0a3218942d986230a5a1afc1f985050ef220c23bac3ad0c8d119e27e852d13990fc61158646873f0e7c35e439b8736211a1cfc39f09fa119c2968792873f0e7c1c683f0873f119c29688468117022c1cf85f910f91c8e2e487748dff06c410a46318a620a92302c4710dfd047613d83468223044408e409b8682026a0dfc199125105160a2845c81d713f4075402f837e00ba08ec0070239164e5a788408253164c09443f18a3e18942d986050a5a0fc43918630886f137421b47a588f607d222fc8470bf21e2a04ec7a50596027422f480d8aca17a4423480989da09d41a0844490070e4442347fd873a0e6436440a7814e2d4419689428fe70034165467f874219fa342c39d0d091e561d0839d0d0d19fe1ce867e8ed311a43ca46f58dea1da23f8c52d0d811a0e1ce83a10d051a161d086848f9311e42788afe8e4f0e641ce872684d70884135468b87420e743454609873a1822330c39d074219823e0c39d0f9117b63e0818a811f0e7c04785ec8c8f191c01b47eb80c6063a3f0c7a50c351f7e1cc87568983) (q (ReplayFast.packedGroup 6 0x196256810e805700c4032808f005501961188439005607440158031011e00ac23c806500f213c40428107071a0522083c6051005021623c84f104ba098c4aa84ad0f22006c2a3838d03e613dc389406580560744018802b00ca041c23c8447039a105c0a1826101090196032802b03aa03f2083c2690055019657b80bd005601a4134826104ce2a2414280790eee019401881eb09e211e40e682af028615944438107021e1ef456683e510a228d453082870df211344ec40e994361e341c2408f8962253a015c4390a2e00ac14c802b00f200c4047847d044e062c0c980e9129e1e3c0db821481d303a423e829c81d311f4113819309e21e4c27082f501d1023e01580790062145c047812f048221443c785290b0a05cc15d83c882e71c2c4a7412f825e01e423c829c825f00ac23c8079050619840b9812f050d078e41c81e305a905ce3f0836d078d023e018802b011e05cc132878f0a2211e44aa886482e701e423c808f05c60a0c015851711320aec0b942e382b62b0c3cb4287850e13dc38742bb86c21f8214ec6d715c20c54254417386c20ff42a78286811f11e401583a909e201e4141817304ae023a143c3910a7e07ce3028bd4825f11c41fe83910a3a2f52047c0790056099423c81f512aa1e0c00d402b805600c428b8479006e0dfc28880f3083900ae0158079011e11f4113812f0315075e5818a54825f111c36b815e811f11e428b802b00620d8c03c824f088e0574097808f129e21344a480410012052e49680ec825f01e41278899011f0264047402b8a2e075c23c812f00f213c420b84e107f200ac113818b15c623541f384ba805701e4097841707f2057404c802b000a01040a5402b825e00c403c841709d20fe4015837f0482050c1bd402b8132105c1fb83f9113200ac008412f8a2e04bc0ebc229016104be23c8a8900f2075c113812f0315075e4268097151201e40ae814b849e145c1af808e828b09943de410789ee2f3c31285e70631023e2a7863912d222e44ad805d12c501e621c81450a2e0d8403983f500f211d43d8808f04d2224c592408f8a2e01cc047847503e600c428b8073034a023c1fe847500f2224c25d847f00f20f540a28519072a188c55b88470d7611243e140798a2e01cc03c828f00620a4459c8329074a023c1fa81f10a220514309809500ee210203cc51700f2023c0a54079806205140d28517020e01e20a2c14500e611d429984f107520fd4143889303ae16042138674850f0ea4299854704ce011c04141f3844e0bd40c9414588ea14cc27887cb028a052e14e8072828b11d401881a50a6613c43e5807980e60a143e0851f00f218942f38610817711d427883f5055e16e42f5836a806302ec28b8031028a0a6411140bb83e600c405d8517011e00dc1e083b109f61464316860116161c6a0a2c1f300620514111822909e2145c23c84470e620a1c0a58408850f051405d84f10062088c11484790e621cac0f987270de6211a0a2c0730576145c018828708ea0fd40a242bb8062145c1d383f1050f145c01881f3020d02ee0188287044602ec23e84f104622b940708302828b05140aa8073011e152c01b40bb80620a1c11180bb04520aea170c30d02b50aee28b8774850f01cc14281f3087213f428d862b0bae1aec55686be8463145c01b41f38062145c05882290456088c0398037080e13020a5c037061a057a05dc447017613c40188517020e088c23c82290e6217a40a584690aca201a0a5c447017613c40188517020e088c23c82290e6217a42b288070bd213f454884710a361c1c31283250bce17c41908334820f01cc047803710de130205dc4790062145c0588229044601cc1fa836b0b7200dc20385ea816311e42788a21006d023e23a85330de208a4039847509e200dc3988493112628940584031820e023c3558107011e194401881f30812052c11380bb0872041c04787290a32189430785b308f213c44188bd70a5a11a41cd86cd0d920fcc1578451057e1b1a0f9c0bb0872041c04787290ca20e8428c8a910c4e08c205dc439020e023c39485190c4a00c4039829d01761f0414283f50bc211e44bd86d309261b2c22d82bb05c60c4c0eb88668177041c047803100e60a7427f408f817610e414381f30c4a146426184f9011e198a0f9c5e703e6193214ec2f5060508c630e852d0e8d0796278807306860502083c1070872122428c862d0c022ca435d41d98c5a18045944107820e00c423c84f10752145c1108149821a1602083c439020e0ea428b8221021a1ef416a84fb010e146431288a50d51041e28b82210062043423c84f1052210340a48107014e145443d87a2820f1ce4083831b095e0c740c888248293103401885170442043423c84f109f6146431285b302921f1c0ec81e50112193a0a4c10707be0c6c257831d0322158a083c70b0975020e25d804b81f2012a03cc97b0d8900c628b8223020e01cc124828509f600c428c86250bce0a743048af9046100c608384fb00f2145c111807308ea0fd410e84390f6214540f88083068a00c430940838492298453882a30de900c6111853308ea07d428c8623156e01cc14783f50062261403c81070292100438a801102e2020c3a584ba834f296c52f817f856a236203cc107044601cc1ea851704920a141fa853309e213ec03c8a8915ee) (ReplayFast.packedGroup 6 0x7362378538836b14ac36241018a1a13bc080820c833f14ac4e5419180160774108418b8f1e0f24428415389ce13ac4c6413d873a0a32092c28905520fba091c215031d0466299866681d704f442c40cb801e265a064c22101e102be09286d8806b064400085050002064401a866d0112062a01ac001006a064429b80eb015e1cdc06480cb02a61da4288856704dd032e000819108d203ac05780350a6e1cdc06480cb09f6146c316862f0c02173c0e6876281971a4434986950a22124c241855d045e0ec40da40c98eda1d5a057c001032211a407580af0ec2220c08c8762815f074c0918001032213dc28d866d0c4a164405780cb0c8502be29b83b1077a1d3c38480af01120322065c233046a13dc28d86230bde18942d98591123606440008537033e02241a989bb019607a417c82ee83a7064401a80010e6d073637b875681d700040c881cd01d61c720e6c001032219b2091c0010322048a0dac53708ca13ec51189e715f50466288849306fe04642ae419183220e8432741a18a5e07f20cfc2c30cd9064623682d1051208da0c5c8a7097a132441e417386920bfc410834681272d5c049412f8a621bc208cc47b0405041e5a984c4814709041bd4093835e17fa01ac093023200d43c78377129d00d600080930232145c051847b03a200d40478243083a143c22040a3800204bc051870d09f6041c0b985f30732132a0b9c7f117a9041e27d8001025e028c386876f020d055e4f1855c8147000404981190a2e122c051412f81ee04660ab8093060604643c7837f04290466049815708120c0c28b800102e627840978119092612643f8848913b5046628b81730232289403387ab08821c940da89a682e71c2c0e8847b144a067c18d81910e05055e0978149930e1a62087c1db0d51024e362810f0126089c000851708f6074420480f7006a052427983ad054a02e40a084d909c22f6450b801b045e186423f84bb0f562af42204149825e043c07b8bcf0c4a28ec29586c9073a280a087c10f012600040ab846d0291055e5e7862d0c02048c05c81570d2218dc34641578eae0b9c3a7414993c225ea087c12f0126074423d8bcf0c4e1894113846d029213cc08781f50172285c12985c70e9a0afc329414988da1f044bd412f80021af2091c6830cda1a043a1410f8a6611dc3c94093821e024c4c386a68127043c000812312ce024c34f412381ee259c23687550c95043e00086e7000214ac27b8891110603dc083c7df17a9024e1cc888c811f08a4135408b90ba049c31c408593e2218a018c2290e6100ae115858c800310e408780930a6200042788479005608ac152844704ee0d32015c47900020214015808f082d00ae0878031012602141bf815b0a2e00ac1128291051e024c08380010062144429884f116720d844a2840d0016048c4048211040e1e8a042c10f020e04bc28b809308f200c42888001005613c4398808b082e021425f412f8a3e04bc234880c8117041c3fe82850a3e1894087860501161ada087c0310126000403983f508ea144429884f106fe1b2c249845b0aba28ac2d287d510a5041e00080930062145c01581570162041c14782910a220dfc29884f102922ce419e810e82af00c404985110002145c1bf835f02930eac2bc8435114504be31285e70aca0e7c23886270c4a0fb4301409384620006015800101fd00861518946800300c401580010042024c23c84f10a2e11ac2ec8107045a089414782910a22072c1d4837f08f2014c2be8b39025e0c740cf832d067a0fac0598210825f144429884f11672043e20684ec812700c401085110a620004278807307ea0a441478b3909da07c4558863302ae074a010c09300422bbc1c887530cb1041e11281e281270084049897b07fa1464315860d07420ff433884210cdd024e23486c0810b25b41128084804300ac07f83fd0a32188c55b86c500020084039809300e60a4428b802b044a11d429981f5075200c41fa828f02aa055c41181711562109c0838893097611fc44d86b8820f092c106896d00a60e242c3819e81270bd4087402180420004039802b045a2fa4083809309be07942d74107805600042998475045a07d41fe85190c5a180431484750945024e23a89548117179c23040018062041c097800102e619da000c12f0002211c2968bd70bf100060978107029200c4288802b0126147c316862f0c02173c000846b08d21dec37d8686800304bc0a4851f0c56175c018808b020e111c1bf814302be11f43c180bf08d2062c16d8000831711a43c0800105ae2aaa0a4c39d029105ce235867e829304bc0a484fb0a3218942f38323108e14b45eb414982e604be0188107005601cc1bf844f0a95041e1fe85190c561834097810702921e5434284210d15041e1ce810702e720b42348bd68293041c2348746825f0ff428c86250bce01cc14281a10d6d043e38a84b10311024e234867d0d021dc2045c0930a2e022c33b835d025e211c04c852d17ae1fda045c479005613c4045867f045a0aba045c093025e00c44bd8847021e147c296846b0c4a1a5c0458786825f14dc5038a90821f117c423852f0a5a1a3c3c5410797aa25ec29688890d021a5a049c02b012603fa05dc0510495024e0158073151208b405d408f89ce024c47a408589ce138426940798fc2186c2f182730139)))) (q (q (ReplayFast.packedGroup 6 0x17e00086c2809702a43d14047801211e401b866101f5002604b804700da289c27885d307ea00a421f8009006e009402f8439084e0ab402584af07d20f8c38a817500fe042445d406d812e017c03680d28013025c023800907ea017c21384f10d96124c2ca82c903c205d42e9404b88f20fd404b843f00be10e421382ad0976012c041409780da011c21f805f08720fd421382ad08f2000420b80230522025c2db803706be008204bc4f107ea11e420b88930ba612bc38a831d008e0a4421f805f000201b421383e30fea170c01b822d04ca099a036c05f012e01b41f185b6812f017c023812d07ea11e420b80230312055404b84af0e92165204bc047025a017c23c83f50002261421f84bb06be025a036c05f008e04b41fa8479082e008c000843f032615fc1818009130a111427885330536001421380bd0cbe1f5a023c43f008e17ec02383e1008e10fc02f843907ea109c156847900da124c257803700960d7c0418001082e0bd419e81230706115c112818905a9048e0008493044a17141374083882a0b8a036c05f08f22ea4023c3f500be109c23c81110106011c44a87f500da1c52088c3e707ba052c25d404780be0fd42138083112a014c21c808307d612bc38a88230b2a11e430f82cf0c3e1c540bb8047052a0442041c43f00be10e41fa8427055a11e41f18083044a2c92088c3f517e2105a02fc05f03a212c408885f70e2904461e681d113be0fd4299847909e2044419d83a90b01017e1e683f508f21c64299805f09621c54088841704e60a540fa817116090446258871502de2fc202fc007079a0fd423c871909e2044425885b90e2a05c402f85d3029e048a088c3f508f2105c0b785b880bf10e421f8005000e0f341fa84790e3213c402f8291022212c42dc871502e2174c0c78acf02fd048e1fa8479059221ac4ef816f082d03be151876681bf182c373407f8f6a03bc2da82b315461534552405783a211ec113878f0a220dfc0d2829f024500ce1f18b32802b284c1a9807f14220fa407e80c501be249c464801500ae01fc50884af09722854502819d02a600cc2bb856d038a093c5cf415382c205940b58a0103c6279203dc099012a01ec1a340df82a6037c070807f1422210c42285c082a701fc508835301fa0fa4509407f80fe0c4c3be407f91920b4c0a98843108a007c4ae80ab00fe26520a9c3130efa249c31a835480ff09c403f82ab0152054c217407f80fe02921aac2d9141d0d4e1a9804f06aa2f7c505435580d6284415b88c885a718d450582d3141d0d4e035877c869b149452943378fea257c2cb4335828216842a3414f878a053a192c39d13f10a7e1bf878f053e12840898323842a0c0a18cca870daa26ba0a5c3eb0756052c01a85ab0631052e2d5814b06330c64190c41505250c6603e88768297025c03e85ab0e45025e21f85ab07d60eac2a285410962052c17a809703261b4432b869d0fb9052e1f58541082e0fdc0a543118a4a26e2185c0070fd10bee1b283ca85f30d8c4ba42e581320b94084897485e70e5c046833707ad0bbe19584eb09c6137427981b3054e0c2c174886c85cf212c56583ea83db07b452188b70b910b8e11282ea859f277c16482cf02fe2b1417184790612014440d84ba85c7013c1fa8479109e01440ac800b14a905fe21f822102fe105421c87c505d6172417e81ec82df12c40b7871484ff296452d82b311b105fe0f0843f006e10e43e2847900021e0c039886b1596013c18481ef05c60c0c10e865b04fe05fc52d42e388f21e0c03981e1087e00dc435804f03de2b2c00084390f8a0b5e11082d58d3a0a0a168c12d02560042140c21b0a1a08920f0c1e10d960a042e18307102616dc2e183e306290a060f083f50d96170c1838479082e21ac1e1867300d220ba13fca1114de2dec54041e18e4a11e427882d5001e0034139828104fe105c168843f060e15bc399837907862b942be81e106fe207456741e18a62078427685550b610b4623c841705ae04ac4ea8563095e0c2446a84b1059a00ac23c843f05b6087416882ea85b7089c10842d585aa0b2a16bcb2b0e660b5654983090ac50b4621c87c48273066409c42c38052008c188421381960a5a101c8df11ca0dc445f41e382262bf41ec87a703c6124c248821283c7078c1ec87a70226080c1d38131006e191c2b182f30b6e0b0c59942038f4e0f6409880370b2a080c2b141e387561e9c0898131006e191c207817504522cac5b683d903c6158c203875a8587013440742bf809a091a15dcb310d890abe1f080bd0f110aa64b188d10156266a14ec86d06290a6605086ae851b01343e64287917e275c15a89d2850724ec45782b5127d09ee31f88150ab909be2e688e484d7077c580426786be03dc04c84d712e9098e288824103ad054e26e8152831f163c5f2818e80431ba434e802084a7233c15688150be900f601e8b27160d08de23e83f90256105a119c4e7130a2ac2118c13f10e108463f585ec83a7144429884f1081a074a103c13707a1044623c879b0222050a101c9df0eb5019623c84f10b0214cc29a806483e718fc3e282ab04f60e0a0f8c50d12a507a629783b30c060d520f2c4f10a22124c24186cb0aba16542c9830706fa0f220f1cac308aa1c5c5b64115865214d42798a270229075618282fa83a70a4419e828f16e9) (q (ReplayFast.packedGroup 6 0x19541e583b7150501260468527010e1374587877f0cba1d6201fc08d0a4e021c26e8ad5007e1dfc369403f95aa196201cc1c10f7d009e45e88f906a223ba00ec5430a7a1664113857501fe009c1f0801d06520abc38483c700ee00fa00ec049044e150c29e859901fe009c1ab801d07d200e42ba82cd00b6125c069822701fe15d424b82a708820f841f4817b0a86089c25d842d12962954082405b8a860074113853d0b3203fc09f83690195012611385430a7a166407f802706ae00741f083e9007206c42ba854509e608bc12586150aae091c00180bf08fe0194024813f06560da41808aa7050a09d40fc811100da15ac33d867d00b619e2024c2a700910196279832d0012077c43c826a80930b4411287d105d5009e00e85430a7a166411381b101fe1514279806500d216744a184dd09d60cb401383eb093e02940248079104e239a03cc943065a0294113821b0f45009e11380ff0a8a009a034c01d0a8614f42cc822701fe002430b40658a8614f42cc8078803b150c29e8599044e06c42ba80ff01f2007438487e507c208540c4861b02be002c105401d8a8614f42cc82270212007403280690fde03fc1ab8575036206240af800f054e0b8a034c01d0212150c29e8599044e06c42a280fb00f601a4003848c80cb007408485430a7a166411381b101fe15141f4807b000e019200ec5430a7a166411380ff0a8a00741f4802787c6139200ec2270a8614f42cc81090aea06c407c80ff006a13cc5ef8111092e0d5c24f8509004e00740404111964a0d5c1a2806d0afd04262a1853d0b32089c3d641058446069c32d81a3088103e6029821500d206ea074c38f076604cc193837303d102ce4d080ab11ad029e215859b13e9026e35682ea80c30234030409388f604c2041ca51059500c623c803080f701ec1a7405587ca044200ec32b065200741ab8055161e0994053809305d21d6c2cd80ed01360bd4334808305b215ec479408391ee270c0558082812703e41d4857280ab086c194857505de13742758357075201d42728597042e060c1e8842d01da00f40048720803b0d5c1d4801d068e1374293825f05de13940c180ec803b0d5c1d4801d09ba03a200ec3a906ae13cc07c80270692186c173852705ea097c049821b03620bbc27280fb03d607ec0c1805501661bbc41a866903320074014873b027205ac576401d8dde0cac27584e709e62ac414b8105080a10542ca873b10e6056c0b08139003a04a2013c027027e02544f5840d161103e61ab83a909c614d43ec808105ce007c02140e9801205ca048c09107261ae2048c35707520ca407c840502e603e420280e901220d5c00180f70436092415d8a608123106c3e9809106ae0ea419482ff0a1a100c59c8a3307fd03a63e9832906ae178c06680e881f3002435e40eb89aa03aa071c00301c500ce035803281d7138c21b40e9874603a2063c473024102de2578ad70ab9025e21f80970dbd02c620a81ef0605025e28b822101e210e411786db09f21abc28c86230b7a0a640fb408392e614944c440038b06000c233849300060f0c229846a8007000c1e180830a12065a041c003080e088c1e183a30a6a1d9c04b80b70d1202c426e84d107061e143e282bf048e01440dc80fb0106087c06880150b82107c42a8a6f12760b7c53140b7812e000c32240b180060f0c1d1868909ba0e0c3c287c50fce087c18c40978006101c1e183a30ac2158c26e849b093a0e0c3c284b30fe5020e06786fe807f21542e840038786000c1b380f904aa014a001c04f00a2020c1e18851074603dc001803f05fa0c1452880eb07d6137415781ff006a0b5a041c3c3074614d4113820f010603dc04b838301620b1418480bd0ac6002c002827d04c221a44a5818881630e8c1e180f7044e02c408c84d106ce1582058c3a30786020c04b87f30705025e19880bc81070f0c1d18785070e055c26a832f06121d74165407f873a0a2c4d683ee80cb12e4246405f887e00da023c9df15b50026032843f044a019402f8415008e0f9c00483ab016e0e8c2ba82cd05b9019602383e708f20f941ee814b09760eac1d4826104d2158c17240478012011c02f80f901ee0a8403f85db00c901fe29a84ad00850196023806508f2017c20a8b2b00fe0fa425d892d05d60ac40a2407f80be011c595843900ca11e420a807f07d612ec3d9887680ff011c07b84f108f2017c59580f90542105421c831b01061fe402181ec808f13c423c8047012e017c03f808300862b441f4843f045a036c11281ff1051020e18d80090e6501fe023809700fe020a04bc43f00be18f401c80b080ff00245dc85bb00561d9403f408389e2010c14d8047063a03ea023c439087e020c023843f00be025c2788479010612ec298849d030a0a6c063822500be034e20a82dc818f002423c8a1703c211ac123409780be11e404184bb082a10fc00484f1012e126c33587330072089416e4097810610e421f80468107017c20a843f09621eec04187bd02f61fb404b8563006e1fba04bc09700be105425887bb01061ef40bd87ed018e157c14082dc818f031c02f84150f76020c3de817b040d031e1f0805f082a10e40f980ec812f017c00484150f76020c3de817b026e1cca041c5bf0bbe0b7c2cf405f887e017a03fc3e707c60c6c3d0878880db0a0c14380c71181) (ReplayFast.packedGroup 6 0x17c113804f092a17b446a800700760062015c00100be0744113800908fa12bc0208237051a00ac02789910bda16540af402b80120c5200dc43f008e006c21f80c9006e289400080090056165459b8070805700ac014800100be11f427882270a8e00dc5128047081e010411b8439087e002419c83af04662b72023c037144a010411b802b001201cc146815e8083000402f841507020c0a01bc43f0442000401581b7049a03c2015c00103a211f402f82da805300dc01484af005602e421f800906c6026405f402984be00a201bc2270a6a13c4512847d00561c12014c02b01e211f405c81d1001200a410c835915c20c5425d8439102a03f4031830300ca21da000c047000200a621f80c8800300a421c81d1001211f421f8047000212ec1108361102a2c92000c00103a2002427886fd08fa14c4378843f015a031404e803701462d7a01bc30307020282000c04703a2017401b85170002023a01bc439001210fc020400180520024023809708fa0174000812b006e012c512405d89e2017437e4029848613c437e81d1017200ac014809d00ce028e1fa8427148502760e88837081100a601580b90486074411385b70052019e4348b5f088d012e189871f0d7100de0e782788037074423e85330a6214d425680370036019c5b1404780ae008621f802106fe10e404e8047103a07fc051804a813b144421c827b008e105428888770b9207e42af4021801200841ae404b8042002421f8359008e07fc40088a8808f0084004843f08720004020c7fd0da22de407782b88043011c21f8041004211e4004843904a6012c04e8115016e025425d409d88f20084025843f0012105c27382bd01fd012e05e843f0872207c00480010ece000414286ed0d4a1b7c1cc8aad0a5a17543324047887e010401080bd08f2002425888c5026e157c2ae83c9035e0e941948955071208b442f8247057a074c3bf404188f2143c0108253017a1444111850900121c444628041078e0ec410e86df01de21d41cc8848808302f401088c50a1e1444284847904a6087411182f701de29b2010c047052202f4004853109e210e421f840d103e008426e84eb0652031417088730316051a010c43f008e1034010828f052214c427880410686012c2888b74809708840254041801210fc0738021808e10e421f881f00022cb423c812f052201041a28020808f11e409780bd008e0e9419485d108c6277c04e4047808e12bc004847901a604bc21f81a904be0d843cc40d380121cb402384390a122054004809586c221da023c00908f2036441c843f008e035c26e812f03fe025406940d7818a035a06cc009018a11e426d80d78abe157457382610839011e05e80d709b61574023855f0012031423c812f15ce10740b3825d099e0b7206bc94f087e11e400480c510c2036413084bb15ae035c2d440d9801211e4430843f0abe035e26e80d386c20d2a05ec00907ea1b2c06980d7017a20e45f8880f144e0c3205ec0d708f2034c09786e10d960a440f08afd0016047c05e82610bd61c242ac840281af00240f286cb0dc21f8c0f040d38dc21b2c1fa80d31072044c57e81e081a7002421f86cb0872207c06985b7088e16e2069c28d15120562062c0510486127441f40bf85f2238c26b803506422062059c3c5066d02b602b80c8814308dc039886881270a8c4fd408d8a4a0baa043cae90666057a040c4af13e901e618f8b33133d01de0098804807b0864120803c80db0d5c009406980262ae201ec509032200f40eb402f8b4e00bc0b489ee80cf0a8431e843904a1017600483ae808b0bf4033831e807325944ce80ab11a500c611f8052805311ec0e8821080332ff40c94017805210541094013961e004c05686a88027193c0098017075a18843e44017802613bc0188039008a1b1c587865d002610ec00c84ef049e097c13480a901ee005c3a084ff01d10116587810f0649006628185070d61004e01c8229161e13bc127825f04d202a407980f70032005c05080130606038431087ae8027058406284ef0c4201740348013116602ac02280dd0f5d01a60598969149e03344be818d139e2824089836f1461004e00981950332066c59a8a18802725e40098134802f05840628811136a26840cd8017132622f402e8a1d123901760c38276802f066c40880c5002e247406c827702f222f402e82a8803302a4062813100d2264c4da89a10336005c48e80e101b200641a781ab136d01a644580a105320e640cf86b304f22c1a032c415005208f4098405b8826024a02ac3fb08562b4c22d403f925a1fe451240398072142c2e488cf133100e62858b2d00720a8c5384039887e149c26e803f00aa019401c850b15aa2c3c02d8161026201a4397879d01be076c2378833022d01a60e686e280cb0e341a387fc80b700fc29384f509b2142c56a86db0dd61a8c11383b713da03c41c6822f0aa5015628580550d4610fc14280390a162c3c35886e303b6049c0f34055887e0a4c01f8ad5161e01540b683ad0ed603c202ac055007e142c56a847b01e2074418a80d680ab00fc29384d9054a2b8201fc52709ba00fc1d480f7087e05ca024c4ef040211ec0e88054807f03dc04c8b0f009500e6293808709ba2c3c01f834b087e00e201fc03f018a129201fc03f00920234293808709ba2b5432880810c36))) (q (ReplayFast.packedGroup 6 0x56026800d00260054086834300c2013400a806d00d6221200ac01b009a0034009843d165a10fc0988001021a0d0c1a2833d004201b4127852100ce02a42c48015023600a402c808710fe013c01c84cb01be0bb41dc88af033205ac59f4029896e018a00dc04d087a0034009801b0a1a04341a2833d004201b421f86d7015a00a427481c102f900a6026858902621434086804b00ca28b4052802900a90036026802b008210f40098525004201b400082fb005e0bac31a82ab001a030402b402f809a01b401085e480570134010806d00262b8421e813f0556149418a82ea8053021c43f80df076a132a010c04d0026149408686f1096a013400983ad0a4a10f401082eb0c6a18fc155803b06020bac31a80cd006e00ba010c04d075a08a4009802100661902010c04d0a76004c1a2833d075a08a40368525082212d403989ed096e008402d815d01ca00ac4b6802902360c5c34f4053965a233c52c82b714bd011606680fe804b01341d683a900a5008e21f804c8007011429e8025009a0ea4036800306ae10f421f81730e42070426e84eb156201c403b8023014a06b44738b5d01f50096026854307520d5c1a7807b0fb208c4076830b17f6007c01284dd09ce00d4040843d00ee12bc25c81ad08b6062443488e6808b013421f804d06ae0ea43d284e302e500ee01a8068802300ec03c8045002100be19f80cd005e01a2043c8c3131e02ac4ab404f856a1e7c4b7402b85e2008c067802b00f20a5c17d8271009d015e0178037806e0adc101404f805e080c15a8a7313a60dc4536404993d60d1a01dc04900ae01e2017c08714ed006602781d48013028401d80f7012a002400c8013011604c442e801905260a2401740a181ee025400c803300250256036804c810f29fc1b889d680d300f40344083806a00f41a4408185fa172a03ec36507a101e61c486b880bf0b1435c4057858e1ae2024c32f0d71011619886b8807b0e9435c403b80920132003c0070585008621f87208003021c35d800100760134284843f00421af41cc8699038e0f5a010c04d087e0084046853108f608ac3d786310e020e343a1874503421ae201dc04d010e000435d850905e50006000803b01010006000801b0d6900860008045011a00842208087007a03fa029c01301fd01160008057010e03fa000c03b0002013428480870e5a102c0cb403b80560132000c04d0a1201dc0268001160e021c01582bf0205000602680010076142421f808d0a62011419483a50712025406880b480771424298803b01050116043835a80030134284848304da01140298001057d01160268509090611cc04385310ebe01f42db804500f2017c15f407d80fa1ffa022c04d087e04c4284875f0fb6120c239808d010e14c42db8079008a0afc05080290d3e1a8c09286a0811b10f4026408780060132042c47b0581006600c84d68103006439e404d80321b0a01ac3290d71006628f81d9003200d435e40418ba21ae201ac0af006a147c3138040806b052401a822b009901a61c186b880ab1c2435c404d88f6028a01bca6b14ca0dc44e84003817a000a00ec40d0095000e034803700062cb413880a680070074583898107ba09e407a8b070026000c298822d0169007602689f5048a10d456a8003003a09140fd804d13ea07ac3f6873b0dde0f1441a8139042a06fc334404d8ab612bc042403795aa004c284821b06fe10f40e586ad086603b200ec7a7000700dc4fa80030472007201bc4af003b00dc00e804d0196166c49689f4809b10ec3564037803a00dc00b80ec806f00dc1ef8080806f0134356843b003a013435681bd006d01361ab843f0526023200ec01d0a12072c2be404788f6017200ec0b9016e14240c4801d008e112c1ab85a3000614c42b48086808f000c059401d863a11ec02680b9003a02dc0c4804700aa1404076404d86ae013405c81890006142429880e3010d014e02987f5157501560de80030a1214c4076842b00aa10942188b0701d60ce402540b9817202f61ab8509087e0a4c21e827b07d2023205cc531012e004c3d640b78a8204ea00ec189010a0f141ee80030a120cdc026853101c6057c0438721003a083a042c14b13e900ee01d8084810f00ec04340b5807612aa058c03b036502b601d80b4814700ec39840a18076095a04ec03b0ea1026e01d85fc812f00ec14d40958076041a047c03b040901f601d825880e700ec0a04071807608ea033c03b0e7d019601d837480c700ec2c040618076170202fc03b15c9017601d8546809700ec2764047807619aa020c5dd0d7100fe1558b2d0239006e10c8263003600f201dc9c909e213cc14981ab111d00de06582a6806714940864031873a0182017c52513e500ae21f802b087a004c000863f00660234284801309de14c4390829303820cf401e838a805710f4015898104be27d4257809a80572604009825b13ea13bc298843f05260d0c255401b885a253a000c0010a1e072430384a7003500a62d3802f02c624c2000c02900021102014c493129e2c1c4fa82431016006e0c085b68003000405e401980121aea000c00908fa13c411381d1000200a400d843f0872017c01584bb003200dc0188335075e02c41b08231007e025201bc47d03a200ac25d843f001201f404a804d00321054191401988fa074401584bb0002) (q (ReplayFast.packedGroup 5 0x140118131008600bc20c8699018e1af40938092800b11fc021847708020584015802f007212042428487083215241518019008a00b400a84e9000a01440a18a1f021628f401f8029042e2a345fd896d014a08d44bf89dd00de2fbc04483ba800b11fc20c8487090a010c151802f08ee0064022802d002a10040b08481136600bc2a484b90016070c59e85ad013e0efc5c58037154605444b680a5041201f451e800507b61164008401588ee006401181610a6600ac017854908ba00a400a89b30972002c59e809f046a00fc04d89b0802b11dc22d82fd060e017c0348075003e005200cc2ad029a0062022c2a311dd010e240852b00461b9409e81fd0d9e0e6403286dc807307ac004400b809a002a01bc063001500be017800a805700cc00440138046004a010c41100b9007e025807100e5004e1a0802502e6036c517801f0086004c25b805c8027002c390889f006e0d04012817301b628bc00f80430026011c04e854f0d31006e041802100a900561498001000606ac3b940098012002a007c00b005e03b2005c0010016008c00d8059001e0a4c015400f811a043415682ab029a003c0478014805700ac00583e905d5003e046810d001e0ab200ac01b006601a400a400b811a002a00ac09b0419003e00d805100d2015a005c00b007200aa005c01b00560d6c019810d00ce0054005800f03ba0aac0be82eb067a02b200ac143008a006c00a80a4808b013c00dc0a9011a014c000801b00b6011413f4053804600040158293068a006c02d858a808b014c46c402b8056011400d806c805700cc015404f809e083203aca9511d20ad45464073955223e415a8aa280e30ecc35d406d80b62982003c007053901a600380ba809b0d340264067800e1fea032c0910099018e188804c80b7001c15d405983e2013202bc1010099013e003824a80970ba4026404980ea0132022cad500990106003886c807f001c2c74039800e2e7a01bc523009900ce286804c8063001c07d402f8a4a0132015c527009900a600386b48043001c022401b800e092200bc025006a01240414015809a001c005814304962c4a009c04d08e61902001c0230dce11b400986d300061aec1cc8317036a18ea001c04d06ae1884144843d0dd600341518a97002e27ec30582a50005004e144846d00610036012803e8013086c003c04d00261494026800700260034004835a801b001c00a8099011a006c45a8973001a2cb446788168037013400983e900d603f400ac04d000e004c07b835a801b22d415a896e800f01340098525000e003401082f4800f00540268013001a0d0c0b68227087e11ec0e880070109) (ReplayFast.packedGroup 3 0x8d0d7e000401186bc800301fc35b8001005e0094001834700260d22001c00500d600c42718007012e138c0048033000a13ac05880070092002c3db802f004a018406d80230006037c1de89c51056009a001c023026227fc1de8002801700240028881007a00d4017800b0106003403c80c301aa0182006c03d006a00bc17f8347110200cc1398b39003a005a005c03d006a00bc17f83470106220402a803b138203541398021002d0016002802f0016020a002c003011a00bc006801f00fa0c3c35f82a3000a2a92003c6bb07a6023402083cf055a00bc00d801f07a6001a005c08d001a004c00740058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22165 : (runProg 6 (evenMask 217) (s22165,get4 s22165 0) p22165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h100 h102 h107 h116 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4133 u20 20) u29 29) u84 84) u93 93)
  have u67 := (R (R (R (R Z4134 u20 20) u29 29) u84 84) u93 93)
  have u5 := (R (R (R (R Z4135 u20 20) u29 29) u84 84) u93 93)
  have u69 := (R (R (R (R Z4136 u20 20) u29 29) u84 84) u93 93)
  have u12 := (R (R (R (R (R Z4754 u20 20) u29 29) u76 76) u84 84) u93 93)
  have u36 := (R (R (R (R (R Z5103 u20 20) u29 29) u84 84) u93 93) u100 100)
  have u43 := (R (R (R (R (R Z5106 u20 20) u29 29) u84 84) u93 93) u107 107)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s22165 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6188,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1375,(R Z7568 u28 28),Z1375,Z1375⟩,(R u121 Z2551 121),Z3762⟩,⟨⟨(R u65 Z428 65),Z6572,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),(R Z7762 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2836,Z5014⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z6887,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,(R u71 Z2012 71),(R u57 (R u43 Z3030 43) 57),(R (R Z5233 u29 29) u93 93)⟩,⟨⟨Z1116,Z7158,Z1116,Z1116⟩,Z2336,Z3388,Z5779⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7618,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2634 u52 52),Z3854⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z6664,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u36 Z1771 36),(R Z7823 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2865,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z6949 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2083,(R u116 Z3105 116),(R (R Z5427 u29 29) u93 93)⟩,⟨⟨(R u7 Z1143 7),(R Z7244 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u38 Z2368 38) 62),Z3519,Z5868⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6408,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1586,(R Z7674 u44 44),Z1586,Z1586⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3879⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6773 u68 68),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R Z1897 u5 5),(R u57 Z2940 57),(R (R (R (R Z5111 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z6997 u28 28) u44 44),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2171,(R u126 Z3207 126),(R (R Z5544 u29 29) u93 93)⟩,⟨⟨(R Z1203 u20 20),Z7282,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2425,Z3608,(R Z6012 u68 68)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6472,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1640 80),(R (R Z7737 u28 28) u44 44),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2770,Z4956⟩,⟨⟨(R u80 Z693 80),(R (R Z6843 u28 28) u68 68),(R u80 Z693 80),(R u80 Z693 80)⟩,(R u38 Z1940 38),(R u121 Z2958 121),(R (R Z5177 u20 20) u84 84)⟩,⟨⟨Z1076,Z7112,Z1076,Z1076⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z3260 u128 128),(R (R Z5573 u29 29) u93 93)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z7384 u44 44),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u80 Z2487 80),Z3672,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1386,(R Z7584 u44 44),Z1386,Z1386⟩,(R (R Z2582 u52 52) u58 58),Z3780⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6584,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u38 (R u36 Z1724 36) 38),Z7770,(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,(R Z2848 u56 56),Z5019⟩,⟨⟨(R u1 Z817 1),(R Z6891 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2019 71),(R u121 Z3045 121),Z5294⟩,⟨⟨Z1123,(R Z7163 u44 44),Z1123,Z1123⟩,Z2346,Z3443,Z5788⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6276,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1542 126),(R Z7623 u44 44),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 Z2644 116),Z3861⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z6700 u44 44),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7843 u44 44),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2877,(R (R (R (R Z5088 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R Z887 u20 20),Z6965,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u121 Z2115 121),Z3124,Z5468⟩,⟨⟨(R u7 Z1149 7),(R Z7252 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2386 126),Z3525,(R Z5964 u68 68)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6420,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z7692 u28 28),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,Z2732,Z3885⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z6808 u28 28) u68 68),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,(R (R Z1919 u69 69) u102 102),(R u57 Z2944 57),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),Z7022,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2185,Z3211,(R (R Z5549 u29 29) u93 93)⟩,⟨⟨Z1210,Z7326,Z1210,Z1210⟩,(R (R Z2449 u79 79) u107 107),Z3613,Z6030⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6496 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z7744 u28 28) u44 44),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z6852 u44 44) u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1981 7),(R u121 Z2962 121),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z7124 u44 44),Z1082,Z1082⟩,Z2299,Z3321,(R (R Z5580 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7502 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u80 Z2498 80),Z3712,Z6128⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6220 u44 44),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1390,(R Z7592 u28 28),Z1390,Z1390⟩,(R u116 Z2598 116),Z3805⟩,⟨⟨Z473,Z6620,Z473,Z473⟩,⟨Z1758,(R Z7783 u44 44),Z1758,Z1758⟩,(R u120 Z2852 120),Z5036⟩,⟨⟨(R u65 Z840 65),Z6895,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2024,(R u121 Z3057 121),Z5308⟩,⟨⟨Z1127,Z7209,Z1127,Z1127⟩,(R u62 Z2354 62),Z3452,Z5834⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6356,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1560,(R Z7639 u44 44),Z1560,Z1560⟩,(R u116 Z2649 116),Z3866⟩,⟨⟨Z606,(R Z6725 u68 68),Z606,Z606⟩,(R u36 Z1819 36),(R u120 (R u116 Z2911 116) 120),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6982 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2128 121),(R u126 (R u121 Z3151 121) 126),(R (R Z5511 u29 29) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z7258,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3563,(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6432,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7712,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2744,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u80 Z681 80),(R (R Z6825 u44 44) u68 68),(R u80 Z681 80),(R u80 Z681 80)⟩,(R Z1923 u69 69),(R u121 Z2949 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R Z1047 u5 5) u29 29),(R Z7027 u44 44),(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,(R u43 Z2207 43),(R Z3233 u64 64),(R (R Z5562 u29 29) u93 93)⟩,⟨⟨(R u120 Z1223 120),(R Z7354 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2453 u79 79) u107 107),Z3620,Z6052⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R (R Z7750 u28 28) u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u38 Z2792 38) 62),(R (R Z4975 u29 29) u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z6869 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1990 7),(R u126 (R u121 Z2996 121) 126),(R (R Z5208 u29 29) u93 93)⟩,⟨⟨Z1104,(R Z7131 u28 28),Z1104,Z1104⟩,Z2310,Z3337,Z5613⟩,⟨⟨Z1358,(R Z7518 u44 44),Z1358,Z1358⟩,(R u57 Z2512 57),Z3718,Z6146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1427,(R Z7601 u44 44),Z1427,Z1427⟩,Z2613,Z3825⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6644,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1763 u102 102),(R Z7804 u44 44),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 Z2856 120),(R (R (R (R Z5059 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z849 65),Z6900,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u38 (R u36 Z2043 36) 38),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5423 u29 29) u93 93)⟩,⟨⟨(R u7 Z1135 7),Z7232,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u38 Z2362 38) 62),Z3501,Z5848⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6380,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1577 u29 29),Z7661,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u120 (R u116 Z2693 116) 120),Z3875⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z6744 u44 44) u68 68),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 (R u116 Z2923 116) 120),(R (R (R (R Z5107 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6993 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2161 u58 58),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5516 u29 29) u93 93)⟩,⟨⟨(R u71 Z1172 71),(R Z7274 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2411,Z3569,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6452,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1634,(R Z7733 u28 28),Z1634,Z1634⟩,Z2764,(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),(R (R Z6839 u28 28) u68 68),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u38 Z1928 38),(R u121 Z2954 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z7089,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R (R Z2289 u100 100) u107 107),Z3256,(R (R Z5567 u29 29) u93 93)⟩,⟨⟨Z1235,(R (R Z7358 u28 28) u44 44),Z1235,Z1235⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3658,Z6076⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6546 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),(R (R Z7755 u28 28) u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u120 Z2809 120) 126),Z4983⟩,⟨⟨(R u80 Z804 80),(R (R Z6878 u44 44) u68 68),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u7 Z1996 7),(R u57 Z3020 57),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨Z1112,Z7139,Z1112,Z1112⟩,Z2323,Z3382,Z5767⟩,⟨⟨Z1368,Z7533,Z1368,Z1368⟩,(R u121 Z2542 121),Z3754,Z6160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6192,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1378,Z7572,Z1378,Z1378⟩,Z2556,Z3763⟩,⟨⟨(R u65 Z430 65),Z6576,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,(R (R Z7763 u28 28) u44 44),Z1706,Z1706⟩,Z2839,Z5015⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z6888,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,(R u71 Z2013 71),(R u57 (R u43 Z3032 43) 57),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨Z1118,(R Z7159 u44 44),Z1118,Z1118⟩,Z2342,Z3390,Z5781⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6268,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7619 u44 44),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u116 Z2640 116),Z3858⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z6672,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u43 (R u36 Z1773 36) 43),(R Z7827 u44 44),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,Z2866,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z859,Z6953,Z859,Z859⟩,(R u57 (R u43 Z2086 43) 57),(R u116 Z3106 116),(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R u7 Z1145 7),(R Z7248 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2377 126),Z3521,Z5871⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6410 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1588,Z7675,Z1588,Z1588⟩,Z2719,Z3880⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z6796 u28 28) u68 68),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,Z1909,(R u57 Z2941 57),(R (R (R (R Z5113 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7003,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2173,(R u126 Z3208 126),(R (R Z5545 u29 29) u93 93)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z7283 u44 44),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2430,Z3609,(R (R Z6016 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z6476,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1643,(R Z7741 u28 28),Z1643,Z1643⟩,Z2771,Z4961⟩,⟨⟨Z695,(R (R (R Z6844 u28 28) u44 44) u68 68),Z695,Z695⟩,(R u38 Z1945 38),(R u121 Z2959 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨Z1077,(R Z7114 u44 44),Z1077,Z1077⟩,(R (R Z2294 u76 76) u100 100),(R Z3261 u128 128),(R (R Z5576 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7385,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u80 Z2489 80),Z3675,Z6104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1387,(R Z7589 u28 28),Z1387,Z1387⟩,(R (R Z2586 u52 52) u58 58),Z3782⟩,⟨⟨(R u12 Z453 12),Z6592,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u36 Z1726 36),(R Z7772 u44 44),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2849 u56 56),Z5020⟩,⟨⟨(R u1 Z823 1),Z6892,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2021 71),(R u121 Z3046 121),Z5297⟩,⟨⟨Z1124,(R Z7167 u44 44),Z1124,Z1124⟩,Z2347,Z3445,Z5821⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6284,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u126 Z1546 126),Z7624,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2645 116),Z3862⟩,⟨⟨(R u12 Z548 12),Z6708,(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u120 (R u116 Z2905 116) 120),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z897,(R Z6972 u28 28),Z897,Z897⟩,(R u121 Z2117 121),(R u62 (R u57 Z3125 57) 62),Z5484⟩,⟨⟨(R u71 Z1158 71),(R (R Z7253 u28 28) u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2390 126),Z3545,(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6424,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1603 u79 79) u93 93),(R (R Z7693 u28 28) u44 44),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,Z2735,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z6812 u68 68),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,(R (R Z1920 u69 69) u102 102),(R u57 Z2946 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z7023 u44 44),Z1023,Z1023⟩,Z2186,Z3229,(R (R Z5550 u29 29) u93 93)⟩,⟨⟨(R u120 Z1212 120),Z7337,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2450 u79 79) u107 107),Z3615,Z6032⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),Z6508,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1654 u128 128),(R Z7745 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u62 Z2781 62),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6859 u44 44) u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1984 7),(R u121 Z2963 121),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨Z1088,(R Z7128 u28 28),Z1088,Z1088⟩,Z2304,Z3322,(R (R Z5582 u29 29) u93 93)⟩,⟨⟨Z1341,Z7506,Z1341,Z1341⟩,(R Z2501 u128 128),Z3713,(R Z6132 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6224,Z35,Z35⟩,⟨Z1391,(R (R Z7593 u28 28) u44 44),Z1391,Z1391⟩,(R u116 Z2599 116),Z3822⟩,⟨⟨Z484,Z6628,Z484,Z484⟩,⟨(R (R Z1759 u100 100) u102 102),Z7784,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u120 Z2853 120),Z5043⟩,⟨⟨(R u65 Z843 65),Z6896,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2030,(R u121 Z3059 121),Z5309⟩,⟨⟨Z1128,(R Z7211 u44 44),Z1128,Z1128⟩,(R u62 (R u38 Z2356 38) 62),Z3489,Z5837⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6363 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1562,(R Z7646 u28 28),Z1562,Z1562⟩,Z2651,Z3868⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z6727 u44 44) u68 68),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u36 Z1822 36),(R u120 Z2914 120),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z6986,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2131 u107 107),(R u126 (R u121 Z3155 121) 126),(R (R Z5513 u29 29) u93 93)⟩,⟨⟨(R u71 Z1167 71),Z7259,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2402 43),Z3564,(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z6436 u44 44),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7714 u44 44),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2757,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u80 Z682 80),(R (R Z6829 u28 28) u68 68),(R u80 Z682 80),(R u80 Z682 80)⟩,(R u38 Z1925 38),(R u121 Z2951 121),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z7047,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,(R (R u43 Z2210 43) u44 44),(R Z3234 u64 64),(R (R Z5564 u29 29) u93 93)⟩,⟨⟨(R u120 Z1224 120),(R Z7355 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2454,Z3653,Z6056⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6532,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R Z7751 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R u80 Z798 80),(R (R Z6870 u44 44) u68 68),(R u80 Z798 80),(R u80 Z798 80)⟩,(R u7 Z1992 7),(R u126 (R u121 Z2997 121) 126),Z5218⟩,⟨⟨Z1105,(R Z7132 u28 28),Z1105,Z1105⟩,Z2313,Z3372,Z5761⟩,⟨⟨Z1359,(R Z7523 u28 28),Z1359,Z1359⟩,(R u57 Z2518 57),Z3719,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6252,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7606,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2626,Z3830⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6652,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z7808 u44 44),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u120 Z2859 120),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z6911,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u120 Z2064 120),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R Z7234 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2364 62),Z3505,Z5852⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6392,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1578,Z7667,Z1578,Z1578⟩,(R u116 Z2694 116),Z3876⟩,⟨⟨Z632,(R Z6758 u68 68),Z632,Z632⟩,Z1871,(R (R u120 Z2928 120) u128 128),(R (R (R (R Z5108 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6994 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R Z2162 u44 44) u58 58),(R u126 Z3197 126),(R (R Z5517 u29 29) u93 93)⟩,⟨⟨(R u71 Z1174 71),Z7278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2412 43),Z3570,(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6456 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1635 80),(R Z7734 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2766,Z4927⟩,⟨⟨(R u80 Z690 80),(R (R Z6840 u28 28) u68 68),(R u80 Z690 80),(R u80 Z690 80)⟩,(R u38 Z1930 38),(R u121 Z2955 121),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R Z7091 u44 44),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3257,(R (R Z5568 u29 29) u93 93)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z7364,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2482,Z3663,Z6080⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6548 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),(R Z7756 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u120 Z2813 120) 126),Z4985⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z6880 u44 44) u68 68),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,(R u7 Z1997 7),(R u57 (R u43 Z3021 43) 57),(R (R Z5228 u29 29) u93 93)⟩,⟨⟨Z1113,(R Z7148 u44 44),Z1113,Z1113⟩,Z2325,Z3384,Z5770⟩,⟨⟨Z1372,(R Z7548 u44 44),Z1372,Z1372⟩,(R u121 Z2544 121),Z3756,Z6168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6196 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1381,(R Z7578 u28 28),Z1381,Z1381⟩,Z2560,Z3776⟩,⟨⟨(R u65 Z431 65),Z6578,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R (R Z7765 u28 28) u44 44),Z1712,Z1712⟩,Z2842,Z5016⟩,⟨⟨Z811,Z6889,Z811,Z811⟩,(R u71 Z2016 71),(R u57 Z3033 57),Z5273⟩,⟨⟨Z1119,Z7160,Z1119,Z1119⟩,Z2344,Z3433,Z5784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6270,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7620,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u116 Z2642 116),Z3859⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z6680,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1777,(R Z7829 u44 44),Z1777,Z1777⟩,Z2868,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6955 u44 44),Z864,Z864⟩,(R u57 Z2089 57),(R u116 Z3117 116),(R (R Z5430 u29 29) u93 93)⟩,⟨⟨(R u7 Z1146 7),(R Z7250 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2380 126),Z3522,(R Z5956 u68 68)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6412 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1597,Z7677,Z1597,Z1597⟩,Z2723,Z3881⟩,⟨⟨Z652,(R Z6800 u68 68),Z652,Z652⟩,Z1911,(R u57 Z2942 57),(R (R (R (R Z5114 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7012 u44 44),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2177,(R u126 Z3209 126),(R (R Z5546 u29 29) u93 93)⟩,⟨⟨(R Z1206 u56 56),(R Z7287 u44 44),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2435,Z3610,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6484,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u80 Z1644 80),(R Z7742 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2772,(R (R Z4966 u29 29) u93 93)⟩,⟨⟨Z703,(R (R Z6845 u28 28) u68 68),Z703,Z703⟩,(R u38 Z1950 38),(R u121 Z2960 121),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z7118 u28 28),Z1079,Z1079⟩,Z2295,Z3318,(R (R Z5577 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7491 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u80 Z2493 80),Z3677,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1388,(R Z7590 u28 28),Z1388,Z1388⟩,(R u116 Z2589 116),Z3789⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6600,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u38 Z1729 38),(R Z7778 u44 44),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R Z2850 u56 56),Z5030⟩,⟨⟨(R u1 Z828 1),Z6893,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u71 Z2022 71),(R u121 Z3048 121),Z5299⟩,⟨⟨Z1125,Z7182,Z1125,Z1125⟩,Z2348,Z3446,Z5822⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z6292,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7633 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u116 Z2646 116),Z3863⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R Z6713 u68 68),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u120 Z2908 120),(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z909,Z6976,Z909,Z909⟩,(R u121 Z2119 121),(R u62 (R u57 Z3129 57) 62),Z5493⟩,⟨⟨(R u71 Z1161 71),(R Z7254 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2393 126),Z3546,(R Z5976 u68 68)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6426,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1605 u79 79) u93 93),Z7699,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,Z2738,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u80 Z679 80),(R (R Z6814 u44 44) u68 68),(R u80 Z679 80),(R u80 Z679 80)⟩,(R (R Z1921 u69 69) u102 102),(R u57 Z2947 57),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z7024,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2187,Z3231,(R (R Z5559 u29 29) u93 93)⟩,⟨⟨(R u120 Z1217 120),Z7347,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2451 u79 79),Z3616,Z6040⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6512,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1659,(R Z7748 u28 28),Z1659,Z1659⟩,(R u62 (R u38 Z2789 38) 62),(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6864 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1986 7),(R u121 Z2964 121),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨Z1089,(R Z7129 u28 28),Z1089,Z1089⟩,Z2306,Z3326,(R (R Z5583 u29 29) u93 93)⟩,⟨⟨Z1352,(R Z7508 u44 44),Z1352,Z1352⟩,Z2507,Z3715,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6232,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1392,(R Z7596 u28 28),Z1392,Z1392⟩,(R u116 Z2602 116),Z3823⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6632,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7787 u44 44),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u120 Z2854 120),Z5046⟩,⟨⟨(R u65 Z845 65),(R Z6897 u44 44),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u38 (R u36 Z2031 36) 38),(R Z3069 u107 107),Z5312⟩,⟨⟨Z1129,(R Z7217 u28 28),Z1129,Z1129⟩,(R u62 Z2358 62),Z3498,Z5839⟩⟩,⟨⟨⟨Z287,(R Z6364 u28 28),Z287,Z287⟩,⟨Z1563,(R (R Z7648 u28 28) u44 44),Z1563,Z1563⟩,Z2656,Z3873⟩,⟨⟨(R Z621 u5 5),(R (R Z6738 u28 28) u68 68),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u36 Z1825 36),(R u120 (R u116 Z2916 116) 120),(R (R (R (R Z5102 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6988 u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2157 u44 44) u58 58),(R u126 (R u121 Z3156 121) 126),(R (R Z5514 u29 29) u93 93)⟩,⟨⟨(R u71 Z1169 71),(R Z7261 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2404,Z3566,(R (R Z5992 u28 28) u68 68)⟩⟩,⟨⟨⟨Z334,Z6440,Z334,Z334⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7719 u44 44),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2758,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z684,(R Z6833 u68 68),Z684,Z684⟩,(R u38 Z1926 38),(R u121 Z2952 121),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨Z1053,Z7062,Z1053,Z1053⟩,(R (R u43 Z2212 43) u44 44),Z3254,(R (R Z5565 u29 29) u93 93)⟩,⟨⟨(R u120 Z1228 120),(R Z7356 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2475 u44 44) u64 64),Z3654,Z6060⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z6543 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z7753 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2803 126),(R (R Z4978 u29 29) u93 93)⟩,⟨⟨(R u80 Z799 80),(R Z6871 u68 68),(R u80 Z799 80),(R u80 Z799 80)⟩,(R u7 Z1993 7),Z3018,(R (R Z5222 u29 29) u93 93)⟩,⟨⟨Z1107,(R (R Z7133 u28 28) u44 44),Z1107,Z1107⟩,Z2316,Z3373,Z5764⟩,⟨⟨Z1360,(R Z7525 u28 28),Z1360,Z1360⟩,(R u121 Z2538 121),Z3735,Z6152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6256 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7612,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2631,Z3833⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6654,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1765,(R Z7812 u44 44),Z1765,Z1765⟩,(R u120 Z2860 120),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6913 u44 44),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u120 Z2076 120),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5425 u29 29) u93 93)⟩,⟨⟨(R u7 Z1139 7),(R Z7238 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u38 Z2365 38) 62),Z3506,Z5856⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6400,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1579 u29 29),(R Z7669 u44 44),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z6760 u44 44) u68 68),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,(R u38 Z1876 38),(R u57 Z2938 57),(R (R (R (R Z5109 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6995 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2164,(R u126 Z3199 126),(R (R Z5519 u29 29) u93 93)⟩,⟨⟨(R u71 Z1175 71),(R Z7279 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u43 Z2413 43),Z3572,(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6460,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,(R Z7735 u28 28),Z1637,Z1637⟩,Z2767,Z4929⟩,⟨⟨(R u80 Z691 80),(R (R Z6841 u28 28) u68 68),(R u80 Z691 80),(R u80 Z691 80)⟩,(R u38 Z1931 38),(R u121 Z2956 121),(R (R Z5174 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z7097 u28 28),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,(R (R Z2291 u76 76) u107 107),(R Z3258 u128 128),(R (R Z5570 u29 29) u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z7379 u44 44),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u80 Z2484 80),Z3666,Z6084⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6552 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),(R (R Z7759 u28 28) u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2816 126),Z4987⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z6884,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,(R u71 Z2007 71),(R u57 Z3022 57),(R (R Z5230 u29 29) u93 93)⟩,⟨⟨Z1114,Z7152,Z1114,Z1114⟩,Z2332,Z3385,Z5772⟩,⟨⟨Z1373,(R Z7557 u44 44),Z1373,Z1373⟩,(R u121 Z2548 121),Z3759,Z6172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1384,Z7582,Z1384,Z1384⟩,(R (R Z2581 u52 52) u58 58),Z3778⟩,⟨⟨Z440,Z6580,Z440,Z440⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z7767 u28 28),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,Z2843,Z5017⟩,⟨⟨(R u1 Z814 1),Z6890,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2018 71),(R u57 (R u43 Z3034 43) 57),Z5288⟩,⟨⟨Z1121,Z7162,Z1121,Z1121⟩,Z2345,Z3441,Z5785⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6272,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1541 126),Z7622,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2643 116),Z3860⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6688,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z7833 u44 44),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,Z2869,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),(R Z6961 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u57 (R u43 Z2095 43) 57),(R Z3120 u128 128),Z5466⟩,⟨⟨(R u7 Z1148 7),(R Z7251 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2384 126),Z3524,(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6416,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z7691 u28 28),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2729,Z3882⟩,⟨⟨Z657,(R (R Z6802 u44 44) u68 68),Z657,Z657⟩,Z1914,(R u57 Z2943 57),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7018 u44 44),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2183,(R (R u126 Z3210 126) u128 128),(R (R Z5547 u29 29) u93 93)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z7314,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2441,Z3611,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6492,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u80 Z1646 80),(R Z7743 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u62 Z2777 62),(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z6850 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1977,(R u121 Z2961 121),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨Z1080,Z7122,Z1080,Z1080⟩,Z2297,Z3319,(R (R Z5579 u29 29) u93 93)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7495,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u80 Z2495 80),Z3708,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6216,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1389,(R Z7591 u28 28),Z1389,Z1389⟩,(R u116 Z2590 116),Z3803⟩,⟨⟨(R u26 Z459 26),(R Z6614 u44 44),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1746,Z7782,Z1746,Z1746⟩,Z2851,Z5032⟩,⟨⟨(R u1 Z830 1),Z6894,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u71 Z2023 71),(R u121 Z3055 121),Z5306⟩,⟨⟨Z1126,(R Z7205 u28 28),Z1126,Z1126⟩,(R u62 Z2351 62),Z3447,Z5831⟩⟩,⟨⟨⟨Z247,Z6352,Z247,Z247⟩,⟨Z1553,Z7637,Z1553,Z1553⟩,(R u116 Z2647 116),Z3864⟩,⟨⟨Z599,(R (R Z6721 u28 28) u68 68),Z599,Z599⟩,(R (R Z1817 u67 67) u107 107),(R u120 (R u116 Z2910 116) 120),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6978 u44 44),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2126 121),(R u62 (R u57 Z3130 57) 62),Z5502⟩,⟨⟨(R u71 Z1163 71),(R Z7256 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2396 u102 102),Z3550,(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6428,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R Z7701 u44 44),Z1606,Z1606⟩,Z2740,(R (R (R (R Z4907 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 Z680 80),(R Z6823 u68 68),(R u80 Z680 80),(R u80 Z680 80)⟩,(R (R Z1922 u69 69) u102 102),(R (R u57 Z2948 57) u58 58),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R Z1046 u5 5),Z7026,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2188,(R Z3232 u64 64),(R (R Z5560 u29 29) u93 93)⟩,⟨⟨Z1222,(R Z7349 u44 44),Z1222,Z1222⟩,(R (R Z2452 u79 79) u107 107),Z3619,Z6048⟩⟩,⟨⟨⟨Z387,Z6516,Z387,Z387⟩,⟨(R u1 Z1672 1),(R Z7749 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2790 62),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R Z6865 u44 44) u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1987 7),(R u126 (R u121 Z2992 121) 126),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨Z1103,(R Z7130 u28 28),Z1103,Z1103⟩,Z2308,Z3333,(R (R Z5586 u29 29) u93 93)⟩,⟨⟨Z1353,(R Z7512 u28 28),Z1353,Z1353⟩,(R u57 Z2509 57),Z3716,Z6144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1393,Z7599,Z1393,Z1393⟩,Z2611,Z3824⟩,⟨⟨(R Z488 u76 76),Z6636,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7799 u44 44),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u120 Z2855 120),Z5053⟩,⟨⟨(R u65 Z847 65),Z6898,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u38 (R u36 Z2041 36) 38),Z3071,(R (R Z5421 u29 29) u93 93)⟩,⟨⟨(R u7 Z1132 7),Z7221,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2360 62),Z3500,Z5845⟩⟩,⟨⟨⟨Z290,Z6376,Z290,Z290⟩,⟨(R Z1574 u29 29),Z7654,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2665,Z3874⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R Z6742 u68 68),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u36 Z1831 36),(R u120 (R u116 Z2917 116) 120),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6992 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2159 u44 44) u58 58),(R u62 Z3191 62),(R (R Z5515 u29 29) u93 93)⟩,⟨⟨(R u71 Z1171 71),(R Z7268 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2407 43),Z3568,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6448,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1633,(R Z7723 u44 44),Z1633,Z1633⟩,Z2761,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z686,(R (R Z6835 u44 44) u68 68),Z686,Z686⟩,(R u38 Z1927 38),(R u121 Z2953 121),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z1056,(R Z7085 u28 28),Z1056,Z1056⟩,Z2280,Z3255,(R (R Z5566 u29 29) u93 93)⟩,⟨⟨(R Z1229 u84 84),(R Z7357 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3656,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6544 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R Z7754 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2807 126),Z4981⟩,⟨⟨(R u80 Z800 80),(R (R Z6874 u44 44) u68 68),(R u80 Z800 80),(R u80 Z800 80)⟩,(R u7 Z1995 7),(R u57 Z3019 57),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨Z1108,(R Z7134 u28 28),Z1108,Z1108⟩,Z2318,Z3378,Z5766⟩,⟨⟨(R Z1364 u28 28),(R (R Z7527 u28 28) u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2541 121),Z3737,(R Z6155 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7614 u44 44),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2632,Z3840⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z6656,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u36 Z1766 36),(R Z7814 u44 44),(R u36 Z1766 36),(R u36 Z1766 36)⟩,Z2862,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z6926,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2078 u100 100) u102 102),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5426 u29 29) u93 93)⟩,⟨⟨(R u7 Z1141 7),Z7242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2367 62),Z3517,Z5859⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6404,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1584,Z7673,Z1584,Z1584⟩,(R u120 (R u116 Z2703 116) 120),Z3878⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z6769 u28 28) u68 68),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,(R u38 Z1879 38),(R u57 Z2939 57),(R (R (R (R Z5110 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R Z943 u3 3),(R Z6996 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2166,(R u126 Z3206 126),(R (R Z5543 u29 29) u93 93)⟩,⟨⟨Z1182,Z7280,Z1182,Z1182⟩,(R u43 Z2420 43),Z3606,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6468,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1638 80),(R Z7736 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2769,(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R u80 Z692 80),(R (R Z6842 u28 28) u68 68),(R u80 Z692 80),(R u80 Z692 80)⟩,(R u38 Z1937 38),(R u121 Z2957 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z7101,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z3259 u128 128),(R (R Z5571 u29 29) u93 93)⟩,⟨⟨(R u121 Z1277 121),Z7383,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2485,Z3670,Z6092⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z6568 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),(R Z7760 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,Z5013⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z6885,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,(R u71 Z2010 71),(R u57 Z3029 57),(R (R Z5231 u29 29) u93 93)⟩,⟨⟨Z1115,(R Z7154 u44 44),Z1115,Z1115⟩,Z2334,Z3386,Z5773⟩,⟨⟨Z1374,(R Z7561 u44 44),Z1374,Z1374⟩,(R u121 Z2550 121),Z3760,Z6184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22165 ok22165)
