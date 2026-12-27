import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 2214846491) (lf 131952938975276) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 7453376395475658784780) (lf 1564735) (lf 1564735)) (lf 1859683)) (node (node (lf 352267) (lf 864790093561856052) (lf 352267) (lf 352267)) (node (lf 11476983971) (lf 1080989262411497526) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 738678305724858400) (lf 117111747289221) (lf 117111747289221)) (lf 130857723248842)) (node (node (lf 11879587985) (lf 112158642372619) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 126459138850916) (lf 102815948431523) (lf 102815948431523)) (lf 7449731147) (lf 2023635)) (node (node (lf 18143619768341) (lf 8412724187497681911832) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 693629115311538184) (lf 12953460909) (lf 12953460909)) (lf 16577716375) (lf 3260685))) (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 14966579355) (lf 112162266251316) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299262110) (lf 7674566191972782178324) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731139018789)) (node (node (lf 774704907479523460) (lf 119852807667723) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 99517413499043) (lf 8412724206189379584058) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503777987) (lf 936836690403262496) (lf 15503777987) (lf 15503777987)) (lf 69826572574823)) (node (node (lf 12013756563) (lf 131949851967499) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292621) (lf 8412724220483030745172) (lf 97318390292621) (lf 97318390292621)) (lf 12396644407632502292496) (lf 7986798647)) (node (node (lf 88520954912905) (lf 810733703289798684) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840499) (lf 6051198665889813790732) (lf 12550840499) (lf 12550840499)) (lf 1794139) (lf 3227927))) (node (node (node (lf 4630683653) (lf 864774695634010123) (lf 4630683653) (lf 4630683653)) (node (lf 87046201075363972919787536) (lf 8412724202890844700724) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197695649) (lf 738672808166719510) (lf 141300197695649) (lf 141300197695649)) (lf 65427989127239)) (node (node (lf 647199) (lf 102263037575179) (lf 647199) (lf 647199)) (node (lf 10846928735012479320070) (lf 9150593972437638709312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982156300482) (lf 1071957877524906022) (lf 981897982156300482) (lf 981897982156300482)) (lf 1080995317645164718)) (node (node (lf 117108257235091) (lf 8486313005409049673752) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 1117015861346893920) (lf 3154468903) (lf 3154468903)) (lf 1080987069898653840) (lf 2105589)) (node (node (lf 120407194837147) (lf 131951865233436) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098979476296204436) (lf 6125012663782550487052) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 69825498701855) (lf 3227941))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 1122439) (lf 1122439)) (node (lf 123708011454609) (lf 15435874358) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 7010528444612839030810) (lf 13624729795) (lf 13624729795)) (lf 1108012517094375590)) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 12416491657) (lf 125358553464916) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323589) (lf 104465953521726) (lf 130306155323589) (lf 130306155323589)) (lf 1153054011731837104)) (node (node (lf 7822230220957885309074) (lf 864774699795087384) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 5903588682303826657288) (lf 1450033) (lf 1450033)) (lf 46734814781461) (lf 3162371)) (node (node (lf 18143888187405) (lf 1080949680932519964) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116998273120764056) (lf 7010528436916257636364) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 53332690018337) (lf 3326257)))) (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 8412724198492798189612) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 8191264172823892541452) (lf 69823350956087) (lf 69823350956087)) (lf 15504023779)) (node (node (lf 80999653353768227677749252) (lf 12080021515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15235113123) (lf 1117019159478976566) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 8781397864592202580000) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857051963562)) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 12550758563) (lf 131956831289446) (lf 12550758563) (lf 12550758563)) (lf 14027448523) (lf 1728691)) (node (node (lf 48930482233367) (lf 9150620972045170425880) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607917) (lf 828753600028393480) (lf 132504104607917) (lf 132504104607917)) (lf 135254830104726) (lf 3244303))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 936849887495585812) (lf 35738356162593) (lf 35738356162593)) (lf 125909316706469)) (node (node (lf 918828892453707908) (lf 136348502523958) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185285) (lf 116561118134336) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 828753601907441700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438291535)) (node (node (lf 29139004465171) (lf 8412417942723020161048) (lf 29139004465171) (lf 29139004465171)) (node (lf 130304007577741) (lf 9150621005030519259220) (lf 130304007577741) (lf 130304007577741)) (lf 123709085573325) (lf 2039929)) (node (node (lf 828750302635278484) (lf 1035913683047727132) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550824083) (lf 828743704692031500) (lf 12550824083) (lf 12550824083)) (lf 50033282596890) (lf 3162395))) (node (node (node (lf 11074084997) (lf 1008889885857349643) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954589) (lf 9150620987438333214772) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 855785094336987158) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 61029808136231)) (node (node (lf 1302673) (lf 918839882200645643) (lf 1302673) (lf 1302673)) (node (lf 11745419427) (lf 8855473088855513284672) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 8781650069469870669862) (lf 42336231399437) (lf 42336231399437)) (lf 62129856716849)) (node (node (lf 86321931657349) (lf 864774695634255896) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468967) (lf 9150666050922397696102) (lf 7449468967) (lf 7449468967)) (lf 6107586579) (lf 69826438225983)) (node (node (lf 102815008776339) (lf 918820094346887196) (lf 102815008776339) (lf 102815008776339)) (node (lf 531458844581576742) (lf 7453178237092054122508) (lf 531458844581576742) (lf 531458844581576742)) (lf 12913288357932668928030) (lf 3260711))) (node (node (node (lf 1122313) (lf 810742494416699403) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624773776) (lf 1026932871938015286) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 8191120065332397817882) (lf 15235375299) (lf 15235375299)) (lf 66528037642343)) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 96768164659336) (lf 14228111444) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062963875027697860) (lf 114361558171728) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1153054011597390000)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 5534689829625983565832) (lf 62126769446957) (lf 62126769446957)) (lf 46734747664404) (lf 3252619)) (node (node (lf 15944663597068) (lf 11543167020) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293658) (lf 765688908372852748) (lf 34088820293658) (lf 34088820293658)) (lf 53332622901280) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 6375596055) (lf 1116987274044571692) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672815) (lf 1071933684510818316) (lf 69823216672815) (lf 69823216672815)) (lf 1892579)) (node (node (lf 81000834017453136196747268) (lf 1116991671687872523) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 55528894275619) (lf 8412580091001303466042) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839556) (lf 792721502327144480) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941677)) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 16107159664) (lf 26941055131661) (lf 26941055131661)) (lf 13893198023) (lf 2007253)) (node (node (lf 48929945329673) (lf 94568469331996) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607889) (lf 101164197281800) (lf 132504104607889) (lf 132504104607889)) (lf 66526963769429) (lf 3178773))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 53328528777241) (lf 12080627764) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389105) (lf 1071938082557460500) (lf 106115691389105) (lf 106115691389105)) (lf 1099004218327990436)) (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (node (lf 15369281669) (lf 126456722931776) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 855785095410728998) (lf 120410416455883) (lf 120410416455883)) (lf 110621361578709332299202606)) (node (node (lf 46732801155093) (lf 702645113209454616) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693907596) (lf 8412724223781565628506) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709085556881) (lf 8121139288)) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 3557179412) (lf 7453151215494289850380) (lf 3557179412) (lf 3557179412)) (lf 120410684874907) (lf 3326235))) (node (node (node (lf 13221601413) (lf 810733698323546123) (lf 13221601413) (lf 13221601413)) (node (lf 88521223381137) (lf 1026922976333217846) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 101165136936982) (lf 4765294659) (lf 4765294659)) (lf 127008828350631)) (node (node (lf 1433735) (lf 1008911876090232843) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 123158993305676) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 8191210146121038413866) (lf 42336164282380) (lf 42336164282380)) (lf 62129386946608)) (node (node (lf 117108257235077) (lf 1116976278525100056) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 1103466580496564236) (lf 12819243183) (lf 12819243183)) (lf 14295916691) (lf 69826371108926)) (node (node (lf 981871590655615122) (lf 8855392004271011168284) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288703129) (lf 8781343810401557757964) (lf 106115288703129) (lf 106115288703129)) (lf 123710025195679) (lf 3195179))) (node (node (node (lf 1188963496369373188) (lf 981879282806915083) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2617548835) (lf 1117009263874179126) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 101165405241370) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040960227)) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 936856480538820676) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 811091)) (node (node (lf 10256632912558071889926) (lf 136349643374616) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 91882494649641645491191824) (lf 5682272789415183171592) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 134154714497172) (lf 3211529)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 909828289194442764) (lf 105015911276699) (lf 105015911276699)) (lf 123710025113761) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 98964502659124) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 675621313871790100) (lf 106115691405471) (lf 106115691405471)) (lf 1859747)) (node (node (lf 112711552868493) (lf 105557411676171) (lf 112711552868493) (lf 112711552868493)) (node (lf 10773348927598900822020) (lf 131953878499386) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468229558381068294) (lf 101165808025632) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 15906676941)) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 26391299309580) (lf 1008918475173527628) (lf 26391299309580) (lf 26391299309580)) (lf 16040714439) (lf 8121147495)) (node (node (lf 101715094462613) (lf 8043591149838238384156) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959857203) (lf 1071931485487693832) (lf 3959857203) (lf 3959857203)) (lf 1549291054346960920) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 8412670159695316156468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744817) (lf 828750302432985110) (lf 141300197744817) (lf 141300197744817)) (lf 57731273482311)) (node (node (lf 385035) (lf 981886979388424203) (lf 385035) (lf 385035)) (node (lf 125906229436549) (lf 8412670166292385923136) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698520779) (lf 936849888703545382) (lf 14698520779) (lf 14698520779)) (lf 132507192058063)) (node (node (lf 83418980732527781374738436) (lf 774702707247513624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 9150621011627589025888) (lf 3288719403) (lf 3288719403)) (lf 1008921229322190992) (lf 1153058410315284664)) (node (node (lf 85232590957988797898440714) (lf 119857237147676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101716973625493) (lf 666609717644263436) (lf 101716973625493) (lf 101716973625493)) (lf 120410617757850) (lf 3277089))) (node (node (node (lf 73735) (lf 10469212171) (lf 73735) (lf 73735)) (node (lf 123705863938193) (lf 14227767350) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 7010483408616565243930) (lf 13356277955) (lf 13356277955)) (lf 135805189808295)) (node (node (lf 1695919) (lf 105561572507659) (lf 1695919) (lf 1695919)) (node (lf 11879637129) (lf 136353133035596) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 936845485422542896) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809)) (node (node (lf 117110136348821) (lf 837753102030815256) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 134702926594110) (lf 16040452267) (lf 16040452267)) (lf 14698569923) (lf 17248952545)) (node (node (lf 1286173) (lf 1008892086894460956) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 738667311682322444) (lf 12953526425) (lf 12953526425)) (lf 14967070879) (lf 3211569))) (node (node (node (lf 10268844169) (lf 1116987273641295883) (lf 10268844169) (lf 10268844169)) (node (lf 11208532131) (lf 1035951066443415606) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 8191291202118238208026) (lf 117111747289283) (lf 117111747289283)) (lf 16040878283)) (node (node (lf 14026940557) (lf 1008918473160097803) (lf 14026940557) (lf 14026940557)) (node (lf 10994520702001000833034) (lf 126458870415456) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6376005711) (lf 1071978764487688286) (lf 6376005711) (lf 6376005711)) (lf 2007267)) (node (node (lf 10671562903) (lf 8486457120597125791768) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 6493929528659879837704) (lf 132503030849709) (lf 132503030849709)) (lf 14967005335) (lf 3326217)) (node (node (lf 87971467575436) (lf 119858310889516) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 7674701295563557027852) (lf 104466155454618) (lf 104466155454618)) (lf 123709957996704) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 136350985551916) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 8781541968785162420236) (lf 35738356244535) (lf 35738356244535)) (lf 6913040483)) (node (node (lf 614411) (lf 864790088797028363) (lf 614411) (lf 614411)) (node (lf 12013854883) (lf 1117018059967332406) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 828753601639006240) (lf 125907840311429) (lf 125907840311429)) (lf 130857723248810)) (node (node (lf 14027071633) (lf 1117009264881107028) (lf 14027071633) (lf 14027071633)) (node (lf 11611234467) (lf 131956697071716) (lf 11611234467) (lf 11611234467)) (lf 6375989319) (lf 2023603)) (node (node (lf 13745439023113) (lf 8486511163792654336024) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686289) (lf 828750301493461000) (lf 11879686289) (lf 11879686289)) (lf 16577519767) (lf 3326221))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (node (lf 105565935485086) (lf 720657310145576980) (lf 105565935485086) (lf 105565935485086)) (lf 57181383442500)) (node (node (lf 918820095555379332) (lf 123151745204235) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565667) (lf 1026922978078392378) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 8781587015776552484896) (lf 15503843527) (lf 15503843527)) (lf 62129856897071)) (node (node (lf 14161240211) (lf 136347898544139) (lf 14161240211) (lf 14161240211)) (node (lf 95119232770189) (lf 8486511196778003169364) (lf 95119232770189) (lf 95119232770189)) (lf 12396716465226540220432) (lf 16712130791)) (node (node (lf 101715094446217) (lf 864776894657511452) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 6124985642184786214924) (lf 12148170915) (lf 12148170915)) (lf 52232909840411) (lf 3277079))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (node (lf 87046201075363972785569808) (lf 8486511179185817124916) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197630113) (lf 828753600967917590) (lf 141300197630113) (lf 141300197630113)) (lf 65427989127207)) (node (node (lf 647215) (lf 12885426183) (lf 647215) (lf 647215)) (node (lf 10847144907794593103878) (lf 1008911878103760960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 8191246172719034187814) (lf 1679437) (lf 1679437)) (lf 1974385)) (node (node (lf 99516339626131) (lf 8855247886883911794712) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 8855473108646722584676) (lf 4228243499) (lf 4228243499)) (lf 1728595) (lf 2105581)) (node (node (lf 102814874558611) (lf 136349911810076) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680295) (lf 6272586616372495335436) (lf 34638307680295) (lf 34638307680295)) (lf 69825364451407) (lf 3162407))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 7084274890716363292816) (lf 16107044918) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14161600707) (lf 7231889373497756303386) (lf 14161600707) (lf 14161600707)) (lf 1108016365720617126)) (node (node (lf 3288473613) (lf 15033171975) (lf 3288473613) (lf 3288473613)) (node (lf 12416589961) (lf 126458065109076) (lf 12416589961) (lf 12416589961)) (node (lf 114912724033677) (lf 936856486981271620) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919390896)) (node (node (lf 7822230218758660702340) (lf 112160387203096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 6272523563778688778248) (lf 35737416622125) (lf 35737416622125)) (lf 48933972254741) (lf 3187075)) (node (node (lf 144131132739452940) (lf 1116978477951549468) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1531963) (lf 7231889365801174908940) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 3162431)))) (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956079) (lf 909804097522712588) (lf 69823350956079) (lf 69823350956079)) (lf 1876195)) (node (node (lf 81000833945388945089052676) (lf 954862086109429812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8338730055520019054755) (lf 126452293746742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 7010528447911373914144) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974509)) (node (node (lf 1543675923) (lf 1080983764853276683) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027448519) (lf 1108019663920054450)) (node (node (lf 48929945346057) (lf 1035911485635477528) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460881) (lf 792708307113869320) (lf 12953460881) (lf 12953460881)) (lf 135254024700054) (lf 3260687))) (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 126455917625396) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584112) (lf 101165002588180) (lf 4362584112) (lf 4362584112)) (lf 130307497435301)) (node (node (lf 139275) (lf 136347495350283) (lf 139275) (lf 139275)) (node (lf 15369347237) (lf 119859653066816) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 101166076461092) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 8486204919017992585240) (lf 46732801122323) (lf 46732801122323)) (node (lf 130303739076749) (lf 9150666041026793046100) (lf 130303739076749) (lf 130303739076749)) (lf 132505178595533) (lf 66528440295513)) (node (node (lf 828746454143238280) (lf 1080949679992520732) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 837768498751226002) (lf 7010429357724455305228) (lf 837768498751226002) (lf 837768498751226002)) (lf 122610245066955) (lf 3195163))) (node (node (node (lf 13221568645) (lf 1080947480969019403) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910169) (lf 1035926878798266420) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 936849887629803542) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 4353927054535982596134)) (node (node (lf 1433745) (lf 954868683179196480) (lf 1433745) (lf 1433745)) (node (lf 15503515811) (lf 1116998269160849472) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 101166478983210) (lf 44535388872717) (lf 44535388872717)) (lf 62129454063665)) (node (node (lf 99516339658901) (lf 10200989720) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 1117019159881777254) (lf 7449600047) (lf 7449600047)) (lf 1745107) (lf 69826908110942)) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 120409073901723) (lf 120409073901723)) (node (lf 531458844581576726) (lf 7674539165976971395084) (lf 531458844581576726) (lf 531458844581576726)) (lf 12913288357382577569822) (lf 3309863))) (node (node (node (lf 9739988966106397196292) (lf 94561624227851) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671624741008) (lf 1026937269984591926) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8338874188302428700867) (lf 765696606027989018) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642341)) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 101166211170440) (lf 123159932829786) (lf 101166211170440) (lf 101166211170440)) (node (lf 936861435992506508) (lf 12348883032) (lf 936861435992506508) (lf 936861435992506508)) (lf 974947)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446929) (lf 5903624711100845686792) (lf 62126769446929) (lf 62126769446929)) (lf 48384216432660) (lf 3260675)) (node (node (lf 17594132365324) (lf 1026915279751790636) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820228122) (lf 7453277316283856453644) (lf 34088820228122) (lf 34088820228122)) (lf 53332622835744) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 6375858207) (lf 12080037940) (lf 6375858207) (lf 6375858207)) (node (lf 96114251527134608856825886) (lf 1071933684510949388) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15504007363)) (node (node (lf 112709673787525) (lf 98964502642699) (lf 112709673787525) (lf 112709673787525)) (node (lf 55528894341157) (lf 116560715481146) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8781442900588476366880) (lf 1630279) (lf 1630279)) (lf 16175177957)) (node (node (lf 10134659219) (lf 1080987063388209163) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 16644030584) (lf 24741897609229) (lf 24741897609229)) (lf 14966972619) (lf 2007221)) (node (node (lf 48930482233353) (lf 774704906270769180) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855301943827497320592) (lf 101164197412872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332287332377) (lf 3195157))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 35736342732817) (lf 8412634130898297126964) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691389089) (lf 6272586621870053474326) (lf 106115691389089) (lf 106115691389089)) (lf 9003074083391570215076)) (node (node (lf 647185) (lf 12482723851) (lf 647185) (lf 647185)) (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 882806693175001126) (lf 13893214411) (lf 13893214411)) (lf 16175194343)) (node (node (lf 46732801187861) (lf 94568200896536) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062944631225090188) (lf 9150621008329054142554) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132505178579089) (lf 8121024600)) (node (node (lf 50031738724379) (lf 8412580074508629049372) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140413874196) (lf 7674512144379207122956) (lf 29140413874196) (lf 29140413874196)) (lf 122060489244874) (lf 3178785))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893785) (lf 12885426230) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033730115) (lf 855766398478565398) (lf 5033730115) (lf 5033730115)) (lf 135805726941383)) (node (node (lf 1695879) (lf 1026926274868150283) (lf 1695879) (lf 1695879)) (node (lf 12416508069) (lf 125358016593996) (lf 12416508069) (lf 12416508069)) (node (lf 43985633050636) (lf 1071950177185366058) (lf 43985633050636) (lf 43985633050636)) (lf 132507192107185)) (node (node (lf 117110136316053) (lf 83571339870232) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 1103475377529241626) (lf 16040468655) (lf 16040468655)) (lf 1794259) (lf 17249018097)) (node (node (lf 981886983952629915) (lf 9150539909450900865052) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136902151184565) (lf 7010483400919983849484) (lf 136902151184565) (lf 136902151184565)) (lf 15101321423) (lf 3244331))) (node (node (node (lf 1188963496839159814) (lf 1008900880973791243) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 2885984291) (lf 116556688949302) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 999900282681540634) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040960203)) (node (node (lf 9731940489) (lf 16643981319) (lf 9731940489) (lf 9731940489)) (node (lf 25841543503907) (lf 136354072559706) (lf 25841543503907) (lf 25841543503907)) (node (lf 1695823) (lf 999907975907491910) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 10256632915856673923078) (lf 10201579544) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124835161333678096) (lf 5903633718300100444168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1098995421161226388) (lf 3227913)) (node (node (lf 88521223348365) (lf 9150449846254446313516) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 936849886958714892) (lf 105015911211163) (lf 105015911211163)) (lf 141302345490593) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 7010456383720266088468) (lf 864796144299262110) (lf 864796144299262110)) (lf 1876069)) (node (node (lf 95118293049477) (lf 442375) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185315) (lf 136351925076026) (lf 11611185315) (lf 11611185315)) (node (lf 1468229558850871302) (lf 882793493800976416) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 15906676909)) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 24741830492172) (lf 9150621000632472748108) (lf 24741830492172) (lf 24741830492172)) (lf 16040845519) (lf 8121147447)) (node (node (lf 88520954929289) (lf 8412526031313100505116) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 5534689831825006821388) (lf 3557187619) (lf 3557187619)) (lf 1549304248486494232) (lf 3326229))) (node (node (node (lf 1409392645) (lf 702645113813434392) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 8486457135990288580660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744801) (lf 7674566193072293806102) (lf 141300197744801) (lf 141300197744801)) (lf 57731273482279)) (node (node (lf 647179) (lf 1080966172666970123) (lf 647179) (lf 647179)) (node (lf 8412526040113556504708) (lf 9150539929242110165056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198019) (lf 101166210547750) (lf 13893198019) (lf 13893198019)) (lf 132507192058031)) (node (node (lf 83418980840614172431630340) (lf 98966247473176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719399) (lf 1035951068054077536) (lf 3288719399) (lf 3288719399)) (lf 1080978823360118928) (lf 1153058410315284664)) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296319140) (lf 8781316788803793485836) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 999919527894007962) (lf 3326241))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 188423) (lf 188423)) (node (lf 123708011454621) (lf 14630469686) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 7231862351899992031258) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846534)) (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416508041) (lf 13691240524) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871749) (lf 1071953475720249392) (lf 130305886871749) (lf 130305886871749)) (lf 132507057660081)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 134703329247300) (lf 12819226791) (lf 12819226791)) (lf 14698569875) (lf 17248952513)) (node (node (lf 18143888236565) (lf 1026906485403975708) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 828753600296828940) (lf 16711688377) (lf 16711688377)) (lf 1008928926708908190) (lf 3244337))) (node (node (node (lf 684626317392527492) (lf 94566456066059) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11476967587) (lf 1080987063388209206) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 936833391868379162) (lf 125907840311491) (lf 125907840311491)) (lf 16040878251)) (node (node (lf 10805715081) (lf 1026932871938015243) (lf 10805715081) (lf 10805715081)) (node (lf 10994520702000933650442) (lf 131956428636256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 7449747535) (lf 2007251)) (node (node (lf 10671546515) (lf 8855392002071987912728) (lf 10671546515) (lf 10671546515)) (node (lf 12953460911) (lf 828744803935240200) (lf 12953460911) (lf 12953460911)) (lf 14161600663) (lf 3178765)) (node (node (lf 86321998758028) (lf 123156845821996) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155389082) (lf 855760900920426508) (lf 104466155389082) (lf 104466155389082)) (lf 140752589668512) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 11543756844) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956091) (lf 7674755338759085572108) (lf 69823350956091) (lf 69823350956091)) (lf 6778806339)) (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (node (lf 15235080355) (lf 125352782102582) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 7674593220167616217120) (lf 125908377182341) (lf 125908377182341)) (lf 130857723052202)) (node (node (lf 14027202705) (lf 1117009263874179083) (lf 14027202705) (lf 14027202705)) (node (lf 12550774955) (lf 136354743648356) (lf 12550774955) (lf 12550774955)) (lf 7449731143) (lf 1859795)) (node (node (lf 48929945346069) (lf 8855446045267516456984) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174686381) (lf 720650713075810312) (lf 16174686381) (lf 16174686381)) (lf 135254830104774) (lf 3162383))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (node (lf 105015844126878) (lf 828753600833699860) (lf 105015844126878) (lf 105015844126878)) (lf 57181383442468)) (node (node (lf 918828891648401540) (lf 125351036895243) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436579) (lf 9150620990736868098106) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 1071944679627096096) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574799)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739125901) (lf 8855446078252865290324) (lf 130303739125901) (lf 130303739125901)) (lf 101553901350691461298487312) (lf 2040055)) (node (node (lf 101715631349897) (lf 10469425180) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 6272559594774731063308) (lf 12148170899) (lf 12148170899)) (lf 51683154083866) (lf 3293463))) (node (node (node (lf 9463472261) (lf 954846692946640920) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 1008905281033994292) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194036617376) (lf 765694405930991638) (lf 869299194036617376) (lf 869299194036617376)) (lf 57731273252903)) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144912193109417990) (lf 9150611986836148224064) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 8781587019075087368230) (lf 44535388921925) (lf 44535388921925)) (lf 62129856913489)) (node (node (lf 117108525670547) (lf 810731504266543128) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 9150621013826612281444) (lf 7449468971) (lf 7449468971)) (lf 6107603027) (lf 2007277)) (node (node (lf 120407060603027) (lf 10470015004) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 6493947545257412608012) (lf 34638307581975) (lf 34638307581975)) (lf 12913153249393756454942) (lf 3211559))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 1368199) (lf 1368199)) (node (lf 8264866511433774596240) (lf 16643981366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235342531) (lf 7674611231267590848538) (lf 15235342531) (lf 15235342531)) (lf 62129454243941)) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 828759099600830600) (lf 131955623329876) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323533) (lf 1071964475802632260) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107209818288)) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 7453115184498247565320) (lf 62126769446959) (lf 62126769446959)) (lf 48384216547396) (lf 3195139)) (node (node (lf 17594132414484) (lf 98967589650476) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576050203) (lf 7305676342096147333132) (lf 34638576050203) (lf 34638576050203)) (lf 53332287299617) (lf 3244351)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 6375596059) (lf 1026915281496997932) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956063) (lf 8781559983183671934988) (lf 69823350956063) (lf 69823350956063)) (lf 15369789635)) (node (node (lf 81000834017446539126980612) (lf 1026919677798285323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351717) (lf 131949851967542) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 7674638256163890004000) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941733)) (node (node (lf 1812111379) (lf 1117012562409111563) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 15436071014) (lf 1417261) (lf 1417261)) (lf 14966989007) (lf 2040053)) (node (node (lf 18143619751945) (lf 9150666008041444212760) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174817457) (lf 855785093397463048) (lf 16174817457) (lf 16174817457)) (lf 135254830006422) (lf 3293455))) (node (node (node (lf 1597603) (lf 3260783) (lf 1597603) (lf 1597603)) (node (lf 53330676293663) (lf 131953475846196) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362584096) (lf 7674755343157132083220) (lf 4362584096) (lf 4362584096)) (lf 1099008066820260036)) (node (node (lf 139271) (lf 8456159243) (lf 139271) (lf 139271)) (node (lf 12148056197) (lf 123158187999296) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500821782538) (lf 828755801064947750) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 13503521126143398363182)) (node (node (lf 29139004497941) (lf 8855139800492854706200) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 1080980467258097748) (lf 792728653582860428) (lf 792728653582860428)) (lf 132506252353743) (lf 66528373178456)) (node (node (lf 828750302635278472) (lf 85770363125788) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 122610245066907) (lf 3244315))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954585) (lf 1080962875072053300) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027619828400288) (lf 101165136805910) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 131407143526599)) (node (node (lf 1695889) (lf 954868679756480523) (lf 1695889) (lf 1695889)) (node (lf 15503581351) (lf 116561923440716) (lf 15503581351) (lf 15503581351)) (node (lf 43985633099844) (lf 7453340383171314171946) (lf 43985633099844) (lf 43985633099844)) (lf 62129789796432)) (node (node (lf 117108525703317) (lf 1026904284635512856) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 1117024657439916144) (lf 11879702699) (lf 11879702699)) (lf 14698586323) (lf 69826908110910)) (node (node (lf 120409073868947) (lf 8412670146501176623132) (lf 120409073868947) (lf 120409073868947)) (node (lf 531458844581478422) (lf 8191048000041778364428) (lf 531458844581478422) (lf 531458844581478422)) (lf 15101321435) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 837764092583575563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 1035944469373550646) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613893) (lf 7674638252865355120666) (lf 1613893) (lf 1613893)) (lf 1621357445551800420)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 101166882275464) (lf 125358956118106) (lf 101166882275464) (lf 101166882275464)) (node (lf 1062963875027697804) (lf 130854232637544) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974931)) (node (node (lf 84022336846697872777953286) (lf 126454038577176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 828743704423596040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 117112149942421) (lf 3318163)) (node (node (lf 88521223397525) (lf 94566456148012) (lf 88521223397525) (lf 88521223397525)) (node (lf 32438948806682) (lf 7674638245168773726220) (lf 32438948806682) (lf 32438948806682)) (lf 53332220182560) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 10805829787) (lf 1026919677798301748) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 5903633724897170210836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15504007331)) (node (node (lf 95118293082253) (lf 102258474139659) (lf 95118293082253) (lf 95118293082253)) (node (lf 10773132750418740527108) (lf 123157785346106) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468216364241534982) (lf 855785095008075808) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16175177933)) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 8412670172889455689804) (lf 26941055082509) (lf 26941055082509)) (lf 16040714443) (lf 2023543)) (node (node (lf 88520954929301) (lf 7084360458003596869660) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 1071957875511640072) (lf 1466419) (lf 1466419)) (lf 66526426865689) (lf 3227925))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293661) (lf 918833288486420532) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744825) (lf 828747003898052630) (lf 141300197744825) (lf 141300197744825)) (lf 1099008066820014244)) (node (node (lf 90119) (lf 918836583665713163) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 891813892429758502) (lf 120410282221763) (lf 120410282221763)) (lf 16175194319)) (node (node (lf 46732801122309) (lf 7822194189957278826520) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062946280693858444) (lf 1117012562812010586) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 132506252353681) (lf 141303956299961)) (node (node (lf 85231410240267290920763402) (lf 864776898818342940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557064724) (lf 666609716570521612) (lf 3557064724) (lf 3557064724)) (lf 122060489244826) (lf 3211553))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938201) (lf 1026926274868150326) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 1071939182069088278) (lf 5033746499) (lf 5033746499)) (lf 135805726941351)) (node (node (lf 1433759) (lf 1080969471201902603) (lf 1433759) (lf 1433759)) (node (lf 11208532105) (lf 126457528238156) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 101166881636400) (lf 114912724082885) (lf 114912724082885)) (lf 141303419363537)) (node (node (lf 99516339626117) (lf 7084387477402337886232) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 1103492969715548186) (lf 11745452199) (lf 11745452199)) (lf 1728707) (lf 17249018081)) (node (node (lf 981886983818403986) (lf 954848891365916700) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 7453205258689818394636) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 3309867))) (node (node (node (lf 9731907717) (lf 1026915279751708683) (lf 9731907717) (lf 9731907717)) (node (lf 2886000675) (lf 1117012562409111606) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 7674701303260138422298) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906660555)) (node (node (lf 10805715085) (lf 16644104312) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 14630764634) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 8781650087062056714310) (lf 5436465227) (lf 5436465227)) (lf 679987)) (node (node (lf 10256632915856606773254) (lf 8043735262827291246616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702701) (lf 6051207670890045292552) (lf 11879702701) (lf 11879702701)) (lf 134154714382484) (lf 3260681)) (node (node (lf 720662262378037388) (lf 112161729380396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 999900281742016524) (lf 102816351084699) (lf 102816351084699)) (lf 141302345375905) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (node (lf 105565935583406) (lf 828750302298767380) (lf 105565935583406) (lf 105565935583406)) (lf 57731139264581)) (node (node (lf 112710479093893) (lf 1105974) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056227) (lf 12483280954) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 891800693055733792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906480301)) (node (node (lf 12013723795) (lf 125352782102539) (lf 12013723795) (lf 12013723795)) (node (lf 26391299260428) (lf 1117004866230616140) (lf 26391299260428) (lf 26391299260428)) (lf 1712209) (lf 8523800679)) (node (node (lf 101715631349911) (lf 8486313007608072929308) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187603) (lf 5682263784414951669772) (lf 3557187603) (lf 3557187603)) (lf 1549304248956297240) (lf 3162391))) (node (node (node (lf 2483134469) (lf 774702701744422923) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919820312) (lf 8855392017465150701620) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115288670369) (lf 720658409657204758) (lf 106115288670369) (lf 106115288670369)) (lf 61029942616135)) (node (node (lf 385031) (lf 1116994971229945914) (lf 385031) (lf 385031)) (node (lf 1368103) (lf 9150566950839874437184) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 999900283486847014) (lf 14698537163) (lf 14698537163)) (lf 16040911055)) (node (node (lf 86321931657363) (lf 8043591147639215128600) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 9150666047623862812768) (lf 4228259887) (lf 4228259887)) (lf 8855446076609906966672) (lf 136905708437688)) (node (node (lf 87421711769747) (lf 125354795368476) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098979476296319124) (lf 7453160222693544607756) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1826911) (lf 3178789))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 106113677861009) (lf 15033172022) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 828753601236353050) (lf 14161584323) (lf 14161584323)) (lf 1108016365720846502)) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (node (lf 12416589989) (lf 119860995244116) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 882809992917844030) (lf 112713566560397) (lf 112713566560397)) (lf 141303419117745)) (node (node (lf 6641530511650192507012) (lf 8412580072309605793816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 16443179096) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 17248821441)) (node (node (lf 18143888236557) (lf 9150620974244193681436) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184537) (lf 7453232280287582666764) (lf 136902151184537) (lf 136902151184537)) (lf 1843297) (lf 3260721))) (node (node (node (lf 106507) (lf 98959670804491) (lf 106507) (lf 106507)) (node (lf 12013838499) (lf 1117015860944044086) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 8781587012478017601562) (lf 125908377182403) (lf 125908377182403)) (lf 16040681643)) (node (node (lf 11879456905) (lf 1080976068271767563) (lf 11879456905) (lf 11879456905)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 5302214727) (lf 2007219)) (node (node (lf 711652314142883974) (lf 9150539907251877609496) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686383) (lf 7010438362724686807048) (lf 16174686383) (lf 16174686383)) (lf 16577716423) (lf 3195149)) (node (node (lf 87971467526284) (lf 125355869110316) (lf 87971467526284) (lf 87971467526284)) (node (lf 102816283967642) (lf 855760901994168332) (lf 102816283967642) (lf 102816283967642)) (lf 1153045214564843680) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 6375612447) (lf 918828890439909420) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 909804096448970764) (lf 35738356211759) (lf 35738356211759)) (lf 6778806307)) (node (node (lf 42334217805837) (lf 12080701492) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013887651) (lf 1080990361923141686) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 747685504979615776) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 129757540335786)) (node (node (lf 7674638256168252833928) (lf 116556688949259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550791339) (lf 15301853284) (lf 12550791339) (lf 12550791339)) (lf 7449862223) (lf 1859763)) (node (node (lf 18143619768329) (lf 1008889887871205400) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766673) (lf 738665111585325064) (lf 106114751766673) (lf 106114751766673)) (lf 122059885166742) (lf 3211535))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 855785094202769428) (lf 1581121) (lf 1581121)) (lf 55531914428452)) (node (node (lf 918828892453732493) (lf 131948911968267) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148121765) (lf 1035930177333149754) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1071944679627227168) (lf 1663051) (lf 1663051)) (lf 69826572574767)) (node (node (lf 1220629) (lf 8043483061248158040088) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 1026937271729553492) (lf 97318390243469) (lf 97318390243469)) (lf 12396716473473078771728) (lf 2023655)) (node (node (lf 720660063086346376) (lf 1026906483658768412) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824099) (lf 6493920523659648335884) (lf 12550824099) (lf 12550824099)) (lf 51683154018330) (lf 3326231))) (node (node (node (lf 10000343173) (lf 981868287690473483) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 1026919679543509044) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 792716003695263766) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 65428391780423)) (node (node (lf 1187975) (lf 12885426187) (lf 1187975) (lf 1187975)) (node (lf 88859811120685952352403462) (lf 1026926276613275712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 999890383721447462) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913457)) (node (node (lf 117110136283283) (lf 837753097467379736) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 1117018060370149476) (lf 4228243495) (lf 4228243495)) (lf 6107586627) (lf 17181868268)) (node (node (lf 120409073885339) (lf 8412634117704157593628) (lf 120409073885339) (lf 120409073885339)) (node (lf 279253416822489110) (lf 7010456379322219577356) (lf 279253416822489110) (lf 279253416822489110)) (lf 105785658228184424664121374) (lf 3227943))) (node (node (node (lf 1630343) (lf 85770362912779) (lf 1630343) (lf 1630343)) (node (lf 8265006124671624773784) (lf 1032246) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14161633475) (lf 765696604954247194) (lf 14161633475) (lf 14161633475)) (lf 66527500755045)) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (node (lf 101166882275492) (lf 136353669906516) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886822541) (lf 1071965575314260038) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011731607728)) (node (node (lf 7822230220957885309060) (lf 119856968712216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605713) (lf 630578720528236552) (lf 35737416605713) (lf 35737416605713)) (lf 48384216547348) (lf 3227907)) (node (node (lf 17594132414476) (lf 810742499382820908) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293674) (lf 7453250294686092181516) (lf 34088820293674) (lf 34088820293674)) (lf 53332622901328) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 4228112407) (lf 9150620983040286703660) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 8781587004781436207116) (lf 69823216705591) (lf 69823216705591)) (lf 15369789603)) (node (node (lf 81000834017453136398098442) (lf 1116991672695062580) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172895966150788) (lf 792721501253402656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941709)) (node (node (lf 5570207763) (lf 119855223881739) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131685) (lf 136355548954736) (lf 26941055131685) (lf 26941055131685)) (lf 16040730831) (lf 2007269)) (node (node (lf 48930482233365) (lf 1116976278928293912) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174686353) (lf 936849886690279432) (lf 16174686353) (lf 16174686353)) (lf 1108007568218308758) (lf 3326223))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342732825) (lf 136351522422836) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362469408) (lf 8191291198819703324692) (lf 4362469408) (lf 4362469408)) (lf 1099008066820260004)) (node (node (lf 253969) (lf 864793387331960843) (lf 253969) (lf 253969)) (node (lf 15369412773) (lf 125357211287616) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 828759099599880230) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13503584177088541343790)) (node (node (lf 46731190542357) (lf 9150287705672744402968) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693907620) (lf 1117009264277127252) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 132506252353741) (lf 8121139304)) (node (node (lf 828750302635262088) (lf 102265050841116) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557179428) (lf 7305577262904345001996) (lf 3557179428) (lf 3557179428)) (lf 122610245001371) (lf 3277083))) (node (node (node (lf 11074117765) (lf 810733703893778460) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454623) (lf 12482723894) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 999900282413105174) (lf 1597507) (lf 1597507)) (lf 131407143526567)) (node (node (lf 1302663) (lf 981890277923356683) (lf 1302663) (lf 1302663)) (node (lf 1035923583015338118) (lf 119860458373196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43985633099788) (lf 855777393594843178) (lf 43985633099788) (lf 43985633099788)) (lf 62129789796400)) (node (node (lf 99516071190661) (lf 1035911484024471576) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 1103463281961631756) (lf 11879702695) (lf 11879702695)) (lf 14295916739) (lf 69826907979838)) (node (node (lf 837756402579759250) (lf 8486457122796149047324) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 693631315408535564) (lf 12953526453) (lf 12953526453)) (lf 123710025195727) (lf 3162411))) (node (node (node (lf 1188959098322862084) (lf 918828887084204043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1335331) (lf 1080980466318344246) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 8191147086930162090010) (lf 55531042086981) (lf 55531042086981)) (lf 1621361844068098150)) (node (node (lf 5436088337) (lf 15435874315) (lf 5436088337) (lf 5436088337)) (node (lf 101166882259080) (lf 126458467762266) (lf 101166882259080) (lf 101166882259080)) (node (lf 1062962225558880396) (lf 936853182003937342) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974899)) (node (node (lf 10256524826167014998022) (lf 131951596797976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124826914795126800) (lf 666607517547266056) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 134154714497220) (lf 3178761)) (node (node (lf 88521223397517) (lf 102266124582956) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 792710506137124876) (lf 105015911276715) (lf 105015911276715)) (lf 141302345490641) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 10805829783) (lf 1080962874132054068) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 828744804740546580) (lf 106115691405487) (lf 106115691405487)) (lf 1859779)) (node (node (lf 112710479126669) (lf 105562176487478) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773348923200854310916) (lf 125356808634426) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 101165807894560) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175177901)) (node (node (lf 12013707411) (lf 123153758814219) (lf 12013707411) (lf 12013707411)) (node (lf 26391299309604) (lf 954875279644983372) (lf 26391299309604) (lf 26391299309604)) (lf 14966972615) (lf 8523817079)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 855758702970912776) (lf 3691421747) (lf 3691421747)) (lf 66526963769369) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 8043735278220454035508) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 693636811892932630) (lf 106115691323553) (lf 106115691323553)) (lf 1892455)) (node (node (lf 253963) (lf 954865381221548043) (lf 253963) (lf 253963)) (node (lf 125905692565637) (lf 12885934144) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 909828290939273254) (lf 13758980291) (lf 13758980291)) (lf 16175194287)) (node (node (lf 83417800140907063963435012) (lf 9150359763266782461976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 1026943868799320160) (lf 1433647) (lf 1433647)) (lf 1080987069898670284) (lf 140754200477940)) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517816152213) (lf 8191020978444014092300) (lf 99517816152213) (lf 99517816152213)) (lf 122060489179290) (lf 3244321))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893777) (lf 13690830902) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570650179) (lf 6272613645666841002010) (lf 5570650179) (lf 5570650179)) (lf 131407143297191)) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 12416589991) (lf 131955086458956) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323595) (lf 7453340386469849055280) (lf 130306155323595) (lf 130306155323595)) (lf 141303419363505)) (node (node (lf 117108525670533) (lf 102264782405656) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 134702523793446) (lf 12819226795) (lf 12819226795)) (lf 1728659) (lf 17249018049)) (node (node (lf 981886983952621714) (lf 8412724189696705167388) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 720652912099065868) (lf 16711622837) (lf 16711622837)) (lf 14967070927) (lf 3178801))) (node (node (node (lf 10268778629) (lf 1080958476085461003) (lf 10268778629) (lf 10268778629)) (node (lf 3422904355) (lf 1026943867054456886) (lf 3422904355) (lf 3422904355)) (node (lf 11953940565911115702276) (lf 7674755346455666966554) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15906463915)) (node (node (lf 11879456909) (lf 1106046) (lf 11879456909) (lf 11879456909)) (node (lf 10994466657705893576714) (lf 125359358771296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 1071971067906162768) (lf 5436465223) (lf 5436465223)) (lf 64877763379250)) (node (node (lf 10268893331) (lf 8412670144302153367576) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 6272568599774962565128) (lf 106114751783085) (lf 106114751783085)) (lf 14967005383) (lf 3293449)) (node (node (lf 87971467575444) (lf 116559775957036) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454634) (lf 7453340366678639755276) (lf 104466155454634) (lf 104466155454634)) (lf 140752589668560) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 12819095707) (lf 8412580087702768582708) (lf 12819095707) (lf 12819095707)) (node (lf 105565935583390) (lf 7010483405318030360596) (lf 105565935583390) (lf 105565935583390)) (lf 57731139264549)) (node (node (lf 112711552966797) (lf 442379) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369281699) (lf 8412670162993851039802) (lf 15369281699) (lf 15369281699)) (node (lf 13893165251) (lf 936836689329520672) (lf 13893165251) (lf 13893165251)) (lf 1957999)) (node (node (lf 14161207443) (lf 1117024657037197323) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292645) (lf 8412697198885266473044) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192781) (lf 8523800631)) (node (node (lf 101715094462601) (lf 8855247889082935050268) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959873587) (lf 5903624713299868942348) (lf 3959873587) (lf 3959873587)) (lf 12691900407449987481624) (lf 3211543))) (node (node (node (lf 4630618117) (lf 810731504870522904) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972919820304) (lf 954862085505450036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695665) (lf 8191075027137100775446) (lf 141300197695665) (lf 141300197695665)) (lf 61029942616103)) (node (node (lf 385055) (lf 1116994970222805003) (lf 385055) (lf 385055)) (node (lf 56628540203047) (lf 8412724209487914467392) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 101166210678822) (lf 14698504387) (lf 14698504387)) (lf 16040911023)) (node (node (lf 99516071190675) (lf 8412526029114077249560) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 1080987064327864416) (lf 7449485359) (lf 7449485359)) (lf 1080987069898670224) (lf 140754200461496)) (node (node (lf 102815008792731) (lf 126454307012636) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098977826827436180) (lf 675616915825278988) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 69825498701915) (lf 3195173))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 123708011454617) (lf 15301640246) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 6494019610548032061466) (lf 15235326147) (lf 15235326147)) (lf 1071983720075411622)) (node (node (lf 1140957193) (lf 14227767307) (lf 1140957193) (lf 1140957193)) (node (lf 11879620745) (lf 123159530176596) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871693) (lf 104465953390654) (lf 130305886871693) (lf 130305886871693)) (lf 1153054011731837136)) (node (node (lf 7822122132367603810436) (lf 9150449835259330035736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 5460866824533992112136) (lf 16040583343) (lf 16040583343)) (lf 48933972369429) (lf 1157561459784024256)) (node (node (lf 15944730714125) (lf 1035913684658733084) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 8781397853597086302220) (lf 16711622809) (lf 16711622809)) (lf 53332690018385) (lf 3309873))) (node (node (node (lf 221195) (lf 837768490630152203) (lf 221195) (lf 221195)) (node (lf 15235063971) (lf 1035953265466703926) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 8781650062872800903194) (lf 125908377247941) (lf 125908377247941)) (lf 15235375275)) (node (node (lf 14026940553) (lf 1117004865827602443) (lf 14026940553) (lf 14026940553)) (node (lf 11745468587) (lf 15033417824) (lf 11745468587) (lf 11745468587)) (lf 6375989323) (lf 2023651)) (node (node (lf 1253401) (lf 954846692342661144) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 675614716802023432) (lf 132504104607919) (lf 132504104607919)) (lf 14966907031) (lf 3244301)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 7453367388276404027404) (lf 855786745484361882) (lf 855786745484361882)) (lf 140752589553824) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p36079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41474cc50d01b53a5e28c80da9d2b0dec06d4e9386fa036a748c0fd01b51e5e41787969d1f10a411c4e8d81021e82745c7f10edd3a2607c80a69d0f03e40504e379c6e0902742c455095d374e6e980c49d07041473f4e818fe61ffe41c87fe9cff0d3406d478580b203143c288370ede01bc0038da29cfb014405147f586a210923c4c0c50f0a1e2441b88350ede1fd40368009092939ee032834f01b539e629786e880e701cc73bce09048139c6105807f1ce139d602780a89ce710a44d847cb878a1f2a738c1111cdf0f143d04e6d80660232735c0e909fa37ba734c4f500b2379224bc059092d399e07485030c8a37ba732c8030a45398e07b86e89b4f369c0624e618a66036a72fc0f906691e3e3c780c48b971d242e544158e92105272ec0c50f0a20dc3b7806e9cb701440504e5980b2061c0b74e578bc634ca72ac773100d37be02c8dee9ca71e140624d9b9b360dca6d1cda3058501ae02c806a9ca31dcc3ed4e4f81ce393602c807280d700dc0354e4b830e039c19d87ca9c9301646e44e4780b200e40364de188520dca6d8c5e30a4d1f2e02c8de110421f2c1608013000e36c26f0c0590eee1e946f04dd39ba60b126dcc0c51b720902722cdd70f591f5641087d48fdb20d43f64e4384f60cc2720c1131c211fee3f387fa8f0f1e1c0624dbf87ca03146df81b49a6703142938d330f0938fe02c80df011201b471ec7730efd38ee088816c85eb0f9417a4e3981020bd271bcdd70f6d38d640687e70f0537f607b83271bf938ce12981f69c6315142ca85668f1b1e340624e2f83020ec26b0c39907611f3e3e78d6106d938b61cc83ec9c5710242154e2984b6112a713c21f0849389608a81d69c47199c3974e2186be109270fc39f081e0fa26e6c0f51b991e4e3c988390ee138761cc83e89c37151437b4e198a1e036a70bc36105d9385628d85da9bc7378c22647c381e61f0a709c0c91b2d3846031822302f9383e0d2843301f6098a706c2f71b7b03146de87d09c1720dc3e747c7906a1f1a704c7b70ee720d43b94e07830e08e23d0c05b0f4138161cc83ae9c07035c2124e01844e163a3d0c0c50f121da63b487a102e937fe3e88ddb06dd356e0238d5a8efb20e43be4d9d9b3a0dba6fec04f0141379e040805d04ea379c17b87c51bf720e43e84df98336011403d4dd39ba61f1a6fbc25b089937d602e8de69be703e42718dcf80a202923e1c04501411db6022804703f51d8e3e187cb0ec61db43b787f91b9d37c63c480c49bdf03143c287890ec61da43b787f51b9f373c0374ded818a125c3c48deb906a1fd26f4c7cb10421fe26f3c2750585379622a849c9bc708642124de180d600140b64ddf81120db46eec77d1bb720e43ec4dd98a12036a6eacdd5018937466e880c49baf20d43d04dd58f42374e41a87889ba31e2c6aa816c8fbf1db43ef4dcf8012125a6e6c1f31b2d1e7641b879c9b6f016c6db4dcb80b600dc07381871b9301ac6ccc0c51b321dba3d7c82f0f5d371e1ad84249b5b36b43e14dc5841205b26e1c8370f851eae41c87aa8fe320dc3f84dc1818a36fe3d58dbd90721e1a6ddc7b30475369e6d3878c9b7336643d94db7822236d606287890ed21e840b74db3822605f23d1c7a3105e1f226d8c16d00d636be3ce8dad906e1dba6d5c7b51b5320e43c94da7858236963b687ca9b471f2c062876d0f19368608d81d69b3f0db46cec0c51b371f5c6ccc8370f09365e02680a09b2b03246c9c0cb0849364638b874c9b1f1c743a64d8d855e35a220fc7170e5d107620f80d508390a16388873a85070a0c142870a9b170e2c2264d898e2e1d3a6c3c36108551ce638687530e711cde38687530e6d36166a6802e9b031c342a58d809b071c7c3a74d8182b215c26bfc7110a9605342b84d7d846a10b26bdc7110742054c1de4d798eae1c341ed873a9aef048c6bac1210e150e46386873686ff0e441bf80da8ec30d5c18545498a8a152423880190fd220dc3b045418d1e12e427445378a6e03342a04d738e1e15ba6b8c71f08120f226b7c01d005612226b6c27d04f60ff26b5c57f0aee0492697c4611a5d35a638983cf0775359e0ca811302b91cfe3aa873e9acb0dbc6b1c7c31ac320dc3eb47e3906e1f8a6afc0cd01ae09926aec0670e4e12926adc06101f6068403d4d598012001400084f7092a05bc6abc7f71aab20bc3d14d5387420eea6a8c21b0bb5353e069802e9a9b09f413f870a8b0f1c9c2c380670a2212926a5c7250e6d352607d82170336098a6a3c51b01b5351637f87050b11350e3ab873e9a831c8c39e4d3f89ea149269ec0fb042e066c1324819906e2062136c11302bd099e13680c904cd34ee386873e9a7317c4286853e9a6f03541344d358a421fc4699c837100534c61a986c09a5f1444260458d8b1a1c042c34d2d8bea1d1a2f7c5ef0e8d34ae286853f0192176a694c75d0e8d349e2c485870e4e349268cc45b1a3134962858d2380ce11642524d218a1614fa68fc21b0be214342ed4d1d80c2142c2524d1b80c203fc03d4d1989aa345e28484c09a2b15542ab87090df60eec152c2b9054a00ba689c71b1a23165c3984d0f85020c2a686c69d0e8d342e32b8cfc9a13046409181f69a0f048c0e84d058e361cc2681c54f0aa200ba680c7310dde0eba67fc39f08060f9a67ec28106aa0b3a67dc369062d) (ReplayFast.packedGroup 6 0x1a027dbce8b00d93ed602280a29f67175c7d8c5530b653ebe10e811b039d3eb634e84ee9f5716b46834fa9819a184478c4fa78d8a18f43564fa581123d2411d4fa382420e840e74fa1841e0f140b64f9f8aa617342d94f9d835e05f27cdc115042a07b40e74f9981ca00fc265808c9e7f1a3479f4f97839e074c09185b29bff0c3c1398dfe9b4f01fc02e83470416369a7b9cf731a913cee79d86c09d7f186475f4f958c9a194c3854f9388ca118c3854dbf81020d0c6df4d9b81020d0c1f28d9a9b5b36b41614e3b878a38ec3d182c09f233b84244444388861d1a7c7c50b09493e362a5856e9eeb07cc7ba4f018226065c0be432986523c027c5c27100d636b41604f8989f220a27c3c0630446036a7c2c5f104d53e0e71e808a9f031de440685269eff08940be4f7d833a098a7bdc68f0d0d36ee3ce8dba9ef3182c3164f778862106a787c34104ea020402e878d0faa3c3a7bac19504c53dce1c087c29d4f018c7534f718dba1b6c3a34f6f81be3db6019806c9ed70d146f84f6981b214e27b3c5f104d13d961f283430f52382c7b1801305f53d8e1f2820b03693d8620c80da9ebf0d441138e9a9ebb1a543a34f5b844e351a7acc15f02ce045c1dd4f578bca14827aac45109293d4e35a80da9ea31f9c3e64f4f80ae1222764c22300c63b227a6c63709493d2e11d808b1e931df43da4f479dc212327a2c2c3002e12727a1c51b1e313d0619d863f0d8e1ab26a3c35f1a8d3cfe30586869e7b1e543bf4f3b8c22198279cc7a305893cde34586869e6b1ea40db4f338996022a798c76f1e5f1e7477d4f2d8bca08ea795c16f1aaa0062794c50b0a713c9e19587469e4b0aec791c02d09153c861cf83e89e3f002424a4d65867618fc3638d6505853c764148dba9ccb20a47324f1b8c420a5a78cc35f0d813c5e0a1829d005d3c562b181389e270f642114e9f861a3a7a788c30d01493c3e17d83e308353c3676b8e4c9e170f8c0da4f099a9a0aea783c77300dd348e28c8d229db703a476d4f0580923a8a781c45109393af60518ebd04d13c0627280a49dff1a441974efd822605f277dc209022205ba77cc35f1d2d37fe19c8dff05ed3bde1af84209deb200c2904ef39aaa05ba778c68f0e8d3bbe104816e9ddb0f8c213841a9dd71dcc0364ee988b2122a773c45909193b963b7879d106d3b8e6eb816e8f9f020418782730f9d3b8622f845d0e153b7e10688289dbb01b46d78dc49db71b2427d85229db30d7c2114ed78ede3b563ce816e9da71d4c69d4dd381c600f418a8dd29da3040c29c4ecf8c1a00ba766c7c91aaa05d2754c1871b893a7e0ec80a09d0b0b14738cde9093939b608881749bbf08346db407380b201ca3e7c3390f9d374e03e8dde9b4701746d1454980ba374a2a3c5470a9139ae0238ea29ccf020c7354e598676399a3b1c05f0ec5372e1018dca8b0f161c2c442f581020bd2729c0eb0a4136c627c8db09bc30cf46f04e4b81063a122e5c5070b9538fe1a38e709bcb13fc6f24de780fa38fa6a5c70d1a9520e60338e9e906f080c72c48358406392a24bc4f7092d20ce03e8e6c90630d046f3406f80b201ba038c05900e101b602c806c836b01fc0da42c180ba0b02046c07d0119024603e809085ef020417b41b780fe06da0ddc07f0375126602f8498811301f404444ab810612aa24ac05f0929127602f849c8937017c24d42c780ba0b1a162c05d058905d602d817482df016c0b7417180b605c20b9c05b02e505b602d816c8953020c25444ad810612b2045c07d0115023e03e808e85f7020417d44af810612ba17cc08105f106e603f81b8905f06747544767906a1d9a409c83510251f0641a87c08f2b20d43ca4829906e394a413c83710511ff641b87fc8fcf1f9c41948258fce209a411c7e71045205e3f38816901b1f9c40647ef8fce1fba410c8211061207e4108824902b20bc40f47eb905e20523dcc82f0f711d9641c87648f7f20e43f5476b90721efa00cc76b00311d9e3b380188ecb1d9400c4dc58222016c6e24ec184023b02707c2191c1d0a1639282848e7f1c3439f4d418e1a35026a1c70d1a85348607f8d209a73040c69c462f8e1e18ba1dfc713077d342e0328d0a859f019416745718e2215c2252c067094905f6031817c8c5b1c3c31646358e1e18d2318c70f0c6118ce38786328aeb1c442ba456f8e2215ba2b9c7110ae50ef638983bc87831c4c1e043bb8e260eea39ec70d0e791cee386873a9d97066472047378e461cda6a9c7131aa533f60328cfc9d930d7c70c47cf8f9e0bda763c6990e8d37e607a80631bf13b160c9823a9d87018c10b819d02f936ce10b8063032a36ca760c07f021a076c0da40738bca01ca75fc617005d3af62728d2c9d73099475c82629d77018c10b819b02f9376e19e80ed08520db23e8cddb0fa13ae63ae8d0c8ed301fc10583e5022201741a38275078a1da275bc69d09d138ee105805d078a38ea03dc04500c203cc03d476985f61da43e94eb5820614fa3f2cdd70fc93ace2ed8eb18aa616e2757c691066120063f388008f5320dc3d44ead80fa038c18a803d01113aae1108e9a9d53019410b817c9d4f085c06d4dbd805a123a6cdcdbd05f5346e0258d1a818b03143648d9a858701741614ea581f63a8e030807a8f171e2c0624ea180ba0f146e94e9f820a3a7628580da9d37)) (q (ReplayFast.packedGroup 6 0x330c31e8cc899e733e4679863f19e933e6322864919f1454e2048d82909f042c6da483b909e20ea81fc69b056a40fc1dd515180ce01948a7c6090cc145363ba87f722971254004806ca29319f433f865aa28f0cec6d147638ec60b0a8a2c7050e120a2a8a1c27122830d24161513f8a423c1e7838806a27b353c252513b8a32129289cc6bd0c22196a89bc4dd226b116c2605133821a077c0db45ad8b5a075a898c5a303751056109834b082939b61048e6ca25f016c108878ca25b03d40f780a088d31554234870aa25716bc69746e786820b1a371c6e30e861b9a894c20f02e912c62588fb2a1d343a435651278cf21c2a712c2290859253e0fc8e2503f9216e117842c907f20fc42d89290262273242dc12d026625da41fc93f133604bc51c483b90762114099883e909f253c427813110b5253e097812d111525364a78667129916960d985a4a24b021c0f551238cd6107a890c6250dd61cba88fc54d0be216d47cd903ca23b0864849511b8e2e1cb2378c6f10ac2189a88cc4b909dd445e304862ca08718bc31680572085445630582ff0d0540de81b83b0a2271d0c25984eca2230e940a383bea21f1a7404f8330a21b1024216510b854e0f026d6cdad00dd442630186f6a20f097c226510588de1592881c6930e8d440635986e0a1ff1a2c34250fd82620ec287dc133076143e638d872ea1ef0e5c87ac12d076143ce1cb83b0a1e30f641e7815ca1df140435890e990421e3286fc5911ff93f262a685b898b30f7c69d4c1f89fa3f2260dc39f21d12f4e60d90df183e077c5e94c1b98363162876c2df089943ae3898746a1d306cc1f450e7806601b471e8832a1cb0e7c1d850e38b223412870c7570e75306e60d81e1178d437e0ed81dd1755437614382890e15436e04083390f19436627e845521af127474084aea1ab041429e50d38a02434622a86490939433e324849aa19b020c27f8828a1970d1c1098df096c3038c0768b60a193053c1e050c7809a4302862c18b02e5430e2ef85c8a18303dc19080a4a17f087c1f981cea16b040484250b38202336e10d80da863f0d3418f8acb84f60c2a068d0b3043209ac13190bf043210741f090b50802108c068835b06a20d5c1fe81ed03de070c1df8ec305c20ab414e82a7055e00bc5cc8acb0eb2334e34586e095972b2c6698b0d083e2c04584c66b1611334e38c8c310e5d315638c872e986319a43338b0295972b2c5854b998e4e184c32e4acb95962e645828665161d2e665cc8b4d8d422c3a565cb4d142242dc5654b9999b630c46098c551732334c1888183126d428e03190a29fab152c7ea50bf84323b6285eccfd05d13d1e02b8f46a17715142b350b9898e13145d650b786d210aa85ac3a1083942ce10c826b21631c941c850af8e3a1d3a856c45509fa42ae7db8494a1532ed40c58b9aa14f1a2434784c0a14b167440b8778a147019c2c650a1820603d45d9509f89ee0f367e2849a878f0f1c37783cca13b00cc263808aa137168c254509980a6058a84bc657059d425672a85229e2b010478a509386ae036a848cd2f211f1a3c341508d8ac616623c9c5630f2601b2845c3f108394226085811117391e4e3c98138a10f04840eb50858432036a6dac05b1b69420e02b802ea10309cc1898e3887231d541c847d186720db43e88e38a0ff0ce4139830f05ed41f6282863d093937766ee836ea0f71b241b950578a22415a6eac2031baa05ca83cc21f07e6400283bc3f30ec141d604384d2a0e703dc0525071813e07f2836d06d089941be28d8d30a0ab097c82a506d9ebe17fa835c6030c4941a61ed8d42a0cf052c1de5065854e0eea831c15307a20ef2830c7570e8d059e08a81ce82c3059c00e8160a0bf0d5c211505d8a9a15ba82dc70d0ea641663458746a0af118425250558bfe17ec2268f5f0891414e38690518eaa1d1a827c07d01024136149831a89231a4c3744487890e0084248504b8ea61d1a824c4d90a6d411e07c80a4a08b014426e904388b61222820c397075d40fe38386328bd316fc2f4503d8a9a15c281dc4b91f3d40e6041807d08de134281bc6f30c4540d62a68572a06710141f5503180fa02047f7502f838e07ea816c47f0ae540ae3ad838d0dc140a62c88730a04f0abc1e050258b2a1cc2811c75d0bed40863ac8746a03f0e5c20483caa03b1c14317862d00ae1174244501b8a9615c280cc5bd1b11405e18283fca02b182c34050138eba096c2245011897216ca807c591200940360e385b4a017183c017500980fe020c2d3c5bf0b4d401e03f80831fa50fb637a83eca00b1c5c39850038eb60e34226500186ae1082763c70f1d8d3ffe3ad87469ffb159c376c6ed0e6117b611b85ec9ff71bac3114ecf8c1e3b3a7fcc54d0b653fde0e38ff58aa616d27f9c2590492036a7f8c14d0ae13fbe1b483189fdb04cc0f44feb855e0eea7f4c6f90d013f9e37c86829fcb0c143414fe38c1618ba7f0c7110e8d3f7e18283f69fbb020c03e8fdb8a3e133a0f3c07f00fa08d40f34fd98a1a3f5e29a80da9fab05642b84fd38a8a16a2713c35707e6389a7e8c05d0ff237ac6d28df1001e0b0a7e7c0830a0220a27e6c0f501b53d9e0818f669f971df43f94fc988aa3f1e24e8fc59d1601ba7e1c21b02063a627e0c05b1bca355c0ba4fbf83c202227dec0391f7703a40374fb98c22) (q (ReplayFast.packedGroup 6 0x16fc6c4495d92ba26ca958caf70b2e25aa957d23f0e614ab608a815ca5573e6c2fd52a99a0a2272953c1790b194a961ab92a3843e1082950c02903ad4a7e0d881f8a53b1554017529b8a5e1d642fb5299826238c294bc12707614a561c28334a5271c7c948c4090e994a3e12280daa51b1c9c2c2528b8e4a1612944c669083d2bee2c88afaa50f087408d81d0a50b45fc3975283846a07aa940c6030cca188a93fc1330a8a15a2927c381249d49f667e82e6a4f71c8c32d52798e4a1c2a93bca1d0812284a93ac133026224c2939c02f075249c62ab870aa4df03c4732504b8e1a412a936c387066941863869060a4d70e0419a526980ae13c2933c13321e5499624182b70c65498e3508d8ea4c3085406d525f851a0ed292ec1330769496e1558632a4b310142165257938619ac4e052558b222c12929c2ab0c5d49461c08444a49f0aac19a495d84622572926c1330ad5492e08a8164a49308541345247870a1ba2922c3830669490e2b392418dea0ec291fc7170e36286291ec591145d44fe075913e9f4b03847d24f9d844a3e7278bc2ad1e2d36fe1058dbe9b37082c6cd407381d601ca90cc041243131563338c54a37703b48dd51ad81c246b28a6c0eb229941ee078907aa19701748654ec581ce3b12861c4f92185427e075909e9f8308447e04fa78a0a3e9a71dc3471c7548ee07f8e6aa3b71a448ed51b3821a46ca8d4c03d235144c61069130a47309542fd50cf8a0a433a584c66716113cce0728f32a16b0d4485a4fbf80763efa17ac34305e936c60778db09bc303b46f0523789fa392a2e5c2130b95379602f8de4a3df13d48f7516d844245b291ac2212395476607b91d8a36f00ec8db51158d224452919c2231b8d2d860748b60a0d71994835509786ba425a918c2271db13d9e10d8f66a45f1a4c7f15027879e409a194c0f9065120ce06f8832a45b0e841fb50158d1a40522d6c2210b5948a61ee8d429f5708847d54d0f86aa343a46fc68b11be1a3448c88890d2221dc1499228a457013c15d522980fa020418d8876a44f0b8c37152258c920dc2911c5e3099d48860e385b6a43f071c90ec5b50e120ff28f4c07f010238b26e6c51b11f70d6406d48df911223ec90f868d00fa020c2688dcd2442237a6e6c08300fa23ec267851d09a211b47ee921d0d221d0c03f80810bfe15d42b7821b1b9a15348f48bc90cee2f0a910c46f11d5487e44488fb243e3f7490e521f911223ec3a1808300fa17dc28e84cea43b01f404086910d1a21cc8268910a09f071c8fd48fb8d1a413c34788faa09f413c348868f10dd486e2fb85fb1b66349a6bcc7231af148662b1813a8f131e2400180112155485e089801d0056406c24652158e0e1982909c60b0d1a18ba853d0a70d0548460c39176a41f03a41b8520d9b5e01b27e3c3a107f13c4622884988ec70c3c6ed43719f8e1d8a116c8070d920cfc6f885270a4608b42618f1106e1482e28d82270bb51b9e13a86e6a413014c0b2520788de41d2902ca2915c204cc4de52038cca19ac5854c31960a30c45804de78066379a2d6c1230b59351e03080f31a8d48063d18172a3ff09c41a382c09f6b03cc7da51fd808e044c0cb815ea3f715342da51f98442059a8fbc70b1dc247d630a802ea3e7164439651f18eb61b928f7c453098a12a28f6c3fd084947ae09185b103ad47a60f68d069eeb085c07a8f74a3cf010c3108472a2db144c8b651e58d1e185c25b8680a3c71d648c251e18e4e196a8efc2230845477613c82cea3b70c141974e459c8a06ea699c33d01e21b2c69951d98642396a8ebc4cb007e039427b84511eaa1fcc6f587bf100e11c42c98520a3ab0e5c37b51418c9245028ddc1e12375474e0f780a2a3a307bc0e851ad807646b28e7c68d09154736093901aa39716bc0e851c9840603b46da51c7a03612228e2d0210a75470e10191c1821605ba8dfc21102dd46f681e8488a3770c5404451b98aba04e2775ceeb0f6d46de0f080e1011546d62e681d0a36700ec0ef8138a36304e48d7c7950f5946b60f08f4a9e7b00ec0708f3ca357019c03287270cc120d61e28834a3530c5404640d1886603428d3c693222d46962e288230f4d468e3f991a18ffe12aa8cfc78f233b208c2e2519b84e20b028ccc6ff0b1d465e35084091b1d46568b9853ea3271e9c41185c8a3231c24381858ea31f03a419d918d905236d43b7800500d9462e13a8da2a31318fc8a14df5868237d28b3c0d3018e13848b3853aa30f1dac3ec51858d2e1d1a8c1c3d902b946060c48203048145fe37783b09dcb3b94035517d8fee37ac6aa8df1001a05ba8bdc6090c5d45e638286ff0b1545de1a387ca8cc71b543a3465f8cc61bfc32f5175802212728b9cf7105d93cf60f08f3ca05b152c81651718e2e1d2a8b7c4b90d0137561e283471ba945b62d785daa2d71a7404f84f0a2d309c48a35167804e006c34a8693091545962028d88a2c711542544db7841236da79ec08b1e7a04e27e3c017000e3f1a8b0c6930c59457e3b787f1092945767e5808aa2b71a6c3a3515980d61dbc15f8828a2af39441b74cf581a6033c033806319ea176a8aacc41170e061c6404ecd80ce018c2a5858a99f31c74350874a99eb154c2c54cf3972206245bd4cc983022dea60ecc1d030e063460b4c1d983a060c61c4cc79d9a0b1a661ccf3198e) (ReplayFast.packedGroup 6 0x46c0be54558d26182c8219444a8a7087c0eb545196de210a611c3a1271d306622d802e96ff2a542c88a9296df2dfc6118b6f030e306261ec16f001a20a25bfd45116fe063461e54518302060c5c2544f88ce1302a26cab50812299267accf52145512e0f781f1035d512628b84a4a03f1c7c80f5447844e176c06c8420a88b182c34990150d0e09eca145443896a13a2a20cf8f22761b8aa1fc557024950f60e085b4a8771acc80a543994b229742c88a64a83b1ba4a0e86e0a86f00dc84f5435854a508c0a183bca86710145275431806a01b2a17c459284550b606580c9084150ae3178707077550a634386b70615183e31787070c1a183c1df9427828600baa12c9fb0b2227daa11c3a3074a00baa10d3110e61507e06b84a4a83b143c29c541b8a1a14e2a0cd37112ca165c56f518f80ba463a9b6d36d15cd505e202874ea82b16040d35413837a04f412281f4a823340c01781450ae14c4e589931315d11d463a88d8f166616fc59c540f813e13b2a06c14b0781502e55a8aa90b222ab266accdf19aa10a464b4959880625623c4c05f0f112b0620283e6957b2af42df8ac0a813045c08c870aa80f033406b826aa51f0944947525b8c16494e34892529b3709d46cd4ff3812a07e24a7cff301b602544a7521d8ab616d28a8c60b0d220c14341915124b6071c90e923107f5496e92d8691060a027c1558332a803382c3d951518c161a4418286830d0e145438793ff28021c0ca0381c7243a0fec7ff8f5b22a23d0aa03d25b0e1e0c1430586910d0e1a0c28a93ff28021c0c932910f096e4cdc9ad91511a61496e182860b0d221a1c341851524b613027b0c4171ec150160df83faa8071a44694540187fa0fdc0df81c7082e036c01384c11d8e10e488753ff812a0e1c19853fd87b61cfa9fdd2ed14b14fe6393865ca7ef11649fac58b1efe16129f9c1c70b714fc66d9858aa7df032c06484229faf14b47eb53ed85da3c1417353eb84b64fa61e79002a7cf4f0c1dd53e58aaa11a423553e388de2b629f0c5cd1fed4f7e1ed844ca7bb1ffc40253db881242da9ecc46f159d14c61e784488a5314c429480daa7af152c98f53d58eb60dfc22653d384a64ef232dc4a10cb54f46393870b23eb184c8fa53cf838e0fe29e6c4790ae54f2e40687baa6071d6c98153c5838e4f147fb53c98a964f1e14993a7876a0ebc09386f3274e15ca9e2c5d920bd4f0e14e82ad005d4f069768a66a77f341453353bd87b2400a278c69509e14eee2aa861326594ee638f9342a76f38d429053b58e621bac31253b385e20c5a9d8c09d03f94ebe149906aa75b16f43a753ab846e4432921c5930262490a9d4c72507be1cf29d3c46d0c4d4e960cc819d03ed3a5e0338e969f93071c7e453a393ea295c9768a20a74304c4879539f8b12162c9cec5170bb54e6e06b8538a73316546825397820609ac06b853ca72b049c718539387aa419a9c8c3a11b194e3e1e89066a71b0abc318538b9b521fca9c4c15505720efa9c3c3d70e754e1628f8ae4a70701440fd505f87fa417c1fc538186d21b3a9bfc36706c61e2a9bec7430899285e6828a16a6f71a4c31a5379846e10ba9bbc1f703f603d40525375803e00b42445373856218d29b6d36d12e14dc62c8859512d14dbe38f874ca6db164c57e536b872e1c6c1e4523d944e48f4511536980c201941765367a6b60fda988c71726214d9638d872ca6c7112416e844aa6c34d5c1fc935f843207da9aed35b07f133662f18cd8a6b70e9c1d4802ea6b3183c145535783ee07ec07a826aa6ab0fdc33d870aa6a704e46d5823aa6a31c3c1d3860f0e154d3e6bf8972a69b1a4c825513d8c1e182489e525f824e497a8efc3f907fa0d5c8ef44cf810e133a9a5c6090c614d2601783a723ed4a2e2a5928aa68f11fc9a2c6990c594d0e2df874ea68311fc3164b358c1e18b253aca75157a102459a533f809a03dc050533d9d460bba99dc09d090213c299cc711266f1a547ff53358e0e0fda999c12721e54cc6307829f0c5d45fe8bf8730a65f183c151862ea65b1c9c385532b8e2a1cc2994c54d0ade40f4993c45b264b0154245532388da049c2b9532181da45a298fd0f3024e15c298ec3611c554be61b092f8a6371a54825531988ce161298bd0e314294c5641087f88c3b187437b53138b222bfa988c7190e362a2a987c2931a014c361ca83f6a61703d40505309825e25125fac08717e94c1e3878ffea60b1c0c383865a94871644521500b8c6a18bc241900a9b0f10046c35303871a111a980c59113754bfe82b8584a5fb035413152fb8a5e17f297cc229085d3a4e1c78e92a5ef14bc36f4e238e42388a97ad0f314a94bce1cb8d70a5e31a7c94952ef84be17ea976c29320814bae3a986dea5d3071c3a386fb0b694b9e38085b4a5cb021c18d52e3810e1342970c04f01454b7e1cb92d4a5bb08d488646f58dea0eca96dc361065d1bd637a8568a5b30cbc19886e9055203e405152d78266437a96ac28d075d4b4e1778fb506694b460d88ff4a59f142428a86e4a59b021419a52cb8e2e388a920d2410ad14b26155832ea4b7116c92d52c787ee087c0e852c588460fda961c07f00fa3fb2960c4290e92236295fcdb30b194af611a822f13014aee1c082e705d20f6475152b9836626f295bcd030ade15c422d8145005d4ad63358a2ca567)))) (q (q (ReplayFast.packedGroup 6 0x41863479060a943184432e52cfa59e1ad4340549f897e16caa4ec04b1d45526e3ad838d220152661fd844b042a31c2a4acd7907b649f2a48c0f109f2367aa45c0571831483e19d920ea8f70fe437e8ef09ec73f0c28585849d3f08540818dd885eb3d8c74f82f4a8e307c40e84e5d80b23972a37c73f1a761d4c29f545181e20dbc291880d0fc1513601a810d03b6039c0db949100d94f3e10891c0a657140c7aa502989ee3d5209dc79f1b5204ea688c35501b5310627e8455092930ae0868201036d0a2618582890d01240e2f082071d8923de08d92349197136474480a3009e476a3c9c0350f2522f621d8746915308440ba489788a2158c238488f81f2142426c80a300421302445c60b0d0522060c38c4090c732ec1e28cde834f18447f240cf8e4a069c06788e511ea164442688811196406c9998896909b428c2de88f722a622720d3d32b034d211628282711ce1069e39288f4819f033c4438701263e2272067c7250e2a2394067888f2052222a067c8e5019e069c38a806300c2218c42681ad1089218e38a806300c2008c00d884504a6059442681aa908b40a4422484d8e2a40a41ec8844834f239406787151a21033e06980cf2146176c392870311ca031c0318061120651340d3884d0262164c5b788bd185603449e78264834f1c94454839700c601840d3825321f6218aa26c06300c2008c00d816502c6094ca23c3d9035922f66b088bca88b0e7c20183c8a8571a5c3ad83890dc1504e7f2830526693f963488fe4a37700ec8dd514d89ee453283dc33f20f5470e0c091c2a74b1a2ca384fad813e3eb2932c69d24c9351e1138d46a353038c8d451198d1e446291cc75524713efe0708fbea65f1a6c997422d8fb608b28acc05d22b13b8e0c28ee29d7b03e475e4dd580ba3752877c08321dd374602d8dd0a0ab1d7482a4ddf80fe377a8bec05b22f93f167e284949ce319247389140a6e31f243ba806d000e0b0a855c187229a355441b8015000a42aa6dbc07f1b6d4d5e0248d84a67b0e1415382eea52b0e1c1bb80daa4db0aac8bd513d80aa1222822c3a5077931c60818e1897230d4c859475198562e440c18c4c8c5b025493640278d26009c157942b0c5e0f5438287070dfe18349c483bf028644f49fa40278d26009c316809f05564a52316c693274a009c2418693266231c423f94930c6a18b414687050ae605143a8802e98e341140139307090631c4011806100c6031c067816304d6237447a937128a131c63498f79208a009c98384830d264cc463886090c520f849ab80cb06fa4cf29abc3e1059e52541c782e698e31a4c9988027090611ec0178c7123c3156c0e28fe3897216e2665c4ff0b46458a638d1e10d2618bc1469331004e3f8c822946f288a1354a1a830b289a009c349933109064c1c23d802f0aae31c4089817b26ad31c62c3944707c20b3c6388ccb19be31343b48cbaa3c31a4c998802709063f8c23d802f023618bca37947b28891ae625186b923c14dce1be86bb0dc54d0638087030249411601386930c164d0482244838d26120c9b95045804e3f8c34993310c1618b43178483051a511482284d5096650d43a88c192826036c947838f291550d61be86b70dc54c1e34993069fc7009c7f193378972071c7584fe3804e1a4c305862d08f6120c23f870f266e3f8ca1a888711ba23d442181311c622382a1ac6930c164cc4387947f26b600bc0e193610226502482f80d7044e35742c64fe3804e1a4c305862d090611ec317828d26621d449ad802f027a070c2ab9434804f1a4c01382ab1fc5525e07980a4a927183423e862ca8ab18d4317860d0911009e01394550d26182c316862f08fa1214146829f29265042a4ac3e11d460baaa49c8871c0a22c2a2ac02728a952463d58770a91f1954385548d84b607f2a30c5bd0bf5251e2028946a8771a4c9d2c70f20414d8e1138420a03b16cc2dc8fb30442036a6b7c5090a71009e349860b0c5a18bc14682b1053e009c23e94110ea3221c820889c804f1a4c305862f056218b4821943b0d0e009c0528df3218203cc374875b291e1c3c34990210c16410c80a86b50c5e0ac401380a5019240743168df30d0e430437493f30bb61d6c079943b051a33f4176848908b21d449d2858c8ea3405434f870f0ea1009e38786932042182c8218687202a0d6435a862d0c5e0ac42448027287635bc9b1874728c21b54a46948529064ddc0df826b01f6523e67e83e105d9523694781f9037e036ca45c079020d3e4607f82ec8ea30fd47c887150ea24c4c3988b128ea31d44a26d23d208250e23a8d005289a1d429b1cd6f0eb60e34a0e825726c64ef4713948303e952268008219043e07e2a43c21503ad52160fe81f9022a4262a41c05502c5520610c81f4a8ff00bc0e1935ca8fb1554235543582ee049215cc2b9286951ee82b916d0b1951e635b8682999317347fa4c1d983a2e0c6648b6ca8ef0c3c21554758b9a17eaa39c4a50bb6163aa38c6b30d0549c63939270a8df182c34986b30d0651b668793f8a5434a84185546b8bb645b4a34c22707f10fa620283e8a8cf16f47fa5465829609aa90ec1c52439518e1a683530d05518630586930e1e1d1c36b904320295156a2a922ea8bf0d34185539b81924e6aa2ec0570c59336666c8c8e9e6700fc799545b87420ef2a2cc21d28af) (ReplayFast.packedGroup 6 0x50caa87c68b28c6543aaadc23724b1410e8218486aab3152c996461f8c3e1bda927c69b249d555e2cb9004aaab33241325553870a1b82aa8cc95030e312290ac7032429553e1878ba6aa9b2e843108bacaa97077411d55498e4a1cf2805c6992015551e82b8f8f09d95516153940caa871a5c825554180561564a6dc5b929b616caa9fd53f06024d9aa9fc02f039a4d7279fc60b00560c141d48fe51e7e0ff428a81cd098154f618291db2a770ccc07b80a2873b0a9c1974129873a04a41d855398e8217faa9bc3210f8554d607d8f04aa6710cc918553189ba39f2a97c7f1101d4c5698a849a9d1701c47458c40aa5b136407c85090a7554ae12d85faa35b081c8d655298bba14f2a93c7f10fd1549627b8d351881548e2718e7ca2bb039462084c722b9548610791c0aa3f040419a551d81d6391aa8dd3110e5d5466263913ea77b097c9de55178e8209342ea85faa8f31be43a29478aa2b04cc4e1551395ee495457055118d3e1d2aa87c6b70dc154362ca896f0cd625aaa85cae10cd62b92591cb230b2e25e2a84c70d0e260f845ad49838b2216544c149858b2216544c25507851a3812a82d24907f1540e5c886deaa0326240988a488d771aec63848978082225a062c0f1018953fe38f840f0e9953f634886110d0553ee65f8c51078a3382a7cc3cf26054d561fa8fab26a953de08a9234a5b7100c67f842b05e24b6aa7ad409005d53ce2dc91f90b6553c61499120a9df0c041fe4f23803e3c8aa76c2931c09537634d862ea99711fc2b74b918a362e42910c4b9244151a61109468a92f154ca2753a58bc608fa9a9c05901d20ce43c5526d805a009400f9366986f30dc03552258216080c9a94f49808a525a792c04f208d3bae80d80550add3b2e207839f07cd3ab634d926c9d0b18449d24e718d3218d26f4c4d9009a411a6e9c6b31f7133ce1ac8c7098d70d1c1624c539bd23c42623c6451585311632283471d092e2e040807f18d52e06282922496eb037c0374881840a03bc3c7453184ea141473843dd81c207848db8f490485059e3ae84270bba1c44a658531203653741ee8b8702ce05643a38b7511023bac2188b8b16f12dd6114875d0bfe0154348862b09c23c920b3d4cb203653741ee8b870a62109c2ee871116ea0c34694869d02ce3b2c4404b7d847e2dde3dc87dc82cf038401e80890ef61e0470587b9047e07fc05f82050402080c5c0811502ce0f8c8408b77032631141f98c5296ef2df485f8b76970f33cc0c9818718992dd6a7683dd29ba14c4a6584270bba2de45ba82290eba113480d83dd02fe01543ae87110772057401494af0c561d1a5bccb790326061c6234b79970e2de25bacb8b11032dd40c98880971703847568dd30f0202fc3dc823e970f06245c54b75970e06245ba4ecb80aa0ee43158ecaa9d700cc04454e9844e10921eed4dd0452532ca2383dd01c2109c2ee853104861edc409855d0b324f7e802897287bb14c4a6e82290eba406c2ff85fb0a1a532c38883dd12e22dc49ef43dd835a05341ee89c2a9cb13f441454e1822206daa6ec75d0452406c2fd94dd022606660cc8f7ea9bb1d74224875d0bf60894031875d0bfe17ec22683511d354ab686e830aa36b144c2d791349f2f087c1f98f96a307144c89a4e5188be122a61bce5106d92e06a708b81030e30da775c2290eba3bac2fd4f6d867a36e2775c75d04521c44a6e850d16e2112a765c48b0056460a5b8c74709c25392298c2290eba2dc4298875d0452406c2fd822716e2051c0a981d9299615748da81dd0bba38442138eeb1d960f3c61a4ecb81c20624a754b718eba08a480d805503ba0384a6584270bba1574a7492ad29da112c2268ecb29de2dc461b8f6d29cf539c3ba54ef84521d74a76844d203601540ec8115230553b6a6e94ed09c21d7411485fb0a1a1c44a72cf71020a14ea956c1d902fe4ab4a7254e98452406c02a81d92996109c2ee855d02d253a408a944702b953a6101816900aa077407094e51dd653a412054ed8eba3f82a75d18129d31edc4098598a9cf1fac2cc54e583ba07640bf815d0226538477554e388aa13f424e54e1832606245b84eeb81c22e0461b80330406061c7758240a9bf032406b853aa9bb08a43ae85fea39f00ac00e868f239d536e11081cea99708a43ae94cb01fe17faa6cc08100fe2f0aa6bc7ab0f69535631494ae818b0cfc06247d184e60c3c3e847cf974e2e843e78ba48ed32eac5cd8b9d17461da45d254d3805a00ac1d58ee09c6f080c71b816ca9a306045d44d9f81020ce41878d9ea99f0ce41b954cd89c63ed2a65c2290eba52742ff83d90bf61134286806106f6175406d54c98fde1e0aa63c69120a5531607d821704d526e64e289bb0b7e26e2a61c7550bfd3cb60778f2ca983011c0b154bf81f609aaa5ec63f22861f34412866c95873f4424e801113b3005c6d14987930e2b0c4b082311369261ea5e89d9045e261aa5ec237046a24c298ad3150d5952ee349902a91171a3444554b98e860cbaa5bc07b05c952d62da85b90a26116c7b0935ca96703a48ab806e9b7b015c6de82baa96313d429154af80ae0aeaa56c3d7055e0eec38187070e761d0c31754ab859a036aa54d423005e04fc1de54a78b7a16ca330c613094219829dac66b2769529628984c0a9471c243818588903717140db87ab1035)) (q (ReplayFast.packedGroup 6 0x2c460f80372b75461e28f8241080e10aa752c1011d4d39b627a8d3388a612aa629c2d92b422e9a622c1a50ed30b6c5d441a5976a52f45d18bb901f601847528bad0ed22ecc28781a5175e11446298ba5223a0d645d58fc31d4e2edc5cd8503078a3112629cba3177206945d786451d4a2eb46298df48ed33a94a5e8ba3177203ec0308d33175e14647368ba5230e036c7538219042a1da28c3d4bd17462ee41a98ba701e21b2cac3827506822eb45d0954d00860c3cacf9187052d06965d194bd1cda2e9413a8bb91d4a03ec0d28f051d462e84aa68021006244ec31b8df50f8a1dac5d4829705c6553aa5ed4bd1d4b06940258ea4a97b2ee45d18bbb2b16561ca5e558b97721b1cad454bd97425534a5e4f399e7205ca8cdc4a508b22eb2736c51901f6018488e83591756036c7538347042a2e6c5ce83c51cda1e946d2919b2b7d3be6322863f175e3be45dd482d97761b2427d80f10c6e0cdc06c882d1736016c107958917460d545d2958b21b55626107805b078a331c6f887a10f8e004c1634cc7801a003c6634d638d9203c419b835b06ae2e8c5d29589174237d46b1959e905b12844165147810209d48a3526f8d9249baae9cbbb01b2032c27d85050a0e2ecc5d78bb70942184474290a70b9a14faae8d5c90481573e32b8baf1772037406680c90196573c5af80ff01f63a445d98b9f174e1b2c19c830f06de1f8440695771769573e06e803700de1dbc70595cf20fe2e9aae7c1051766573c27b84fb175e195c5dd55cf820a2ecc01b86372b9e427c5d755cf82022e7c06e80590102195c5dd83451b9620a45cd82072b0557365a784f709f22ebc4b08bb6ab9710c491855c982fe061cae3c17d17353bb619c830f186e3bb471c55c58fe2342c67e8baf0c6e126aae1c0e90ede200c7268193173e428427c85df2b49395e27c8e569aeb019c6ba4f779eee2ea2addcba905a62e826bac3f30b5a089c5a795bb176216bc2be81d70cfe35d2addc517044e424c5da80dd00b613d4041878b0f7206242f28241084e41e28a1c34901fe56ec5d7850b26da450cae0c63f17714db603087c50f9237ec3b58d5502e605bc1e28005022242245d48bab05c2087c8498ba101b62e941a8936d174d450e8a195bfab0e2e82adec015002e05bc3d182c2ab770d2432485050ff2434cabe849d17622eb422791c789aa012c8e347f98fee1fe46aa8da502de56e600982c2987b201c4018dd718793a460308e90ab6f081419e8828ab6b02041a18df0ab6706745d44e8386760d045d38e831749420e7709082ab631274ad7c645177156b607d90a116be56ae01b95a381d601ba0d2c1a5175134ce07d806109ee017cad5801108aa2ec4ad695a30a2a56bc3228ba306ba036c0ff821b04322edc5d585df1a6656a2ad7c4f7093556aead595ad97763e9cad455ab89ee1254ad1c0fb00c213dc3fc8deb1b4a201cad595a7174e568cad255ab9bd6201c27b851b176e177cad295a9974e569e1718ba8ab4b03c43658526ab47177c5db821b01b60cdc1ac835d174a2e8c13a8645058556867d38bb8ab3f0c3c1b7559d8a0a126a8c5c0812315566e5d2907917395626aca9588ab3319242828deb0f8e1274acbc01722815656078959386922e02418c30f1061564603080ff1eb5563e363863f0676563400782c30f9a1f9c356558d86760174874558b90421ab2ab5c63f1b5a55aaac4cb5f2b0f0b845d455859736560e2bf8bb69b5b000c0078daca86f020c27a87848f972e6c85487ca9ea33d44161514b8a622ea27d3d14b20f618f419f84f7286e12743fc88211f4d50de364833f01e218f427b805f0022126c3fc8deb103e20844038df10cde1ac4293840d0b8236228a5c63d09ee1f6c7dbcdeb09353b0e7618fa985a62ea2761cbb90c7a50dc5d045318a622e7c761819d02362e741058bab08664fbc068453183fe08041038205173a2edc5d5945902fe067c2bf8b5f175e14c46f58773229514c67138ba528b21f4c3ed853117460d6c16982d707b22e845d3841b04e60c3c1f18e388a6315fc7138ba5175e51640cf8b5f02fe15e42c08063169e14c45dd835f1eb648c4212842708620fc45d3870b06e61b0c7d445318a62433c0048fb6ab0345045d7482d869613ec252857f0c6e2edc5da874904261ac48618815105955fe0cf8ba8aafb1924228850509394db6139830f052a387471c4c979bb62df6214820516f930fe1938df2987702540fe4ac7a8324db2551c5950b2e2c82548c697070a0e7252aca85158e100c5514a5194a229542078a9094a310242028a5092c315dc2be828292b3251c4ac89609873477417749539876177c61f4947928e254a5c1cc971706062c61c557b803e0b3a60ac18b0322064c60a4e0781ce381a4a6c94d12a125fe4d0897eaaf3160c38554b182f206aa616d4b1185a13245d954b1899613145d84f0781d63c1ca58557789ee1794293557580ae123a873c0df21cd55ce0268164aae31314a58956fa3422012ab6c05502c952c626294b0aad70d243c2556981d6149c72a806caacf087c0924e359c6a148aa50c6b329414c266da917d24eb005424a49cf87fa087c1fb4949849a17e2495c92b139e04c44ce4947928e25224d0d27526122682ab2c7070cf647b2ab1c385051a476aab0c121039d557e2b18964aabb188457054338812) (q (ReplayFast.packedGroup 6 0x5e427c8bb7034a48445af41a5976a0f0c5d182c5176605e427c8bb7044e2eac1128b9b078a086c5cf822121120afc2f28189168638da0bcc2c517660afc1e18ba303fe05e40d28b9f0ed62d7c3c282991756088c10f8227173642245db85e3159e2ed46da816f06921e9c40b88230b3a36448614acf8f0a0b145d982bf07862e8c0ff80c902fe534478282e3174245a45d34299858a2ecc15f81790ed62d7c3c281a5173e0f0c5d1805d03fe0d1c3c587b9159e2e6c1128bb70bc62d0c14c8240968710a4ad4429985322ed2567c3c317460b145d982bf0f0a07fc1a38ea08f0b0b145d982bf07862e8c03f80b9173a087410f8b9b2b122eaa3b5c1a5173e0b145d982bf07862e8c3b5807f000600345ce821d043e2e6c5d58187241a3e823b5c1a5173e0b145d982bf02f20f0c5d181ff24221e145db83470676178c5d595d51c9a1dd43dc842b048106961628bb3057e05e41e18ba303fe069410a821916be2e745d5807f068e1e1215fc0eb01de367a0bcc637057e05e45af46438cfa2e9231dd56f0a4105e66228b9f0c862ebc1628bb307862e8c06b80c9094a415c010845908c62ec42758ea3010642e40bf8179173637545d5821f044e2e742dd8bb70b462b3a15fc6370c862ebc0ff80d7057e129482b845917622eb4041876a857f0f0c5d18347057e2eacaea95db0c751dae01c8e5c8c870b145d986431736085c5cf8225176e178c2fc876b02f225a23b5cbb50c862e6c1118bab058a2ecc27b829985324c845dd4643858a2ecc3218b9f01de13dc1e18ba300ba07fc5a18bab043e2e7403f8e3b0ed63edc6f8476b87862e8c19d8ba7058a2ecc3218b9f09ee03bc855876a9c770f0cad78ba296870b145d98643173e13dc07783c317460d1cad795888c870b145d984f707862e8c0d2821504322d7c5ce8bab01d638fa162c2c5174e190c3b5d5a716bd0b163218b5f17720b143b58e3b0d8e2eec5a183c317460cec5d483c31746035c06a82e1174209c416186370d812d0e0bf83c317460cec0ff80d701922ea40cf936d17351dae06482c529be0f0c5d1833b1772190c5af8d1b1d463c14aa68e71004200c45d082712b3e0b0c3e2876b052e0c3c5d2868f09de19f433f8bbb27f21b1c5a1559f8c6e1914aeb42c58c862d7c6228b9f01da0f0c5d1833b177201740ff80c90d86561c5d082711c76346c751954d26f60084475896b2b3e1f6c3eb87c710520b0c16286372baf34745d7559f973e03b41e18ba3067637841b98bab045e087c0fa89bc9c770f0c5d1864316be2ee4ac38ba104e20d841738c45173e03b419d805d03fe035c064817f033e2e6c71d87db1bc22eac10f8227173a2edc03f8df126da0b1427f82c3175e3bbe5d8863720ad38ee1e18ba30676375c3e382c1078a2eac10f8eee9b8b355441b464397720f0c5d18dc501ce2e7c10b821504322e6c5ce8bab078a575c3218e3b1aaa001c3ba80709d531b6429f4dc59d520f0c5d181ff2b3e2ebc3228ac3068e2eacaea8dc52bb736bc726559fabae567aaeac21904462e7c0c38b9aab3f567c5d880831d520f0c5d19211176e39343b787730f3a432c6e28baa9ddf2e748448eeeab6f0d24ab5559f88c20f0c5d180d720ae357431b959f175a00e4037876f1b8637d45d286110cfa1972acfd05701ae032426a853b20361a2c30890429d53567c5dd80b324222edc2818baf1d521dbcaeb8e4ca4230f0c5d181ff044a089c10d8b9b24222eaaacfc0b301860f0c5d181ff0a0e2edc11282270f962eaa162c0c307862e8c3228503058a2edc112822717360f145d54ea99b861e7406183c317463aa431b8df505860b145d280132b3e2e6c1e28bab043220dc5cf559f844a2edc27f954f8cfa2ec2754c79d01660f0c5d181ff2a9e2eac7548bb7044a086c5cd9211a4222e7aaa7c2190446087c5cf8b9b211220da754c4ff20ae2ec21e1d5d52bae56841e18da781da03a46cfcb9f188a2d7a1e1cda703fe2ea416d82d316be2ee45d080591b3e0f0c3bb8bb70fbe3aa45d5833d219a2ec4aa78b9b042e2e7c21487631b462e9433e8bbaaa9f2ea416d8ea917720f0c5db8da70f3a567c5cf8215211246fa754cda70f3a37160ff8223043e2e6c844816e9b4f1dbc6cf95d49b470cfcaa74d9fab421ef60748e4c8c87085c10a8b9b1b8a2e7231dc2190446087c5cf8ea91735115e3d387fb09350f0e113821b2b3e2e7a14ccbb52bae2d7c0ff8c45173e06245cd8ba9043a0b6c17182e1173a2e8c5dc8ba7174201fc02e834704e210a407695b71b46369c6cf87870f7a1f5c321863b07862e943ff8de10d9619941d8867d0dee0a645d884570086134c2555321842e2e7c5d4819316be08745ce807f044a2edc0ff850717720b6c17182e117462e9c5d0863f2641576640a87f6abaf2ed48548193042e2e7aaeac76916bd5686ac58ba6ab3f562cacf4ea99d522e72acfd59f17762e9c61bcb5f175610a419e80e71f522e8401b8c37061e2e946858cfd175e18dc33e8c1f1761567e5af80e71756562c5d386c71bc21f6c7d4877300d62e82ac5c2d71751553e36383729df3019c06d9093066e0d6c1a88ba517462e9c13a8ef905861f343f38f408b830d2427985170a1614443588bb717662ec407594370b82149aa5ec0eb1cb93f1606180b1066e1154a5e863723ba2e8401b8fc4a97b) (ReplayFast.packedGroup 6 0x12b472586c10d8605e408d811d0b962eac4008bb10046036c06e8b9d070e0424212842307c6109c1bf8ba706e61f643d591310b022eda725cb4f02f2046c08e811f0b962eac4008bb10c6e3e543c28bae900319f48f64785804605e425680db01ba37bc5d1811b173a0e1c27e8ac304022e7c622837116bd12be6f58c40895b12b46f78ba302362e7408f82bf102a2ecc5dd850b0a1a14245d78bb70b762ec432485a30f0a2bba256c4f3070e452c2798def1746017408d8b9d00fe0e1c3c68df10f1e36946f588011c962eec2568511175e1924acb84f3093912b608d8b9d00fe0e1c2798def174601743c788011c962ec45dd84f300fe0e1c02e878f100237c46f59015095a168c5db851721a22eba256c4f30056007425784ad08a6130c2458bac9c9713cc28c851b0a2a2ebc5db8bb10b46392a6cdc7c50fbb37ec17d45cb8b961f7440a811b173a37bc5d1811d023e42e402e8b4f0b021c2c33d8d9a8fbb172c40a811b173a01fc1c3820b1bde2e8c02e811d023e42e43c788010fba1ebc0848b4f176e435c5d885a322620f945d2867b0e1612bc22a8583175d435e5ce805d0cfa366e6cd8ba4a1732d3c85c8bb70a0613fc5d78bb1219f19e4abc50b9969e15fc5d790b909fa2ec285cc6790b021c2a3eec5cb102a046c5ce820b1bde2e8c02e807f023e04741c3802b0f16433c5db87dd09ee15fc5d747dd8056047408f85cb02362e74105807f070e37bc5d1805d102a1e2c011817909e6036c8678bb70fba1f245d990a11d362e7c5d3842906e61b0c85c8baf09fa2ec436086371bea190a85ccb4f2171433e5a78503175e42e67ca913a902b008c0bc80dd057e036c2878bb28b97046c5ce8def1746008c0bc8bbb102a037415f80db1766142c2868509175e2edc5d885a321a657642e548159776046c5ce820b1bde2e8c02e807f070e42e47db878b1be220546f590cf175e19244ecc9d90939433e08d8b9d041600ac2bf8bb7176a1d248618f8f176542e6393811f023a2d3c308870a9f6f047408d85070a0a2edc6b58bae9bdf047c08e8029169e0b3c6f78baf1d07194432c870a9bdf2d3c08f811d00520b3c3278bbb0c6e046c5ce83871d0637bc28282bf176614242868bb1176e11542d190d69bdf1da46f78b5e9d072d3c08f811d00520b3c3278bbb004605e406d8e8316be314c07f8bb29d07008c0bc80db01ba047c08e8029059e046c5ce83871bdf2d3c3278bbb0a0a18dc03f914b1bdd0e1e0148b4f066e0e1c7418bbb059e3edc5cd811d023e193a7dbc337004605e47418bbb00520e1c16786bd01b62ee435986371f6e2ebc06180bf021242e48678b5f02de061c24d8ba9173e1fec16987792b5a2e82867cc4505b60b6407f8079173e2e9c5d994d10d9625ba85cc33700520e1c16786371f6e2ebc06184569f6f0e1c7d08e8317753e8601490969d073a0c1c34ea1804603fc74e4e83867e568271fc2cf0c9f193ca47438797460d045d2834717560e1c1f9802b004600749ad8349177600a45a7867b1c7e2edc2ab92730b02049271fcba306822e941a48bbb0cfa2ec41a38bab070e0fcc5ce83e306762e9c71f8023216a2e7c71d8bb3018602fc08485e30b4644c48ce87b0870f2e8c19d8ba702f20cdc71f83471756008c06d8341174a00a43b08387083538fe5d1834717560cdc0bc842506922eec28a8bb10a322ebc22a851b176e0d045d283471756030c08483e307e62e7489887ad1bd656c271dc349177605e42878e829c6f0f8c2124531817e14c23f3c2071cad170631f834905861f3440687e70b81375627d8505176620e45d744978c6e195c24b8bae9b3f0b445d04d7589f60d2c6f84d118a42130c5a18d2e987b0d4c7484c2d8106553c5d24b438b42171256bcba304e22ebc8a087cd0ff6433a568c3531c312b3e073819300d91e1634f84930cbd1dae1a282f6865b03fc2868173175e31145cf806102f22ee406d95a7174e03b4196959106ba0d645d58ba3174a081421486451bea1f243e387b90fb60904a6785dd0d8614fa196cbb9175e2eec31e8ba700c203fc0bc80db066e1dac68882d5059a2e941968ba1061e27fa3b5cbb9175e2eec31e8505188a2e7c5d380ed1746197cac38ac312da0b9c101819f17350f0e8be849482e72ee40b98461176211645d6844f07862ecc2758c2d09ea2ecc15f8c45173e2ed42f28ad10a42201c3f691e717420b7c5d386cb15ae1d642ff43c382e6008407f8ea3078655fc5cd43c382e611640bc80610a2e03fc06d833700423a8c2328c45173e05a40d482e105c60f64aa68631174e2abc2148bab2b222eec6228b9f04060b6c1708ba317424db48c441738a2e31145cf806102f251242bf8bb5173605cc5d1865717762ee43b583c3176603fca5543c389f60f0a3b5c179066e0cfc3c243c38406016c15f85e50d8a30f42934173878605cc5d98517188a2e7c0bc876b066e0cec3c2ce91174d1daea2486370afe2e6c101829917560afc8c58db7174a35d45ce43c382e62ecc6228b9f0afe2e6c1018577289218dc0308179169e13ec5dd8f9505322eac7ad835f084a01d49ad4299878a48046354173988a2e7c28b857f1736080ca24863700c205e407f8299177656445d583c501b605cc1ac87a5174a0b166d286e6853331145cf8b9b0406450a0d2c189176905e61628bb3057e))))) (q (q (q (ReplayFast.packedGroup 6 0x22a240acd6b174e04040038baf0f422eec324811f173608443298b9d070e008c0bc8cc7057e06945d983c51d3e2eac5d48bb108623794131817f0ff11e866b58ba7023e2e6c1088653173a0e1c084817906a620546168db50f4236fc0bf83c5173e2eac21b81010836070c1314c2d810230b26dfcd6b174e0d4c40a811f173608441c381091b6a061ca688d9b85c62d7a6bbc649158535ae6d38cc7823e2e6c1088007175e0e1c3eed5af1585196633987468ca7047c0d89341000e155c2c541a5800e2ebc08f8b9b0212008c0bc80dd057e036c5d9850d0a122edc7e08bb082e70d3c16740d1884e48c2003c11f1736016c1c38b4f000e034431b8173034a2e8c32b8bbb1772194c5ce807f04121f743c687df104219645d5958b174e1b1c6d18aa788121ac232ccb4f01a206945d182cd0cb21944015801d004600a40bc927308491f7606881a517460b34011817901ba0afc06d850b1765194e09081231d0506960d28b5f01a218dc003811f17360f143298bab175202bc101820902d62e7c5ce843320f22e946fa8dc30fa31dbc72646538056008c00e811f1736001c1e28bab070e034431b81730fa205e45d48653174e10c420d935b10722ecc15f918b174a41e4a1f4653823e2e6c0038ba9078a2eac0d28b5f01a218dc1c381091b4e194c2198b9f030e3bcc9b8465381a22a9c3268653070e05cc31b811f1736001c1e28bab0fa200ac00e8023005205e45a787dc954f369c0b98bbb2b1e2ee23e8c35106ae2e9c5d28da723150696003811f17362a9c400817901a205cc08f8b9b188a2e7c10181a51d422ecc15f8637169e2ea417182e1174e2e845dc91692b1e01fc5dd8b9d0ca619346bb41a58c6e0d441668357174e2e8c5d28da7228d05ce3e88b5f000e047c5cd81a502e62a9e5d583c510031da45d141738fa22d7c27980d1004605e40b980db21260d7cae9417381fe05cc5d984f9176d06963e88b5f188a2e7c08f81a517351f4608f90a90fa11f76939841a8fa31f440598e4c8fa3030408f8b9b02123b5a2e5c11f1736008c0bc85ca81a300ac06884a48b973d7c0828bab1cf60f145d142c780720afc78385231762130c8954171870e33f45d280811cb90346003811f17360e1c084801d0052036406684f30a2e144428582cf176e2ec45d98ba30422020c15f83c517562ea46da817f1d4603445af8187173d001e08f8b9b070e042400384f30a2e14442858bb717622ecc1088083057e1e82003c11f17360e1c015801d02f2129431b8007176605c45af8c451d4203fc5cf8ea304060b340bf8f39174505c60b88801174d05c60038bb30056129401181790fa2041441c8ad11cfe574a003c02b094a18dc08f8b9b070e0afc3ee8bb7176a27645af880102e242a45d387a51aaa172c6d28775174601b400382c693b331140b98189173d200608f81711aaa42a43ba87d88fbb0afc01584a50c6e155c08f8b9b070e04245a7821109f21e8403f8cc7173a2e8c0908e828fb3369c72645cb82f21f441a78dd50b9505c608f8b9b021242a40b847d1823e2e6c084802b0fa20d3c1a8834d17462eac5d284a50c6e44a4373c7a30dcd1f4608f8b9b070e0424011817901b63a4406e810116be2e7c0c3820302da37446aa80030eea01b23e2d58b1745172e7d08bba895b0f14160411f870e04245a7811b023a047c5ce807f095a172c3e28bbb06a60d7c1ac835d174e2eac5d28ba31b4e0f9402e87d1175e15fc5db90cf176244c427f8dc08fa312b43e28bbb06ba2e8c1ac8ba504ea0e1c3e895af05851f4625687c517760d745d1811b173a0d7c5d58359174a0f9413a83871b351f1625687d1174e0d341a78ba517461f643e287dd0c6e37d23eec7d90f8a12b43e88ba7069e2e8c1a68ba504ea560425687d1174e0d3c5d1811b173a0d445d5834d174a0f9408e83ff1ad62edc5dc87490c7e2a9a3ecc11b173a12b43e88ba706a22eac1a68ba507ca0d3c5d18275070e1f723e8c7d1175e1f645d184ad01b200ac16684a48fa31f645d187d116be016408d8b9d095a0d6c5d58355174a369c2e580cb00fe0e1c08481790a0a1e346df87df03b220042138429173e3df45d448019b4e368c5dc47d182362e7425687d917460d6c5d58355174a0f945d58c45173e10a46d387d105aa2e823eccda70b96046c5ce807f0fb22edc283880116be57046d391692b7d20062e595b717711f667db8da70b96017408d8b9d00fe0e1c6f8857f2b322eba2e5c4ad0196046c5ce8387004602bc106820104162edc5cf8bab1eb631141ad8bbb16be2e8c2bf8b81175d12b608d8b9d10022ebc256820d2b0512b60118179095a036c2e58b9f21421f645dd8ea5174e1b2427d80dd1bde2e8c08d8b9d00fe2764ac645cb8fb22eec7db85ca93b31f645dd8def2b822e8a2e5c11b173a08046f78ba30fb22eecae08def17460e1c0118179095a036c06e8801175e172c5d8811f023a2d3c8c58ba50cfe55e2400c7d91776008c0bc84ad01b603746f78ba302362e7403f83870c9214144008b9f04023f444ec480181ba1e166228b8116bd172e3ec8bbb0a02008c0bc84ad01b603742e58bab1bde2e8c02e811b173a01fc08e838702121e145d78d6b084a2edc1f1820d1b8244c23c2c7d9177637bc5d186490f091f660bc85cb1756046c08f811d169e1f64ab2870a8fb3) (ReplayFast.packedGroup 6 0x2d7c1c380b08f9705fc0be4769833e2d7c0bc817106a62ecc06d82bf09e6146428a851b175e2ec45db8e69010637ac3fd8779183e00dc5d082d11746067c5af800702f2432c7268bab2b92108c21b8b9e861f0cfc6f8419fab52561c3e58bbb00c2067c5d980ff02f21da428580db174220045dc86c7066e369c6228b9f0c7e09c41618d650f8e0c3c3ed8ba51bc20d5c5d547cb80c2067c5d980ff02f21da428580db1b4e0d846228b9f06b20d7c5d584292b0e1f3a3b4c19f176603fc6228b9f00c205e45d787cb0ed22eec28780db06ba0d641af8ba3174a2eac6fa87c70fb61d8cadf4769ab0e2e843b48ad68f9703fc5dc806102f2191431e8ba317760d7470c419f90022ee43658c45173e1f945cd87cb0ff22ebc0cf87e1101a36c4ac1419f988a2e7c0038de117562ea40cf8e108ff30cec27b86452b4a201c6f587c71e891f9619d8da7177231145cf82030fca2ebc27b8c468fcb2ed43f28c45173e080c19d805d17721b2c6d38e5713b22eda3f2c083176201fc5ce8081174a02ec19d8da720ae18dcac48e2717550f0e27b820303120f0c0089308878706241e147d98a2a30f23e5cc45173e17945da43c384060f0a3d0c4f71e051e165d386cb1b4e0b3c13c8281174237fc5d24653ab16145c032805902f22e9c2bf8b9b21521f643b987850ca6036a3c2c2bf06b60d541ae8bab174a2eec10780811ae9194e3c2800702f22e9c5d48653065b0b4c5d087770fbe1dbc70580070f422eac3e58b9b105e0cb41028b9e8f971dbc70587a117560b4c5d087770fbe083c196c0dd01960cb41678cfd2b9a2e948508763173d1e8606582d3174203740bc82cf19fa09bc7768ba48f0b56ec01b86e781ba01ba338cda7000e05e43b98e4d0ca705fc0be90a88b9756945dc45299736083c3e54435a17e2e721c3c0e7086a2e7a058d0a91736369c5d382bf176605e4034829910722ebc05980af01620e1c5db8e9b00ca2e8c32295bd0ff212721c3d0a91736369c5d382bf176605e4034829910722ebc0598529070e126c0328645174514a63fb87fb1aaa1de48df800500e10a665af80e7173e0a6421ad5b3082b001c0bc817c85332e6c8548da7174e0d3c5d1835117560d4c5dd863f015e0a621c3c17901ba0afc5d98da7174e2b445dd883901b62ebc284907d08aa2ec2196c05919fa47745d28ba101020d0c01b8dc8858b1a4419a41a58bc210a41204171820a2b4208fcb9f16be061c0b8811f174e2ea40d295cb1755069605980c100ca05d68bb8ba282e305e40ba83531d35047e08f818701660304003817900ca019c5d18baf106a13f45d58bb11c9a48c43ba842702e210943dc9089173a0f8cae885dd034905d65cf8b5f174e05d45d182c516be061c61b42c5973e2d7c0ba8ba3023e2d3c162832d22da2ec427e8baf0cae2584167432d82f2047c8448b9d1c6e0692162c16909e605e42948fd91e86195c32a8baf09fa2ec4a4b858a82eb047c0c380b30182030c0038179106a2ea45d59231084a109c21a83e302ea42245ce81a50bba3f64ae88f430f7218dc9b841a58182482c2d08e45106d05d60038b4f07e205c45d884fd175e15dc2be870b0ce21d1a0b8d16d291a48d208fc35d06be2e8c41a8baa800f05e4011802b023e2e6c0038baf0ca62e740b884f30a0a140c27e84f717762edc5d88bb30b5e130468f916d173e14a45da835d06a60d7c0c48ba3174e2eac196883516bd05c60ba8171176e069420a8ba3000e2ebc08f8b9b070e0b145cf82030fb90b160038baf082a2e8c01182c5177605c45db8b91174e31145af95af241d0b160ba8171176e001c5d78415174619240d2811f17360e1c56182030f0a2e7a0bac4151746001c5d7811f17360e1c37381750f422eec324958917560d441ab8ba7174a358c6fa8bb30f9a1fec869957d176234645d6417581b210545d18171176e001c5d7811f1736042405782bf1b4e2ecc5d385cb06a60d340ba8bbb174a1e9432482c48f4310545d1811f17360e1c084835f06b22eac5d2820f078a3a32373c415174605c45db8653173a047c5cd8387021216bc5d880830dce1e845dd835f1756083c73747a18ca62e740b88bb70b5e2ec42d084151746001c5d7864921b11b9e06c8171176e047c5cd8109015e0afc6d38bb3174e172c0ba879f0ffe1e8220ac41506aa2e940408387069e2e9c6d3811f1736016c1ad8bab041e37c46eb81090dce2e7c6da883729a20b6c5af47a18ca62e740038baf0b4216bc91b8bb08dcf31145af8415069e2e9c6d3811f17360d6c5d5820f06aa2e940408387021242a46da44158ca62e74091812100522d3c20a8e3f1775105620a86e716be001c7618bae8dcf001c6298bae882b05c45db81a5023e2e6c011817917663f0c2868b9f01b6080c07f8b5f030e001c5d783870f110696011817901ba0afc06d850d176505c60d28ba3023e2e6c1088007175e0e1cac58ba71752369c16d82d316be2e8401b806f0ef205c472e87fb0c6e45d20d2c1a5173e35ac5d38007175e1e845dd8649023e2e6c1c38ba9082a039c6cd441584222b0a0d2cd6b174e001c5d787a117761924373811f173605e420a8cc7034a0f147bb8baa8dcf047c5cd8109069a0d445d28bab078a1b9c45444158f422eec6b58ba70ca62e7408f8b9b02120f8c0e1881506a22eac1e284150fca)) (q (ReplayFast.packedGroup 6 0x2d7c0038179016204045cf95c9018906962f185c8818b02c43e28179000e05f40628819001202c40808b9f020a2ecc06e80cb033e2d7c0d28baf0afe2ed40d78bb7040e430c1ec82dd084601cc5d08bab081610247c541a5818a1fc400480b1020a2ecc27b95af093503163b780c4816302c45d7857f176e2ed40cf8b5f174e19c43db8807034a2ecc27c85df0b9506960588baf0afe2edc5da8ba7033e2d7c00480dd02062e7c0c982070bc209042138429033b4fbc5d540b1974e02c45d1833b018a1dbc3f88dc32b5e0b0c00b8498818b067c5af800901ba001c0bc817d02fe3932058c00702f205f45d3800901ba032c063819f16be001c0bc8b4f01622ebc2bd85830afe2ed41418bb7059e425c31b84a1177600bc5dc8507067e00c4ae186c7104e1ac415f874921422eac78981ae816305fc00480dd033e2d7c3e8817f174e002406e819f16be1fc45d482d318822e845d8806b065a18dc24d85051776573c32140098162369c0048baf033a03140d285170a622eda0d2c275175603140ce8009175e019c0bc8355173608445db8f5b034a2eea1aac371176606740048baf0162067c5af857f176a2edc2ef8671100e172a13ac0c5001213cc5d740c5833a00245d780b106aa2e8c19d819f16be369c0628bad007239746d680831ddd03160048baf08b203145d28371176600245d78067016205e413a84a52126036c5d58359105909d60cf8b5f00b202c46d3835517460cec0048baf0a222ec428b8bb7219a1f5c1b88bb30a322eec3648373084e03640bc827508462eaa13ac0b106aa2e8c19d8da7033e2d7c02c819d00122ebc2888bb101061e3c4118517176e0dc45d9851917761d248618bb4818b0dc45d9819d00122ebc058835517460cec0cf8b5f1b4e01640bc808104ea462c86d8df10c6e1f5441087730b822eb422c913b094a2eec06c86c9018a0bec3578427080a3c3c5d545c18072568a1b8c19d00122ebc03380b106aa2e8c19d819f16be369c02c81790a160dc406d8359174a02042e08df123161dcc31b8fbd1a4a2eb22e0c37100122ebc033850b02f2036c1af85c08a93080c5cf437197720dc45d88083177600245d7850b033a02c41aa8ba30676067c5af8da700b205e4363863f1df22eac2e090ef1f9e152420487d71b4517065d584f3841e084cac2437180122ebc82b863706aa00245d780b117760dc45d5819d17460cec0cf8b5f1b4e56245cd857f176e084cab58bb886e300245d7850b033a05e40d2cef9177106760048baf00ce02c41aa8ba30676067c5af8da702f213cc0ce852921522eac8498ba5034a2ecc1b885c1177634945d6803900da1dbc5dc8dc30c7e37d20d2c1a5176e02c41aa8ba30676369c0cf8b5f033a14a45d58009175e019c27d8f5b177517060bc8009175e019c1b88bbb0a022ec46ec84f301620d545d1833b1b4e067c5af819d0a522eac84995d286e306945db80b106aa2e8c19d8da7033e2d7c0ce8529175600245d780671eb50696058835517460cec6d3819f16be06742948bab00122ebc033817909f2141c27f8bb317762ec41af8dd8833b001c0bc817d018200245d7819f16be02c46d3817f0afe2ed45db84f90a0e2ecc5dd8ec90ce22eac3db8ba9033a06945cf400986e20304004416b800e05e40bf816b2b8d0dc60cf8b5f0162369c1aa8ba306761702004c37100c61da427e800917611da6058835517460cec6d387dc80131da45d981791bb202c41aa8ba30676067c5af8da717022eec5dc83590c8a2e946fa87cd1b861fec3b7849900123eea1b8c49301620d545d1833b033e2d7c6d38b9b0f0a18dc3e78bbb06e2140c5db87db17563d6c8bc91aa8fb70f1463587c91b8635543b79129000a3eea3e7c0b106aa2e8c19d8da70f9d1e16058835517460cec6d3878517761f3e2828d768f0b2e6c3b48bb301620d545d1833b033e2d7c0bc8bb90a1e1914477920f1cce39645d88bb7023e17c43c28ba51bea370c3b78fbd175a135429c478591da33ca3b4c0b106aa2e8c19d819f16be369c27b85c1ab5e0dc21aac5c106aa2e941ae8bbb0162369c5dc86c71f5237fc5d045c180ca05e42e08bb31bb22ec43c28769175d1e162e08bb300ca05e474e47698b822ecc03281790ed23a645db47698b822ecc0328bb909fa02c46d3819f16be05e406d850f177618f419f8e670a6314c45d445c180ca02c41b081791772036c3c28bb90b82128c5d745c181623e9c35e8bba8a6314c41088b9a816302c45d3441589aa14ea058c0b117710e1eae48b9e857f177c7c095a281631f1405881790c7e19145dd8baf05330d4c74b40b1833e2d7c14c806300ca019c0588ba3175e2ea416e8ba104e200dc037876f0fe2370c16180c309350a663b48bbb033e2d7c0bc82bf17460e1c73f80db174a0a646fa8dc30ede39341e6c17f082a42a215fc5c10ed22eec0cf8b5f000e05e473d84a3175e0afc5d985091762115483e87fb0ef20b445d08037079a01c43e580b0857f0afc1e68d9e8b8317043e243cd833e2d7c01b84f3079917063b48bbb033e2d7c0bc8349070e39fc06d8ba5053237d46e1876f0b822ebc28283708b83067c5af806f0072466a1c3c349033e2d7c0bc80d909e60e1c1b88baf1072145c2888bb3176e2ec436294370b8208341098275173a2eac5d283f3063e09c45d04387833e) (q (ReplayFast.packedGroup 6 0x46494e47d18ba617e4285858c8f9f1d4c14247cd8d2e3f823e4c11503a11f1608a821503a11e3e02680a28f0b1c6c53347778eb241623b4c71328461c2a3b1c0d906a60d3485347518d0e0ccc28a91368dcf1a3c8b746b1805a0c2c1ac91e48ce31864140465b8ea63162329c3d52819190e76786308c271a4418283328b9705540b545c98d16374c7428d2f2291170635981a68a931d6c34b83890dd114c635b8f528a5312042b945018c26196a279c69d066912b6015802102b9126624c812f0262267a24cc9d1025a28f224bc497139604b451b4497825e04c44cc443593062c8a219c51319b510c63a184468307312c6148183171d106e3a8841b182e06445bd441b831606145b6440b8d2e1a7429d43cd8cca1b321e2c68b202a394434043878ede2dd21b8cb8717050d562a594ca86931d6c87543418f2a04e2196c39725aa484a187c691060a1a1a163d11908f20afe017861906120a0625c8f7a84f30acc0ad83be84eb1d0c2748e8709dd09c634e940e833f033c67a419d86be42120bcc11528e105d6076830e82db251c4ac8409081e255208fc21f2901041e1a986d90725031e0778f88818b30c45849203161d02c60288c1880131b0428a8686800f00245d1958b00122e8c0cf8b5f000e2e9c19f8339018a2eec5d28baf19fa3f1432a9149176100265d4800706822e941a38bab06922eec00480c71c762ecc19d8ba701622e6c0cf8b5f020e2e7c0c380c3017e0374218811f174200dc03587750ef21ee440695cb20f22edc5ce85e31b623b748c3913e823f001c19d82dd174d041e003800902022e9c19c8ba5067e2eec19d8ba30186041cae2876e820f00240808ba7000e0cec5d195ad2b7503160038339174a0cfc5dd833b1a162e8a003c0b1001203740cf8b5f000e031485084f909f605b45db8bbb174614a45d4953317550316003819f02ea002408380c517622e7c08f8baf01622e6c5af8179174606743b7879d1b86415c31b95b9106d03160588b9b033e140427f80c4833b2e7c0bc8ba301622e6c0cf8b5f030e05d40048107000e047c5d780dd00da0afc0028bad1a4a18dc6e2937082f356ec0588b9b033e2d7c0c38175174e002406e80cb02f201ac3b787771c161f7c0ce8ba50ec609d45d5419d8eee1f7c0ba8ba7000e047c5d7800901ba342c5dd8bb90d8e368c6f08427033905d600380c101622e6c00480dd0196067c5af8179020a04046ea8bb3173e2eec27c816d030e2edc5d18ba92b9645dc5d5416d823e2ebc0cf8b5f09f213ec5db8bbb0cae194a08fc0b1173600240cf84f70a0a140c5d990a1018b2eec08f8bb6800f03140588b9b0012067c5af8007030e2ea45cf843327dd05ae1d083be800f02c45cd82710a92002413883710ede382c0588b9b04122e74062816b174605b40ba8ba701ba032c0cf8b5f000e05e413c8ba504ea56ea13cd0bf04ae41e213ac2731dd909c6062816b174605b40ba8ba7001203740cf8b5f00b237240188039006e09e45d6416d8012032c0038179169e020403f8ba5173a0a041f990bf20ee1a4461d88bd083505ae06280b11736002406e80cb033e2d7c0038179058e2e84138816d0ede1dd470587b9175205ac1968ba71dda2e9413a842708662e7c1018e071b96076403f843484eb067c5af8179058e2e84138800901ba032c062816d0ede370c160816b1c160cb45d38eed174a0b0c0588b9b04ea41e48ac8209173905ae0588b9b058e2e84138816d0ede370c1608ba9018a002406e819f16be01640c3816b173e20a4219827482db0b1c5d0819f16be00dc0b642c7858e067c1e68b5e858f03140588b9b001203740cf8b5f00b20b1c21383710ede1dd41aa87b9173e080c703882900fe07a21aac43317510b1e1968ba7018a02c45cd8009033e2d7c13a83550422080c5db8b9f21420dc43bc880d058e2ebcaca923117750b1e00480b11736080c5cf90a104222edc1048b9d018e067c5af8007169e15dc1c38bad058e1b2c5dc438780ae1164017857d1a990dc600480dd033e39345af4355865a2e9c0588b9b033e463c5af432d818a2ea4218817504eb020403f959a82eb02c45cd800902022e7c10180dd033e2d7c02c918c818b02c45cd800901ba067c5af8bab041e03145d38101173e061c0ba95a1018b002406e819f16be01640588b9b1756083c0628df10f8e375c13a8ba3078a12b4009912884eb02c45cd8bab041e067c5af80590012037406288290ede0afc5d68275006200dc13ccba104f2002406580c7033e2d7c00382cf0c6e00bc60c84591762399c5d7427581622e6c5d5820f033e2d7c02c800901ba0314414876f04e90afe0cf8b5f00720afa062cbab01622e6c00480c7000e02040418003001e2e945d880c5174209eca458bad057e1dbc6e184ad1f522e8a15fc00901ba067c5af800702f2170403690a1070d031600680b117362eac0628ba3078a47fc3e48d55225103160048bab057e2e7c8508103033e2d7c0408ba50022000c1b080b11736037467e8637018a062c5dc86cb00de1dbc3bb87f1103e125c33786e31a0a229a062c637033e2d7c008800d01622e6c107800901ba01ac062876f0eee1fc441387df092e2eec5dc86c7154e41ea15fc19f16be00340588b9b001203740c38ee484eb067c5af816d8dce0022062c16d1b5e01aa058c009033e) (ReplayFast.packedGroup 6 0x115c0b7422d89f608b279bcd030ae53c4e23784d29bdb017c2828dec88eb158c02084749e1b076491a455b8ab63c32787c25503ed3c362ac802e9e0f13ec36485269e07040421b83929df32ddc5cd4ef3a41255b43194eef861e14547f24b2d949a4b5c5964eed8d22186418186829dcb062c7864ee3860a3aba76fc1cd0ab6049276ecd4527f13b5e03f8ede9d87087c1f895609d4303a48ab8fbc9c1f032406b853e9a3f185c30c8e1899d7347c6a24bb580c2011ca7a45cf8096123a03bc1b10b9e01dc2de8bb51a7a4b9c4a1c5530b1119d60628cea80ef250c0d88ec306ae0d7c4a386750362097c10c806100ee3aa24a3c617097e1a2233ac1b10b9e250c76180fb043209a421d835706be222c1ad8ea1207a066c7078401128e1a2c33a86891fea16ac69d93f9289203142c5871519d61d3c9894ec381f60864212806101b63b5c384855b0ab247b41848ec29daf12f42dc4ec380ee353a4a1c5cf01f608640d89554925b12644968133128519d638286750b71251e1af8357128d3a8607d8219034255524a3cfe71179173e0d885cf00c203ec75089470e0e1be433a8ec29d9b13ec9374ec3917a4f1420e49478362018407d85cf128e067451e86830d221db46ad93769d5310749ad905e9d43251c2dc8705033a1a224a3c4bd0b6e16e47ad87050d11173e07d8061128e12f42e785b70b723d6c38287090a9a156c2ac86e70d021a443b69377005e0684a60827b1ad2501a2e7c5cf0b6d3a766ab8efa9d3700d4073818d00d93a6604083391be13a5e082853e97cb020403e8be49d0337847408c409d1b0c144454e5b89da396c2744e83894a163a73dc22103a539be09890ba8f4b50cc54e436f9a321a0219dc403073e1c6c1e483cb085a10ac3978185238603b419d87a50fbe0dbc33487a29cdb14542604e258366387a5b4c5d30bf527562de8e250bf526860c48b6892ff26844bf89d5025a28fa734c2f129f9399e17f86849cb300ac01081649a3f51248bc4b778d7e3ee24bac9750f6d29ce4d6813314e50aa614d82a9005d0db6076836d16ee09024bacdd71df50a0e14183ab1d0524f668f8d26892f125c4ba81331279349e2a58d270add38de71b901a9c7f10143a786ef07d1328e2018f2099274ad45174b3d873243f2595cb2b191a1b1c6514b2b8d961b146494b198aa638fa58bcb3d0b262caa4e4cb1913924b5c58b499b9482266c11a8a1e9c7f38fc2d94e578b7a360a728cd831c3e16f49684e4b8cfe1c2a1a1c347068632b2722c0cf1d9938fe2a98ff51f5e161a71dccfd059e0d744454a5583b64962528ca5114a938de66485cd255537d62028e1c8f473c841f38efb0f4637d270cc14102a200ba67ac20119e92ee60818bb892b308044ac482d807220b21e1c0ef0785384607795769c1b1c44aac4e07896a55026ffc08126a537be10d8f84919703e44654de58d164b3a6f0c4fd22c537762628e6c974b04145d24dd58eba4bba6e9c75d2a5537463ad87cc928f01844a34dcb87be3502280c7270a01041e08281069b930f54aa2427f84fe53525bac03316e937160cd94c48cc31c9c3304dc3830a4f3a615c1db18551f160f687c49b831a347bc4dbf8d16374a6dac07d29b136be2a58eea9b4308746d04dad81f2548a116c0ed045936ae03093569b4f042c7714d9f8a2651aa6cdc5532039361634594289aef118498c4073832601ca6bad1a5238123ee34086870a3223ea61ccc3905d935ae07a8e7c9acb44cc8d791b29ac703d48e94d0b80a6361267ac0e12a950d3e1a790b299b7092c22241a3834648ea663c5ff0e8613a2635c31129d51056284841488bb012c68d94cd09c637cc155848b090e11747f84c5987e6032406594532542045461d4c53843e424a21cc4390e8d312e0718ddd01111bae0ab814523e9188e39786eb0dde188c99183b0988f054c80d428583320a12622c71f0e6130f60d88e1e973f50ac5cf8548986f1c3c8814c318eba41b48094c2d8d3a3f82614d4850669307e35086cc982f0f7c39f4bbb8e1e456a5dcc50f03392ede90d856e976b06c46644bb386ba0bb25d8c71120412ebe3ac92fa93b303b44ec4bad8d360e049644bab964633f41fb4ba9826607925d3d55117192e962878ea89747407425e80db17431764a1e431d810e0c725cfc50f2606400c081819c973b12e4a79855b02be0154026911897371a1c3408b8f86b21b025c3c75d21d52e0ea8186e8970302047064b7d820209aa5bdc58b02264fd25b6c30905152d9e6418c43030e2e225afccad07ca32c25a7c2e516470d6c1674b0987761c0c39d41998a96406c2b78055091600ac22c85850332162a56bc4011e412b463468634958717842164aa7807e11c4a64808a947b0a043828fe2946f3afc79b46558caa193c14183aa93b32df46f049d18cd62c4a4e5c18703122d9a4ccc4f72155260e101823a8da71b5c369874692f3063c7964961831e3c524acc18d289925563a995529283019ca17492b81964bf2097c92b12aa04bc099894092ab25e40968a3a928f03ec88e40b38b32203c40987f10f6e125406080b3047522a628185e1092a54bc2cc48358fe61dc424a80b300d920be201840f156d20b64818e09159d207e0c78f2d1b563c5240ac10d0f25200627f909a8ff3568c27b915e8fcb07e402681f68fbb014c02781fa8fb7)))) (q (q (ReplayFast.packedGroup 6 0x516a5bccb79191d45be8ab8e04a2cf3e9c2455157a2ae28ba8b1c2230b1d4566175915905cd456e17582e70096456607e8ea295332a6454d4bb386a62eca748c2e71d220baa8abc2931405453e10f935ea2974f645764e9587163a528a4c26101b53de607b80a68037006c7bc4f3780363cda6e6c01b1b99451e00d92609cc3006c730455b8036156a68fc01b1a3d3df600d8f7c9a17006c685434f80360d3a154c01b0551386600d8e189d53006c75448fb803623ea375c01b0dd52e8e00d8ba29773006c5dc4c538036314a618c01b18612e0e00d8b82973f006c5cf4e9380363a4a51bc01b146d190e00d86428867006c21947db80361f6a8a1c01b23e9450600d93d08ed3006c3b44531803614c26ecc01b1bb102c600d80b0a107006c84151318036522a0b8c01b02e1067600d819ca253006ca9f4ecf80363b3a88ec01b24e53a5600d8e948d77006c35d4cf3803633ca881c01b26cd43c600d929498e3006c63850ef803652d274fc01b1d3d3d8e00d8f62a1bf006ca544b9180362e4286dc01b2931436600d947ea1af006c9474d9b8036366a307c01b0c1d306600d8c188573006c15c4f6180363d82869c01b2821434600d94229faf006c7eb494f8036253a867c01b27a9432e00d93c2a187006c9ad50bf80364d22805c01b201542e600d92b6a16b006c8fb50b38036447273fc01b1cfd42ae00d90b2a127006c84950a9803642d282ac01b20a93f3600d8fcc9e2f006c78b4f5b80363d6a7afc01b1ebd3aae00d8eaa86ff006c1bf42a580360a9268ac01b1a29036e00d80da805f006c0174d038036340a853d2ed28713c4e56c8569024e07f42ff80850a3a3c4a2b4c8dd0ad1428e1d083d520c9428682090f3051a049c27992f920e1426e3808fe4a1130a9c6e4816b272a25aa678cb0f15b223746788afca10b2c3c55a90b7140516ee25385baa0f7388c52c4fb79c463eda83cc71320b13fee2378ffb23e533c628f8cf0a0ef16543994ff39fe6288a836d3d3158d418e5bf8a9aa03b4f4c4ab500da4aa2bda801c1b105e238b27f9d3fb13ed306e60d89c29fe341045314ebf879e0e041538ebe95332a5c3358a989f931c4c6864fc18d3a027c1994fb7873e100c38d94451a0a0f2c2ca87a29f2f298c3358a6495672acc3358ab492ab1a5c4aa4f43a70a2b7a75fd10b05de356c2264eb3a45225aa15fc481057d391600d8fe3039612e434585410a66398429883070d0937de00d8fe3039a404425c868b07e628dc3428f5b0a66305604984ec970f0c1499a830e96e3006c0e38fc9097e4d72163c01b058e120488c49a1a8c623d607b839291e30f546a948e991d20fcc7f148ed8a363aca474c68f09720a0434286111e85239680892210e0a239244ec01b038e227480681551f6d239625c82811f2e16da46ecae727c62c12458c01b0ab6527c017489d82d60e840e392210fba405c9bb4857932e0a4c4de42bf8036122c7f181cd057d2136380870a90870ea41d0815c907708d44b4470180363afa368d51515cd10f609f841b80364f9a0cfc3d90889034e34784ec80cf1a443a34065a90e07f2031c4790add01861f981d2804b006c0aa94268037213400d83db0036350c42640238cd61b4200dc84d0036009412d875d00461c4442b80d31f1a2dc42ff402591ea009445888e4804723d40318061033e008c472843d0836049c86f88dc80470094421801b11ea067c426825b00c601841b8401b804a210c01280230036019442683cf0e02057c2a58857071a019c031858b0e061c9c6c683bb11d20a34478906b11d91c06031806108350196032843d804a210a032c01b004600940ae901b10ae213400d8023004a057403180611076106c032843d0e01033e228847080cb21340318061083610f45b7402591ea213401283d11f1226844728b87182900960678857109a0194030801b004a0e041ec82bb05d5033e42b8df7109a019c032806300c20e341ec9447134210dc067914f11e22274476866929f537de426806500c20f447e04c1590ae21340328061071a0bac478828d055e4ed447448e187a21d7412f844890af238442b806500c20bb447a819f0e2239148518f8d22ce17ba5c3c59111b92dae3478b8689231d6c24848e1909a019403083cf05d9215e42b901b11c221343ae806500c217fc12d82ed109a008c00d90f091c323949b488f5109a0f64458c8430b2e4aa2443c6951fc1215e47a9369033f213446e83d9079e210c44e888702624a6487b8d6111c2215c45893e1033d0d263ae8df684871a541a4423d848602bc11e49a1909a018c030825f03591c0660a89a116d50e461c887010ae13f9e0d88ca29fb313dc24a4fd18b4206da717ce2f07952dce157921296d7018c0308c1516e606145b54fc5880651dc67f4fc382624902279c09f09e5187630e85649f830abc1754c4d840e08ea431c863189923160ac85730e120ef2426c84d11893ef615782e49f771b9c38290109f73095c7f94fb78e12156c7d4c30907f93e9e02a93829f430c1480b83fb0e0e089c76c8fe49f171c2c1fa92ac9f13054c8318f858e1215c27c0c6810d0e0d649564e618a5639827bec70f26a249ca7bcc711281215b46854833898e20ca75bcfb51d6e1f0a7bbc0c91df93d4e80d848d09123d1634c917a979301f40418bc89e7316ac289944e88af) (ReplayFast.packedGroup 6 0x2ab630f84cf14cd187e141861f0e221dda30fc33b0506187c5568b3d081e1c6c9d68dd2967b2a4c802859520392ab654e8ae927a625cc1cf93eb21fa28c230fc33b0506293c9e9861f27d6284a396c4bf0d010cee59e833b0e5a2d6472b8fc5155a35fcaab895a9f8b34146bf901b024e05647e2896922ca178492c4fc5aab643945134e699afe25aa72bcb3d05061e9419d872d0eb2152c80d8f8d1cae486a5accb3d06763f5480d933314352b5e2cb934e8e5b2a747ea901b15ae28c219dcb3d0f4a39a481b833b0e5a2d64a058d0496b31c6c5ac8adf0e9e16f42df8ca325a22b72511d01914452d666c18d050b2216f4511c39f0e3651141e58c550e9a0af40b48bfd15f11cb6570900d1a090cee81b8283083a1e9459e8e6906761cb43ac8fc51446095472b85fa9447288c1f08b5923c64bb44fb4fc58eb21c6c7e2825513ab4eb42fd472d8e361cb44ea895b204a2aa24eacd830eb227527e2c39f1a0a165420f86671dba25b219dcae1155e441c514839f0e36381439883b11f8a0cea883d39912d61cb612a872ca06f0a0c3d28b3d1cd22a4c81b90631a09161e2c685870942415a81bc7591a0a16544ab82551f6f40642fd4e69953a2c1c5748fb7156d2cf61418a6714be293c5298b3d1cd22974aad8f979afe252a734ca67149e2cf452987590a96406c2b7921b0b7a459259ec4cf07ce284c30f82550eb251d42a2461f94b22cf44a545458732296438b8a5b0a8a107c30f8e04899f50e480243e78e261dda141c3e7099e2c4c5328a9b0506270c7128ebe85070f9c2678a9b14ca2c4c75f82831cd203141f384cf15362994589840f0e3e4d0c57e8f1384b61d747c68727186217fc0cc8c3d89c23f82141ce69018a0f9c61e87110a9635fc80d8daf0e4e0f840a28b7b22820a0c1d5827d22b139a61f384cf160a30f47348a2e9d7f2bcc714c40f1b0616f47148f209cd3406c7c6812708da40da728d34315f938a60d891fa988b4a5c80d4b0194ce2c0452f4c3d9faa0f9a368c75d1c5115a61e7910a87cf0f9c2678b13160a2c3c5328a9b145e0e7c2b486d129fe1a7c35083b31d962c2c73491568ad328bc5898a65081e2b9c61e8af31c3e06c4589871f0ad130f6207839f0e3e151437b93a10e9e18044b885bd0b7e1d3457e8ecb0d3e095417885fb0e861a0a613c75d220d306e1cf90fa95af049c87244cf899e274456b840f073e2c4654c8edd01892b5e56b89d116033e5c20f4ad794be133c58189d125122c0420791f69533107c4e8ca670d7f274487c44cf949e2a6487c43e787ce133c5898a651536103c7284569a8ce1d3a267c3e70ad21e140628a9913a2542c38b84cf0cd61afc57d8727199217347d789428d7f1afc3c244cf93a22e5c20780c5160626f43a6869f0d8a18443738ecb15a60bc434494fd094e133c4fe49b9a87233242e68f9f16323ebc2d2c4610b1915a61f385a50ad227445cb950b0e2e103c35f91f50b2a052c1ea93930ca61c241d290cb162210744dc8ad70cd62bea588cc270ac633743a7845b294d2b5e4b582530e5b052c61e81f68d7f34145cb456987ce1afc87c94390ad2482a2d2c3e715262a642d28a9d149e1c7c39649b98b9a374a30ec3cf1b92442c15383811d7e055417787430c5a3a8a2d2c59516fe255c2b4c255029617347cf81fd2a5a17e21f3c3e70ad22c4c5328a9b081e306a2b4c3e70ad2169454c89d1172e542c38b839f188a19ac5788545137218722d2c3e70ad21afc5888ad70b4a26e456e8e25136d26e638b85910b2a103c3a785bd1e4226e44b38dd515d526e63a785bd036626e46ea8924988b47fc70f45a58ad20f9c35f8b1114b250e452d89a524161d742a2825f28c2169256bca6715d22bd498989c50b2a06cc4b98ad711c12c4620f8a9c8d7f4d9490143e78ad20f9c54c89d1172e0f3c35f8c4516210f9e2b4920116262b9c5828a6515362bcc38f839f081e15143a786f70b7e18043a683e715fa1a7c178825b0eba1a0c3478f12a40315a49008732a41729642ca894aa407446c53346bf98622b1c129814b0d7d30c612d8c311ba5480620f8ae90b2a25cc98983d1105f052c41745698ad22e5c54c839f13a203143d28edca3ff4ae457645698ad21e943c28c1b94ca2a6c60d8af28ad31e942b480c5153227445cb91f7873e3b728fad50d2a153b7638f874f0b7a0f241e5874d057a05a45fec69f1db92e5e7cb8a5e96232b9c5828a6515e60e7c38f85450c39274658389d1162115a63d2841d0ad23382417c2550d7f07dc6d081a88ad31afc3d2841d07aa15a44178785210920be153882e8ad31e145738af3156a25c42a2842d031e15a2417c30d03b2130c279809f05c62ff45cb803316ea38f404847858e5e107c3c246bf8f4a1ccc5738b05161e2bcc55a8545085a159c88290b70452049c56c907114051af635e86bf01b51e963d28a530f4a20bc54747a58f4a100ca198a66a3e728ac8f6d2ed13fd479ea7689e8a3a7381454d51ab93fe4bb453050598e2241628d2ca1b279227ba8ced2ed145d188e2a58622a337056c0a3918f8a9645028c6cd030ae1462e4e189250b2e26ea8c4d2b11609461e0928529005d0dd61ba838301b534de0658d3684c7033406b8262a2fb06fc8785177803e0c2a032c06503f5459e81e85710aea15442a7848b22ce0144032517582b2)) (q (ReplayFast.packedGroup 6 0xa0c2a280c515ba324c335813125da2802098ca99172e1afc141854513a2031456e8c93072e19ac0988199188a2b920ccc66b15f64012098c54515320e045cb86bf0506031456e8c93072e19ac3ae813115ca1c442dd8d0d12de066487a89c0833306641a44131992619ac87d89c106920f644b781311c624f845784add879e516c1d08d69053a0ab4389861115af1f6c9964acd8aaa4502559c2611b152ab608a815e944b12dc13a49f99e862b3235fca99018a297c4e8854505061afc80289f9144a1c4469485bb0a96406c6d78f8d0e4e210c8e790b493f303144fc91f52a260e2c1ec825f0eba11243938f61094644e235fc54513a22a640629005155a3c4c35f4aada3ea544c1ec8c3095273d848814a25a3123e249eb8a2893f347d4a8989ef87b2309a49ec3a1079e419235fcaf72aae39a20ccc727033116ee1ec90548a8b2c042a286bf21f203144fc8aaf13de28a22a2c9d10a8a2abc559841e8a8b27441418545160224f454c80c524ae19ac2dd8c4712de288e117910c8b77102438d85bb07aa516c6a9874f029e04fc14e90cb0b7a1f6c250928c927b1024581841f127a42dc4fe493d818a0e8438990a3054e34140b5919b23e9151649e854513a22c0420f80c513f3324c55989ef872e102476e49b98302489249ec283074224f454c80c5135f1844706493d85060e845808a99272616ee8fa8d048a8b2c044e88aaf0a8a28a41cb8409162115167ea8283074227445808aaf08122b842a293c515d9151658190b7211227f2141c28302ce2c4c5328a9b0676151449e8afd0b76133c75f45bb8506059c5898b0514ca2a6c19d8545138624f457e8ae70b7628bc60d8ae68b77103c9dc8af30eb61c7c38989af14061d3c2de8ef10aa6387c9f18ad9036216ec97149afa9fe1a7ca15493d93861d6c54d8b13127a389471b8af2927b270c57383e724ce28ba2a2c2830676059c5328a9b1626103c38f854515fa24f49a18ebe927b2c144438a2f22de1d6c34b83890e8e24f4a8384f2927b2b9c58293e3090e2d6c9d083d912e1221e3ad90788a8b0cec141875b20b2151230fd2ed140515160b38ae705062a6c19d93eb145e35840b3828306764fac5178131277a25c2267c40f27710cee0b3833b15fa2c4c55a8a9b14ca103c38f93430e9e2bcc2de8fe71fe90cee0b382830eb22c4c55a8a9b14ca103c38f8a22833f0e3481586e30d2a3b420b3c2830a8a133c0b3819f200a0cec30f8887127a38a47128aeb0b2e259c7c48a2525da0f645cf89f8927b103c57b92b31c522bb2443ca97152a165c4ab8f8914364bb46e889ee8f471c6c9a1461f850615142678167033e1c6c30f875b152e1e8c3a7840122e21a7ca1594f923491e8e2de859486770a0c19d8545099e059c0cf9005137a26bc30f918b1f12265c1ec8b9f25da264230fc40f0e361d6c9d685948bef1a5473c45958a962edc80d419f82ce133c14185450676067c2fb861f0b2a544c1cf840f0e36221c1e583c918aa360c3a68169057a1e8c5714887873e103c38d859107960f2462a8d830e9a05a415e8af90f4716f45fe45958bee187c443839f081e1c6c2ca8e2515ba0f2462a8d830e9a0af457185bd0d3e2e6458c45958b2a0e7c207871b07960f2462a87a2910f332470f461f9526418c2ca895704be499c9f48a1a8bef26f44d7840f073e315476e89be833f34142674167899e1c6c141854506762a74583819f02ce2bfc398859712e63e241ec8a31173e07969768a0482cf271454e901b110e3e3409381e502ce07a20cfc71b167a2ba41cf89c5160e067c2ca89730bee100447090fb1461067e4e28ae90c3e10041c6819f12e653e45188e6f249a2bd42378adb110e2ea411485cd175d067e12f819e8c3f27142fbc8871e41133e14185450676299c52f8a4f099e17dc52e861f0b2e252c7c48a1307b22e7c8f345f785060cec2a28a6714be133c3ad838d127a10042fb85bd22e21a7c37185f1089524f6533875b1b1216f42fbc5f71baa17ec127911f20363bf449e44cf899e1c5c398920b04be26e43758c5514c21c9c2e4454586760a0c3d2854515ae2ab45ac900516fe0e7c6518e57155d328e38d8ca3275a10b411a8e1f036206cc8fd8aea99471c6c4dd842d0bc21d3a5bfca8f135e35f454a4b5995ae1c6c3d28b5916fe26c480c87590bf617dc88f8e2515552dfe3ac871b14452d663ac8a8f1447288c2164aad953a271455b8aad1afa2bfa556cab7155a271256bc7a514ce293c4d28a5315ae35f452e4ad78e2e1d6492c8a23845227522a2c33b0f4a0a0c5ac854515ae328c5bf940b2a2610b466e82351445337698089b699471e9466e839f1ba6328c72bc41f0cce3b745584dd399462aba664c1b1199247fa375c7590dd533765478ca3885a08a43ac8fb695af15145ac833b153a271455b9313155b328c443c1b10366332457a454596b20cec3d2841d0506299c52f8a4f14b250e490589b91b1216f494d848714ae11bc2a28cdd07aa284a375c52f0bfd187e8028a6686770cec141875b0c3e2ab45ac8ad71ba61bac2cb8e691cae053444391669caf165c80d815912764bb46e889328dd71c5c54a8af7073e103c62a901b15f20f243a686eb057a1a7c9fc4dd394ba165c7cb4ad795ae2bfa5acd005277d2ab630f8283067641b430f8aad200a1c6c59ed3130e61) (q (ReplayFast.packedGroup 6 0x3ca4a0d858c8ff300e43fc435d8eb60f3c223844d0432455c1ae8424a08b36cc822817c86bb0f3c56e835c97eb2fd44b389730b7e25a2374c6e90dc214cc295835f1d92559c06d48fb8c161a3447d520d8c22480a8fac48723e9482e34586e8a40749c4566802e926344d45cd413b821604ec8e0492f925e4014498520181ae3bf21e8d53507a147fe0d4807aa3ef354c212455182b215425dfc17305dd272e5df89cb17ad47d60988cf18a6e33c28f3cb0f15b2147c57e51dd92de258c28f8968877f1c242a78199077d378e0988a0315b24b944e1443195961a1c3a18de308613f5e806845b16813116176912118722c8c3ae91dc97eb24cc4b18bf51249193e9f4824f071a53e414e871316460d6c62283a11fae2c8c32786e2a3bb455c2224b41a1a22d028e7c4b71f8946967b087610d0e1a243a1819d0899062e65d818b1885466e348926aa31f52f472e80df17e5462e098897099cf462c31f864519cd462e65a863d198146164b7896d12e61a848b75171890e30647bd516f92ae252ca7f8972a2d70024341506d86b20c2a6a7ce211a62002430b8d4e9c431c0434143d387a61d5c22643d19ab60f02125c0550919067e1e8875b05be41b4613844d088e516c125819f1c421b8a0cfcbb9033e03642124b4f87760e8c5a74db981c236e2189cca917b60c4c6564d939b2611128b3c02b0042057a8b2cf590781455e06591569b27380c7078d930a7d455e06a8264a2870d44a6f8424a273142c74b512185da2c8c223510581ce09023fac7f50bf92d3e5a78446a1db3c14751815b07812ace3ae8ab28aa311e4882441b8aa215bc2b88479028e14a420d4b4183320ef2118c98f168208c44f14e0381b2380a136c3bb077a014c136506d834243b281fd03f056a37d683683c09ac31c8c9c34a559bea29546b0511f851a4482478c2af11e12cd6075806c89031a6423f94cb166a1202883c60d054a2d62882c529077943f623d9442a1eb354c91690e5851a4eca871c4a127e925ee8b58c1904e124b675682ab0d3649f41974499925a12644bd507581de26e2307c6932712183a7b1c71320412afe146832f066a33f4a5b495d88fe39c2494c929257a257455f4f5781b23d8a294c7090a5110f61d0843c967b182459e41318e5204c20b3c72902cd3c1e0788f0698d7037c63541a589f20692781c0ef1ead37be07790749333039c4cc4061843e0182278c52f09e125262ea8948976f0d447814103820637ba306c60d176d2f2603f8bc8a19f153c9e650c987e64d523a8c7510d0542f627a9570850b1c941424ecd867e3b3240dc20d10352e8e2a98ba2902b064440a50b58aa653ca063c207018d069610381a4a1130d1cac44c9781da325a83cc6912a793d5e27b8f56a0eb081c9d2479383221e4a839d425140535de3928d7685730ae47374929936624a411b89d6a0db01547ac50638386432a82ac69d0132491281bc9cf25894096250947ca03b0ab48644ce188123382622d303071a311280cc3a128b6051c6b4500d855a01541e0500b894239e2294c3a3033214a48684ff5859a0e4a7e2c3d521a23f122a8c3cf0e1215447f3c54f08350a2e165828a9f8b437c014841a8feb089c3fa4fb7864e41ca21ec3d5087a516a4e6c9d7139a438c4d3428b86020a2a51cca39262e290253dcfb5217929be53d859114dd3e5e09390349e8b0da418e4f4384be06ba51dca3b284127be1c089ee989331240c58b8c9e2729bc3358a6a9db3087c76c4ef79f8e48b40df8edf860e036a2dbc1cb1dba16dc38494689dbb072c2dc4ea1867e3a8257ad46920bd2a2e1f08c38886b10d4333897694f32a143338a8a948729e43338a769477290c51d4a6d94f216445364aa387523b7a4bbcaa312ed0d761c682ef05da47741ae835b15e93afe73782ad053a39a273cc709074a4fd2737c3bb078205548684e69804a43441de4e57844e088c2c645d1849e174271bd2d714ed2a4634b8a91054e0e1467e833505d20b9c1ea807a9c6317342ca4e1995864012706cd0514c13756530866914c5374e34f94ba9ae711f46b94491863a41d41b084909587454c2048ac28ca70abc3294d8b88fa0e8c0cc4d698e22463a686ce19203533762a585b30b722a642ec956099930abc7a24ca3880243643d245f78eb217da649c7590dc1311e9d08a28988b109406582cd27d92b5e1ea87130742354ca2d829d055a04fc8a18ad69837450c32e4bfd87a210647b0825d219d2ede23d9344975f50240af4ba9813213b25d0c04f00a607f25ccd0d703f92d6634c8b58964b156c2d94985930a2c942cb897a972f0ac414f802e970745ec99882b1005d270668189c096ff11242fd8f5f0bfd1bbe39890050ddd1c6606580d90a7917462e885fc8ddf1bbc38c83af14952d6e10f8ef6892314742484b598c6a11ec8054b3d8c1a33aa588c7110eb2053412a85750bfe46146f981fc8ddb1bb48824b03870a476a4bbc9810b2225da580c54b0b1d2bee2a98ba095eb1d6c21886e085130a243424af18a9a53ca575c68b0d661b7a54cc7110a9a1c2a500ceeb005d06660ad819893a312042b8856f08f23862240c54f1a0638642408574938338642b8409389da16cc049855a8dd700940fe46bf8eb21a5497b45bb8eb21a54297929b17061baa1a4c51b06a6036a0ccc147005d04c654c8b970d7e) (ReplayFast.packedGroup 6 0x1a22212c3c121da0eec1d181990782056c1dd83a3086e12842124437877610c63818e78884b2efc8ac441b897e2bc21e9c70706ba43421e7cb1d25ca278a1cec21118e50dee3818709044e458a1aec4b71ef50d6e30b868884c307cc277423184622842123cb171319090e25e8fb28463278c11891251639061e5c98c99030e3142024c04904860f3c559819f1f12309c12f82df05b20dec61883c1077647f4a5187d10baa3a420cfcf051d46011c1e04049879e067c024819f04863afc016802b048e094c611814b281a372416f82d5088a19843b081f71c06514c78c8946848f3afc010802b033e090c03d83d11d46032c064838b089a11143a1842503f22b740e38c590e0245aa0cfd3e90486356c1e8819f0781012602482430e26363415790271a2a1c0c38383a3176a091c0cb858b17fa18c2123cd5b008e2ebc751847d07164df431940498092090c38982a720ca0e0449e85690e061c1c1d18d5b176a1134222874305ce4b4c1ce8e031646415484984a11cad0126121824705aa0b7c024829d04c2516c1de87090e061c1c1d290d10cc20d7403c83d306b6106c69e858a88371d8422687431c063c6434143d3888a336c69e858b273e415ca6d435d84860b7c02483d11d46365422242618486091c6a182df1ab6111420082610e4e0ae21adc49f20ae469215cc131161e2c2c9318b1284c3090c1238049053a1f6c1db871304c2437c0cb8f930b1509863898243048e012414e87db076e1c2c16f8d5b088a3a8c72080cb019203342128add0c2e12942c542478776090c1e0804721a20e8c38187091ab6354c12382e7088a2c8c1ad9233084a128470042479aa60eec12183c1008e43441d187070e061c2407e82d928be3a8c33081972946162c83790570d11090e12183cf1862098412342b39cde0a841598e6884c31874121424784860f3c13082471a86009a123c2612722090c1e78261057200b468a835d04a60b3412382af1c760b92123c243079e09841298247208a095c1bd8d8d01b61c0ca5185171cf10d7612183cf04c20ae4010802b1a2a0d74222844d1b261d0c1e981fd229e07dc2129453019643f405243d3805a052c1668b231f790d7612183cf04c20ae4010802b1a2a441c1ae814b281a3edc0fe435d879e0b341bd82af241d0b36015872721c5098644382cd04860f3c3898261271e0ef41dd814302b205541ae870107a62b1c8fa8ef1083607b421d83f888370f3c12183bd028605541dd8713088a105c20d91411871106e2aa8f1687a70554389872507a61c2c0f68d6d0fb50d761e78d4305050b361c682cd06ba098412183cf077a05540a1938f0e263afc5668d43158e19d20c1c9f903062592130c3a10e060f3c130435d84860f3c0ac88c522ea0ef480685510916116c1bd838b074a3edc6cd8064859b0f3c1dd87031aa60986870828284870f3c121835d184e1d742268261059a106c14e82ad086e0ef43ed8430886f0f3c121835d08361d742268261059a309c38484318c9e4fb21aec38d059b0b34121875d079e10c4613844d049e41141ae83bd0e121c0c1d283a30b161d741e790cb094244821aec24308620b3402983cf184e1d74226824f208a0a743ed91210e4e0d72218c431079e090c1de8ab306f60b341d290cb089210dca2d875d0fea2dac8a144498e061c243ae88e10892093c06d9045093e162a218c2cd086210dc12183cf0eba2dfa218c37b04860f3c55982af00a61d7439f88e10892093c06d85d30b2a057c08a8fc705050b3612183cf059a106e1dd87030e120f043ae844d169e36cc1aec6510b150b361e78243059a10dc1bd875d16d647dca6f85d50bf90b361bd83cf07820eec1218ab30e061c243ae84491b66093c2c580db0946483a121c3cf1a860d7412182cd08360d742188cc920ae0f3c8bc82af054e0a741568ee704ea4482664c2cd079e128466483c1077a0e948654cc9859a10c41e786518e260bbc02983b7053a480c32882ec88630b341ae83cf227210c41e083bd1bfa0e945fe84eb08c2432a218c35d08360b34664905706f60e0499f8431055e0ab477384eb1c1e20e2664c35d19922b7414142cd86ba090c16683cf1a560eec6c6828d02622c3c585906b160934ae1d08de508630f3c9089178859b0f3c16693e9071a53e456e82191b8e0bb2166c72708360d741e78add1a560a9c14e82ad1c0e0ef43848707074a4fd490a82d1059a473c2184e078e4e1c4c1db87db228204fc5bd4d2b99922b7439383cf07820eec3848707074a0e8c9f893f5029e3f142c28e071a56486c1c0933f28be45c4900521b85ca111416694e8a4230dec907441b86ba0f3c20d5201896e13aa1aec3cf1a860d726b4cf59004233a6a2484a5188b48042c4435d9ad231141bd835d0a6e0f3c90782af018a04c48f38ce8a41f0eec17583a3059d379615782829ad32b745b98282988b0f3c6228de5079e45e41db82af053a0bb45d58282988b31141ae8add1ad21c4c8bc8053076e0abc14e87db228204fc56391f4a2f30f3c1774c45879e31146f2d45b1ad3409c1414c45988a0f3c1db82ee988b051c0ad8f89079e0eec6b4829d18890d761c6835c97fb40344a0435d879e0d745fe875b089a111c7018ed1043210941af868b0dc92ff63ad844d088e2ff4a2d814f1b66379424f8fc49bcb1d6c8bc8de4a2af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc21883bb055e012419d845b0c9d034e20e863080eb01d409f90a30a8a0df421e80d308b21c4c80e82751de1127e5868b130cce2c1a069c13f00ea407421e802b07420df4024849f0dfe034c03c8569094612c406d830706b9034e0248075203a04fc851843d06fa127ca2d802d0fb6151401583a10ad2128c2d98581035a4c2c7b380d28ad351a495345678e9a1d2c53a8abd0b7e4a4c53e454586fa01d480e91ce893f516c01687db07421c4c30b870a87cf1d644ea437d893e0f9c1be449f80ea04fc478837d1aa60a3485180490e7e151450189c315b22ad47a28b0e86fb15a4769804900ea04fc4788d7b0ad2516c6a9843d005a0e843898ad717560df47c987150b06127c2b382df03421b5c371869f0bfa1d34200861d28721986204940a8acf0bb40d6838f215254121bec13f00ea10f42b48ad711e235ec24380491aa60df416f86d70dc61a7c2fe86610ace50e4949940a8acf516c09385668daf04fca2d8075032e01e48ab437d827e01d421e802d074215a456b8bab11e235ec243804928b6049c85182ed06c20df4330856720e643d472b84228acf185c2b3856b2176150c23584bf229519865718ae720f62b822b4d5490ad1193e39293e48ad304fc03a856911e218ce02482b984da0ae22b4c07515ae04fa20dc4870ad104fe09f90650e0e494c09f90650e061cf421243d188c24c121e7d53b065d0f062e68b18859f43e4542413faa9204fa0b9c2ef02e60baa09fc049083604fa0a7c68f1ef641b4340413f87760e8c38387030e1201d41e0814f027e0124389833b15a21a3460c8f8083070f3c50841479892337a03ac0490306051c0cf80c900ea0b3c8b282af0c9e18ca167c183028e0f440cf80ff009201d406480cb059e0a745a08d03005615c42b783b71fae117c15385ff0e8619845658686859f0eec88887090e060b3c2b7464f8742516c556905e828f060c39f81830e261ddc0a38d53055e193c8c546619f3e128a327c1471aa60abc0248545138609b442d8ab484db151455a8a6508122c4a0a3c0490306051c13682a7207e198419d426d830609b41de87030c9e1a263aa873a8c9f09b46f283c088370abc19d426d828e459c32782af077637d49bd87090e064d2c136841b16f519863aa8b08828f051c7c283bc828f051c330856f0c9e362c7f546618e123f9a327c183009218ce39f833a85ab1c0c805426d809209b477e83b70aa20bba167d3f721a10b3641d895a830f032c16741838092099c0c19065054e442c384870307420b3499e81871eb240fc01082d506e20a0c6a0918488375124a5142d59dfa2dec06b84a51a820cea0c3c18320ca1c241d1910b02b62d0438187070d22061a166c19f00f603f4162418796f6118424f84a11735060e0c18ed30c65060e20d82ad03060f4c1de818702be0454015868f00920b346a082d50c9e0fe216acd41055a057c08c802b05aa1c945bd43d38742434435883d2830718cc76981828c631e9466f418388360ab40c386330c62350414e80490e4a34ec0c1874321a200bc1de8557022a198416a8b7a8c6309b431887030e861cea330d05f01ae51a47414449819a0e4c61c42d5894a44ec82b80d90511060e02482ad055e0a74133802b0c2e057ca2d8183033e0b540658d3b0cc211220c1c537183a060c8ee893312d6258c903892488930c2c22446519d0a1844359946c8c67106c15782ad030e0b3414e80490e2618cc868802f077a483408a864f07f20cea327cea9283e395a319c02b0c2e057c1de945b0e060b1c2308e788c631c4c13687090e061c1c1d090d11cf211847c045698a8a33c2166c41b055e061c156829d158e19d438982cd21a24832166cac70aaa0b3433a418788360ab4157829d00921c4c6818b410056185c0c3868b209615a40cf82df01fe0324371869f0d660cec1d084a30e1622c438a85bd0e9617f230ec86319aa294a2b4c18708360ab414e8b410ad20e8434582ad0c62185c14e90190c3a2eac25f8fe10d021b5c176463188f228947f0461da8b6012401583a10946384ca34843704ce0dc45fa45fd96262c1c5868e2314cd15a60c387cf1bca106a212c04906750b1e3458d850d01061e024841b053a0ab45a086170056340c157828d0e2610941d0870b0e4a061c0cf807b01924fbc25183f7058e0bc46f141878092106c14e82af055a10941d0945b086e40643898d031682185c3858725018a099c0c3918a8aa3035406483928947074482f4437a8b239041fc4425968200ac1338425077a433c38180a9094615a42a88c1d033e032c06480cd061610da2b4c617097e33722a8c16d083a099c0ea8bd31249128e5a083bd0056340c7bf84a3128215ca251d28b067510965a086171a061c4c1db870b0e4a0cea20dc3c10776354c08b87090e060e8c20d84251eb2011c9fa8d6905de517c7424425883637d41e08f59008e01246a983bb07461c1c08b8267084a032c064830b02fa128c2b49184894701245688d5304ce0dc419d8d610e861a0c34f916e884b099c25184250ad215448c24569883a1e945d345518d7a4fe47fa82ee894705f4212c0d507260bba20dc3bb0782106c6c58ad08837012420d8d530f9e0cea20dc3bb0782045c6a983a30332106c21280cb01920334185817d086f176c21b44498e8645aa21bc7070e062c0423084a10d82) (ReplayFast.packedGroup 6 0xf5c56381c900ca0f5c09f8097009205cc08f869f0296050c9f1856b024e05ac146814e82872d145a382a71b1d025e0aa80490742092c35b90370cfa01941ea87130d1605cc1ad8f5d0daa13a42768d23012e14c4a34858c823f1c4c09f824b0d164084032815502860ee415682dd023e1b8c30b84310a121a020a1c71304961a2c8108049074605cc03283d507420d6c0b585cb02861c040c3868082ab1c4c125868b20420e8403283d5009247940aa816b20c64d8209fcb7302e6092c03283d507ae1a2c09f8bb102b607248c493110bfa1cbc333896d2aae2be20adc24b0d1604fc5d8815b00920e8435b90370cf619f418482f10d3e01941ea83d70e26068c118828d07720ab4681870b0e2a40f42b3818284630e84389816b077e049c38582310e2a1d2c2de8ff90acd068e024806507ae092c0ad86b7074240dc09f868b0cfa05cc67e82f10e263f8436986d5034613b414680850636280a0e4c1732841068e17487c309d904fe12587130eee05cc02483a102b61a7c03283d506b60f5c1338ac7027e05ac1708b6f0392263c4a8929312bd04fe03283d707aa2b1c024815b0742092c35b90370cfa05cc67e869f024e0ee409f81a30392052c16a823127c60ae20e4cac72841068e0d182e9174a4cfc27541a38f86068c2754199a0be395c1fc415b80ca092c0cc87130eee056a0ccc2e1244e068c0b5415b84961a2c0b9804900ca0f541d0835b07ae056c1dc829d055a0b7416986e31d0e0b240cc8f371a0634643408685078a185c3808307230e0724730419984ce0d6c5638b6f03310b261568aa321961c043964199958e1b8c133868b125e0b249cd84a3005651040cc42c9a3ca551c0ccc2cd05ad056e032804904961a2c0b983d507420d6c0b582c92222056c710870106121a040cc84bf030d0b260b580650092092c345817307420f5416442d7970a323c6528c87193a2d84ac942c986b6459c675868120ae1634a34916d20bd061e6cf90570b1905ce164806507ae0f5412587130d6636fc30893f905ae1ddc742830905a605cc371816b0b8237a428e82db00920e841ad83a5158e099c1db83d1030e25c21e8c9370bda282a1dbc95f030e27ca164c06507ae0f5412587130d6636fc30893f905ae1ddc742830905a605cc563816b0b821b8c6f482db16e60e84361804905920e94133813f130e32046528c8f17ae2e1464d83151d410b2603283d707aa092c389877702e60b221d2c5cb24190b26563900484972dcc12541558742019402483b902aa050c012870105910e8e1d081c715ea227208fc16b055a0a741d08049219643640e193ef20be029408f42c996da0c24164903686b751648ef42d592522a0c5a3910d15890ae62b589d314e22aec511897c84db415c6918680849701941eb863304da01941eb804904960cea136c06507ae0124098826c854f2b145418409168d092e1d08611054e476c7f283050706273c35e419f8c224fe20c3c9cb22aa0c545bc4173874226ba09fd1670495034e234802e80cb1c4c069877700ca354c16a804901a60abc39f82b880cb034c39f80651bca0eea03ac5cd1161019603a8ebf00421c0c38480d3027e0194a06807505aa3afc01083a302e501961db82a7074a01941e99377014a03240eb417382e645640c3819e84db09b484242d580ea1c4c16a83a11aa6516c75f82ad02862b3216ac71305aa0eec14e82ad24190b5639380d300ea1c2409f882f00ea0b5475f413f9f3e173475f84610b09034e06983a100ea3afc833945b086e185c09f835b0d161a041b88d9f0b490dc60e38559097e16e21adc71301a60e8403a8ebf0c2e0b1c8ba8d53055e04fc8338ac70a0219d2163c55524f1052e55d8b2f252629c209fc07501a63afc1d090650c2e354c156829d20ce0124389813f1da6480c2b4819f029504fe069807507421c4c02491751aa60abca2d9067086e2b1c09f86b50d660b1c9f7819d033e0dc49ef8970858f034c6a9829d07422eac03a906722ea2b1c024945b086e0fe477b81ed071e187209fc75f1de2106a069c0751d7e0b1c069807500921a2c30b813f0d0241941e88a90827f0084015802d23ca1a2c2248e21097e0c2c06580d5014a04fa163c0d323ca0d6c163846508b24e3403a88c509e6034c024841d0d021d0c6a580c50cea50e4a058ce126250d6e25082c7804200ac01680d300ea012430b82c7202a1a041ad86910616032c06a80a5027e1564235863101a60b1c80a8424827f075c09f42c7aa92116c2a240d380ea3afc03a80d309e600b423290970aca0b1c153838505cd159606980750aca1194279851909422e6c3a18d4a8acb034c22c8545884a0abc56844f388c23afa0a7c56b0de21592069c07501a61514327900d1d7e00b4015845f029e0a9c4bd8ba509e5193e7d68ebf0c2e1ac41ae454580ea034c25b8ebe827f07e4a32806481a7034ca56813f00ea1514318cd81090d15a606580cd0d811516389856907760ef415681430e02193c75f40d380ea034c3299067027e15142b4c7070e1211ac75f45459afe121a224c617058d10f61a9839281a7012403a8fd5158e034a0a5cbb308921b0209fc0750a2a3afc0158021027e419c6e4814b0e0610f439c8d410d82035425f81d726ed10f603a813f0ca61092218d0471da207f21bed16d0b1d04fe389867900ea)) (q (ReplayFast.packedGroup 6 0x109c0c18233256904fe08f82d1027e0a348208a52855b1d64156413f827e0b440c186670cd6047c14683d1076e49741d79041072a26bc78943d188ca0f3e8208a60876f410454342d1943a060c33392b508ca28aa156c46b0d66184416893f884973c8ca57413f827e060c3358667136a07ae4ef846513c1060e88f811e827f107c335811f051a315409f9041134626a423289aa827f26544ce8465133d047e03280792426047c5199213023e01e44e38a6921e6049c099901b162904a625382f10d0d01e603283d1027e0ab41db81290306047c9098079092e29446be8a77079e2cda094c3b7023e484c24b8129141227ac96e8a0c8253021c0948b37046a47340f54129a00a04a45618a5e825304a44888a7721ee4434715901f22a64a4c1b1824a892f275c4d38e1913b50f3e87b8183023e484c5508981079e389459842ad827e0edc08f80792426266c50a910d148d04fe1e883b7055a406c093811f24264a1424b901b024e152c98f83b1027e0e544d74497a036049c6d78f8d24261d6471885950b7a460c8bf8dbf0e561134a8883c4855b484c08f82ac87a3125c909811f076e126451c83d109420f441cb90fb164d12861cb900521f62b0c5904499892e484c08f89cc892f484c08f83b7137a0ab452f926715c10ab650a8131055a291a1e8ce3714d50ede03283b6879f1a440c1854b207a417485a8eeb0282072460c43b7a42601e408f8a1f079e406c09383b6879f01949098079023e26cc55c8a1f02660ede03c9213023e4bd21c5cfdf1b0e476a156c71b221a1024156411f892e047c03292130e52295c51092ed13ea2c0c141411f8f0a01e408f921304660e2c1db816725da2c0c50243b7a00a4bb40b38b0313f62b0c4f8438ba42601e43c282330cce059c4d28a6116063a141e789e88467199c3618065142628c44cb8889110a08ac50e411f823e125a115d10d081210ac11582331b22362419f850721d1092e28391c8823f484c125811f0cce019456a8e8502ce295c510830525da27d208fc75900ca484c08f838b1d0a36fc2358aeb02ce28c41788305094e0d8428e83b68717047c909844c823f1d6403280792426047c7428dbf08d62bac0b382f1060a129c1b0851d07160ede266862120820c5c4f4438b942638ac50e411f8cce01e4909811f16060e2c33391aa87170194515424b80ca0f44581824b083e0edc51a424b96061a2c3ac8065083e546c359824b071643e450c43d18eb20f441c2951b08d71a2c88043d18ca2546a167c7050b6902a6301846a80f3484c1e88b07242604c480282cf0942484c1e887290152019403c84650a9612642518597263e2532251c98113ae43dc5214499927e165c52042cf87a2107c90982ce87a312841e887850cce484c098807908ca25b42cb8af8871743e44f6838b135911ae149862487a31ccc3358667200a11ac1e884a1242601e4345949b14f2262c87b89de88d701945268a4b08cb1a2ca4d443580ca28a2054c0a9092d0f466828a8c865f0cbc88d80650e5248f2197ca45025f28fc7fd8a3481531284054807987b20e343ad80790d165072054c4a100ca484c054812f065e19ac4bb883f09450cbe4c28499094504be23584a1015201949098465025e19ac51c412f930a285a054c0650942484c27985450d1640ac359832f015210d4097883f1a0a3ff4535412f82c2199c0979005000e27241e8808713bd151623584f380ca128490984650d1640ac3598435255d13ae3649450894734147fe8f1289430ba424bd213026111ae032841f12fe4a12232c065083e251483b8a3e87170a4c0438bd8865f0e049358a7b065d01e603c838b05dd03fe07f853a85d31d741c6920b0a5a1a2c81586b70a6a036c12782e91eb617ea174c75d071a482c296868b20561adc3ae82e908951136394849e858f1c34163428b8c2a0a2a224c75d0ba10d7630b835c80c7153c031443180ca1952212c0651e11106e3488750870f00cc1c343d781de1f9a1eac45321790a2e1d3828a87a737dc47488e487a327b44c989e721ee24e21e7c08705e241321ddc69123b6184c316809b07763d8477787070e02070c80b4183860a41e415c8183003a008481a83cf0e0e4b1c80b43cf861e3bbc26043bf8e22500a1ddc305170e0feca09851522f90b5e34882d6876f53c450343a58eb641621d1c46f15d10dbe60c8b2486db098c2e985f90a1e0dba1adc497124d094e129844c8677480c01787090942163a174c24f22910b861c0892c85bb35fc49d42db8612434a16bcafb0c5a090c5d190f105fe0cba16ac41f14e64a12169d23f0e5d0b36182875085930cf4214836c857341e40288612855f1c9c88e42ad84520f9a153c2111ae90a861818750853b12cc06d42798fba4dda13ac04f1f6d099e13c83bb05422d02125cf791d121b92069c0d304e908c61b092cc82d70d7c0b540c5818a18920e4c303079d068e68b86de815339d47bc87c3014e02a417480cb2af5061e34186850c2e13020c1d079009a184a0b9c5310d0505ae95193630b69056e01784bf146d0556301864a829f146c5cd414b8d424e020a1c4510ff104fe540866914fd047e394833a80cb2dcc0324097831210b2032c049012e01941eb833a812f025c12581731521025e1d0824b027e025c157860e812f04fc7ea871304961a2c810806507aa) (q (ReplayFast.packedGroup 6 0x1ace93b8a30862f014468d84e31b5a37cc09e814d090e3b3c92942f38b5e5292147c78109fe020c0708fbf0f1608e414782f326fe0c5a358c0d70a72478ca6f45458cce0ba45648545085919d60408f6a85b3124c33a82d905be339c6558cbf108a33b233acb950c7a2e4a324cf55093633943248cb28cab168c40d4653829e16ca069c02f1dc2034a328c72905b648f2166cabf20d50ae615c8b0f0262484c0328a2d051a3fc215cc651275225ba140c69b0c1645441828ad1059a0a0415c465194c601943288a2c8ae3152c3928f8d0ae211f46748b7a8ca34e8487991cd15c9193e5a68b0a8c970f6c5cf45e98ea61b821e4c71f07911726509829313d1153e15b82a3005d0f3e3858d4d024244c2169c0f525c10ab602f808309fa37c212cc1131dc2342a124c61b0e5218447428727049202742e4424995320a0c1f782d283470ab43ac864b186e18cc010805700a6013c5d0902f09e2096412487590d161ddc0d185311fd10ab682d827b00ca0ab418580cb01aa0364a1a8539004e18cca57922b003a0f3c3ee42ada0b6009c13d806524560ab481786330042416ca5783070a9e0a345d087dd0452085432786510d661ad45cc8575158e1bbc5798b130bd22bf2328c68b05e21b8c8158361051a0c5c4f889e91c562812327c68b1a2e3b4463886810e0a1bfc7ab454fa0b6153c7308027037e1f74319454f8d2a153c013863283471a2c33e81a28c9709ec185831f0d6e334a319c27b00ca0aea318d0170e0e0c3a316c1c70e8e1bf41fe44858a9611f42428f7c86bb182c746830524ca0d7488190c306be0f42312c75d1d8d188e19a8f711d2d18762be85771a99184e2f693dd23dd0cae792832b0bdd183e2658d350f4117f60718e988bdb13d42628e528ba303c46ce8e65061a130c7a445cb87e2421a2ddc79d0fe2140c93a91be8b4b00e4036951d01ce321213ccf2704f1161617f83328ad72c1c1d18ada89e707f427981fa88d311a4260456981963da22b3c50f0d81159665a8503197915665958ca1194e1b24648430186024d622aac5130bb513ce10a8b7c89d3147c56944cd9382340c6b944a38d1a34a2241c6932662120c306802e8943182c8b5446b8972536a226c04f2615108e58385bf15d90f4ea318d4e876f1a4425f814f08c90e3e594813313b90d3e30b81c30e020aa404d861285df055c7d3857285a311ac16842dd940a0a4c51842db85ba165c51342ad80a60aea14ec6bd211d0a26345817284a3388434385150339033ea9380ce84330c0c232409d83ca027404f81eb0c360e147718166813b07ac04e853303ca0ba4394861b00ca0ab433381670512184474286b31b7e094414e830923ca13641f081bf03f207ec10c923b21b251ec3ee86dd05dd0a268f98a6084a3184474286b31b7e13cc18384b321ad02760f585bb03ca0ba404e82890d1e4cec0f5861b02ce50d412842898d1e11e425b84e884a3430c16d9036848b3954726409d8e520274563861b05d21e140f59435013a0944a038167048a184435993f90dc60d3c1c790a91d4a528c1db4251813a1ca4563861b05d21e140f5872900ca02741f081e502ce2d7412286111d0a1acc35c8727061247943718e93223a06fc3f24245a00a113204ec09d00ca1ca41e9409d83d60ba434781e50846091412894350a62435c8f286df0966444c04e8288884707ac0f2861b0f0a199c0b384cd09421c0425186b31c190a26298842305aa0a222a7c09d24d112c604f9071096207e2156c065055915161a586ac829f053c340449f896e00ba206c49f0e0a1032279c4a1099a128a232d21d11610ba623282e903d511963c2866703ca07ac3ad93d30d1611947f094191c1913360e1813d03ed0e76266839d18691336104820d189d12c608a9482894747948478309005d0a7635e829c894305249d8449f89724fca14ec68f211e1a04183829c881b12e43739221038e16dc47643cfa232075a1dbd14707f1094e1ec825285ab0f3c86c42d3838e2dc40ab8fa7206908ae18293fe83cb01940f281eb8c3604c20f2c3b7027e0b5435985c11d0a1afc17881eb027e184437382d30cce19ac9fc82bd093e103411592f303c908ae4cb8a31110a2224115440d827e130c4f48a67134a284c52d889b14ba227c14983170e2e08d42df93430e9617ac2068ecc893f287424cca53092f4bb44f842d583d60b4c1db82d50cce04fc5158b0d14c2102424b8aef0f4638ac57c83610bed125e0c191ec85ab199c55842d3a1f20b4c31182d487170e54146838a88d712e4347855309623ac4808822108d613b404c80db0a62399a235c68f0daa399c73043d1860a40da15fc2bf1c890f3e184910283d7019409f81eb0c3604c43ad83890a9250ac29585330d6e059c7b0830521b507ae09f861b079e07ac99c813083d71e14333866b0e52186c23581eb07a2119424f446b8e5240141e9d23d214e41ca1e8cb2d167d0f3e30d81310eba04fc297838d24150ede30d816685a31a7425c8ef10df61be42d985b90dce088435b85311cc22ea2156c2d3083e43e4a7889ec84671ff477a418389720c3c5c3870507a504fe30d8065027e060c119811f051a340482083af072a1ca44d794388467047c1468c551a02410453683af076a1bcc093862708da15d20c1c13f18aa04c408f82ad023e0a341e7413f827e) (ReplayFast.packedGroup 6 0x2d5c1f183e5196222f40b5423f84662e240198cbb00c21ad465c85e5159e064c3b887750ef21df43dc880d19ea317411f8cb30da6130c26387128da71ad465c80dd019246dc0458521184a13d4377423f84662e2465d8033159e1de440687710efa1ad465c85e500c203242658f330bda46dc37842339976018435a8cb901ba032407980fb17b6320c2f2873b1966132c11f81d903c207746128c5d0da61f2465b85a109ea08cc8f7423f81e62f6c35a8cb90e7632cc265823f196a32ec07d8c830bca018406e8f330f021e0c3dc880d0a42030479681890ea315fc621473b847e32d407e8caf00c21ad465c8b5708b251242bb8cbf1f2a1b2c39d423f81e62f6c03e80fb190603f46578cbb00c21ad465c80dd16ae1d44659804b0f42130c2638cb708b63ce48c182f30b4231740ee8201047e06dc0848111109a1604621423f89ee017c2f287b10f5e1ea4406878b0f6638441b2823e8f431ad465c84f701f6320c65d80611e06201c4028deb0ffe1df478f86b981e62f6c07d8c83236e309406e80c901161ae40ec81dd0b421e163e48c5c8ea303ec64180f317b61ad465c84cb1e061cf64038deb20511cee37182b8858b32bc65482c51c7a46a239ccc5d0e2746d465b46b981ba03248db808b1bc21bc2351c7f1205117f635a8cb901ba32fc5ba86cb2129018603083d78d6a32e465e85e3190603ec08082ec80c332f40308cb50d722f6c1eb8c8301f6069438a8cb6834b03ec5c48033034a1ad465c84f9227e040465780fb171201f402f86b5197213e406e80c9099619f46598cad067217f43e98dfb0faa1dcc3c3912f1ede0834621817f28ae31722fec3110672017c17b907f04de32a489887170bfa08341088c5d0236310a1ebc07d00be1ad465c84f901ba081c35183d71be218ec5c480fd195e1a9e3658cbe8d47069435a8cb909f21a8c5c480fd195e0ce465686e5100e37ac33e8c41196d1a8e10386b5197213e406e80cd0c76201c40e85210986131c2658cb719662d0c89a463b80d208a406487731ede06360bf818c834b1ad465c84f901ba069465b860f88aa131c31d41a599821c4c65781011906017c35a8cb90e72183c6d8880710061cec40c86ab0349183e3898caf0202320c10386b5197213e406e80cd0d461a9c3078cb30e76201c40e85210b8e130c2d091348e7737acace47399906330403e86b519720f5c396c6c5197d1c4e03e805f0d6a32e427c80dd01920cfc3648f0707ae201c4018c830ee620a476b80fb042231745c48c431ede046c3e546b981ee03cc17642c5971256ac6544061997a1c4c0308cb7058a2f6c07b86b8858b32f43898061196e0b145c480fd0d7332bc19f83390d723302162c6b5197213e43968caf02020b12396c6e5100e1c5e3b98b74858b018465b80bf0d6a32e427c80dd058a1dbc3bc8819101a3442162c2c51905018635a8cb909f21c5c40388050ee61ffc3be8061195e03dc08080fd17b6320c5c482c580662b3c65d40618d6a32e45ab833d067e0ce46588cc1195a1cb45ed84c7235232a413d80611966015c5ba8b8901f61ce41628c8280c347bc79985a10b4607640308c5c8e73033422c802f094a357432694088e5b03cc07a8b8919061ef474d817f16ce390461247178d6a32e406e8521098e2f6c07b8717195d1c4e35a8cb9197a13e40378bdb01e603dc07a8caf0e2e2e2464186b519720374389872b832632ea389c059100e200c3b980c7000601b2372c6b50e2e32e2037c6b5197232f427c80dd00fa01bc621805b04221b92037c6b5197232f427c80dd019a032c3898c8301f63a945c48caf006601bc3bc880d0e2f569465f4715971200cc35a8cb909f25462389ccbd040e01f435a8cb909f2037438986e59052467c40185a10a42130c26386e48e2708a435a86f38bf2238a378cc250ddf1b4c65b46e59a5e32da36ec1e11b76470a36bc57f19691b4e0ec81dd18ba04548e546c1a1ce1afe18886b98cfa32b235ac1051f2118061f98cac858b46dc612418d99062e245b3818d1dfa3092138c09f2232478425c869d0dce3bb434287050e0e1be437f82ff1fc609c484182c48943400c0fd43f7838e0c141fb442f8536119210cc691066a3bfc04d821884c718345cb8b58824b098c49591471d4e0492138c2711d5616ca118c235085e08c494142f185e24c321fbcfa1243d0f663a180952a3e30ea1d9c3890a9250ac2878f6101f23b8a115c22b1ec10e3e17e8330818b03141c78aa50d820ecc17e837707f60f640f78eae87b32d2406286c107660ddc3688b39071e2a9417e910f1636147c1fd81c716660364065853d07ee1c1c38480d500ca11142258b4b0bb61d0c2df833103e224c42b98c2f07b2540459443b3818a0e3c55286c10d223f7c182870722d503161c78aa50d82105c0628b450d360c1425040c5871e2a9420b86c10d220c1435c916b0c02186c062415b839a056a1c7c6c115120e3c599806514920ecc4c48b4b099e2ce41df93a116510ece5a5838f16661b0454484cf13de2ce21c7c38f16522d2c7148a88871f1ad45a5838f075a2a241d98e1f024e54040d88e3287672a241cf83b30d810e3e2ae8a89073e1b041c78b4b07670ecc35f8eca89471c3c25146c1941e01945248a890d820194524832d15111b069768b448d7f0bc435cc28d07023bfa35ac0651491)))) (q (q (ReplayFast.packedGroup 6 0x18465e84f919522dd48c783150ee20cfc19c877d198232b4419867d196d01be03080370e1216842da806f03b21ad465c8061197a13e401b80c902423b0c0e78cb107ea084c65680bf17b603cc07b80f5171232bc6418dff0bc610a43dc818d220902fe01b806f03b23b0c65881210192073c1fa8cad00c232f410986b5197213e406e80bf195e040407e8c831712016431d95b4817f00dc03781d9024203240e783f5195a02047618cb10686018465e82130d6a32e406e80bf171203ec64185e304ba10a40f08241184a05fc0238842817f1ad465c8061197a13e401994bc80df01bc03083d680df062464180fb047e2f6c0308cbd04b202fc0378715196a069465b42598d6a32e40308cbd09f208fc5ed8189190603ec5c485c50e2e20720c4c6b51972018465e84f9006e037406485e3040e096462185c510461eec11d818919750b1626593b71e6509760308cbd040e1ad465c85e300fa13e406e87b30f76206440685c70a421d242638cc1196e19f41a1806f1052017c65a423f8d6a32e40308cbd09f200dc06e80c901ea320c2f1823f04b30474103817d0b8a05fc41187bb047508fe35a8cb900c232f407a8c830bc603cc06e8c4316ce260c3db877302d5050e0888c4281a332bc6418cb1088a39ca061c95918b901ce01b87070e061c240658b57061a0c4412c4061806e1ad465c80731966030c0688b892a3a1dbc3ba87790fe21e743fe87b9101a40a465a857f1976310c0308efb19623174a90820f024230940a18c830f8a16842d791ef196d050e2f28ec50bda076491a8cb681a3030c0398cb3006e1ad465c80dd019203f407980fb01a232bc5ed8c83196a01f4265857f1976310c2f2805b04061b747668c251982011c0a1877f0f02375c40987b91df616644c18c5d0aba07647d1924a828700dc38186b519722d5c7998f9903b207741888c5d195a43248fc40c3818603ec64180d1196a15fc65d8189188503460398cb301e62f6c01f86b51972132c81487f30ffe1df435c40c380e632cc35a8cb91712030c0a18cb4818715fc0c540738d6a32e403980c3018213dc27a8cb5196e15fc65d8c4301a209745c4818b047d09766588459006e03f407d804b088a430c3d2423f997e00dc38387030e121ad465c80dd019a03240658b57171208fc6418fcd21562f6c65780330d963b94a598111061a0c4462e82599f1632b211fcb890d6a32e42f2816b0ede1dd43ce87b9106e3bec76281091e1a31720b5ce4f1711034635a8cb900e613dc65a857f188632ec27d8cc101ba09645c4818b02d601846418dd70bca1edc068918080e732ec0398259171208fc0c9818b0322320c6d98c2484b300dc3818709009609742c5845904b1097607d8c8301e62f6c02580370e061c2435a8cb9023a15fc9fa8cb5032e30940f0803b22ba32dc22d8259a186365211fc073006e1ad465c8b8902d6320c2f2823f188604742bf8f9d196a01548a687b90fd616642ae8259040231741f88d9484b33cb40ec825780ca059211fc16b190601846aa82338eea393a030c16b1906080c01b86b51972037441b8efb000a3174845842700c105ae01b80cd0192032c7e68bdb1ede1dbc3ce816b18863bec62e8ec307e2095c951416b806e04747bf825d27dd01ce01b87070e061c2435a8cb9019a032c5ab8cb100e62f6c0b58c8301f642ac5c48caf067a08cc105820f18ba310c2bf8cb5047e3dbc3b787f11fb231042278cb705e60f3c26182c4847f05fca2c4233971200cc03e80dd1cb905ae658822902d62e2407e8445197605ac5c480fd195e10a419e820500e62f6c35a8cb901921794119817f031e06246128efd188508ce03e88c31b7105ae102807317b601f401b86b51972037402c8033197617940c98061159e1dbc3ba879d10521ee41a1840719ea3b148628c5d03b2310c1fa8fae80e71ad465c80f301ee03d45c48caf190610a41028073197501862f281931cee2b3a01bc6b51972018401b8b5709f613dc27a8cc1196a32dc2bb857d224d00de0b58bdb197608cc5c480f51906064c35a8cb90bca03dc65780370d4e55a201bc23f196605ac5ed80f5190608cc5c480610d6a32e45ab8005006a00dc6128ca9070e32d44cc8c430b0215e412c438782d62f6c07a8c8304662e2465d806101ba15fc62182031dc908fe65d8233171205ac5ed80f51906064c35a8cb90bca03dc65785a50eea1de43dc880d0dca0304882842708524fbc658416b84662e2465d80610d6a32e41c38cb302d6062c8eb86d682d70e1c659816b019a0184065823f190642ac657823317121ad465c8f6f21ce1dbc3bc83110ffa20346568edb198219f46ee8cb6870f05ac0668061019608fc64190ab195e08cc5c486b519720e1c7b790e70ef20c444068cad1db6330433e85fd07cb13d465b438782d6033403080cb047e320c8558233171232ec35a8cb916ae062c0c88c25022616042bc8ee11a160b120b5c0cd00c2032c11f8c83215632bc1198b8900fa01642de86b51972037426184c7099632dc659845b05e631740b58cc109f60cfc36483871ede1dbc41388290d5e1ab410590ae870f08cc5c48cbb02fe062c0c88f77184905ae26180610d6a32e42638cb7099632cc22d82f318ba460c79c80cd019608fc64190ab195e08cc5c4867d0ce632b419c831102d60be4705838682d7) (ReplayFast.packedGroup 6 0x10467b780df1f050b2608981150591101e032920887e315fc65e43ef82260194ab943d7866e036a038cb8900c201c21e7c7f10f3a125400a816e878b03bc03080331ede1dc43ba877d0f72022c84e8cf509861ce21e1cdb3188500de0898047032e00da1c3ce9d20510c2e00084c309961e3c5ed42c9839e310a162c7731c8d09968798a2e8207049c08195491976019491e90f3287109862f090a5159d08ce8d0879e832b0194ab6415380aa3b9c08a8ecf08b2122434c815303e22e0caa3415380aa3b9c22c84890d3201947794103824e01842ae8cbb032a310c1198b89020625a40a681ad137608a42cc880f0fd61e743ba8efb1ede078a081c153196a098422c856d020632e41198b8901d632ec0ca8c4300c200045ab85e50bbe320c65e8517043651246ae82c518ba3bec6aa87751ede01ac5ed8ca903e618746868264858b01540f68115217e47e2130c2331712040c65c8cbb032a310c2ae806119664174a8e876f0f3a09842f282c884c30184a73951c8467040c0008d5b008e3a8c0a0814d046632ec65c8c830bca32fc13082df195e1b2c15c8ed315fa07946e08af684c332fc6598ca90c86188457b4233820632e465d8153196a356c64185e5008e0004751814d02822d5c2b68459197e08cc16f826119821b1415c8ed315fa07949098af684c3116428c8d231aba350485f9213050508ce65f8cb916ae32bc17386cb1b560ae46ae85190dc5065665d81031972054c65a857f197a177c0308969032e2e2465d81031972054c65a855d00c215fc65e85df12d216640ca87eb0466320a0a9ccbb020632e413082c51976040c65c800118860c2c5c48d5b008e3a8c64181530bca0f0c5138aff14ba10441cb83c8861701848a689991aaa0b266418efb0f8a3172162ccbb020632e427b849300c200041628c430b1a17642eb80db066e0f0c6418d5b171203ac3c48db7041e317465881ed23f2105c92442c59976040c65c826184c2179413ccdb31905098665d81031972157403089690b32065c3f5914d1711033e814803f0996033a123c5e51905040e0008103048e32cc1308cb708a63ca4a0d8cbd196a15740308cbb11524afc641426b988232d2130c103000235ba12ec6c3196a000406d8531066e3304673850526290966a97859a848f040c0008055273615a429b85391bb2143c1e24103820630f47c6423f832e346a0e7cefb18b906960c88b8882a336dc62141039f1a018c081814102a2130c2ae84e30ada135423f8cb7034a06840cb8c83039e142c6908d251aba1b5460d41cf997632d422a806111523a0465e858b0b42143438187250bb651a414141a597b601840008b571712069465a819188aa13f48af8f6e820700045ab8103190632ec7c68d1b09c613545c48bdb196e00cc0c88cb5034b142c8ca419188aa13f48af8ace820701840c884d5196e040c2b685b3197a1f1462e85a312cd040e081875b1a71064691d874316ae06448b98eb4832314241308d5e831f0c341888315195a068c654418d86b232b20c5cfb51d721f0a047ccbf1906109c65a84f700be147465780f10d96023c6608ce70dc6197c6d187d70fc22094413866d0a8a19ba047ccaf03de317403f81f30d96023c21d8cb104160cf42e8408f85ce32bc0788c2518ba04340ec8b57088e09e46a384c3197a08340474189809a07cc7ba80491acd058e85482ec82030004a4e40618202310c0308c831976062c0c28b891ab63092080c0611906085c0bf800102fa3bf400e8c25197606447518b8881fb0d4c28a8ea681f709ac4c28d43048d03760728e35011503368148cb4819313ec27c8cc1172232f205fc6a30fd1023e03f8cbf195e0b9c36585d10a460cf419c8805196232b43d5827b06463c2c3b0407389962a9a037ccc10fb232da030c061184a063c65d406182fe1cac5c480011cd500f60328160806f01940b14001819201cc0008bdb01e606340008bdb01e62e2402c80f7195e018465e80731906081c35a8cb90bc601bc27c803701ba03240478cad007a0c3472782c90ede1dd43bc8cb10f7220342e582411b6231741b28ed6811f016410384f91d3202363b98e4e807b00045ed80f31712016407b8caf00c232f40398c83040e1ad465c85e309f200dc38387030e1203740658b57050e0c2c7c583ef18ba32c403f84291ed900060308cbd00e6320c35a8cb90bc613e406e807d011a1484402880310121df43dc80bf1bde022c000803d0066031c6548b8905be32bc1b1808e817f02fc6128073190601bc06481d903ba1e12046c6b51972132c0468cb2817f1ad465c8061197a01cc64185e309f2037401d81e1058a32cc04693b70115023603786b51972033426184c7226a32da039c061197a00dc06680c901963f340808bdb195e02fc61280fd0f5a0234186831100e632b462e820d050e0c2c0ef810d1e15023607e877f0192032c0668fcd17b603ec5c4803300de1ad465c80dd1f3220cc0468cb3196e130c89a40fd817e309406480cb019a3f345ed80fb17121dcc7b78191197502fe0378061197a1f1462e820d006e02fc13e80c9019603347e68bdb00fa03ec5c48033020232bc35a8cb900c232f427c8b75231e1dc419e833f06721df46588cc1195a0fbc185867d061a20cc65b40bf8192032c0668fcd17b601f407d8b890066040465786b51972)) (q (ReplayFast.packedGroup 6 0x1ac08884f7020617740a18b8901d604f42904143806632d403581111976001401e81a119063c0c09ec4c32279044600280cd80ca3962035ccb509ee001408185dd000201ac22d8063196e39f45ed80e50c1d01ae2ae8cb5197613dc28e81030bba01842cc880f10261fc44038c41196e02342e6806a811b4afc2fc406b8a26529489b84c317b60394290403380aa32ec00281030bba0184000806b00662e247518d5b032a065c2ae8c43011a17e42cc880f129217343ce87c9039d02360198b8900aa0004751819700d600140ca810316ae033469384e10bdd00ce0468bdb00d60154002806116ae01a40198cb91a4a1c9c0ca856d019a130ca6590e7061a109417540cd8a16015408180011dd250ec29d4033811a2f6c019806900d6040c2ee80611ede1de440680cd0986131c65b85111a5e0444ab486c3027a1cb4660413d8a3a11642ee8001197e5694657835301b6112421e82a905d5044627c85cd197903360308f6f0ef220343ba87b901be001408185dd0a4213e427d84f5197a330465b92350d8231746578cf50192320a046c00500c236b465c80cd171203ac122808c819b00146d6845900aa01ac01780010f1e365c0818ea31ab6065415485f929861204a24828b050501ae22c8055000a040c030800100520424089811518863174104806b17b6365c3c78dad02de1e9c406808d17123a8c6ad89d10bf212347569448811b00146d68cb900021e3c08185dd01d6054a035c1131886045462e82090212040c2ee806102de375c6aa87b70eea33d46418d5b1ede2e22021c00502061774030830b2a3a39547294005820600145ed811100c201ac6598043197207cc64181f118ba08042ee81d901de08ec3db87732a3a2e243dd880d1bd61ecc2fc813d019a02346978521098a32da09ec06100d632cc0218cb9000a2f6c0f98c8303e2317410081030bba0764077823b0f6e1dcca8e8b890f6a1eac2d0905d29c200dc621408d89f613d4660808d196d0446030806b1966010c65c800517b607cc64181f118ba080408185dd03b203bc11d87b70ee654745c487bb101a1ecc26185f9198e148427d8cc1011b351c33e8cb11eca32b2021c06b196600145ed81f3190607c462e8201020607642ee806100862e2407382c4808700145ed81f118ba01340ec810300022d5c021850b1d46065c621808d014a478c29d408d822217745ab84d909ca32dc2f78cbd0b4613fc40d4043800a2f6c026810300022d5c65a804309ca3a8c2f781970b19010e0358cb308a232ec02f800517b607cc64181f118ba080403f804d03b2040c030800116ae02940468329064e43042f78ca9195a32f40218273265622a43f9855d0eca00dc0a1408d861a17740308b57195e03b411d87b71bd61f049958cbd065617bc6548325008632b465f82731e3501ae0028bdb03e6320c0f88c5d040201340ec810300020234271849500d60c5c5c4406b8bba0184073823b0f6e1ee43b9813d00d632a209ecdf309c62d5c61f8323065632bc65685651bfd02360028bdb03e6320c0f88c5d0402076408185dd00c232e4077823b0f6e1dcc0b58cb9011a32d427b800517b607cc64181f118ba080408185dd00c20764077823b0f6e204c65d8545188600dc2ae8598811b00145ed81f3009a040c0008459011a2e242ff85f91d461d0ca24814d027a2e0c773408d800a2f6c0f98c8303e2317410081030bba01840ec8cb901de08ec04687b682a7130c26e83e50a41001608181d90bba111c65980051712054c64183c319720f1606f80611ede0f143ba8cbd0f7231321e1c3c318ba054c64180051712040c65d80df03b2177403080011ede1dc43ba877d0f7208ec4818205197a32c42868c531ebe132e6568c6b195d1256285873f1dd2009c29d43c382a6021494f4153800a07b462e83c3022208240308ed5171201843b78f6e800b12540028cb90206111c65984cb000202140ec85dd00c208a42fc81f90442054c65a84f70a8a3c0462145458406260c1e787b282a701540a9814d1d45001608184471966132c0ec85dd00c208fc68d8d5b1886053464189830f6e375c0028cb502a6073a002c447196608fc62181d900c2040c2ee84cb1ab6320c4c187b50efa1edc6eb87b30406016c68d814d000230c403e816f000a3e94045830d098644f4243845b287632dc29d84fd01b2143c414839319820cfc65744cb81ca038465c8c8304aa346a223c44701be03845c484959ab6320a223c44719750b1611d82c50f6d111e23684471886125413c8569171109e662e81030bba01847b787750f7233d413c4495888e310c23681d9020617740308b5703da320c24a8cb508a2151426584c9197232dc2b48b89105a3dbc65e876f0eea17bc3f887b9047619cc06086488ad33e3401b4545807e01842088aa71712157401b449583da320c2238c43007e076408185dd00c21254261808b0f021ee411d820707e112560f68c83007e076408185dd00c21254045877b0f021ff43dc823b0182081c65e912b1a6632da24ac4cb0a8a32e2223c103186200fc0ec84950fee1e042238f33011632d465c84c30a8b142c081800116ae1ddc29d449583b2040c2ee80611aaa1ee477d898318ba07b4641444788a200fc2ee806120524cac24a8c41197232f40608505196e17c46608c831f4a0c3408386bf195d) (q (ReplayFast.packedGroup 6 0x14612803b197232dc26384111712012c2ae808522ba32d422c848d09121a642764073997232cc0308005184a32ec799877f0f2a03942b18f15002a01ca080ccb901ca0014612803b00c232ec0808cb30ac63ccc039877f002a0d02080c6c319720014612803b020232dc26384f501b90406080845919761b0c65c8005184a00ec03081cf197a177c27c80dd2ad2130c5c48d2f009646f20e7c101197632e40028001039e320c2f283c51712012c75181d58afe06a20e7c101000210cc9b99056834b0014612803b00c23dbc20884c31a5e0bcc2d0817918b9040665c86c3197632d427b8005184a00ec06e84c7196e116c0d68c8300c2069465e858d0bbe55a45c4819b020106963618cbb196a13dc0028c25007603742638cb708b606b46418513043606920d6c4f7000a309401d80dd098e32dc26180e500c2179470888090f7208ec67a820718ba0bcc65e41a584ba32fa0d0c0052036000426e8dcf00a2116c92d848e832f001461281e10bc60f120cacce7197d06366eb91c282f3001461281df021a1dbc3b887a90efa06dc0028c2503be0004106820b197a32c428990b32152132a0bacc4302d7080c0028c250216016c0f080e10076020c030800123861b743cf8dd71aaa17743be8da90f6e46dc09c8137098613242ae8cb300961224a0d844f197a0a3c00c4169a386310a0b2c0051d36309209ec005184a076c0868061197604f478a8b89028632ca0afc0011bb214240028c250f5a3b040af8caf1cfe0d445af415f800a309408682010f5a06dc2d080011bb205346608061022232c41ab815f196a118484886111f1d057e100807f00be14140ba414d80c20d4c1af8caf022232c20a1c45b238d04f60028c25040225e465c80e7102a32cc68c85a112b104561008005184a043462181151712039c6d388150f5a32cc0db81198b42346208ac229000a06a46218c25021a018468d8cb31e2a044e7978790822303b474741038216464c8df40cd800a3094086850300c2206c2d08d19196601c6995938b1e2901ae0008f5b197a001461280611772143c6418c5301da081c62e81db0b4608eca6b8c2a809b317408685a3036d010e025848d0912013415c80430bed0136025848d197e32e4023c6cb195e010e16f9212807b130c263848900a22f6a01cc0010a4e56943628caf0532330201bc005184a0184112821b0442310c6418c5d03b6260a019d51d1caa17b2002c005006632cc01b8cb50072310c01e8cb91f1a47f45c4804309f20fc201ec037196a142c01c8c43022600cc0028b57008e35747c6857b23fa00f2023c037196a00cc00284630ade033201ecd0b05d500e60198cb300c2011c08a8c5d007a2e2401c8f3100e100f6023804d006e32d40818033023215bc002803d034217e408b802b003a00a45ab920d289101360238117005600740148037196a2d5c9068d1c808f05a4019800500d63174088804d008e2e22026cc83006632cc65d800502061774030800100d200fc0d687750f7233d45ed804d1b2e1e3c0af815d00c614a4133411180d6317465d8005020617740308efb0f4e355440b87750b3215740888b89034200f2088c033196600140818061000254747b78cb917b617d46cb878f1f9255ca035c05b006632cc0028111197a084409e87c51f36417403581a11712050c65c84f90085050e0028f9b00661f1482e806b03422e24081825f07c6168410a8037196a1774030800116ae142c8a3833702863af46968bdb00fa3dbc06f876f219a467c65b85070ce633020a1c33702061774030804d00a62f6c654807d1ede037c3b7919f1c16141c840818d198104f60888cbd197605a40198cb3000a040c2ee80611906011c5c481ad007200fc13087750fd616642ae806b02be07545ce8053023d011e0238f8d04ad04460b48033000a088491a8fab23f21f2465b856f0b4201ac08881ad008e095a088c0331966040c2ee85f1034232e43098b8880d705840af80531aa500fe01c8ace806f00dc0198f8c806f001401b8bdb007e0fbc621403f82d200fc0008005006e2f6c6cb869d092600cc659810300c22d5c2c685cd0baa05e42f78c5d070e32e201bc493000a040c2ee8061006e32e40358c430b1a17342ea85f10f92320c09e8c5c80d700fc019808502221a3c277403f80d632dc27e8001000a1e3c5ed80331966132401f84511976040c2ee80611eaa1fcc3fb87bf0fd611cc0f2859c80d70004002878f17b600dc65c8493020617740308111188601ac2b285f1190604f4a7b8c5c827b25d467a4111806632cc002806123fa2e247b7876f0fe24cac65e88f704f101ae0028cbb006632cc08185dd00c23d543fb8d550fd63bec2ce8c5d023e04542034037806632cc00281030bba13dc18580e50e7a1482019c00500c200cc65a8037197236b45ed806b196e06940198cb500d632dc27e8005006e32e46d68bdb02061774030823f1ab6310c64180e10a8a07747cf858d0baa1e12035c037197201ac5c4845b09aa00146d68bdb00aa01847b7876f0eea1e743f581110aba123c90982c9054a0592088ccbb02061774030859880d7116c26a8d191a3644f49948141172e484a01bc033196a0014030800109ee01ac088880710061dcc2578cb7027a2f6c7b78b89006e00f40d08c431906080c1e7413d89ba1e3a088c033196a) (ReplayFast.packedGroup 6 0x1840118cb90bbe13e403695690ede1dd43f580910112022a048c7f10bbe32dc03085110a2a32d466086c52b3a191c397859c811332ec0118cb90bbe2e2427c8061000a309401a806d0ef2203429084c30ede1e746e18c4300b2000489a85a1207a022406d83371dae317408d848726ea44c49094089800a309410b821d0186320a011ccbb1712000428480230a7214240028c25006a01840008b570986136426b8bdb00da10443b781d903c2077c3f1879d190631746e191472492310c19b8427088622f47d78caf19620f8c360821308261d2466040238a3a32ec0028c25171200d403085dd0112130c26c84d50aea14bc5ed8cb30ac601b415c90e712ca1dc43ba8f430f7e1fac55484770b3e0da401140898bba32ec0028c25171200d4030806d0eea1fac044808ba11a32ca044c0051a3240f4044868b2086182c243408980021052039ccbf00e6005417540738bba0c340238085000a309403080010096346c039831305ce0d340458393084e097c64183dd09860222045c52f0113484c2438f23231901ce0238d1b00e60194025830d05be09fc6578311195a18cc3158c930c6618ac00084150d0101ce2ee8047000a309403080010a1e01cc16f8caf062232b433e8359196e036c035824d1962320c21483dd13b2130c36180fe80e7143c2ee830d010a0014612806100020c4c1738e7f0db2041ca6f824d084e130c1ee8c8280df01cc0378cbe80e732a418a8caf010a0c4c0238005000201cc36d852f01160bac8ad8b11009651542434073869a0c3420a839300ca523480a885680df0014612803b002a32a4660806f195e011c042808906260d34186800500022d5c03991390a6e0e4c32f8ce709c2110c0fe89be81170194909885681130014612803b002a32a4660806f195e02240238005184a00ec00a8ca9198201bc6578001227214dc20a8cb519ce130c65b94e31f960242044c04700e72d5c7b8406f862a0cfc3638c4a802b0014612803b00ae00545c482df195e01bc660833f0d8e312c15c830d0622063c6568633297650ec9a689b1137627144e18e19134901be00a8b89008e0b7c65780e31a360014612803b0002143c037877b0112022c1868311098632b407f85390cfa068c1ac85dd196e036c035824d01a101be023850f002a2e2416f8caf01c6346c03e800500022d5c3f8807300de18ac31482ab01ba14fc29c86d50906135423d811b0246048465b8c430e161ba402d8d5d196232d419e820f29c903760d880470a1e32bc0718005184a00ec00085dd01ba036c8a3821d043e320c22280d1188632c40ba8429038226e47e98aaa81bb17741ac835f195a32c41888991192e0954641406f80ae03742438ee709aa01ba06ec005203501ce3d480470a1e00545c482df195e038c68d828d000a309401d8b5700e60c3404480dd0daa019a039c005184a1ea43f880470a1e00545c482df195e038c68d828d00762d5c03984c309c2022c33180dd800a309401d8c5d021a01843bf8795026e1e043dc8047000214fc2ee8cf5190634e40cd8e05073a06d2039c06504fe143c68d805701fe092c349829f099a1224821845900df09ac65b4015808e0014612803b00c2000403480df08223dbc6f384c30ede1dc43ba830d0fe21ea46d487b91c2e32bc00a8c5d021a46cc09b855d075a09fc6de806f0a1e05c436c843d21aa07fc213824f0472320a037c62b000a3094086800111160c7c1a683e30d0237640ff81b4802b32bc1868057000a309403090e500de33044458ee9196a41f42278015237255d2037c0610002143c36c8353087a43548a384270bba08f4641404782560bb409580dd061a2e24039806f00ae00146128047021a31740858c43001604240808cb901ca00ec030800108223dbc26184c70ee632dc22d8c1905e609ec65e8cad09f2065c64180fd176e330465882130ce904ae0378101197232fc16f8caf0d960ae2037c005184a011c0858c43021a317410e8073020232e4042800119520bac095830d06260c54657834d0726109c65f8005184a01848ad819b1976320c2f282b907ba1b14263806e825732fc1758ca9000a3094023810b1886004c03981011972039401d806101121dfc3e08813052a0a5c095915b19760ae4335819b048e167a06ecb8900c2379a023c073000a309401d8061039e116c0238b8908223dbc26187711b5204e42ae8f4f05d5011e65c8073039e0404002804b008e415c15c807709b6406c773917b197e0b7c3658cae80ef116c8de8d2e808f32e40398cbb039e0014612803b00c20374261804702721e443cd87a9102e01dc65e80fb8bbe166203bc45b000a3094179918318ba168461591331906082c03b8cb0808f32e40728101039e01cc22d8cb509ee0374261855d01f632fc2e78005184a32ec2af8047197232d427b80731976073c22d80e5000a309401d80610002149c0d68807100a320c6f587951bf6126c7ec813719ce18e432080170a2a19f40ce86f7195a32c41cc834305f503ee2ae84c31976018400085dd0bca177c28f8c83197a10cc10d82f3066e03ec62e819b02a1037665c8cb509ee32ec0e780e5000a309401d8001011603743bf87831bd620342908f030bbe320c65e849b086632fc3658ce706a632ba0e7ccb901ca0014612803b00c232dc263808b0efe1e5409c807300c2))))) (q (q (q (ReplayFast.packedGroup 6 0x32e45c485dd0d9255a2048c3e30a26002c62e808917b632ec0028c2500c2000489b8cb30082158c0568c83012210ca059c0bf112d02b608681db23623b02048c005184a32ec0448bdb0a2644dc65985630082516c1f1800b18ba04340308001066e0c1c656809102721e447058f65015a0be4658826f04e60c347ad8ca9111648aa048c08917b600040ec809101460084a524091800a30940058c5d03b6320c0448bdb03b212dc048870721861d8c022804f05c9024618383ff202e0d4422687c305c9002e0448bdb0002033c65c800b197a144c2d7822101b60cdc04881d9246a074c00e8121014602847ef84c3061a3d6c1a88cc1195e13ec2754091819e32e465d808917b6002c65e85130b5e44dc6598005184a158c02082210002036c03080911886042c78a87910f36382c3f887ef205232d469784c308e2005c0568e7b03de320c2f29074815b0cdc1f1830705f632b2048c00b197a02245ed800511ee046c0f78f9d01122f6c0058cbd11ee07bc64185af1b42046c28991371966088400080db019e32e465d80450122130c26f80ad060e0b547ad8e20815b001461285630082113c2308471196a1fb44038f02812302245ed8cbb019e32e40058cbd11ee07bc64185e50b5e144c89b8cb3000a30942b18061294a44ac22780b31969002e0678cb901122f6c65d84a7000a309403085df01a202b407e81ef1906081c06e80ef04761edc3d987bb1bae204c4068dc31886087408d800b196613746d880910002037c06d400b81de177c030820704761eec40687b710261e543d984a7000a309400089611b62002c006809107ae031a07ec0ad01122f6c25380cf1972034465d8005184a3ed4071c4dd196615d42b189b6815b02245ed84a7019e32e40688cbb0bbe13e40028c2500c207647da84c309ba32cc0208563015a148440387ed102611dc0f2859e815b033c65c8cbb01122f6c0ec84a701a23ed426e8cb3000a309402084c30f86177c27c81b100c202b405580ef01e2320c65780fd064237f46218cad195209cc15385470b5103465c480eb0045033e0448bdb094e00045ab84d9019e32f406881d91f6a3a245c4802301d2039c6578c830d22110c696924881a303442d88b57000202245ed80cf197a136465d80e3287a08547da8dad19062e244168cb281c70344002903d16ae00040448bdb019e32f426c85091976129c6128dd901c63ed47448dad25c22e240118cb3023e03a42b189d3195e1a44829954321a9038e0688b57000202245ed80cf197a136465d84a703de4874641820701ba037c5c480e70045037e19b80451e9200bc18682ff04de3bb465682f72802053206ec5e1000a3094030844f08b611846598cb50ac602ca068cb57000202245ed80cf197a13642848cbb000a3094030888f226e34bc26081ef196632d42278c830ac622a2067c4d90b5e0884179802b0042185c0eb80a50d223f942f78e14811332ec0028c25010a00ec0448c8301c207840688047197a033c62e85af1a3232cc2b180dd188626e42ee916c81bb07f447b40cf8112320c0688cbd000a30940f08047197604341008115044a030c3ca8961027a32cc3da8d190f563f42061c7b702bd022665d8005184a01840448b8901be3dbc0618c5d03be20540bc8047023232ca061c0891712018465d80c3196a3dbc3ba87eb0ee21efc3b787f1094e037465e8005184a16bc0678d191966158c2288f110b36315423a40cf894e022406e8cbd0b5e2e2465d80c3196a144c06f8cb9008e076447b8d510202310a061c4a70112037465e821b000210cc2898b89000a11840618c5d0b5e033c02381d91a0e07440e988f7003a048418381ab15260492067c5f122d9030e2308005184a077c0d2408999760014612806100022d5c067846101fe32cc2b181371a3a022406180e31886040c62e81132365040e30882151d3e040c14e8307290d04de0678005184a2d5c02381d903be317410a80fd08c214446ae8103246a250c0e84103a0ae00a400e8121241903fe2308005184a2d5c0a1804b00ee011c82b901b09b6077c7738c5d1706182401481212405033e00280cf1966050c07f40cf996a32ec09b8c43000a30942b180cf020632fa09bccbb000a3094030800103363a8c0258cb3025715d4aaf4103996a11440028c250ac6017c114803b00fa0184000810b020632f410d812b1eaa3c440608ce702763cac6e6839b195a09cc1d7412b8ac61fdc3f585eb0b31040e6e18d57265503fe65a8cbb000a30940308cb9008e03940ec81df18ba03f46218101020632f42ef80fe820716bc2898d5082030014612806116ae177407f8cbd0b5e17cc91a802b1de2529207fc10b09ee08442dd84570206200c40785272512167207ec8f71a92408c69e40e3833632ec0028c2500c20004751857b009615ccaaf8cb281a3129c06e8005184a00ec65d806100022d5c070820703c217847a580470476130c0a187b7196637ac99580891969030e0028c2519762d5c000808909aa32cc2b184d70986144482b808500c2030c65e80d10a7e177469691ad190503765c480df004503460028c25197632cc2b1901b09e21cdc8d39513013a2b9a061c5a1000a3094030857f0b5e310c62e82091ac9022628880890a75022e0008b5709b21444a9680898eee14e2011ccbb196e00146128b89006a) (ReplayFast.packedGroup 6 0x1514044405b997a017c65a805b0ea1028e65e8229000a03bc07080ed19722f6c6578171044a47fa048ccbd0026330428d80691962081465d800b196e020c0028c2500021e1c3c688290efa1f7c3d9803b17b6011404881d903b6028462e830d0442036c1a98ddb195d0246102800b196e020c41487b300c23c740888f2d0bba32bc5d28cb8807708140028c2500c2078403b8fbf022208e41868caf084e041a009c0691962081465d8cbd0452002c65b8083000a3094030869f0696004c659809117b600ec07081e100ee01645c48d1b035215fc65a805f08aa37b47e782d90f660444657405980b2028a048c06919620d2c1028cbb001632dc0418005184a02445c48059006a039c051cd99159d02460098cb300d232c41a58cbb197a08a4002800116ae024465a805f014632e42868df309c6102c2f78538814708140058cb70106018400080ef0bca220478e880d03b2054c73e40918afe47fa009ccbb000a30942368563002615d446d408b89923cf2009c00b196e020c65d8069196208141a5803f17120014612856308da004c07780e101da32e45ed8caf008a0ca465f82df195218d42ba955c8027002c65b8083040a0d2c01f8b8908a600146128563008201846f887871f9e1e543f68dfb0f6611c426184c917b601147da8f4903b20c340888f15195e004c860876b195900fe02c80e71b3200fa034ccbd000201a47ad8cc080d332f4113800100d214348498f5f195e002c34f8cbf0d8e43fc15c4015802a32fa034ccbb197a002c65b8005184a01840008cb900ee03bc2f28bdb1eb633040348b89006a00cc567956919661dbc3bc86c900a2382c4068caf02a602948608275061a32b465482730ed501a60058cb7197a32e40778cbb0bca022c65a845500d200047ad8cc101220b6465f94e30d8a37ac4038e10812301dc5ed8cbd197203bc65d85e5011632d402f804500023d6c660800b196e020c65784af0459022e0008f5b1982089c0058cb70a2e036c19b8351195e3c1c364880b07aa208465986ad08b23d32044c07b03aa32d203bc005184a0784023403180021b2c3628caf06923302011c0d519722e2407580590002058c658820f05da032473f95b51959005e03d8bda801700140448bdb00460114018800b1966137403b400b8116076401884610a22002c62e8017197a08340028c25021a02245ed8cbb00c2158c78a87910f361ea440b81b70b42130426c80fb1971022e0448bdb0046011400b8cbd0016317465d8005184a018400080a309b2137465c8cb30bbe158c2cc85df09f2011400080a309860014612810d00c2204440788131b521e744038f151b8614840ed8c4301e2320c7b98cae806302245ed8023008a32ec0028c25000232d401880a30986136426e8cb9016632ca018c017197a32ec65a8005184a002c62e810d01122f6c03081d900e206846594023802e32f40058c5d01122f6c65d84a700022d5c5c4802301a203a465c8caf0a1213640458275196a00c40ec80cd1ee254a2018c005184a01846d6811f1966158c12c932a802f02440448bdb000a309465d84dd1966158c02084d909be130c018800b18ba043403080171952029c78a879b0fde32fc3108476814f00146128ca9197632cc2b18575197e18d43108a9f0366150458f4017812202245ed8017013e001461284d91972002c62e800116ae37f47938caf197e1b2c05381db190610cc2f98d37173e0ae2053c08917b6024400b809f000a30940718cba802f00146128cbb01122f6c04884dd1966158c02084d9197215d4261800b18ba04340308001014e02840ec8f15017e1e443cc879b0f2e320c70587a90fbe1fbc3ba843308ee11c4a8e83370c36005c5c480ad05be18cc6578cad197e03c417a86cb085a0dca056c00501122f6c04884dd0aea32cc0008c250016317408684c309b232e405380a103b2018465d8f150082158c3cd87ef08ee32a43108cbe814f00146128cbb0ac601040308045009e2e24654951d0ee21efc6d4889708ee486465a8293126a15fc0d540918a260014612800b18ba04340448bdb197601840008091196602b405380a51e9207640108b891e2a20542608791015e168479a40ad800a30940488cb30082144c0058c5d021a01fc0448bdb00c2000418680ad0042011402784c1171232a42d0805912b2320c219833705fe32b413982f70fa61dcc3b3951d08a232e40458cb4815b02446598031000a30940058c5d021a02245ed8cbb00c2000405181d91e2a02b43c840bf800a309465d800b18ba04340308f150f2a080440f8cb90186089408a40ad83b23174002800116ae07dc033843305fe32b47b28cb108761072048c08903422f6a018c00b01122f6c65d8005184a000404885ab006202b42b18cb309ba373c02880be806302442d5800b01122f6c0028c25000200c40208cb309ba373c05fd0ef1f4102b61f18005184a002c62e810d01122f6c0308001015a320c05f87ad0ee61e54060813919660764a9840c18436000421980910a260014612800b18ba04340448bdb1976018478a81d901822e24a8e8cb909b2232c2f88f6706fe14f2060c0450f863ed417e84b521860ff205fc21b000210cc04885a107c60014612800b18ba04340448bdb00c206ec0dc80c10412082c0ec8c4319623d6c1a88417198232bc4658d4904d2)) (q (ReplayFast.packedGroup 6 0x32dc65a84fd00662e2201fc015196a004c641800b196e00146128061007e17742f88cbb197a01140cd8b8903222f6c6208dad0fee32cc3f5908c808b004c6418217001632dc0028c2500c205f4a2c901b1f3e047462e83bd0b460d6a01fc013190600540058cb7196a11540028c2500c2000469e8b89006a32ec0c88bdb188220d46d687f70f7e32cc3f588970ac6130c2cd92e100f100ce0098c83001632dc0028c2500c200d4075803300da32cc3bc880d0a42130c2638d6b17b500ee0f78bda802b00540058cb7196a115427e8233001632dc65a8c43002a00ec22a84fd093a0014612810b00c200048df9521197a32c47ad81948077002c65b845509fa468a00acc43002a32e42618013190600042c685f1283500562618005184a042c0058cb7196a115402f80131906020c0308001098e13145ed8cb300a235ac6e78d6303b23174104801501e232bc1908327195a32a46ac82731e5500561048005184a042c65a80131906002c65b80150f3e375c3d582ad036e0cdc2d18cbd04363f3428d8cc1067e0d146578321195900561048005184a01848e0401380c200040098207002a32e403b80ef0bc62f6c01d8cb3007e130c73e81d904761edc02d8013040e005465c85e300c203bc03b8bdb007632cc000803f098639f40ec823b0f6e375c02880a50b7a08a40058cb7000a309422c803d09163fe40fb81691b42046c86190d30a9e0c0201fc015002632e42f185bd04521bcc00980151972178c077800b196e13fc1038083000a3094030803f1be21e1c78e8dfb03b2076c62e805b002a00ec6598cb901de002c65b801309fe081c0418005184a018422c8045109e310a022c001002a01dc5ed803b19660144050830d02364a1c7d7802f22520f8c1f9826f1c7232b201fc01500ee2f6c01d8cb300a2004c65c85e301de002c65b84ff040e0014030800116ae0cdc01f8c43009a016c02c8cc1067e0d146578cad008a476436181d90a4a4f2c11d405b996a002c65b84551bd600547ec8cb880b3116469185190e4e193406d857b0ed21c2c0bd8f53218609f41d5404d802a01dc5ed803b196601440098cb90bc603bc10385bd001632dc0028c2500c200043db88070476090469f81d903b60d940508c5d195e0c84193811b250e0dbc8a285b2807f005403b8bdb007632cc0098cb90bc603bc1038061007e32bc0268dd70f6e08ec12081d923b20d0c215404d800a470c6124045866e005403b8bdb007632cc028800116ae0d2c1a28cb1195a430419084e708720e4a01fc005184a004c00a8cb90bc603bc0058cb709fe00fc292818d100d00fe0028c250216004c00a8cb90bc603bc103806106ca09043db8dd7237d00ee00a807717b6004c65c85e3001632dc27f820700c213140198b8908da03bc29088090f7208ec0ec8eb6806f142c01b91c51e5100de272840b208d005601b800b196e00546598453002613fc1038083000a309465d8563007e2e240228c5d007608742ba8013197617842de82290016018400088a915be32d439f85fb15ce1d6447d8130808b04340ed85a312c246bc6154037802a00dc6598229000a30940308cbb035e04aa01bc0451886004c2de800b000a3094026810d18ba087401b8fb11b4101360228c43000201646568343068a013202cc045188601646578337002a32cc0098005184a018402d8cc1069632c41118839196a01a40388cba80d3001461281d903c254dc5ed405b801632dc00984ff000a30940b88ba5043a177462e81db0ca90166000833d067e01366588ec91981011605e800b196e00546598453000a3094020801309fe081c04180610216470c795879f0ffe01345c4816b17b60114657833900b232b4173832303461f0a022c045001632dc16f8ca904e632b486084c3095501660058cb700020cf419c833f196232b4660806b0a1e177429f404d9aaa1dd40b2403780020cdc06d850f19820d2c1a286011961005665d80370026081c1148005184a01840008b570bc201645c4804b1a3606a400a823b01c203b45ed8caf1b5a138c22e8df3070a1ac402d853702363c3a00ac0370026081c0058cb7000a30943da87ab009a1ed43be801500022d5c2718005184a004c10380370bc201645c48df30d62012c22e82291a3606a408d805b85ce05c419490c11c4100561148005184a004c10380370bc201645c48d1b03522f6c7df805b03ea087400a8005184a3efc01b8ca900de46ec0b88cae80b701cc4dd4059806a2b3c7048ec4806f001461281d903c236b45ed4013801632dc0028c25197a32ec00984fd196a00dc5c48035159e1dbc3ce857f02d100de1148cbd001632dc00984fd196a13d465c8005006e32cc2bf803b800a309465d85630452002c65b8061188606a4085807b01162f6a01bc1d51a35004e0098cc100d232c41028cbb197a002c65b8083000a3094000805b171200d40738acf00b21dc43ba833d06861df43dc8caf1b9a00ec01b822117b6179462e83211972076c40a8df31965016e0098cc100d232c465d8cbd0452002c65b8005184a0004051805b01220cf41a18caf1b9a0b7c1108225195231740d4810d03b6022468d8cbf19661884229896108ea1fbc3cd4089800a309465e8013198200040348cb10146016c04883431b9a088462e81db044a310c65d822900c232e403b85e517b6) (q (ReplayFast.packedGroup 6 0x1ac3a7404f874a016a022c05b00162a5c022804f155d01ae02d902100d22bda027c38923b63b8c027806b0dfa1c1c861830f1fca12dc35b854901f21ac46ec406b87663f7a022c05b0d2e002c54b84270b820c14035806d07a2405c4e780cb01b21adc1bc804502e63bb48ed804f0e0a1bfc30b909b02b6046ca39406d80b6002c54b8a5f074228a4ab1904080d7016c2138061a3c6017e18286fd28f20f42005c43514be002c0308aae80172c1c035805f001625ac207871f073238bc92c400b80b62c1c8a985bd24722bdc005842280d72c1c4de806114aa2aba030d06900bf0f8c141405b94be016c5578131160a1d5c02f85bd00d601b402d8aaf00d601844de805f0b7a01245148b07209e47ec54b81b1081e3872036c4230b2a2bda030c05b155e01240308a2880d7016c557804914522b840988b0524524e844b5405f80be016c5578049145226f4030c131160a43dc759405f80be2bdc02d8aaf02622c14030840107b6404a030cd83160d017e02d8aaf02622c143ab870d05723bc427485e700be0a14570405f8b263aca02dc05f15ee2c1c52f805b00ca01844de915300d316f47fb842280c328a458381d922a643cc2118127207a481202fc13121622c1202dca97160e101415c8a5f0e3e0e7c02d8af7085610b43a6874f06d60d9411b86a50796377c790405ba1620a0a02cc3972526454c8208d710a0e081c8b440518c160c3c898835d1e7d01361c08bad0556525201ac68d0c2200d4391870d1116197428082af1a1d012e972812925c5011e71f83e92066170c13b8b80808b0de41c7404380aa4dea009c0130501010686e8332807f019449d403da08224ea01dd4d3264900e60328a2e806b517431740338832112a011c0230aa63912011c02308f2153423f82be8047060c0118759081a1d6c3a9874100ca12e46df8033006a0c2401c83070f86014498591d90ab63f8c0e6924b07ea034ca0a8a8a80731a5425c80330b6e13b41838e60806f50e43309312806b008c34a84b900663eec2db83090daa024c2984023804600ce34a84b9147a19c4342815b03961adc2988e61182900c60318a00804712e434a87470d2a1bec76e85b3004613b429585331cfe373437040238df616cc76e80230a5614cc73f8dcd0d2a1b82011c6fb27e6060c34a8e631cb5005e35e81a6802b0aac14040138c160c3c15182b71e7e12fc017400b8e6e154c39292ff1f61001604f84a11f8100060118cb3002e00540098c83001632dc0028c2500c2000465d85750ac625940d585830062130c2648bdb006613147948cb88067130c344825515ce0b4c03c403180c200140118575184a32cc65d856312ca005c0d581772962002c65b8031197a13fc2298b89006a004c64184710fd21fbc3fe8779095220047b785a118ba47445ed4031804632cc00b8015000a3094030857f0aee06ac65d85732abd008e00a800116ae008c65c8031188600cc5ed8005184a042c00b8b8900c23dbc3b7879d02de54841088cb1197a3d7c176403389c6014401b4031802a34942858005184a005c5c480350026320c0058cb70106018400082170afe3a9c65e833709fe00c46588213033e05c465780e91c9100c600a850b002e004c0b18c82804732fc0028c25002e2e2401a80150026320c0058cb700c213d4075806d0ef220340118c43042e15fc01c8cbd0bbe32ea011c061002e2e240028c25006a03ac036876f0f3a1dcc28e80150026320c00091c11df6084462e8cbd0a2e008c8a34017802a002c65b8005002e32e401884590066406c01e4033802a00c422c8017000a00cc80d80428067005401884590026320c02580170016001401d8cbd289215dc019903d09123b9c2dc86991d5a44b4276403b806232ec0098c830002012c751819b188601940058cb7002e32e427a8005184a01842ef8dc3144e0a9c3d3901b0b46203440b8adf18ba14842ce813301ca00ec9804033802a004c641821b273900c665d80171972002c65b8005184a32cc0208453098a158c23887e90ffa377200bc0150026320c0028b57002e34940258d1b08b21c9c0cd901b09123b9c2708b3d0cba4cc490194a304361aec69c4017802e00146128cbb1966158c00a850b000251bc032857515ce37040f29204802f00146128cbb1966158c0058cb708a6010400a80131906018400081d9002e066c12a8c431e52042c26181390f361fbc2384017800a15d46128cbb1966158c0308964802b004c641800b196e00146128061196a13f400a803303b2005c018819b1a3632cc65d8f550fe636a478a81091d7500c65c48005184a00d40058cb7196a01847454017996a002c65b8005184a018465c8c410ff61de400b8b89006a2cd200bc0330026320c018825503b2011c00b40318066004c64181d9008e2f6c65c8015006203ac6fc8b888063002c65b8cb518821fec3bc80330026320c0ec804717b607bc65c8015000a3094030800128622e243b68dc50062130c0528381011d00c60098c83002a002c65b8cb5188200cc0ec804717b637ac40387f30ffe07bc62e8cb9042e13f46658523197a00c465f4033802a32d40098c83001632dc0028c2500c200fc65c80331a7a2e2401a80eb215900ce01f8cb90026320c00a8217196a002c65b800116ae1774019819b03162f6c07284c72a4900ce01f8cb90016) (ReplayFast.packedGroup 6 0x2748078ada80d300dc30d813102ce27dc62a85c115c5018e10c8ba108c900de04e813f00c600dc30d8c5500d201bc6bf898b1a26165c53c873280df00dc12481ea80d3315401b80631676092459f866b29e201c2031c1e5006e152c032803700c60b6c8024063a78e00de03180690e4e019403482e903ca528415e8037261e4aba01bc729006e19449b5943880c7018c04e866b29e201941974069813a01bc62a806500d234049768a6c80df0274149806500d3289c0348667147501a620f812e80c7019451682931a024bb4537405ba1862132029c2e90015013e0f3885080631c440048f8d203636bc018869b06aa11f4a1d860b009e3cfc08b814124e20f041b68930809f1a6c2a781c9005d00c638887770086018c81d8daf20363e342a5871100621c9c30889af009e502488e8529075500c67c6804300621354004903b2036415c04685d50f923e84141403180861a7480d80090062026402985d30baa036c77c8b770dfe347c032806e80a7010c7c684e30d3a406c2a585f9011a06242c48d450e4e09b2018c0430d3a1c4427685ef00861a742768daf1f1a152c69392170d3a1c0434383030061010e80d8f8d264a4c9c22f830f050501065328ab522a62c4a00dc26514c9002680d803b0a9600241778d7f0e22051402080430d22019c380805300d211040fc801b05360c8c85c8686803700246bf803b0a960bbc020856f00860514380805300363ee416b80a10835006e02187111afe002401d81590a960bbc020856f028a1c04029872700b6534c00d82d680d300ec0218283008635fc004803b0a960bbc02082e100a5016e2a587110e4e26bc02783aa80a71e9420e803f171a337c01e8147032636cc64a40438086152c2b78145007600241778d7f00b63ee4029854b0ade35fc0a2806308fa11649fa87030e4e10dc03b858d0ba6024a02dc05308b24fd438181988087152c2b7800905de051401d802705061c0404880528083356c75180f303f100ee7c68d7f2036152c3928b7b08b205146c0800905de1c4401780531a1643747e0803b00d215c2004cd7f0a961c44a2c901b02ae05140f880090e4a3e342c58459011e00bc685874300810026021901b03e21c44033805b0ebe002421f8ee3249e0a0a02dd01b028a055c3808691008605640f68d7f28b21c447c687d100b60c1418183ab005e01ec03a93bb1261016e6bf9459203607b43e883bf028a055c380869103e2152c75786871c42518c85c85871db249b42ea80868013406c0a281570e021c440338691008607c46bf94590a961d7c0518eaf0d0e0ccc710837722da00243938d4d00b5028e388806700861d7c80d81ed1c4e4942021c3852036056434b81f1028a0cc405187531afe010c182828281471c4403340a199fa4aea049c00b057204c4589864f23ce0f34062404f9a9a1864027409188b60c3a047cc2d17760a12045ce43066900b601680898d221864181807880a700bc86194ee8087009c0ae80530085021e2e6894e80f7127c01789d1095a11e47d640798d0639b434340779ec20fe2037c06f095a058425294490a963112037c06f02c101ce33282b880e30194513406f8a962dea036c7530d2e491a026c065143900fe03283e0807b252c032803f0016484c146803c807f01bc026895b007e0ba44b8403f809a256c01f864b05710136032893b00da01344b8842712e600fc15c828d00ca24ec1498933160625540b6869f26de252a026c0710e52186c01f82b90cce252c141896d0b82019449992ed127500fe01f804d12e201cc005866b00e101ce909828d00d901c620f8972809b252c03883db1af225b403989330d2201341c082cd001501ce0388d7912da012449d93af065a002a038c95b129625cc038919712d901c64ad80651276252c4b9832d00164bb44998e2b06c201c496f91da80e318dc4ad80651276252c4b984091c560e5c4ab9041158220c41e4406f80ca24ec499829300db41044a54059881238ac216836b00b101ae348858480d31824a6e405b8e4e0cea027c691054101161468230806b002c01a82b9008a013c52795072425013e4d286932426182c6e0828d055611b44f4804b14ae008c9a38a5b24fe2962022d05b004d00d6005804f006a011452b860d04c6496c014801d13d241845298369194610aa022c00b006a0114909868d05620a7ca4990d2808b002c02784c32426182c6e0828d05620ebc2448395058d00d60278035242626940228a570d860a341558e7524ba0ed44f48a59024e04b418e80870722252c365853707be2fca027c03514ca484c14f82b10d863754146870f0c160ebc1ca9202806b299c01a841f14c900d6834925b13d2294c1b48a67270210ac35087a5006a298430a82cb053e0e9c5b6403593d24e0434f86a1006a2982022c9a5008a2964816925f12b90116099925d24820a342368e708017016c0278ae100162abc024875b1452297c1cb83b1274248144b5838d04a5002e52f806b00d2076400585dd160e102438f804513fa013c57088e711d64434215874d040e0d8c1b3850700ca311c78e4069809e2b844de92670869002e583840900162a5c57b806b00d235f44de406ba2a62c1a027c06b137a2c1c0278aaf14be102438f805b085a35f411483e715ed01ae583804f155e297c204871f0e22002c54b805b0d16)))) (q (q (ReplayFast.packedGroup 6 0x46447a3862280af00ac041807d002200bc0408be729122fdc0238c0900061d2402b402d800600bc0158011008e1a4403e808301022f9c5e480d703ae048c843870d005a19ec93c402d979236846a286808023011c01780030022036406b8515084200b425980888023011c0178003005600446da80671f82443c1ba81bd00c5019e0448db480c712dc1544057922e0156051890e80231c9401780030cfa1c340089001005a421c8f58e4a805b011c017802b00fe01f45e68bd1178e1d24012c8d91182100c4564011808e00bc33e802b00fe01f4776805523ca52240168bcd17a207ec5e38749004a0042016d1e51dda00bc001802b042a1bac016801080ab011c01780030e1a34bc2348089005e00ac03f807d06f61e945e340478056011c110821b03f1011e001802f00561554392870d1792421c2d6870b0bb601f4041851b0a2e18446068c0111de18f4605402f805600bc1828eef069e36d2017cee3060a36d40df837480070fdc01d8002802323048f4889280070194001802b0022070434e9543010601f404084b9223209c42768be706b2159c6798dcb0961004625c8bc8800f001c46a4003aa8600ac03f807d010202d40178003178652245e380071fba030a003c921080a22ea001c083002200ac03e81c101022f9c8008bf700062f547cd800700c500be03f80810043011c48b4003aa8602d42148229038a00ec0158003002345b403140038aa607f4041807d0b662fc45f582e316ca020c03e8bd501022f9c17f8d9b06061a440018011005e00940a48383185100460108617204a0eda001c011000602ec041807d00aa1c04017814f08b218dc600849d0ff61de45678c06800f16bc03e8083010200ac5f382ff1b360c0c121870d00ce1a440e281c12a8607640018c3b000e0f645cc9397297e30145b2806b17fe015c380802f029e116431b909f180101ae055800d010601f43c98c0680c7154c39281c5038200ecaa1802b0e1a076403e8fb1097e018c5d180a700d60bfc88a8dab1a1655d4046800680c73ec425f82430aa600ac348870d00ce071401d80cb0116027c18180a51f360e0c03140a585520f6204fc33306620294279408b8b6612fc34895430e1a2e640a4846501160c0c7768d31013e0cca053c691010601f404086bd014e2f9c33d8652814f1a4425e867d1a620cc2052d09907720aca04fc7231a1502667e98906812b029448b402baa8600aa016c0a5013100ae04f807f010202bc05e802d0056029402388d0805b029c48b402b805602bc04a809b0182027c47c809501360764055800300fe020480b86910c6200b48a883050e0e0ea41d080b1122238841fd8c631dde228c1288a2708de0d7c7c38c5721e626e461940c180fe020480b86910c620c1438383a92092388463283fb04a23d6c62b85e318d102f603f8083122624842d3890a815f00ac05780bd0572027c03f808107ee02d406080c518ca31d4191832106ae4d8c10c40c580fe020428f8901206622d2060c09f0182147c061c901080a22d2060c07f0106020463b8c65064219f46368c7d017f1b1c63d40bda0923ac205ac07f010222bc7168065110502ce7ee88c8815f0fdc056c9170133234403f8081008f40cc54a402b81321d0c01580470382071404a809b0e021a0434383031b9a1192053cfdd120101e603f80812065011e1868079014a011a050c07f01020282052c07f0102028c467890f206622e2051c07f010602042d385a907da2302023c0ab016a02dc05c807f11a2245c4848047152901e6015809b03861c04187402b805645b404d842f22da027c03c916d01133684697870d0e4a46442c7846901ae47aa03cc09f005a026c0e18d77005d00ae04c87530e8600ac04a809b013e0fdc0df81c3060a476c00b802d0e020f4a015c099013601e40158617097e12ec233846103ae0224190867d24f6028c25f8da108c2119c1be408981aa1d4c3a1870d1c4245ac39184311e7501e604c916d0ea61d0c0f7809b013e0294a5c808908ca00bc6978da100f234248cc4089812a027c0448eed038212f435e8d30814b07bc04d870d06060c8433f802f1a120484385872301471cd493e40a191aa248481988ba81331c34033408d8156003403e808116c62fa43c98be280f72f045e8863f179d01be38f94168087010c9fe8075075a237c0378d29008501be3a28711120a01bc43280430eba01fc03e8fed21d62242037c04300fe020403d808d00ca2244a0186f900de024e77780918d2208aa046c8790086128c48d806511224bb4455407b80861b441c0887900861b441b0807d01020c6203bd1e900e9010e03b804300f6021e4869009124501ee03287570e1a237c3a34077a0d22452021d069008501a603e863f0c8a300c33e8be4808701940218865122a01a499b88ff11be01dc7ee891e80ef071c03f808300fa02043ad8fff25d21bf45a98b5516a2144c03b867d01ee03e48f8406980ca01a44484043808601d60328890808701fc03e807510f23fb448281e900863e5a03ad2c3120a2454041807d1ba2247c7ed88ff00fe02040c1806f9c5a22fa034d1e9117d010e236808300fa0204826891b25c611fc47f40378c361ca404e8069008600dc03481e50c3604c45028249259627fa034c069006e186c62a89fb02622be42e0816680d301a42c886ed00d2) (ReplayFast.packedGroup 6 0x4403f807d000e20f4117802a800f305c003400380fa02047f78007000600a4010865b1225000e014801f0006079c424400380520194001802d009e289a016c01f045e01fc03e802b825a078a014d0b1000d0096001804300fe01f442a802911050046012802d002200ac0178adf006301fc03e91cd03d100be8038908805b531c003402b804a000c43080070eaa0044001885f00fe020c7e9808f10b90096008800300fe020c01288670b4e217a012c043004a079c46c402583ce0044021807f0106169c46740118022009400e40299fda2332012c0250022010c46c81e7122e0eb400388df20a50096008800310cd007603288928023001c38680030086009401588d50022060c25c85531d62404423581210b7a00a400e920d19f223ba008c025008600ac46a80b3002100ae0218003004a215434880070e1a01fc03e87531fc23bc446688c92072234c91782b51fda220a012c0110043079c00fc00310b1004634880070e1a010c008905111a100463488007000600440c1801320a623e4488886100fe020c03e84d103d211b42378127206a2b7a008c691000e000c03c8853152a1d54875887f00fe01f47f688b703d2049c81e40078022000c432807f00fa07a4093903d000d0046001886500fe01f448681e9024e401c80d8904800f24147f680748007000c0088879000e010c46b807d01023fbc48f943b1236413403a4011803e010c1fb80030022243200fc003117e000c03b4011800e000c021807f01063f4c0188904800f000c455800300ea000c48a800710f2000c8f488bf00860fdc043400780064104976828d2426246a001c0432162009400f8011000e1c3401580030e4a0f7c8038adf0a963e3480d8eeb16f6051422c805a8007000c008801f00ca0094015807f0106008446f87531fc2402404c402b9212228448783df2756211a012c01f00220094450890f1a823b4c477919712150096008800300fa0204769802110e63fbc489402180fa0204804887b1fde248200fc065000e000c99b801111be412c00f891710e6244c9ed88a2803f237c825801f10de3f7443b401f91be412c041807d01023fbc49088a711fa102438f874f24464432008c00711a2004446793371192019446f904b1fba2352008c8d100fe020c2d388d8800f001c001808300fa020420e80b5004221b44608895081233345fb905b11760da466b834d11e9001e03f801f000e22bc70f8898800f019400f80070b7a004443f806f10f9004600385bd003e47a48a98894800f020400380110056009420e8cd0805702040038011005622bc20e889508123342015c0810022001c03c841d1132103c6684021804201fc04083ea8043008400f4011803e0084008802b000e07bc040841d1916020466785e1015900ae003801f00fa0204010841d17c100860108409081e22ba010c899080a225200fc8c100fe020401283ea800f000c33e8d0f0cfe001c9fc88ef20ae330a003c67f000619f46878011003e001c82d8021015a0704050802b11de1a8402a402b8e461972010d1eb0cfe19f438680210dce421c93c4021a3d619fc38687190e4a3e2a003c6770cfa4bac010801f0cfe000c008870d000e517c2a8828723d649e2003c003015a4a9403e802b0bbe2fbc5fd86c9000d00ae03e8bed17f21d2400388d906d221ea010c01f0cfe19dc001867d002207bc01092eb015a2684017802b07be07bc0f8944b03523d243738da0805707bc0f8802b0bbe3084646802d030a51644a9402b993e00ac66c402f8cee19fc33e92eb134217842f18cd9083a4b04677402d907a21041b4884a803f19fc33b80030cfa0044056801f03de008497589a1005a178c2f08cf6805b1564050401f815a19f403e801f181e177c608401f802201f400180ad003e142433f867d005a14fc29b8e0f01961b9c950402d80fa1cdc477905700d2304a00fc67d1a1e2f7c0f780211912178c6624011802219f4008800300fe01f433b867f003e2f3463f802118f24bac4d08c6f00571b2405040218cfe412401687532a1e45da00fc0110cee000c687807f00fa0084015945f069a041400f83930e6e23bc03d802d89b2411a015c02b0bd24122015c00f017602e403f807d17822f445e78bc51e8218fc7a84021802219fc33b800300fe01f40108bcb18fa4bac05089a1017e31b2010c0110cfe19dc001802b015a008436f80a080571d4c05680a10043147c010903111b223242df86e7119d0086437887b0dce16fc438401180fe02046da8c69004200ac6328c670bbe0042015d04909b214243458187059e1a0a010c07f010231a46da80030a2a19e40108753209231943a987431b6a01fc04080ad1342178c62f8c5701ea06745c58c610d96001a010c70d0cb1004601088d0800700b40158011179201f4041808117ce00bc0018bf7285a314a001c083002201f4015803b181a000c017804718121d2404a403b807600b4001802f005600445e48da1008e020c03e8c0916b62fdc39280570b1e155c0eb948727362f5460285e30159015e041807d179236845de808117ce015caa18b8e80af02ac05d808300fa18dc32b908917b900ee0168083002201f40158003005e2f246d0804701022f9c92d869d263613b47d6948917ee015c60683590ace1c8c31b808300fa2ef438680ab017600ec8448bdd0cae)) (q (ReplayFast.packedGroup 6 0x3e0088a5d007a004c52c9243001d004e52e803d002600244d28065000e284c09680450769004e00e82b914ba27a41b48027002300146e58002801f01945094005800229840028ab1161a019400c8a2a80030004533800100ca28c41cb8005156e1c84008800b001e004c15c9281221243cc23685610a86049c2b98ae880270194518800720820a3458192db1539004692d800e80030004002801d0572019450e91971425000600e801300e60ae4350871d001e0c348358c1f0e9a1d2c148821302aa1b3c02e8347002a00440008da50581004e007925b0015003e001800f00264d3415c80170e3a1a84948861b00ca009200bc0130c36019400f8a308027002c00d80230016004c00d800f13d21c7430191d5252643cc204901f085a38ac08786ab0d52060400b40138016006c00e8012804f4de401e401da0b6000a00dc00f00ca28c44f2801b057201cc0a5401b80ca28c4213800700061d4c3598a131b1e1a7c98e86e0801f001400740158d421c743a686cd0e96084c0aa86cf068e0072009c0730151003e4f8800f001601940098a1c801f013430d801e800f006c0328007002a2874348800f13c9005600a868d00150056348801500474f045024015802a006e34582b8802b001c1d68691002a00044f485c9216e33ec1d7840105e21e9200ac691000e1262009d2ed14a5003657483a31f85001e00183db0e8634ec0014005a0d2000e00180050262001400580030d160ba41418037005a3d8c38886f900be027424380071fe611bc00695090a5a14d4a8b8edf051100360f2803705d211bca8482552a71001e04e93a2800b019430d8005004a0034003832d004e50ec4f28a271462265c00a823524b2286a006c0650c3600140128027287600341968003247a3412006c61b004a182c909828d001a45849a3846d065a28744cb849114410036a1d861b004a109c1968a270d6635f44cb4005800e0ae40028065001a484c14684272082003e35990b6801b186c0124007800a000c30d8065004a1c6c3988dc1000e11fc006832d0c4a2872006c32d2479001e30d80250e36484c1468dc108da1a34398860b000e0cb4510804b132d001e30d8025000e128c1968a1c800f0cb432840058c360194012860b24a60cb44f240038072000c0028ab505722c4c5328001a32e0002002c00513860124517800715ce04cc024801a800f012451793d714c90016003800b000a2a6c00182b9009228bc532861f060a0eec34893ff051a00348358b0a800f01240078a2e800b01245178005000e003e1968a64800f004c5014005809228bc1cc8003000e0e041d88e05024e0a34002919b1dfe2b648f3808501360c0c90984d308da3cdc46e4007800e128c1414007809228bc0038a0314ca128c976800a800f001c589840100060ae49318b0b0122184477740078da2096c3ae800f16d23a52001c039000e2994589871f00062bcc1cb802b1c362b9a003c0290046002c00386030b822c2a015c02b0eb61f34014402b94ca2c4c55a84090e3e000c5798e5100520184003402994ca008c0058a0300ca4672011ca650046000c579943b15fa2c4c38f85bf1ba61d2a011d43b15fa000c5798b130b7e010200ad307265e0a040288dc0802753b400540079536000c5798a65050650ec57e84cf1625000e01c8003140616841d6800703b2004c0058293005e0f8c01181c706e200a401580150a9a0bbc8694015801623cc57388dd090e189c37a8c5b0c0e1814086813503721ebc00a402f8006280c009800b0526474a009c027000f00bc4e140038072000c00380270505001e00189c315360e6487d8b1315ce29546e88ab480070b4434b830500062ad43ad83890c5a4b62001c2d10026002c21383f71386001c0018ae6805f29948799267024e40f4573402d8016408401b402b8fba0aea014c3a71f51009601a8a1280334a4c8a9850708120e5c215842d208235c407682070031004607884f9002100863a98697070a01b472f941c8003000402c401d8002524200cc00122d1005e00091c8802b000400c401180021e32007c419037e00cc0fb81f928f6431c1fd400d860a184400b80932809001e87d838b24b9000e2a69563274d00060018001001e496c43d4003800e00340009213051a003c00892930d3e3a3482080208003003c0008003000e003438d872f0cd223bc335801110ea069c978891c801f001c8188000801b00040088007001a229400a903110d500360008003224622b2000c89f0006001c2138729001a02ec05b871b1a0a1cbc00e84092526454c34f85bd001e18dc31f802526d60f1c6e09015111633f4000803f02fe05bc3d38823221a08a42f085c500e2168468c85f8801f001c0018d05001e003405d80b701721ab44158dd70f8e0b0c1e3809702dd0096001871b0e5e315431f936b00510076001801d11de315448e832d00ca222200ec9210022170443d801d25da0cb448e401180222304040800719fe01948f4887c802322cc03f80812066001e00880250006231c00382e9123100a6032888c804b000c3618131000f231c00182e900ca001c00fc32d0069001e4469213051a0aac00388688023231c983800300a6231a003c07d01020c6a001c06500060094018801e800700440018007004301944344007803e0044001800703ce21ca003c003003e) (q (ReplayFast.packedGroup 3 0x400389b114a600f487b804c800f000400280030e46001c0328a1d001a2aa4004800b222e45ec304828d1c0a12145474009800200345548065143a294c0048496801b00040328a1d14a6001400193a1001d00060328003001a0ae49a6800b000228c4533839700220ebc146802105b9004698d8002801b00045188a67072e0ebc0008005146200444e2800d0026002c53390a105b900360008a31000a2bfc00889c50026002c3618a67072e000c56d85370a3e0ebc16e80090ad600342438ce307be00f2009c001065a299a008ca67000643cc096800f9b9600f2000c011001e000400c80708023003c00893ab0079) (ReplayFast.packedGroup 0 0x12162000a000c003000a35e400280031b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36079 : (runProg 6 (evenMask 217) (s36079,get4 s36079 0) p36079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z707 7),(R (R Z5255 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z7016,Z1553,Z1553⟩,Z2507⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4262,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z849 65),(R Z5496 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z7407 u108 108),Z1756,Z1756⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4551 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,(R (R Z5693 u36 36) u100 100),Z1054,Z1054⟩,(R u7 Z1993 7),(R u121 Z2956 121)⟩,⟨⟨Z547,Z4883,Z547,Z547⟩,⟨(R u84 Z1219 84),(R Z6775 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2234 107),Z3376⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R (R Z5352 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1603 u127 127),Z7077,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2576⟩,⟨⟨(R Z294 u69 69),(R Z4339 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z895,Z5566,Z895,Z895⟩,⟨(R u107 Z1805 107),(R Z7481 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2830⟩,⟨⟨(R u65 Z430 65),(R Z4727 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1105,Z5768,Z1105,Z1105⟩,(R Z2052 u36 36),(R u57 Z3033 57)⟩,⟨⟨Z583,(R Z4951 u127 127),Z583,Z583⟩,⟨(R u121 Z1268 121),Z6887,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2295,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z783,Z5397,Z783,Z783⟩,⟨Z1651,(R Z7211 u108 108),Z1651,Z1651⟩,Z2621⟩,⟨⟨(R u7 Z315 7),(R Z4419 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z938 u20 20),Z5636,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u69 69),(R Z7596 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2876 u127 127)⟩,⟨⟨Z470,Z4794,Z470,Z470⟩,⟨(R u7 Z1141 7),(R Z5852 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2082 u100 100),(R u126 Z3200 126)⟩,⟨⟨Z629,(R (R Z4999 u36 36) u100 100),Z629,Z629⟩,⟨(R Z1340 u94 94),Z6919,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2411,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z804,(R (R (R Z5449 u36 36) u91 91) u100 100),Z804,Z804⟩,⟨(R u65 Z1698 65),Z7334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z336 7),(R (R Z4482 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1010 84),(R (R Z5666 u36 36) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1962,(R (R Z7739 u28 28) u116 116),Z1962,Z1962⟩,(R Z2926 u116 116)⟩,⟨⟨Z489,(R Z4837 u127 127),Z489,Z489⟩,⟨Z1182,Z6716,Z1182,Z1182⟩,Z2145,Z3317⟩,⟨⟨Z663,(R Z5055 u127 127),Z663,Z663⟩,⟨(R Z1443 u91 91),Z6973,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2461,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),Z5292,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,Z7024,Z1560,Z1560⟩,(R u121 Z2535 121)⟩,⟨⟨Z268,(R (R Z4267 u36 36) u100 100),Z268,Z268⟩,⟨(R u65 Z856 65),(R Z5501 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z7422,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨(R u117 Z1067 117),(R (R Z5699 u36 36) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2007 71),(R u121 Z2963 121)⟩,⟨⟨Z553,Z4896,Z553,Z553⟩,⟨Z1223,(R Z6808 u28 28),Z1223,Z1223⟩,(R (R u107 Z2238 107) u108 108),Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R (R Z5357 u36 36) u100 100),Z758,Z758⟩,⟨Z1614,(R Z7132 u28 28),Z1614,Z1614⟩,Z2596⟩,⟨⟨(R Z298 u69 69),(R Z4362 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z902 84),(R (R Z5588 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R Z7491 u28 28),Z1893,Z1893⟩,Z2842⟩,⟨⟨Z446,Z4745,Z446,Z446⟩,⟨Z1118,Z5781,Z1118,Z1118⟩,Z2058,Z3071⟩,⟨⟨(R Z595 u108 108),(R Z4961 u91 91),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1280 121),(R Z6891 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z788,Z5410,Z788,Z788⟩,⟨(R Z1655 u94 94),(R Z7248 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2632⟩,⟨⟨(R u71 Z320 71),Z4427,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z944 84),Z5644,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,Z7631,Z1931,Z1931⟩,Z2888⟩,⟨⟨Z477,(R Z4800 u91 91),Z477,Z477⟩,⟨(R u7 Z1148 7),Z5866,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2102 57),Z3231⟩,⟨⟨Z637,(R Z5011 u127 127),Z637,Z637⟩,⟨(R (R Z1363 u28 28) u155 155),Z6926,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2426 u43 43),Z3503⟩⟩,⟨⟨⟨Z141,Z4191,Z141,Z141⟩,⟨Z808,(R Z5458 u91 91),Z808,Z808⟩,⟨(R u65 Z1704 65),Z7340,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2671⟩,⟨⟨(R u7 Z340 7),(R (R Z4490 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5671 u36 36) u100 100) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1971 u110 110),(R (R Z7761 u28 28) u116 116),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2930 u116 116)⟩,⟨⟨Z493,(R (R Z4842 u36 36) u100 100),Z493,Z493⟩,⟨Z1197,Z6731,Z1197,Z1197⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3322⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5210 u36 36) u91 91) u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6978 u108 108),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z5312 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1571,(R Z7033 u108 108),Z1571,Z1571⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨Z272,Z4307,Z272,Z272⟩,⟨Z873,Z5515,Z873,Z873⟩,⟨(R Z1764 u100 100),(R Z7442 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,(R (R (R Z5706 u36 36) u100 100) u127 127),Z1079,Z1079⟩,(R u71 Z2016 71),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z561,(R (R Z4925 u36 36) u100 100),Z561,Z561⟩,⟨Z1228,(R (R Z6844 u28 28) u108 108),Z1228,Z1228⟩,Z2254,Z3412⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z771,(R (R (R Z5362 u36 36) u100 100) u127 127),Z771,Z771⟩,⟨Z1637,(R Z7172 u116 116),Z1637,Z1637⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 Z305 7),(R (R Z4374 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z906 84),(R (R Z5593 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R Z7588 u28 28),Z1899,Z1899⟩,Z2850⟩,⟨⟨Z456,(R Z4750 u127 127),Z456,Z456⟩,⟨(R Z1126 u94 94),Z5817,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2071,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z599,(R (R Z4979 u36 36) u100 100),Z599,Z599⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6895,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2339,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,(R Z5425 u91 91),Z795,Z795⟩,⟨(R u1 Z1663 1),(R (R Z7255 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2655⟩,⟨⟨(R u71 Z328 71),Z4443,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),(R (R Z5656 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7657,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z481,(R Z4811 u91 91),Z481,Z481⟩,⟨(R u71 Z1163 71),Z6038,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2119 121),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z647 u69 69),Z5018,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1432,Z6931,Z1432,Z1432⟩,Z2431,Z3519⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4223,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z814 1),(R Z5471 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R (R Z7358 u28 28) u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u117 Z2746 117)⟩,⟨⟨(R u7 Z344 7),(R (R Z4502 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,(R (R Z5684 u36 36) u100 100),Z1023,Z1023⟩,⟨(R Z1976 u110 110),(R Z7808 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z517 u43 43),(R (R Z4847 u36 36) u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1206,Z6748,Z1206,Z1206⟩,(R (R Z2185 u108 108) u110 110),Z3352⟩,⟨⟨Z683,(R (R Z5235 u36 36) u100 100),Z683,Z683⟩,⟨Z1485,(R Z6995 u28 28),Z1485,Z1485⟩,Z2489,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R (R Z5326 u91 91) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,(R Z7049 u108 108),Z1582,Z1582⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z289,(R Z4319 u91 91),Z289,Z289⟩,⟨(R Z888 u20 20),(R (R Z5529 u36 36) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z7451 u28 28) u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5737 u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2022 71),(R u57 Z3020 57)⟩,⟨⟨Z575,Z4944,Z575,Z575⟩,⟨(R u57 Z1242 57),(R Z6883 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2264 u36 36) u43 43),Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,Z5376,Z779,Z779⟩,⟨Z1641,(R Z7192 u28 28),Z1641,Z1641⟩,Z2616⟩,⟨⟨(R u7 Z309 7),Z4391,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z910,Z5611,Z910,Z910⟩,⟨(R u117 Z1905 117),(R Z7592 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2857⟩,⟨⟨Z462,(R Z4783 u127 127),Z462,Z462⟩,⟨(R u7 Z1132 7),Z5845,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2078 u100 100),(R Z3119 u116 116)⟩,⟨⟨Z624,(R (R Z4994 u36 36) u100 100),Z624,Z624⟩,⟨Z1328,(R Z6899 u116 116),Z1328,Z1328⟩,(R (R Z2346 u110 110) u125 125),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4075 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z799,(R (R (R Z5444 u36 36) u91 91) u100 100),Z799,Z799⟩,⟨(R u65 Z1689 65),Z7298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2659⟩,⟨⟨(R u71 Z332 71),(R Z4467 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1002 84),(R (R Z5661 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,(R Z7723 u108 108),Z1954,Z1954⟩,Z2914⟩,⟨⟨Z485,(R Z4825 u127 127),Z485,Z485⟩,⟨(R u71 Z1171 71),(R Z6534 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2126 121),(R u126 Z3304 126)⟩,⟨⟨Z652,(R Z5041 u127 127),Z652,Z652⟩,⟨(R u84 Z1437 84),(R Z6957 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u107 Z2440 107),Z3546⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4247,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z840 65),(R Z5489 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z7389,Z1743,Z1743⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z364 71),Z4527,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1047 u53 53),(R (R Z5688 u36 36) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1986 7),(R Z7852 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u107 Z526 107),Z4863,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1212,Z6753,Z1212,Z1212⟩,(R u107 Z2228 107),Z3359⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5250 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7004,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2502 u108 108) u110 110),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),(R (R Z5256 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,Z7021,Z1554,Z1554⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4263,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z851 65),(R Z5497 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z7413 u28 28),Z1757,Z1757⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4582,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u117 Z1056 117),(R (R Z5695 u36 36) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1995 7),(R u121 Z2957 121)⟩,⟨⟨Z548,Z4884,Z548,Z548⟩,⟨(R u84 Z1220 84),(R Z6783 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2235 107),Z3380⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R (R Z5353 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7078 u108 108),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z295 u69 69),(R Z4343 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z897,(R Z5576 u127 127),Z897,Z897⟩,⟨(R u107 Z1808 107),Z7482,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2832⟩,⟨⟨(R u65 Z431 65),(R Z4731 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1108,Z5769,Z1108,Z1108⟩,(R Z2053 u36 36),(R u121 Z3046 121)⟩,⟨⟨Z586,(R Z4953 u91 91),Z586,Z586⟩,⟨(R u121 Z1270 121),Z6888,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2310,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4002 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z784,Z5398,Z784,Z784⟩,⟨Z1652,(R Z7217 u28 28),Z1652,Z1652⟩,Z2622⟩,⟨⟨(R u7 Z316 7),(R (R Z4421 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z940 u20 20),(R Z5637 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z7615,Z1924,Z1924⟩,Z2878⟩,⟨⟨Z472,Z4796,Z472,Z472⟩,⟨(R u7 Z1143 7),Z5854,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2083,(R u126 Z3201 126)⟩,⟨⟨Z631,(R (R Z5000 u36 36) u100 100),Z631,Z631⟩,⟨Z1352,Z6920,Z1352,Z1352⟩,Z2415,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z805,(R (R (R Z5451 u36 36) u91 91) u100 100),Z805,Z805⟩,⟨(R u65 Z1700 65),Z7335,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z337 7),(R (R Z4485 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1013 84),(R (R Z5667 u36 36) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1963,(R Z7743 u28 28),Z1963,Z1963⟩,(R Z2927 u116 116)⟩,⟨⟨Z490,(R (R Z4838 u36 36) u100 100),Z490,Z490⟩,⟨Z1184,Z6719,Z1184,Z1184⟩,Z2151,Z3318⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5056 u127 127),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1447,Z6974,Z1447,Z1447⟩,Z2463,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z719 7),Z5296,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1562,(R Z7025 u116 116),Z1562,Z1562⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨Z269,Z4274,Z269,Z269⟩,⟨Z859,(R (R Z5502 u91 91) u127 127),Z859,Z859⟩,⟨(R Z1761 u100 100),Z7425,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u1 Z389 1),Z4639,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),(R (R Z5700 u36 36) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2010 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z555,(R Z4897 u127 127),Z555,Z555⟩,⟨(R u84 Z1225 84),(R Z6835 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R u107 Z2239 107) u108 108),Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z761,(R (R Z5358 u36 36) u100 100),Z761,Z761⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7133 u28 28) u108 108),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2605⟩,⟨⟨(R u7 Z302 7),(R Z4363 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z903 84),(R (R Z5590 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u53 53),(R (R Z7529 u28 28) u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2843⟩,⟨⟨Z450,Z4746,Z450,Z450⟩,⟨Z1121,Z5786,Z1121,Z1121⟩,Z2059,Z3079⟩,⟨⟨(R Z596 u108 108),(R Z4963 u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1282 u91 91),Z6892,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2332,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z790,(R Z5411 u127 127),Z790,Z790⟩,⟨(R Z1656 u94 94),(R Z7252 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2635 u179 179)⟩,⟨⟨(R u71 Z321 71),Z4430,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z947 84),(R Z5652 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,(R (R Z7648 u28 28) u108 108),Z1937,Z1937⟩,Z2897⟩,⟨⟨Z478,(R (R (R Z4801 u36 36) u91 91) u100 100),Z478,Z478⟩,⟨(R u7 Z1149 7),(R Z5868 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u107 Z2112 107) 121),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z641,Z5013,Z641,Z641⟩,⟨(R (R Z1364 u28 28) u155 155),Z6927,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2427 u43 43),Z3505⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4195 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z809,(R Z5467 u91 91),Z809,Z809⟩,⟨Z1706,(R Z7341 u116 116),Z1706,Z1706⟩,Z2677⟩,⟨⟨(R u7 Z341 7),(R (R Z4491 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5680 u36 36) u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1972 u110 110),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨Z499,(R (R Z4843 u36 36) u100 100),Z499,Z499⟩,⟨Z1202,Z6733,Z1202,Z1202⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3323⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5216 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6986,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),(R (R (R Z5315 u36 36) u91 91) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1577,(R Z7036 u116 116),Z1577,Z1577⟩,(R u121 Z2547 121)⟩,⟨⟨Z286,(R Z4311 u127 127),Z286,Z286⟩,⟨Z882,(R (R Z5522 u36 36) u100 100),Z882,Z882⟩,⟨Z1765,Z7443,Z1765,Z1765⟩,(R u126 Z2809 126)⟩,⟨⟨(R u65 Z415 65),Z4663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,(R (R (R Z5707 u36 36) u100 100) u127 127),Z1082,Z1082⟩,(R u71 Z2018 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z564,(R Z4936 u127 127),Z564,Z564⟩,⟨Z1232,(R (R Z6846 u28 28) u116 116),Z1232,Z1232⟩,Z2255,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z772,Z5367,Z772,Z772⟩,⟨Z1638,Z7176,Z1638,Z1638⟩,Z2611⟩,⟨⟨(R u7 Z306 7),(R (R Z4375 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z907,(R (R Z5595 u36 36) u100 100),Z907,Z907⟩,⟨(R u117 Z1900 117),(R Z7589 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2852 117)⟩,⟨⟨Z459,(R (R Z4772 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1127 u94 94),Z5830,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2072,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z609,Z4985,Z609,Z609⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6896,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2342 u110 110) u125 125),Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z796,(R (R (R Z5431 u36 36) u91 91) u100 100),Z796,Z796⟩,⟨(R u1 Z1666 1),(R Z7261 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2656⟩,⟨⟨(R u71 Z329 71),Z4447,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z998 84),(R (R Z5657 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7687 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2908⟩,⟨⟨Z482,(R (R Z4812 u91 91) u127 127),Z482,Z482⟩,⟨(R u71 Z1165 71),Z6246,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3301 126)⟩,⟨⟨(R Z649 u69 69),Z5019,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1433,Z6937,Z1433,Z1433⟩,(R u107 Z2432 107),Z3521⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4227,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u1 Z817 1),(R (R Z5472 u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),(R Z7359 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u71 Z361 71),(R (R Z4505 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1024,(R (R Z5685 u36 36) u100 100),Z1024,Z1024⟩,⟨Z1977,(R Z7830 u116 116),Z1977,Z1977⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4848 u36 36) u100 100) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1207 u20 20),Z6749,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2187 u110 110),Z3353⟩,⟨⟨Z689,Z5245,Z689,Z689⟩,⟨Z1487,(R Z6996 u28 28),Z1487,Z1487⟩,Z2490,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z740 71),(R (R Z5328 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u91 91),Z7059,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2560⟩,⟨⟨Z290,(R (R (R Z4321 u36 36) u91 91) u100 100),Z290,Z290⟩,⟨(R u84 Z891 84),(R (R Z5530 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z7464 u108 108),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5745,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2023 71),(R u57 Z3022 57)⟩,⟨⟨Z577,Z4946,Z577,Z577⟩,⟨(R u57 Z1244 57),Z6884,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2266 u36 36) u43 43),Z3420⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3974,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,Z5377,Z780,Z780⟩,⟨Z1642,Z7197,Z1642,Z1642⟩,Z2617⟩,⟨⟨(R u7 Z310 7),Z4411,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z915,Z5615,Z915,Z915⟩,⟨(R u117 Z1909 117),(R (R Z7593 u28 28) u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2858⟩,⟨⟨Z464,(R (R Z4787 u36 36) u100 100),Z464,Z464⟩,⟨(R u7 Z1135 7),(R Z5846 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2079 u100 100),(R Z3120 u108 108)⟩,⟨⟨Z625,(R (R Z4995 u36 36) u100 100),Z625,Z625⟩,⟨(R Z1336 u94 94),Z6900,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2347 u125 125),Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z800,(R (R (R Z5446 u36 36) u91 91) u100 100),Z800,Z800⟩,⟨(R u65 Z1692 65),Z7312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4473 u36 36) u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1004 84),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1956,(R Z7732 u116 116),Z1956,Z1956⟩,Z2920⟩,⟨⟨Z486,(R (R Z4826 u36 36) u100 100),Z486,Z486⟩,⟨(R u71 Z1172 71),(R Z6538 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2128 121),(R u126 Z3305 126)⟩,⟨⟨Z653,(R Z5046 u127 127),Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z6961 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2451 u127 127),Z3547⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4251 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z843 65),(R Z5491 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z7390 u116 116),Z1744,Z1744⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z365 71),Z4531,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1049 u53 53),(R (R Z5690 u36 36) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u7 Z1987 7),(R u121 Z2952 121)⟩,⟨⟨(R u107 Z532 107),Z4865,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1213 84),(R Z6754 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2230 107),Z3372⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5251 u36 36) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7005 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2503 u108 108) u110 110),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1557,Z7022,Z1557,Z1557⟩,(R u57 Z2515 57)⟩,⟨⟨Z247,(R (R Z4265 u36 36) u100 100),Z247,Z247⟩,⟨(R u65 Z853 65),(R (R Z5498 u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z7418,Z1758,Z1758⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4583,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u117 Z1058 117),(R (R Z5696 u36 36) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1996 7),(R u121 Z2961 121)⟩,⟨⟨Z550,Z4886,Z550,Z550⟩,⟨(R u84 Z1221 84),(R Z6789 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R u107 Z2236 107) u108 108),Z3382⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R (R Z5355 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7097 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),(R Z4347 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z899,Z5579,Z899,Z899⟩,⟨(R Z1814 u100 100),(R Z7485 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2833⟩,⟨⟨Z436,(R (R Z4739 u36 36) u100 100),Z436,Z436⟩,⟨Z1112,Z5771,Z1112,Z1112⟩,Z2054,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z589,(R (R (R Z4954 u36 36) u91 91) u100 100),Z589,Z589⟩,⟨(R u121 Z1271 121),Z6889,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,(R Z5402 u127 127),Z785,Z785⟩,⟨(R Z1653 u94 94),(R Z7234 u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2623⟩,⟨⟨(R u7 Z317 7),(R (R Z4422 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z942 u20 20),Z5641,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z7626,Z1925,Z1925⟩,Z2884⟩,⟨⟨Z473,(R Z4798 u127 127),Z473,Z473⟩,⟨(R u7 Z1145 7),Z5855,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2089 57),(R u126 Z3204 126)⟩,⟨⟨Z632,(R (R (R Z5001 u36 36) u100 100) u127 127),Z632,Z632⟩,⟨Z1358,Z6921,Z1358,Z1358⟩,(R Z2423 u43 43),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z806,(R (R (R Z5452 u36 36) u91 91) u100 100),Z806,Z806⟩,⟨(R u65 Z1701 65),Z7338,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2667⟩,⟨⟨(R u7 Z338 7),(R (R Z4486 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),(R (R Z5669 u36 36) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1966,(R Z7747 u28 28),Z1966,Z1966⟩,Z2928⟩,⟨⟨Z491,(R (R Z4839 u36 36) u100 100),Z491,Z491⟩,⟨Z1191,Z6725,Z1191,Z1191⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3319⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5196 u36 36) u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6975,Z1461,Z1461⟩,Z2472,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z720 7),(R Z5302 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1563,Z7026,Z1563,Z1563⟩,(R u121 Z2541 121)⟩,⟨⟨Z270,Z4291,Z270,Z270⟩,⟨Z864,(R (R Z5507 u91 91) u127 127),Z864,Z864⟩,⟨(R Z1762 u100 100),Z7439,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u1 Z392 1),Z4643,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,(R (R (R Z5701 u36 36) u100 100) u127 127),Z1076,Z1076⟩,(R u71 Z2012 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z557,Z4901,Z557,Z557⟩,⟨(R u84 Z1226 84),(R Z6839 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R u107 Z2240 107) u108 108),Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3822,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z768,(R (R Z5360 u36 36) u100 100),Z768,Z768⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7158,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2607 u116 116)⟩,⟨⟨(R u7 Z303 7),(R (R Z4367 u91 91) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z904 84),(R (R Z5591 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1895 u53 53),(R Z7568 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R Z2848 u53 53)⟩,⟨⟨Z452,Z4748,Z452,Z452⟩,⟨(R Z1123 u94 94),(R Z5787 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2064,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z597 u108 108),(R (R Z4965 u91 91) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1288,Z6893,Z1288,Z1288⟩,Z2334,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,(R Z5416 u127 127),Z791,Z791⟩,⟨(R Z1658 u94 94),(R (R Z7253 u28 28) u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2651⟩,⟨⟨(R u71 Z322 71),Z4431,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z950 84),(R (R Z5653 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7654,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z479,(R Z4807 u91 91),Z479,Z479⟩,⟨(R u71 Z1158 71),(R Z5872 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2115 121),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z644,Z5015,Z644,Z644⟩,⟨(R (R Z1366 u28 28) u155 155),Z6929,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R u107 Z2428 107),Z3506⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4199,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z810,(R Z5468 u91 91),Z810,Z810⟩,⟨Z1712,Z7348,Z1712,Z1712⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z342 7),(R (R Z4494 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5681 u36 36) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1974 u110 110),(R (R Z7768 u28 28) u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2940 57)⟩,⟨⟨Z514,(R (R Z4844 u36 36) u100 100),Z514,Z514⟩,⟨(R Z1203 u20 20),(R Z6738 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2171,Z3326⟩,⟨⟨Z679,(R (R Z5221 u91 91) u127 127),Z679,Z679⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6987,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z733 71),(R Z5321 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,Z7038,Z1579,Z1579⟩,(R u121 Z2548 121)⟩,⟨⟨Z287,(R Z4315 u91 91),Z287,Z287⟩,⟨(R Z885 u20 20),(R (R Z5525 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7444 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,Z5711,Z1088,Z1088⟩,(R u71 Z2019 71),Z3018⟩,⟨⟨Z573,Z4939,Z573,Z573⟩,⟨Z1235,(R Z6847 u28 28),Z1235,Z1235⟩,Z2258,Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z774,(R Z5372 u127 127),Z774,Z774⟩,⟨Z1639,(R Z7178 u28 28),Z1639,Z1639⟩,(R Z2612 u116 116)⟩,⟨⟨(R u7 Z307 7),Z4379,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z908,(R (R Z5596 u36 36) u100 100),Z908,Z908⟩,⟨Z1902,(R Z7590 u28 28),Z1902,Z1902⟩,(R u117 Z2854 117)⟩,⟨⟨Z460,Z4774,Z460,Z460⟩,⟨(R Z1128 u94 94),(R Z5837 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2076,Z3104⟩,⟨⟨Z620,(R Z4990 u127 127),Z620,Z620⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6897 u108 108),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2344 u110 110) u125 125),Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z797,(R Z5437 u91 91),Z797,Z797⟩,⟨(R u1 Z1672 1),(R Z7292 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2657⟩,⟨⟨(R u71 Z330 71),Z4459,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z999 84),(R (R Z5658 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R (R Z7693 u28 28) u108 108),Z1951,Z1951⟩,Z2912⟩,⟨⟨Z483,Z4813,Z483,Z483⟩,⟨(R u71 Z1167 71),Z6270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3302 126)⟩,⟨⟨(R Z650 u69 69),(R Z5020 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1434 84),Z6940,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u107 Z2434 107),Z3524⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4231,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u1 Z823 1),(R Z5486 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),Z7365,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u71 Z362 71),(R (R Z4506 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R (R (R Z5686 u36 36) u100 100) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z7831,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z519 u43 43),Z4860,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1209 84),Z6750,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2188 u108 108) u110 110),Z3355⟩,⟨⟨(R Z699 u94 94),(R (R Z5247 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,(R Z6998 u28 28),Z1490,Z1490⟩,Z2500,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R Z5340 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z7072 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2563⟩,⟨⟨Z291,(R (R (R Z4322 u36 36) u91 91) u100 100),Z291,Z291⟩,⟨(R u84 Z892 84),(R (R (R Z5531 u36 36) u100 100) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1791 u43 43),(R Z7470 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u65 Z427 65),(R Z4691 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5752 u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2030,(R u57 Z3029 57)⟩,⟨⟨Z578,Z4947,Z578,Z578⟩,⟨(R u57 Z1245 57),Z6885,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2267 u36 36) u43 43),Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3983,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z781,Z5379,Z781,Z781⟩,⟨Z1649,(R Z7198 u108 108),Z1649,Z1649⟩,Z2619⟩,⟨⟨(R u7 Z312 7),Z4414,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z917,Z5630,Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z7594 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2863 117)⟩,⟨⟨Z467,Z4791,Z467,Z467⟩,⟨(R u7 Z1137 7),Z5850,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2080,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z626,(R (R Z4996 u36 36) u100 100),Z626,Z626⟩,⟨(R Z1337 u94 94),Z6911,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2401,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z801,(R (R (R Z5447 u36 36) u91 91) u100 100),Z801,Z801⟩,⟨(R u65 Z1694 65),(R Z7322 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2661 u116 116)⟩,⟨⟨Z334,(R (R Z4474 u36 36) u100 100),Z334,Z334⟩,⟨(R u84 Z1007 84),(R (R Z5664 u36 36) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,(R Z7733 u28 28),Z1957,Z1957⟩,Z2924⟩,⟨⟨Z487,Z4832,Z487,Z487⟩,⟨(R u71 Z1174 71),(R (R Z6554 u28 28) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2136,(R u126 Z3306 126)⟩,⟨⟨Z654,Z5049,Z654,Z654⟩,⟨Z1439,Z6965,Z1439,Z1439⟩,Z2454,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4255 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z845 65),(R Z5492 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z7391,Z1746,Z1746⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z366 71),Z4543,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1051,(R (R Z5691 u36 36) u100 100),Z1051,Z1051⟩,(R u7 Z1990 7),(R u121 Z2953 121)⟩,⟨⟨(R Z540 u91 91),Z4866,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1215 84),Z6755,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u107 Z2232 107),Z3373⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5252 u36 36) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7007 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2504 u110 110),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z5267 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,(R Z7023 u108 108),Z1558,Z1558⟩,(R u57 Z2516 57)⟩,⟨⟨Z267,(R (R Z4266 u36 36) u100 100),Z267,Z267⟩,⟨(R u65 Z854 65),(R Z5500 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),(R Z7419 u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z386,(R Z4587 u127 127),Z386,Z386⟩,⟨(R u117 Z1064 117),(R (R (R Z5697 u36 36) u100 100) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1997 7),(R u121 Z2962 121)⟩,⟨⟨Z551,(R Z4888 u127 127),Z551,Z551⟩,⟨Z1222,(R Z6802 u108 108),Z1222,Z1222⟩,(R (R u107 Z2237 107) u108 108),Z3384⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R (R Z5356 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z7128 u28 28),Z1606,Z1606⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z297 u69 69),(R Z4359 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z901 84),(R Z5580 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R Z7488 u116 116),Z1871,Z1871⟩,Z2834⟩,⟨⟨Z440,Z4743,Z440,Z440⟩,⟨Z1114,(R Z5778 u127 127),Z1114,Z1114⟩,(R Z2055 u36 36),(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z594 u108 108),(R Z4960 u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1279 121),Z6890,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4019,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,(R Z5407 u127 127),Z787,Z787⟩,⟨(R Z1654 u94 94),(R Z7244 u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2630⟩,⟨⟨(R u71 Z319 71),(R (R Z4423 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z943,(R Z5642 u127 127),Z943,Z943⟩,⟨Z1928,(R Z7630 u116 116),Z1928,Z1928⟩,Z2885⟩,⟨⟨Z476,(R Z4799 u91 91),Z476,Z476⟩,⟨(R u7 Z1146 7),(R Z5862 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2100 57),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z635,Z5006,Z635,Z635⟩,⟨(R (R Z1362 u28 28) u155 155),Z6923,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,Z2425,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4119 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z807,(R (R (R (R Z5453 u36 36) u91 91) u100 100) u127 127),Z807,Z807⟩,⟨(R u65 Z1703 65),(R Z7339 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2668⟩,⟨⟨(R u7 Z339 7),(R (R Z4489 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5670 u36 36) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1969,(R Z7753 u28 28),Z1969,Z1969⟩,(R Z2929 u116 116)⟩,⟨⟨Z492,(R (R Z4841 u36 36) u100 100),Z492,Z492⟩,⟨Z1196,(R Z6727 u108 108),Z1196,Z1196⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3321⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5207 u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6976,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z722 7),Z5305,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,Z7030,Z1566,Z1566⟩,(R u121 Z2542 121)⟩,⟨⟨Z271,Z4306,Z271,Z271⟩,⟨Z869,(R (R Z5509 u36 36) u100 100),Z869,Z869⟩,⟨Z1763,(R Z7440 u108 108),Z1763,Z1763⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u1 Z396 1),(R Z4647 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1077,(R (R Z5705 u36 36) u100 100),Z1077,Z1077⟩,(R u71 Z2013 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z559,(R Z4903 u127 127),Z559,Z559⟩,⟨(R u84 Z1227 84),(R Z6843 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2241 107),Z3390⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z770,(R (R Z5361 u36 36) u100 100),Z770,Z770⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7164,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u7 Z304 7),Z4371,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z905 84),(R (R Z5592 u36 36) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1897 u53 53),(R Z7578 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2849 u53 53)⟩,⟨⟨Z453,Z4749,Z453,Z453⟩,⟨(R Z1124 u94 94),(R Z5788 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2070,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z598 u108 108),(R (R Z4967 u36 36) u100 100),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6894,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2336,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z794,(R (R (R Z5419 u36 36) u91 91) u100 100),Z794,Z794⟩,⟨Z1659,(R Z7254 u28 28),Z1659,Z1659⟩,Z2652⟩,⟨⟨(R u71 Z327 71),Z4439,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z969 u91 91),(R (R Z5655 u36 36) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7656 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z480,(R Z4808 u91 91),Z480,Z480⟩,⟨(R u71 Z1161 71),Z6030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2117 121),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z646 u69 69),Z5016,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1431 84),(R Z6930 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2429,Z3517⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4211,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z811,(R Z5470 u91 91),Z811,Z811⟩,⟨Z1729,Z7350,Z1729,Z1729⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z343 7),(R (R Z4495 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5682 u36 36) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1975 u110 110),(R Z7787 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z515 u43 43),(R (R Z4846 u36 36) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1205 u20 20),(R Z6744 u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2183 u108 108) u110 110),Z3351⟩,⟨⟨Z680,(R (R Z5223 u36 36) u100 100),Z680,Z680⟩,⟨Z1484,(R Z6988 u108 108),Z1484,Z1484⟩,Z2488,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),(R Z5324 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,(R Z7043 u28 28),Z1581,Z1581⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z288,(R Z4318 u91 91),Z288,Z288⟩,⟨(R Z887 u20 20),(R (R Z5526 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1788 u36 36),(R (R Z7449 u28 28) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u65 Z421 65),(R Z4671 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5716 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u71 Z2021 71),(R u57 Z3019 57)⟩,⟨⟨Z574,(R (R Z4940 u36 36) u100 100),Z574,Z574⟩,⟨(R u57 Z1239 57),(R Z6854 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2261,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z777,Z5374,Z777,Z777⟩,⟨Z1640,(R Z7184 u108 108),Z1640,Z1640⟩,Z2613⟩,⟨⟨(R u7 Z308 7),Z4383,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z909,(R (R (R Z5597 u36 36) u100 100) u127 127),Z909,Z909⟩,⟨(R u117 Z1903 117),(R Z7591 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2855 117)⟩,⟨⟨Z461,Z4782,Z461,Z461⟩,⟨Z1129,(R Z5842 u127 127),Z1129,Z1129⟩,(R Z2077 u100 100),(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z621,(R (R Z4992 u36 36) u100 100),Z621,Z621⟩,⟨Z1322,Z6898,Z1322,Z1322⟩,(R (R Z2345 u110 110) u125 125),Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4074 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z798,(R (R (R Z5443 u36 36) u91 91) u100 100),Z798,Z798⟩,⟨(R u1 Z1677 1),Z7295,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2658⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1001 84),(R (R Z5660 u36 36) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1953,Z7699,Z1953,Z1953⟩,Z2913⟩,⟨⟨Z484,(R (R Z4814 u36 36) u100 100),Z484,Z484⟩,⟨(R u71 Z1169 71),(R Z6410 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3303 126)⟩,⟨⟨(R Z651 u69 69),Z5036,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1435 84),(R Z6942 u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u107 Z2438 107),Z3545⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4243,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z828 1),(R Z5488 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1738 u36 36),Z7383,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1046 u53 53),(R (R Z5687 u36 36) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),(R Z7845 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u107 Z523 107),Z4862,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1210,Z6752,Z1210,Z1210⟩,(R u107 Z2226 107),Z3357⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5248 u36 36) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7003,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2501 u108 108) u110 110),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z5346,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u91 91) u127 127),Z7073,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2564⟩,⟨⟨Z293,(R (R (R Z4323 u36 36) u91 91) u100 100),Z293,Z293⟩,⟨(R u84 Z894 84),Z5545,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1802 107),(R Z7479 u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2825⟩,⟨⟨(R u65 Z428 65),Z4723,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1103,Z5762,Z1103,Z1103⟩,Z2044,(R u57 Z3031 57)⟩,⟨⟨Z580,Z4949,Z580,Z580⟩,⟨(R u57 Z1248 57),Z6886,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2268 u36 36),Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z782,(R Z5381 u127 127),Z782,Z782⟩,⟨Z1650,Z7199,Z1650,Z1650⟩,Z2620⟩,⟨⟨(R u7 Z314 7),Z4415,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z935,Z5632,Z935,Z935⟩,⟨(R u117 Z1914 117),(R (R Z7595 u28 28) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2864 117)⟩,⟨⟨Z469,Z4793,Z469,Z469⟩,⟨(R u7 Z1139 7),(R Z5851 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2081 u100 100),(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z628,(R (R Z4997 u36 36) u100 100),Z628,Z628⟩,⟨(R Z1339 u94 94),(R Z6913 u108 108),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2404,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z803,(R (R (R Z5448 u36 36) u91 91) u100 100),Z803,Z803⟩,⟨(R u65 Z1695 65),Z7332,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 Z335 7),(R (R Z4475 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1008 84),(R (R Z5665 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1960,(R (R Z7737 u28 28) u108 108),Z1960,Z1960⟩,(R Z2925 u116 116)⟩,⟨⟨Z488,Z4836,Z488,Z488⟩,⟨(R u71 Z1175 71),Z6713,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2140,(R Z3315 u127 127)⟩,⟨⟨Z657,(R Z5050 u127 127),Z657,Z657⟩,⟨(R u84 Z1440 84),Z6970,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2459,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4259,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z847 65),(R Z5494 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z7396,Z1755,Z1755⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z367 71),Z4547,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1992 7),(R u121 Z2955 121)⟩,⟨⟨Z546,(R Z4867 u127 127),Z546,Z546⟩,⟨Z1217,(R Z6760 u108 108),Z1217,Z1217⟩,(R u107 Z2233 107),Z3375⟩,⟨⟨Z705,(R (R Z5253 u36 36) u100 100),Z705,Z705⟩,⟨(R Z1499 u125 125),Z7010,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2506 u108 108) u110 110),Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36079 ok36079)
