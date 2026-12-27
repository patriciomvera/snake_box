import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13454 : Store4 := (node (node (node (node (node (lf 548869) (lf 106115691421881) (lf 2056381) (lf 138001460822078)) (node (lf 14161240211) (lf 119310502125765) (lf 3408249) (lf 999900281473581064)) (node (lf 15235113123) (lf 66526426865737) (lf 8412697184591615311930) (lf 12349341728)) (node (lf 11745452199) (lf 7047274569) (lf 1130493675819008012) (lf 999890383721447462))) (node (node (lf 10000343173) (lf 15235326147) (lf 3318163) (lf 5460866824533992112136)) (node (lf 10404368998033204142098) (lf 5436465223) (lf 94568469331996) (lf 74773770665992)) (node (lf 11678310562) (lf 6241869909) (lf 139650862661696) (lf 14496366680)) (node (lf 12550824083) (lf 17114718439) (lf 16845979722) (lf 108863999836230))) (node (node (lf 1206980094371930116) (lf 1026937276495052932) (lf 3375413) (lf 9127460872)) (node (lf 88521223397525) (lf 184723389923344) (lf 9150422824656682041388) (lf 7969759128750899150860)) (node (lf 3959808043) (lf 6913040483) (lf 1867876) (lf 6494001601647080685604)) (node (lf 105015911276715) (lf 2007219) (lf 137999447359520) (lf 107759119499332))) (node (node (lf 3288473609) (lf 48933703852103) (lf 3342663) (lf 8191093033839028895752)) (node (lf 106113677893777) (lf 121510599237829) (lf 139649520484396) (lf 9932963860)) (node (lf 97318390243469) (lf 9003074083391570215076) (lf 1130488177992351752) (lf 882795693897973796)) (node (lf 8523358271) (lf 17114783975) (lf 1130534359494672422) (lf 8523358271)))) (node (node (node (lf 1335429) (lf 106115691323553) (lf 1810621) (lf 1130525565549002822)) (node (lf 5704491029) (lf 110514207752328) (lf 3187075) (lf 7453367386077380771848)) (node (lf 6778363941) (lf 16644776148) (lf 136351925076026) (lf 118758262374436)) (node (lf 16040452263) (lf 7449698347) (lf 137998105182220) (lf 101166881767472))) (node (node (lf 11074117765) (lf 14161633475) (lf 3326221) (lf 5682263782215928414216)) (node (lf 120409073885339) (lf 6375989323) (lf 1277980) (lf 6051198665889813790732)) (node (lf 126455515504802) (lf 14832853149) (lf 116561655005256) (lf 7305631313796454940698)) (node (lf 20669825044) (lf 17114718383) (lf 16846274670) (lf 111063023091786))) (node (node (lf 94567664820356) (lf 12027736546106405347394) (lf 3522869) (lf 828747002958528520)) (node (lf 8117288054694580748428) (lf 745555) (lf 9150449846254446313516) (lf 882782498147827724)) (node (lf 95669055742114) (lf 15369789635) (lf 125358553464916) (lf 747687705076613156)) (node (lf 9224227824150620029082) (lf 2023603) (lf 1130507971080994852) (lf 108858631127110))) (node (node (lf 10805715085) (lf 48933166964745) (lf 3539285) (lf 7969741112153366380552)) (node (lf 105563922071696) (lf 9003002018649834406084) (lf 7379562422871689527354) (lf 6051252713483388846100)) (node (lf 8707709974640019669132) (lf 57731273252903) (lf 1130496974085505032) (lf 999889284209819684)) (node (lf 140200686117051) (lf 25233924184) (lf 1130512369530224682) (lf 140200686117051)))) (node (node (node (lf 1597603) (lf 869299194305118368) (lf 210015244632126) (lf 1130525565817438282)) (node (lf 116558702747794) (lf 6107521091) (lf 3441021) (lf 882780300735184904)) (node (lf 125905692565637) (lf 52233044189259) (lf 109964048269376) (lf 1507408)) (node (lf 11215908654132681342992) (lf 893029) (lf 1130512368053829652) (lf 891809488611885104))) (node (node (lf 13221798021) (lf 125907571876035) (lf 3260687) (lf 6493920521460625080328)) (node (lf 119859250954395) (lf 7449862223) (lf 119857237147676) (lf 6051225687487578062860)) (node (lf 3288653833) (lf 8523604059) (lf 125357748158536) (lf 882790196339834906)) (node (lf 2031801) (lf 15973843120) (lf 1130507970409906202) (lf 130854232637544))) (node (node (lf 1433745) (lf 1035941177416278210) (lf 3391803) (lf 6051252706886319079432)) (node (lf 8117414157133615890572) (lf 14698569923) (lf 9150485875051465343020) (lf 76972793921548)) (node (lf 1417261) (lf 1035953273856082082) (lf 136354072559706) (lf 792723701350400036)) (node (lf 12685107373) (lf 1859763) (lf 137999715991588) (lf 122052770775120))) (node (node (lf 11879587985) (lf 44535120437257) (lf 3424615) (lf 7969786148149640167432)) (node (lf 11208532131) (lf 9003002018649834291348) (lf 109963645616186) (lf 6493992585651732906004)) (node (lf 7449468971) (lf 1108016365720846534) (lf 1130511267736879112) (lf 855785095410728998)) (node (lf 139650863194298) (lf 136905708437688) (lf 138000118644778) (lf 139650863194298)))) (node (node (node (lf 2483134469) (lf 5033746499) (lf 1148555360443678910) (lf 16845176912)) (node (lf 5972959253) (lf 14631395522) (lf 3383707) (lf 909801896888844296)) (node (lf 1026915284114751620) (lf 9224371956933029675162) (lf 9371927879724791709760) (lf 13154189380)) (node (lf 11879686289) (lf 1941677) (lf 16845717546) (lf 909834889216999492))) (node (node (lf 109960827576452) (lf 125908377182341) (lf 3195163) (lf 91268592222216)) (node (lf 18143888236565) (lf 14966972615) (lf 139648446742556) (lf 828750301761896460)) (node (lf 7046832165) (lf 17047478490) (lf 1736788) (lf 738678306798600224)) (node (lf 172627486793770) (lf 24831082578) (lf 137999044902938) (lf 909834882237677636))) (node (node (lf 1140957193) (lf 1646665) (lf 3522881) (lf 6125057697579801018376)) (node (lf 6375596059) (lf 121510599237843) (lf 136350985551916) (lf 12349243412)) (node (lf 26941055082509) (lf 130307497435301) (lf 136354877866086) (lf 972878685588357156)) (node (lf 12684992669) (lf 2007269) (lf 1130512369261789222) (lf 12684992669))) (node (node (lf 10403094675) (lf 57730333810761) (lf 3482023) (lf 891813890416492552)) (node (lf 11476983971) (lf 729173) (lf 1523770) (lf 792714905257377812)) (node (lf 11879702699) (lf 1108016365720617126) (lf 1130522262853320712) (lf 1071957877524906022)) (node (lf 1581121) (lf 2056379) (lf 1130512370872401982) (lf 1581121))))) (node (node (node (node (lf 548883) (lf 106115691421873) (lf 2007277) (lf 1130534361105285182)) (node (lf 1220629) (lf 119310502125705) (lf 3424633) (lf 101164197412872)) (node (lf 8338730055520019054755) (lf 136903762026697) (lf 9371927876426256826426) (lf 10738073632)) (node (lf 12819226795) (lf 8121032805) (lf 1130496974353940492) (lf 7969786166841337839658))) (node (node (lf 11074084997) (lf 13624729795) (lf 3350935) (lf 5682227753418909384712)) (node (lf 10404369013426501148690) (lf 6376005711) (lf 94568469331996) (lf 972852293282758664)) (node (lf 126455515504802) (lf 6241869853) (lf 9371972915721065496640) (lf 14899019870)) (node (lf 102266595197074) (lf 16040911055) (lf 2056272) (lf 972886383511928902))) (node (node (lf 1206988890464952324) (lf 1026937276696404100) (lf 3391797) (lf 118756383326216)) (node (lf 88521223397517) (lf 1513254010252492816) (lf 105564659515436) (lf 7969786150348663422988)) (node (lf 10994520702001000833058) (lf 827491) (lf 1884262) (lf 828753601907441700)) (node (lf 105015911211163) (lf 2056439) (lf 1130525562998865952) (lf 972885278631592004))) (node (node (lf 5435957257) (lf 57729796874311) (lf 3195211) (lf 738665112659066888)) (node (lf 105563922071696) (lf 121510599237781) (lf 9150611975841031946284) (lf 6051225691885624573972)) (node (lf 130304007577741) (lf 1099008066820014244) (lf 1130491476527284232) (lf 891802891542118436)) (node (lf 8523341883) (lf 2039929) (lf 1130500274902138922) (lf 8523341883)))) (node (node (node (lf 1597573) (lf 106115557171377) (lf 1126034063100707004) (lf 138001997692998)) (node (lf 117108525670547) (lf 118760746303624) (lf 3219847) (lf 882780299124572168)) (node (lf 827429) (lf 16644776136) (lf 139650460008506) (lf 12349390886)) (node (lf 16040583343) (lf 1630363545496207434) (lf 1130534357749841932) (lf 7305793455477668479024))) (node (node (lf 13221601413) (lf 15235375299) (lf 3162383) (lf 5903624711100845686792)) (node (lf 120409073868947) (lf 7449731147) (lf 125354795368476) (lf 828743704692031500)) (node (lf 3288653861) (lf 14832803997) (lf 8486457146985404858440) (lf 882806692369694746)) (node (lf 20804255782) (lf 1144045712428351662) (lf 1130491477735243802) (lf 122058139484240))) (node (node (lf 94568470151309) (lf 113812943986883) (lf 3359031) (lf 7231817306008113594376)) (node (lf 8117414157133615939732) (lf 14698586323) (lf 109962706092076) (lf 882782499758440460)) (node (lf 102266259734699) (lf 15369789603) (lf 136353669906516) (lf 7969759141945038684196)) (node (lf 9224227824150619963546) (lf 2056419) (lf 1130514568150859812) (lf 972886378143219782))) (node (node (lf 11879456909) (lf 57729259986953) (lf 3277151) (lf 8191102041038283653128)) (node (lf 12886220944) (lf 9003002018649834406036) (lf 8043645209526441345082) (lf 828750302298767380)) (node (lf 8707709976289488437388) (lf 61029808136231) (lf 1130500272620437512) (lf 828759099599880230)) (node (lf 140200686117039) (lf 206716307046488) (lf 1130514568553513002) (lf 140200686117039)))) (node (node (node (lf 106663500726404) (lf 869299194305052832) (lf 210015244501054) (lf 138002266128458)) (node (lf 116558232961156) (lf 1486237360290619458) (lf 3473789) (lf 891787498379329544)) (node (lf 94569074278532) (lf 52232909840411) (lf 9371846814931498893376) (lf 14497022040)) (node (lf 11879702701) (lf 892973) (lf 16845586458) (lf 891809490222497840))) (node (node (lf 139273) (lf 125908377182403) (lf 3293455) (lf 666607518621007880)) (node (lf 981886983818403986) (lf 13893198023) (lf 9371927859933582409756) (lf 828747003226963980)) (node (lf 7046832167) (lf 12913288357382577569822) (lf 126457259802696) (lf 84669375315994)) (node (lf 16644571321) (lf 15973843120) (lf 1130512368456482842) (lf 999903577860980798))) (node (node (lf 1695889) (lf 126457260597442) (lf 3350935) (lf 6125039683181291503624)) (node (lf 2214846491) (lf 14698569875) (lf 116559775957036) (lf 87970862596116)) (node (lf 26941055131685) (lf 57731139018789) (lf 139652607492186) (lf 855785095276511268)) (node (lf 12685107357) (lf 1728691) (lf 1130534359360454692) (lf 12685107357))) (node (node (lf 792721505079361672) (lf 57730333745221) (lf 3359083) (lf 792708308187611144)) (node (lf 11476967587) (lf 1777753) (lf 8486403096093294919738) (lf 6494001592850987663380)) (node (lf 4228243495) (lf 1108016365720846502) (lf 1130512367248523272) (lf 882806693175001126)) (node (lf 1144019871287689390) (lf 136905573990584) (lf 1130534359763107882) (lf 1144019871287689390)))) (node (node (node (lf 4630618117) (lf 13356277955) (lf 1148555360443547838) (lf 138004682096720)) (node (lf 5972860937) (lf 119860593516738) (lf 3408255) (lf 909801898499457032)) (node (lf 125355869642884) (lf 9224371956933029609626) (lf 125357211287616) (lf 122059079008326)) (node (lf 12953460881) (lf 15906676909) (lf 2056376) (lf 107764488208452))) (node (node (lf 13422895236) (lf 1026937276696404162) (lf 3195179) (lf 96766150443016)) (node (lf 18143888236557) (lf 16040714439) (lf 102266124582956) (lf 7305631306099873546252)) (node (lf 7046733833) (lf 139652943790286) (lf 125358553464916) (lf 6494001599448057430048)) (node (lf 172627486793754) (lf 2023669) (lf 1130534358689366042) (lf 909834883848290372))) (node (node (lf 3288473613) (lf 44535120453701) (lf 3547567) (lf 6493992579054663139336)) (node (lf 6375858207) (lf 119311307530437) (lf 125355869110316) (lf 9932767252)) (node (lf 11068532859376786292772) (lf 1099008066820260036) (lf 139654620758136) (lf 101166076461092)) (node (lf 1564735) (lf 2007253) (lf 1130514568285077542) (lf 1564735))) (node (node (lf 12013707411) (lf 48933703852041) (lf 3359091) (lf 909828288926007304)) (node (lf 12013854883) (lf 8120901705) (lf 136351925076026) (lf 101165002719252)) (node (lf 11879702695) (lf 7047274597) (lf 1130525561388253192) (lf 8191210143922015158310)) (node (lf 175926223028272) (lf 25502253148) (lf 1130514569895690302) (lf 175926223028272))))) (node (node (node (node (lf 1161964990027153412) (lf 106115691389105) (lf 1941725) (lf 1130514570432561222)) (node (lf 237589) (lf 119310502109321) (lf 3449251) (lf 8191210127429340741640)) (node (lf 1351717) (lf 136354006204616) (lf 125356808634426) (lf 118757993938976)) (node (lf 16040452267) (lf 7047258185) (lf 1130507969470382092) (lf 891813893100847152))) (node (node (lf 13221568645) (lf 14161600707) (lf 3449251) (lf 5903588682303826657288)) (node (lf 102814874558611) (lf 7449747535) (lf 7379535384781250838556) (lf 999873891047030792)) (node (lf 15436406946) (lf 6241820701) (lf 9372062987713613070400) (lf 6051252716781923729434)) (node (lf 2523172) (lf 16040911023) (lf 16846143582) (lf 108864000032838))) (node (node (lf 86321394720901) (lf 1630279) (lf 3424565) (lf 9127657480)) (node (lf 121506572230797) (lf 1728595) (lf 105564659515436) (lf 101164465848332)) (node (lf 102816082665643) (lf 843875) (lf 2031736) (lf 7969741127546529169444)) (node (lf 102816351084699) (lf 2023651) (lf 1130534359092019232) (lf 999906876395864132))) (node (node (lf 5436088337) (lf 44535120453641) (lf 3178833) (lf 6494001586253917896712)) (node (lf 10805805200) (lf 119311307415701) (lf 9150620983040286703660) (lf 828747003763834900)) (node (lf 8707709976289488486564) (lf 1892455) (lf 1130493675550572552) (lf 891802893152731172)) (node (lf 69823216705583) (lf 206716307046488) (lf 1130507971483648042) (lf 69823216705583)))) (node (node (node (lf 1335443) (lf 106115288670369) (lf 69826438225983) (lf 1130534361642156102)) (node (lf 117108525670533) (lf 118760746287240) (lf 3391869) (lf 7969876220142187741192)) (node (lf 6778363941) (lf 136354006204616) (lf 9371972912422530613306) (lf 118758396592166)) (node (lf 1450033) (lf 1630363545496207402) (lf 1130496974890811412) (lf 882802289357127728))) (node (node (lf 11074183301) (lf 1613893) (lf 3211535) (lf 6051198663690790535176)) (node (lf 102265051635858) (lf 6375989319) (lf 8412670146501176623132) (lf 7305577262904345001996)) (node (lf 2617548809) (lf 121510666338460) (lf 9150539933640156676168) (lf 101165405175834)) (node (lf 1573049) (lf 16040960177) (lf 1130494776270176282) (lf 12348883024))) (node (node (lf 94568470126724) (lf 127007486189767) (lf 3408183) (lf 693629114774667272)) (node (lf 8117414157133615939724) (lf 14295916739) (lf 7822320301741961707564) (lf 891789697402585100)) (node (lf 102266125508770) (lf 15504007363) (lf 139652204838996) (lf 828759099465662500)) (node (lf 9224218816401005428890) (lf 2056371) (lf 137999715794980) (lf 111057654382666))) (node (node (lf 10805715081) (lf 48933703852101) (lf 3391845) (lf 747672311913824264)) (node (lf 2885984291) (lf 9002984002601856041108) (lf 105565599039546) (lf 7305631310497920057364)) (node (lf 1433647) (lf 13208364209916567371814) (lf 138001058430984) (lf 7969786164642314584102)) (node (lf 140200551866543) (lf 136905775325369) (lf 138000118448170) (lf 140200551866543)))) (node (node (node (lf 1409359877) (lf 869298094524989600) (lf 140203773386943) (lf 1130534361910591562)) (node (lf 116558702747780) (lf 13826089154) (lf 3539325) (lf 7969885227341442498568)) (node (lf 125355869642914) (lf 122610245066907) (lf 1572928) (lf 14899675230)) (node (lf 12953460911) (lf 7315693613) (lf 16845668388) (lf 96764003221552))) (node (node (lf 9664798852) (lf 125908377215173) (lf 3326223) (lf 87970057289736)) (node (lf 119859250946194) (lf 14966972619) (lf 125354795368476) (lf 7305604284502109274124)) (node (lf 7046750217) (lf 140202699612367) (lf 136352864600136) (lf 6125057710773940551712)) (node (lf 16644571321) (lf 1949872) (lf 1130514567479771162) (lf 891820483728162884))) (node (node (lf 1695919) (lf 126457663258823) (lf 3408193) (lf 6493974564656153624584)) (node (lf 4228128799) (lf 981901281160872082) (lf 1409068) (lf 90169885884436)) (node (lf 26941055131661) (lf 13134568226422340206628) (lf 136354743648356) (lf 882806693040783396)) (node (lf 12953559213) (lf 9224480056518695862450) (lf 1130496976098770982) (lf 12953559213))) (node (node (lf 1204243) (lf 48933166948361) (lf 3441003) (lf 855785093397463048)) (node (lf 12013838499) (lf 5973385289) (lf 9371846811632964010042) (lf 747678908983590932)) (node (lf 7449468967) (lf 1071983720075411622) (lf 1130514566271811592) (lf 972878685722574886)) (node (lf 139650863194286) (lf 2089211) (lf 1130507971886301232) (lf 139650863194286)))) (node (node (node (lf 4630683653) (lf 13624713411) (lf 1148555359906676926) (lf 138003608305758)) (node (lf 5972959241) (lf 1695823) (lf 3441023) (lf 972852292208951304)) (node (lf 1368103) (lf 9224362949183415074970) (lf 126456722931776) (lf 13556842570)) (node (lf 864788446912544912) (lf 1957999) (lf 16845881406) (lf 999906881764573252))) (node (node (lf 13422952585) (lf 954873085387358340) (lf 3457325) (lf 12349145096)) (node (lf 15944730714125) (lf 16040845519) (lf 8043618180232095678508) (lf 828752500785184780)) (node (lf 7046832137) (lf 17047478478) (lf 136353669906516) (lf 747685506053357600)) (node (lf 172627285327898) (lf 2056437) (lf 1130496975696117792) (lf 972885277557784644))) (node (node (lf 5435957261) (lf 57729259987013) (lf 3211591) (lf 828752500516749320)) (node (lf 1318945) (lf 119311307530389) (lf 126455380754476) (lf 118757188632596)) (node (lf 97318390292645) (lf 1099008066820260004) (lf 1130480481410842632) (lf 7305793448880598712356)) (node (lf 4362592315) (lf 17114800375) (lf 137999850012710) (lf 4362592315))) (node (node (lf 14161191059) (lf 57729796874249) (lf 3252619) (lf 101164197216264)) (node (lf 15235080355) (lf 729161) (lf 116560715481146) (lf 10335617050)) (node (lf 12819243183) (lf 66527500755017) (lf 137997836943368) (lf 882796791798988838)) (node (lf 175926223028256) (lf 2056429) (lf 138001460625470) (lf 175926223028256))))) (node (node (node (node (lf 1204357) (lf 106115691389089) (lf 1941693) (lf 138001997496390)) (node (lf 696341) (lf 118760746303684) (lf 3539321) (lf 7305793433487435923464)) (node (lf 368677) (lf 14564360392) (lf 126456320278586) (lf 10738270240)) (node (lf 12819226791) (lf 8121032777) (lf 1130512367516958732) (lf 101166881570864))) (node (node (lf 10000375941) (lf 15235342531) (lf 3178765) (lf 81372987424776)) (node (lf 120407060603027) (lf 5302214727) (lf 8043618171436002656284) (lf 81373255860236)) (node (lf 15436464295) (lf 14832853205) (lf 1638472) (lf 828750302701420570)) (node (lf 2523156) (lf 17114718415) (lf 2056296) (lf 1071965575314260038))) (node (node (lf 85771571798148) (lf 6912811079) (lf 3473717) (lf 5903651732698609958920)) (node (lf 6936696433977169445004) (lf 696403) (lf 8486367059599694495788) (lf 7305793435686459179020)) (node (lf 102815948431523) (lf 15504023779) (lf 2080894) (lf 8191102056431446442020)) (node (lf 9224227824150620029098) (lf 2023635) (lf 1130496975964553252) (lf 972886377069412422))) (node (node (lf 9731940489) (lf 57730333745223) (lf 3342673) (lf 828753600028393480)) (node (lf 12886220956) (lf 121510330671253) (lf 9372062976718496792620) (lf 7305604288900155785236)) (node (lf 8707709976289488486540) (lf 61029942616103) (lf 1130494775062216712) (lf 90166933454884)) (node (lf 106115691405487) (lf 25233924200) (lf 1130511270018580522) (lf 106115691405487)))) (node (node (node (lf 1597587) (lf 869299194305118384) (lf 210015244632158) (lf 138002265931850)) (node (lf 85771907383428) (lf 1663051) (lf 3416479) (lf 8191237149027105013768)) (node (lf 125905692565667) (lf 1794139) (lf 9372062984415078187066) (lf 118759067680816)) (node (lf 4362477613) (lf 1941613) (lf 1130507970007253012) (lf 882802290967740464))) (node (node (lf 13221666949) (lf 117111478853827) (lf 3244303) (lf 6124985639985762959368)) (node (lf 119857237680274) (lf 7449731143) (lf 8486457122796149047324) (lf 9396092940)) (node (lf 7046750245) (lf 1826911) (lf 119860189937736) (lf 882790194729222170)) (node (lf 16644571321) (lf 1949932) (lf 1130496975293464602) (lf 118759604682840))) (node (node (lf 1216014783430770704) (lf 113263121064130) (lf 3359035) (lf 693629116385280008)) (node (lf 8117414155484147122316) (lf 14295916691) (lf 8486403088396713525292) (lf 891789699013197836)) (node (lf 102266259726498) (lf 15504007331) (lf 125358956118106) (lf 7969786163542802956324)) (node (lf 12953559227) (lf 1859795) (lf 1130525563267301412) (lf 118754235842640))) (node (node (lf 11879456905) (lf 57729796874309) (lf 3457381) (lf 828759097586614280)) (node (lf 2886000675) (lf 9003002017000365523092) (lf 8412580091001303466042) (lf 6272631656766815633428)) (node (lf 4228243499) (lf 131407143297191) (lf 1130507969201946632) (lf 792724800862027814)) (node (lf 105565935583406) (lf 136905708437720) (lf 1130525563669954602) (lf 105565935583406)))) (node (node (node (lf 1409392645) (lf 1597507) (lf 1148555360443678942) (lf 138003608223824)) (node (lf 2214764553) (lf 14631420107) (lf 3359103) (lf 891787499989942280)) (node (lf 125355399856260) (lf 9224371956933029675210) (lf 116561118134336) (lf 1507432)) (node (lf 12953460909) (lf 1941733) (lf 16845684774) (lf 891820490707484740))) (node (node (lf 109960827576452) (lf 125907571875973) (lf 3162395) (lf 90169080578056)) (node (lf 1286173) (lf 16040714443) (lf 126454307012636) (lf 6051252709085342334988)) (node (lf 3288637449) (lf 14967062734) (lf 139651399532616) (lf 6493992592248802672672)) (node (lf 34638576050203) (lf 1933488) (lf 137999044706330) (lf 891820485338775620))) (node (node (lf 13825851536) (lf 126457663250626) (lf 3440961) (lf 720650714149552136)) (node (lf 4228112411) (lf 12544200349672429731860) (lf 125355869110316) (lf 91269397528596)) (node (lf 24741897609229) (lf 13134568224772871192612) (lf 139653278580836) (lf 891813892295540772)) (node (lf 12953559197) (lf 2040053) (lf 1130507971215212582) (lf 12953559197))) (node (node (lf 1812111379) (lf 57729259970569) (lf 3285391) (lf 882806691161735176)) (node (lf 15235063971) (lf 8120901717) (lf 119859250413626) (lf 6494019607249497178132)) (node (lf 7449600047) (lf 1108012517094375590) (lf 137997836746760) (lf 101166210678822)) (node (lf 139650796044462) (lf 2056411) (lf 134704671424600) (lf 139650796044462)))) (node (node (node (lf 9463472261) (lf 14161584323) (lf 3195139) (lf 1130534363252768862)) (node (lf 1269787) (lf 5436465227) (lf 3539327) (lf 999873890375827464)) (node (lf 843815) (lf 1810525) (lf 136352327729216) (lf 852048)) (node (lf 12550824099) (lf 8523735143) (lf 16845946950) (lf 107764488405060))) (node (node (lf 109960827576452) (lf 1026930679425286276) (lf 3309873) (lf 108860778528776)) (node (lf 18143888187405) (lf 1513254010252492816) (lf 8412553061706957799468) (lf 7969732107153134878732)) (node (lf 3959791659) (lf 139652943790286) (lf 1785946) (lf 101165808025632)) (node (lf 103916399583387) (lf 2007267) (lf 1130507970812559392) (lf 999906875724660804))) (node (node (lf 2214731785) (lf 40136939708425) (lf 3227975) (lf 7969732104954111623176)) (node (lf 4362346525) (lf 117112149942421) (lf 136350985551916) (lf 122055723565076)) (node (lf 97318390292621) (lf 1099004218327990436) (lf 16845438984) (lf 882795692287361060)) (node (lf 69823350956091) (lf 16712130791) (lf 137999850209318) (lf 69823350956091))) (node (node (lf 12013756563) (lf 57730333745161) (lf 3375481) (lf 972878683709308936)) (node (lf 12013887651) (lf 991321) (lf 119859250413626) (lf 90170691190816)) (node (lf 16040468655) (lf 8121032807) (lf 1130534357481406472) (lf 891803992664358950)) (node (lf 175926222913568) (lf 2056413) (lf 1130525565012131902) (lf 175926222913568))))))
set_option maxRecDepth 524288 in
private def p13454 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x165e03880e48b0f035c0b9804f085a04d4096848b0c26174421c889b1121000600185db07ee015414e85870bfe17e406c8695057617ec0ba8603009e10ac21684890916109c23182930002165c1c485e48b2f0fe40af814b0b2e1612300c031047d172e20686108b4f0ccc14986108b0f000c2ed888101ae0a7402a83f9056e0aec30285d902e6013c215842d0912122c213843908c60a4c000889b0bd2057c0a585870b2f05440214003848a0a841328003114a05d42cb85ff01b222222cbc245000622940ba82a101ae22c222ec5db07ee0fe40bb85d28007099415080030bfe175c06c845d02ea222222ec2a10bb60adc2fd821908ba22b41b4860088bb11742cac48b08c60a4a001c0030bb621ac4438595025a165a001c0d70542000c02781730b2d000e15b82a1085a10bc245847d0872117c00188ab0147169c1b485968007035c2ed80030432028c0db85ca8bb7176c1fb83f5117e0cfa462c2170432230430740d387ea0fe406981f70b7d230e42885fc91830fdc14d48bf8bb60af444048bd8572181a45dc17b00ad22e62c4815f0bd922961e583c307ea2292449c189112522de1e583c307ea05fc1d5885b06ed182e0bd860a916b04d430c48a582fe22922f0c2bd0c35174e2f9887d0bc204b42e948b39166181414f860691670a9c150860e82bf05e40af48b1809e22a6215848908ca22a2301c8450c0522be1fa83f90a15176e2ed8880915b0a7c10c88ab84ca09222edc3f70bb62282454c2650585229e1fc8185029e00441fb82b70535172e1fc85eb10fa06142e548a586ee0eaa2edc2b7052d172e0a785db01e604b42e548a39126181a199c40d066522862d283130b410ac630f8313108d05c6158816f02e217e44498602856321f42f285e911260ac243ac2b110e9226644986090546181a423c3f7108d182e449860b1132181a43ac5e502e2180a435c3f707ea0fe443588750a0521ae0db85988b7721ac2dd489f90ee17ba259c3f707ea103418984b2856305bc158489d82de2222449c3f51125226e0db80030522028a30ac8630c090aae155860d054e185244cc27d0585225e1898177836e13fa0bac89702ea05dc2eb48978bc205cc30144218842184228cc3f707ea0fe40ee81e10a0513ae1fb83f507f214640f184ea912b0fdc19c45d38be6221c2e9489386de0eaa158c1770be50ab615882ac9123221c2f8488f826a1802446c3f510ab0fe442a488781e6221a445c0f302cd057e1fc815f029520ae41581a488c311840274889809e1fa616187e90855115e0bf83ae83ff115c0ff488787f205740a6488583120ec2441c05702460e8c440c3fd075d20ce419807901a121fe0bc814e90fb0fe443c4451891e114243dc0210fd9119e01087fe88a701c4075442988ce114c21444578906115a43cc0f90302053a43bc3f707ea0ce243ac5a5081a16a2439c17b024121c61f3886f87f61204247848c8167001c00f80d1016521b60bd883a8907121424144978932125c209486b8b5e0e242da47e78fce1582421c8431089219e1fe83b69087062c421458190ce16042c1406187ee17ac34a85e880b7018402d855c90d304ac098856490cf05640aa85c68aeb0fdc2ba86950ae521960d2844f0375218e1fb829690c3069442fc82b07cd21761fe83b08b03054c2c04037804200da42dc2b9087d11862158489084d10d620083ff003e008406742ab85560abc302442388c2013c211843490b3013c124842f08fa117a21fc3f707ea0cfa219c00d029d108634a86088323013c2198191084210fa42bc187024107c61fc83f5040a07c242ac17d03ed030e061884e90a710041fe83f902ce05ac0c180f3029d21461fc83f502fa08240f9484f87f20fdc058484d83ee05f410a484b80ce00d2424c01f0069046e0c1814a822b0454004811a850b0a1401d42ad87ee0ab415488478c1a1a5430a484587fa210c0be83b090870fe4420c3f503ed20fe1fc83f5107b01440fb483b81e2048241cc3fd07960ef4011802506c10f963ef83e4906f086c12948358022044a419c3f910630fdc05a47f987421062227c7f9089d03ee07d80fd07a920be1eb830307dd207e40f844e905b069c415c4810887123c22144258906109422b81fa9053015419e482781ee004a225c49908951fe624c8440888b069c1fd87f90889209608f81aa90470fd41ee8418904308141da481f893211fa40ec0710339206e1eb83ee90330fe40e481cb033e052240bc81107a9205624284449027066c0ca8056902300340078350901f0404406c1850291202e0eb840a90130f641ad840505d1201e003800f047920160e481cd01e6200e0c18148900307a40e447ff80de00d234ac2b304460a6a29dc3830a75099e133869d04c61a52133c2610d42099c34947fd811e003408b41cd87f207323fdc05301c9098613c82610d2d00de03680368ff3121424840f781ea03dc1ea47f78566093a3fac3dd06711fce1d783b702fe1fc615e805685830a7c16047ef80da03923f6c06d00690fce1eb83f28fd701bc01c47e9891211923f3c575062615ea3f2c1d908151f8e0c2814a88db0f9c1aa8481091e11b2249c15b07f610f423c84928fc310443efc47f0fbb126424b47db85fe0fa23ecc081015d1f5e1e783c706ee0dc43eac18902411f4e16682cf002504a607c81810251) (q (ReplayFast.packedGroup 6 0xd200cc86707ea2254002887d054600642fd85e50bfe0c4c03085ff055221f4076803f0bf2050410c81e48033001443e80190bd606dc30883f707f222bc19884fe8033001400c805f00de05ec43e840107fe0f2c1e1804f019a01d412283710086048a027c06f10910066002887d003221f40b9814300b2013a0b9c16f0bde0c4c0a0414382f60a74153889880b321f40a1861700b217b20a1c87d00ca16f402c85c281db0aec449404f81860a8c43e83bd07ee0f2c1fe83f9009e10b4245843b06ba050c30b85ed0b9a0c4c076414387960ef41fe835d009e10bc23e845f085a122c21d843908561224232887d02e6050c0bd887d0bde187444d812706ca0dbc30482630491050e1fb83f9062605d4076c1b701da050c084850082eb0fdc2f882c3070a153a0b9c3f707f2171c44b85ce82e306141d5415f804600e2077c06901d50016002886681c7007c42540db80461fb2061c0230ffd01d61fb83f9018606dc06d84630666129c03a85c481b70e2415840c38be6160c2de82170bdd017e000840107fe15fc3f3857b0ac60ccc2b4815f019a085c2ae401980021f9c02f8568800b0014440401580de010a002c0050bbe0aec02983f902f2053c0008015008615ba00ac015000a05e41fc814b02a2053c0af8887114a22cc02980190087002401a40198002159c2bb85650aba05cc00c805d08c2010a00ac0c30b62005406b40c38546005642d801480c7018c07140058b4200142c9859901860aec0bf80a301a701bc02b40c38b3a00540db88a10841028e000855e80eb02ec2c54063886a00d2030c3890c05017e1fb83f902ed01660db8313084100fe2fe80650b7d00ce012803e802b0af44524001800200540c58844802b0fe44208000800b00142d4400190ce0004440400587121662000c59d0002001440980d28003005400085a2802b0aec2cf4001856e168402c887d057a035c14e801502fe0fdc1fc8001016a00340918365006605bc2cc400180b221f400082bd01ae0a7400a85af02de22c202cc2b70b420af406b829d02fe0fdc1fc8059016a00340a7805f02de05cc2ea405f802a028c019405980020af406b829d002a16b40b9803306d216e2002c59d002a05fc000840107fe0fdc1fc800500b216dc42780b500f2036c02b4059802a0014000840107fe0fdc1fc805900be224c2d9884f016a22ec03c80da80bf0fdc00a8005114a1a5402c806102de22dc06b8175009e10ac244846500be184c13e888880bf00541604059802a0014030816f054210fc06b88b0802b000402f805900c617042c480c30b6d001615e80d705760a74030816f000a07cc00083f707f216cc05a800d10e50016030816f057a035c14e804f085a122c20f82bb056e0a4c00083f707f216cc2ec8605016a03bc148807500f2001400a859080c3018443e859881b701ac03880d080c30a940bf80db114a091443580610bda17542f8829f02e609f442d80d71111036e152817f057a0aec0b880db01ae05cc14942a580b2018c45c4293853a07ce45885a281b700041fb83f90b66036c2f4417180020fdc1fc85ad0baa036e21980b481af036c2d24033884622b2000c0330001034e28c84ea800701540fb400190ce000443e817b01a60a7406b817111460ab4231885b000505c606b829d054e218c30740d7853a0a84152829f108e224c30a40d3800205ec0b881f301ae230c06941f3800205ec1fa83f903ee07cc0b8800102f621f42ed8293114617f42a985ed0666186a149c8bd052617b415585fd08c60cce1fb83f507f206dc20685028557186c149c2bb0c0d07ce000817b07ea0fe40fb817103e617f4259800110fa05ec0b881f3055621d4149804e85570fd41d585ed06ca17f4462861902de09ac42c41f383e605c400082ab0b4a0ad42f083890c1d07ce0b8800110fa176c0f988750bfa013c0b882938bb60fdc1fa83f9052606dc281840d0c350a4e218847708d6176c19985d283e70adc30785fd0bda08640b781e5809e16542164171800205ec1fb83f5052605c406b80d310a20cfc151417182e200041fa817b07f207cc149881282e30a4c00081e502e211742a9c87d07ee0fd419f846387ee18242f7861f0d2a118a22ec893087e18220b8c293000205ec0f28171009e10ac244846510fa0fdc2a9845d0bca180c2fc8695071217ea2a9c2930c160002259c3f707ea0cfc2d244638712184222ec43108ee11ac2ed833308b90a4e000817b07ea0fe40fb829288430fdc1fc84fe85270a4c44042ab90fa227a149c00110fa176c15e82b705760a8c0f285f90bd218140b7804f085a122c21c846311360a4a151c0d701b217fa0f2c00110fa176c454804f02830fdc1fa83f909fe154c0a081e50bc900061fa88550001000e1fb829d052e0aaa000c0010005085e05d84b2800722d42ee400190ee000c0ba8001111e175a0bac3f705460a7c21040018002000c2ed858702ea18341fb869501ae013c2ed83f507f21fa410b85a7036e140c2e585a8842f096410b824e8b970e242e545a7886211dc235842d0916118c06b85db0b4e174a306c3f707ea0fe4304860d081a140c0db85e90bbf05e4435458781ae0fdc452817f0d2a21ac2c385df01ae176c0b9804f085a122c231888904fa0a4c309458781ae161c2efc5df04fa22742ea486b87f2052c2e8c19900ad) (ReplayFast.packedGroup 6 0x16ae15c84588907120c1f342d7810e0b5a084c3c7103502561bd8109072a02522d4c17b024d1656078812484d3099401f426784d2099a1b2c1cd02ba0d92130c2690d420984351426984d216522b3c0810acd0ef603383bc8b4f0b2c160434f869e004a1f2c3e5081d16960bd81228b470be417f854a8b4300f401d80530016093a2cfc40f0fbe0fa22cec113054500fe2ce827104ee1f2200ec01d007d164e13185928b3b1ed413e87b68b370e5c2804599905a0f9a134c26904d609943e7448f891e0f9a2cac59504f609f43e545958f8e09fc3e4459384ba1a2a2bec34705e10de62be866c8353110c0d4437586f20f141ba459184be1e6a2c7c58f0e5202f435d458f817e02e435a458d87b211ea2c5c58b0c56188405d86288b17162c31280bd0c8d162e05f80b90c4516262c286788b0f0e5c154421583aa065c10a458584ca09c43cb43f187e206922c1c12b025a19c22c0c13101361bc22bfc701012e1b622bec12b0ce515ee22181a68af3025c36d457788160cac11e45758266196a2b9c6f90c6204d43794571826204b43a6456f868e0dda2b6c82307ba0814124456b879e0f4c08140d980fe01ec065407783a2072201fc05d01b202f41898041007e01da2b4c32b0525157e00f855e850b009414240eb85760942050c05301d501de03b80bd0141159e18a80b48acb03ec090456384560f522b0c02f047e0904172828a8abf019c01c455d856e08ac14a433f867e1102256c085010e12b22a9c3dd103514661fc81cf0815140e010803a8857101c20280cd0856032a280c347055113de118823700250166003805889d700ac02644bd87420eba18bc3e1062d12ee1ee824889670f7c12444ab866e0bba253c6eb0dca02ec3554499873a0bb224bc6e901761aa216bc2c705f20b5a234c1a706b611a2226c451089904060bd849681ff03fc08083d4892f03c4091449580e208340ce449180e2015a12ac2bb04a9005e36280170df5123e24b847e891b00b4049448b82fa07ba244c18300ad058e0b1835580d6012204ac34106a9024604a800701211216165829288fb0e5c1db447b872e102a121c3d703b20e64205423b8476002c121447990360f141784477864e0b2c161447385960a42238c1050349087e1e782f1055200c410f823c88df0ca4237422d845a0a4a237c0a9058111b611a880888d70d2c1a4801288cb0b2c155446383261742230c1d10815117e1d4805688bb21bc1f4445b800e044a22cc21b0502093a224c3150fb110fe05680b101020aaa21ec02b009110ee1d6840a88730d441ea4437880e0eba21ac32b0815089e113822507a910ce1d382ea886302cc0ad442f801a023a216c20b081510ae0138048884f05fc0ce442380d600a40b0804888430ae412b441f8572095220ec2b9049d106e0d28419889e06e220bc011047d10361eb840a8803101c1db43ff8436095a023c029008d0fee15d821b04a10fc618c844087df008c01a43bd803e011a1dcc06900910886110821f07a90e26010803486df00b43fe436587f220121b1c02d0225098613d826086c30fe4400435f890a11c218ec48f06390d7622d845886b7116c224435388f211ba18cc49906310cfe24c8472866712541fd431d891a0fea18dc49107f50c6623d83b8862f0fd43fc42f187b20d72177c3f508390bb61fa841883930fe40e442eb87ea105a174c3f508350b0e1ed82ea85830fdc18c42b187ee0c6a156c3f706390aae1fb831685530f641ad42a787b20d8a152c3d906bd0a8e1ec8360853f0f6c178429d87b60bb2149c3db05d10a461ed82ee84930f5c1f841cb87f2072a0e3c3f9038d018e1478062800300042ba424587be206a10cc2230fed085e01187ea83e700042bf41e5800215ea0dbc0010af105de000857682eb00042b94173800215c20b7c0010ad5050e0008568828300042b340ed8002159206ac0010ab90326000856e818f00042be40b3888e11e421e407583aa0592032c0c90812031a031c88d0009017e02781f1000900fe2138489086d00162cd800507ee0fe401f80b5000e1fb4051403f880200fc10981ac80b3003c120404387f221fa01fc005007e0fdc1fc80b5000e010a027c0010ad9010e0388035014500fe00280a30ffe008420083ff07ee0fe40594019821611b2002c867003216d4002887d0b7603b42d982a70b6216bc0b780010ac216dc2dc8263008600fc2d5404381aa019444440198086001400c80590bea00042b7806d10fa179420083fd01b600d42e481650042007c21a81530b1e013c2c24059800200fc2b7404380320164021806d00c5010e00c805900da00140218401041e00f401a800900be0ef41e583c3036204941f7828306e1017e02c8005003201b401a80090fa9016602c81b70086006402f885c80c303c43ea405f800a21f402f8069000215ac20083f707fa0fe40c487d501e215940b28153097a1fc43f3405f800215ac20083fd07f2059c2ae81550975016600c800510fa010c000856900da178c20083fd01b600d40b28021003e10d42c685830b02013e05e84a08087220400280190086013c01fc07102f600fc0048882809f06dc000807107ee0fe427b87e7057a22ea021c005003221f4000856900860084011801f086a20e4012858d0b8e160c2f380bd0be20d4c2554043800221f42b4803f80e2))) (q (ReplayFast.packedGroup 6 0x13f406d81b702de03541648155028603cc0a644fd842e170a249c1d7019a03442bb8362891b12341cb85ca891b0e5c1db85ef091a03b418f820d0be60b240c282f7092613f22f9c30d0e2503d61e880f50c3517be1cb85cb0031123607681d700520e5c2f9848d032e043c2f78166892704140c683b9027e124a246c0ed08b61234076845b0be60ca4014831a837b04fc0de445b801a116a2f9c5f30031052e01882a881db075c014839707b217ec30185190816185c070830d007a06dc06a80ed059205640ab816f028606540a5461790660332301c60301c20c7c1cb802903ae17ec2be8617030a0b241c988710a570bdc29546178c2e00f418687af0eb204ec33f4617872e184610683b6860313c418084fc8c0700a4301860f86520e5c17882a70692201c11e802f0635180e1cb802903ae17ec00c45f98bf21b722fdc19702d517e632180970e0917ce0d882148bdf084c0c1814e8bb3041c26f45c38a9606da2bbc00d106115c646080048aa30cac2fd450f8fa617ea241c3310aa10d561f3848706ba07ec0a9848282c3061c091402982c20d541cb850f0052044c1a582a88757062c1d5445588aa139a262c107098905861aa839702c20a9a287c3550c15138630782ac82c305841db42fb827e0bea268c38706fe13ca1a7c34f0cba15c43a14455827e143a1aac02b08aa0d5423e44c784c609f433c442583be1092247c4d1070213921f2c4e107ca131c247839f09c90f961f284de88df014402983aa85930b240c2434f88de0d3a22ac45502c211f22a6c3ab076914b60c4812288ab00ac22a4517836a14463ba8759025a19fa247c3e5091e13360ef85b288df04dc095866688ab07641cb83d905e20f2c1a4857688531a0c3c481310eed106605a848d00c90e5619587d30026022c16143578ab60d5c2a643918a3e145c180851086af0c0429b434f8ed615c43374221834608821a6c02f012501ee03d807d07a90bd617a876b026a19ba18dc0b500c90c6619482aa85f706940ef841885eb04cc09e8666818b0764062805702fe059a0f3c1e700ad061617a818485930bdc17d84cc830b0bf429641798516170c01a4149829206140bc83b4858b07a410983ad05d90afe1e4822d835a09220f6c1ed07520bb2077c32b0585006600c80ee81970d341a740198032032a0fec10d072a0fc4162810d034a111c1ad8353090e0d5c11683e88197032c2a241a788520afa0d0c3a91026103c02b40cb819603be18d8540819713540658343021a069422080ef0a7d067e2f985b481df0b2418c40cb8152074c07785ef019503be07782cb0c2611ba077c5f906860ca405481d30c0606840cf80ef004e072c04180dd03b6069c220844308aa07f42ec85168197074c054832908de0f4c16580cb0721131e1cf84c68bf31844237c329015217e42374611859618420e0c06d01a1067e0cf81c10c2d188e41182bd0b69180e0e98603072118861db80c30511187e11382568c2f203441140cb8012003430b40278196033401380928c3b06242b2461b855200c408945eb87f217aa1c5c7e107d10c46188838a8c330c1c1f946178126033a308c0a90652074c3084615806220d411e45f98bf20ab2301c009001a180a16ac00d00220b5216bc08705ad184e0d684ba8c230f4c16983910012180a23dc05306790c6e23d831a8bdf07a42f7447b865211ea307c2b5052917961d383ae863718142f283210636205423a84d48c1b0e5c2be4321864214e2305c397054d0ee61c984d2819f032c1dc80ce8c130024008823c8c0f0e9c19b460587261352295c37f070e14aa301c09301dd17fe2f881c68a97152c17b82f48a97152c17d852885eb0bd429a45f38be6208a2fec2b5056e174a2fdc30b052517e615a833c81df074c07745f5809203420e4c5f1039117ce15e83368be3067c0d080128bdf07241e485ee81df032c07780ce8bdf07a440c81cb030a0bb22f6c055066d17ae0e3880f07a917a60f482e88bcf087414a44d9872613622f2c32b08f7074c1ec83f908f5103e070821286fb0f1c16d881a86230df41f3887108fe1f74188840e8bc70ddc1b983eb8576093a0d4c1a907d511861cc84608bc305ec1d84391839a200c0e4401986860e4400c438b86fa0e2a2efc10709c108ae1cb822a8bbb0e5c1d745b98b72052223ac1070349109621283e6871711d41c545db87320eba2dcc34b0b71103e1cf840e86430c8429f45d9858e0c6222bc457076d175e08282f081d30c1c40d407180e203a2234c82b07d10b5e23482d68bab0f5c28c45d387ba0baa2b1c18d076908a611485628ba3111426bc39109ad08ae008800b0455167602a80530b390e2e1a2839f0715173e15b805689af0e4c26b459d833a0eca115c22b043a1672192c539064a12a22e6c463076d172e0cb83b68b9304ac0fd45c7843a004a2e2c22305660a522e1c287004a0a2a2e0c3d908c30fe423042f383aa1032116c2f3045916fe03c808e8b7b0034007814f00aa0a6a2ddc48d016a033a241c1df07ce207c0dc4475890611d2133c34707be0dc20d4c1a909010986133826080330e0c00c444f8016045a1ddc3bb08150ece15b83b2837b06f422781a48b7303cc15145b7830a0ec22dac3dd05d116ce283839f0a1516c6036803c8b2709ac2c945af82fa12421b0c1cf06c116b615e818500ad) (q (ReplayFast.packedGroup 6 0x4fc0dc41fb873a158c0fd4301860212043ed44718706155a21ac1d307f20f6c21a418b8316015a237c1d70425117e07d8122804b009401a40ff81fe053a197c32f094d115629181dd0a19114e0f081e309dd10de0f081e309d910c604d809d0da503f600880fd01ae0902214c5f707ae0f6c184442780620902212c2bb075d095e15d82568827104c3ad8777025a1a0a209c413026a04bc32e44138e8604ec333440b810e12ba17ac2f5085110062008735026a1942200c13b025e194a1b2c57306ca18cc09886f480ff01fc0564365882604cc317413986ca04e4205840082730d9409c813b025e199220cc26504b61a42019c06f0065105e037803c85f70f3c1e382fa882704d409e86f282af0f7c116415582ae0554378437187920f441b8403f84d600fa208c4970dc502f635b8725017a1ba2205c135027a04ec3a040bb8b1e02ea200c5750cb1072e0e781ca87cb004400781a287670e64206414783a20ecc0a385fe8767004c05581c882bf01b40af439f8216041c26d4391814e0eba1c6c30d0b520ec20e2c1c5089217aa1bcc3db03b210d21b6c009082d0dae0c3856486cf042c43040a7857a029a1b2c36506f2198a1b2c365026204b43a843658e9204dc3b7435f880a101c066435587b60fdc193840a809310142048166803f007c024433b805e0a4a0dcc1e303710cbe1aa832f06750b0603c807d05810d5e195829086ab02fc19d41ab823e06aa19fc33f0eb61e240958776867f0cfc09c812f0ed50cfe3a681330e8502ee35686ed01761b9a19dc6b901721aca197c0bd0e4d0c6e31d809d0e1d0ace31b809d0e1102be18780ae8467001c15941198062004c11981188567003c11f42218022003c110418187360aa207cc11f096d024e07c818102410086010809284470acc111825680eb0e6403a43118802084a186c189024d0c06043857a85f70e841b8411980620462164c40905850abe1b583670f490a6619385a6851f1ebc3d183690ee906ee0ee81ba847b118400c421f84be1f020efc32b101506de11a8586835707740d5418d872e061611a850082ff0fd42c640dd873603720b5c327090905a6096858082a7008401c410f872e12f2062c3a708bd029e0bf849080cf07ac02b404980ce0122050c34904660aa202dc2cb059e02d2014c0a700520764062805b02a6043c05081110656143a094c2990009016e02d80a1035e0644027832b07b20e5c3f280a681bb0d2c08782f0818b028419582ae8143029c1cb80dd0afa043c08883470b36076402d802907b206d401d804f08160764403834d047a086c19480c503be028423140c5876e07640cc815d10da0ddc1ba83c9074603141b240dd80b606d405381d900520e5c186812901ba0414088810f0076077c0c6810102d2061410f81b70a56109418040dd83b20372050c0a1063504a61cb83b7014e05ac088810f025207641cb82a906920a3a0b5c60b0253029c186805b036a00a41cb8129022200ec1db81010a9605a63ba867f026a1eba094c807069a06d40ec816902d604a40cc803d05f604a4164845300c90bee18683570a2d0b2618681c30a220b240f0839085931d4c3b8812d0ce90a5e14b800481bb0e5c06e42af814e0e5c2e040dd81ba0a8e1a580d6851f17c400980a506c908ae00980a50391087e1ab846883bf059c2db814e836f0e442344153872e05a40b582a303260d2c0a740dd82d205ac0c9814e814f03741cb857d020a029c02d801905fe136428f815303bd056e09f815a81bb03742ad8537036e0e1c42f40dd8032016c06e82ff014d07ce2bf863c83bf14942738455031e041c218847482db04fc23a833f0719029e2a3805b072e029c2be8105003211a428f8153843e137a053c01900b60374053839707d212042218471054d029e00c805b014e0376115851f0bb2087a053c0dd047208cc02d816d072e0a3c0a982cb055a029c009834b07d2120422185d70349054e1f4848706ba120422884430032145426a81f309a2077c0fd81a502a606e20f9c3e90902110c15781df03e60692157c60509fe141c18884f0851f016c1cb859d0bcd08ae24784c1099213940ef8345073e104424d849d093e110c1af835d034a17241b6421f85f6142206ec0dd0a8907fe23783b481bb037423e41f983f21e0c36181570e9d07e60fc815302b21b020fcc6bf02aa1d2a0f9c38b06aa16ca0dbc5df034906a6011803a81bb016c06a818d02da00a41cb81b703e603b40fc821f086e06a406e81ff07d106a600c80cd01a201e404180b506320cbc11581a9070e14da0d4c3e5020e06a2115c3e90b3e11fc3ee84cd082507e602d83e90902110c26281a483e708ac14a40d580aa03520dbc397036d05b60b6847c836f166c30a857c82db05b402d839708ae20720c8c025007505b60b6801900520cac194845b083105b619580190052183a076c46f084d035e1cb82f081ab014c0ce405b83ae07e4014839707b20354195851908160fdc0768151032e17ec42981670222043c002814f114e00ec14783b302da07cc0b780c900020cec157805b01ae0642076c3d9072e075c195840b07ee03b407081b7108600141d9822b053506de1cb819510a200142e783ae81db0f640eb8617081503560eb8029072e0f64076848d0a32102c1fb80d5032e214c0b380050b7a16ea06ac493061a) (ReplayFast.packedGroup 6 0x6cc044816b077a065c151834e81130d0c04480fd067a134a1a7c12507c60d3a044c60d054604940d980fd07ce12042218599011211d4250819702d60ef409c4343831a0d0c0d983e302d601d40cb855f01260d3e0d8834e868703f426a833d820e2182199c48f027604bc3354247807e0a2429341838b5211ba023c39900a2064c0c1804683f7091c1c041618af21902091c12302c207ea05dc0bb04d6162a08dc7e302360bb2198c1550ddd077621b81dc861307d40e3427384e6191214bc255075d09fe02a81f483bb142c0ee852084f70fec130427987ee0a5a13ac3130d3509ce38380970dc109b6136830904fe09cc13c868a84db0c2413d827504da1a8213dc69104f61f02184c309066209bc13886a286631a7413b87ce864721a40a043098f861ef413e868c826f21cc42b8212826304dc2c1865f02621d3a09bc76d026e1d1217fc70d02621c3a160c21900bd039602880e4819f0b0429b403f807e033a17dc17702e6096c0ba426984d20bec13e826f0ced0bee34182710f3d0bde25282f6859f134416785910cf90bde34187ad04ca1e92167c58504b619da143c7a70ef20da43d842698f5a19f413b879a849b0b3c207421d89520c8c29f41fd859607bc10e82ac83f7062417641ef8596138414c41c1807a157c28181c083970234045846a838b041443041bb8902110c1cf81a4836703f41f181b30e2d06861fa836081bf12d406f851a82f7070c0e2410183ae0682040c17b020101ee20283fd07aa01ec04040fd81fa0dfa0c6c2350c15061e1fc81fc82fb0f4c1e48565037503f607e818702fa0e8c2314187890a03f20bec5db01f905961e0826881fb0dfc1c3816501fa006417d81ee81fb0bfc0b28019070e03f40c6832b02fa11c41f4848108a2061a0bec2f70396141207ec0fd062e059400c83a1070e0bec0be40fd81fa183408282ff08d106e61cb83d9101503f61a1847102ca006407e835b07160fa4240848708a20d740fd8383030f06e419940fd82ca00640fb836b06420c7c1c383e3022a061c1d1824d06620ed4439800901fa0c24143418783ae0f8c409805708320cf41d285c505560f1c1e7818706e510660eb83e31026015c1d28375030f061c1dcc1b1041d07be1d0831702fb07bc0be83b486d70bfc1dc860d020a11a217dc3f507c212f41d0831708060ed4409824d06620bec1b541f780a2014c07081f709810ee626b834308b90e0e1c184ee86b70e0c20c43338706136a17bc383097d05961c38439031a1834082832509aa11d4234835b05ee0ee41994047808e05920bfc17f005112c61c984ca870f0e1c293403f807e164c343826f0d251296263867d04d61e8224dc25708420baa18ec3470ade086c2f142a5854a0a9c1e7831c82f3126c0bc437f86fe150a24ec1230a5a178224dc257075d059e06f84b6808f011c0b34239847211aa07ac3d101e9125e0d48191054d03d607a82f08927204403d44918016095a180c3010a9111ce249854e88db066c1db41d583aa132221cc3830a810d0e17b853a86770cec1614331874609341ba431d880a0a4a160c3310a5d07860f0849709d107860ee81e083bf0f6c0ef41fd86c200620e5c34303f9058e18e84810fb614d2017c2c1005d00ae068802b02c502a607083370b5a02a40e542b385661bfa207c567081d082610480a6882308840d18438881f089405a440187ca126a1f8c1e907e217a2025c06b00950fc630382ec856310fc158434182160d041f843718f8a1eec1898730858b073c162851886370c9c239412b8c7204ac31b409d89220c6c04e82b3025618e21a5c4010e72195c096873c826f04dc33442df85961f6210fc1cf0939033e06786a1043e1f22134c3d107920f341e983770c3a0dc2067c269081e1a5a040c081019d03c61e283c7060611b2016c3db00f60b7c01640bf869603c417840b98172104205ec4b1066212e205cc0bd017e02e435842d38d8a02fc39f42d183a2071a009c2d305a2004a00ec7190e3e1abc37e86e10e46007438e44938662155a232c1e908ab073c0e344538eaa04bc3b9415582aa1a9a053c2ed014e0ba2226c39b08a6037427b41bb87920f441b941ab837611340d541e183c213d2042c0850949114e154846b02220a9a03fc07f102e02b220cc45308a9103e1318418877f075c207415b8726056a115c3bf092501d60cb807482d70e640b54225864e11920e9c1d3045505ae0ea85fa81e7086c11282908093045408b80f3009100b60168826805f023c048802f02d513462c487a089270f141e883cb0925032e046808b01950de60c38126847b0ca411e436187320de218ac3d3078e17a418a8360804f02d40134101824604041a582f0899b066c23e4335866a10ca264c399032e12bc2fd406187be099c2b780610af90ffe14683ff05150e061c0811f0efd0e760ea839c87230e441db42fd85f20bf429444c587ca089a24ec1e9093a17a2260c81308dd12be08a81170732222a253c2bd0679127e20a82bd07551276108820f014e0bb224dc227049d102e042840a892f07740f1851282e305c41d581c68927089c12944838906156a248c49109261954096873a892704dc095865289231cdc32881310e6910ae1cc842a891f1d1c09a8660891b0e642e5448587320eda23fc00f0016023a15ac2b500ad0e760cb820e8373)))) (q (q (ReplayFast.packedGroup 6 0xf141cb82f107c20f740d78595009103fe1cb846d018a0eba077c05503d60ea425540b5820e06f2051c0ff05aa053a04ec07505ae14e204dc5a1007a01b43d6855f0d8a1e9428181910df61e7c169801a81330f840c4811f07ba0f84041c1c50ab1018e10380e680bb05843814059835e012608f8558805f0e841da4025848a00bc2a98025007a105c0ff4025809201642a983f3005e038c095816b004a06940c78389006a1b74004805d080a101c031837b0816034400c820d029a07e426e406380ba101c202802f07e601242a9818f006a002401281a501c604ac0b583890dba12b40688019041a05340fc84da80bb00bc2a9818f0315012601783970aa6012202cc025034a1c82024c479031e0fba017c025005e0e5c40d8479078a052c2c380490c1212340894049805e206c1e28587072e08c42668178805f0094017823b0092086c1454049804a00bc02c834d048200240928098805f0a34012826d091a045417e853102161c22012c02f02620124017832b03ae0fcc40d837d07920f141ef81fd01de0cec02e80e303220094233887b045e0efc1af8183072a05b40e1810280bb206c1ef806303260172031c02f0656206c1ef828b030e02d202ec3f30092206c1e283df01ae0db429881250272083408582b2809300bc19581d700920424149835903fa206a024c02f022a206c1e18360805f00bc03180e30352008c06180f100920dbc02e837d0585018e041802f10360f0c03183df0b2a026604c83f280c7018c1b782e706c60d641794083805e206c14e83c7078a20241b7402f805e0a74041838908ce014402982450601020e01782a501060acc04d809d032e0e7a04dc24503a9020e1f98063041a03940908138805f0fcc0df802f07ae07840f380a30136020c173842d071e0874222409b83c20fcc0f3809b048a16a20f3c1e710360df41ef8379024e049407280630592084a0f3c13903c3154c0128245031d06fe0df832703c106fe08481dd052606fc0f0c7f510350776224833b0b7e0b0a04cc099041a0af20eac18300c604920dcc62f025e18b20d3c37b0815069617c8538826304242b4412b8256045204dc099041a026c098419384c220dc136418386f2060a0c7c05100a6066c2a6418b806a002c0bc40b587e6206c1e1824303ae07f41ee83c703ee02d4005824b006a0ffa05ac22303ae095c2108319076a083421580b5000e01e42fa418986f216a4107412b81c6008c0ea40f381e6093a053c5af014d000600085708137026c095809b0c7505be0c983a9076105b601a883d0aa606c2047c5fd0529017602e829e80f7101c03d401b8036023a094c3f7000204a2082c48d045a0f141ee83df01ae07740828543034a1104225882482b705741db4061848a0e5c2cd80610502086c0ad857c82ab0c0c2a2415183ce06ca0a5c14b05e1051e1a28146816706bc05940cd801e1d6a059c70b0166156200fc01f0199047e08f870a806300c411f8303084d04fe09383e10ac9043612b83e50c3d02ce1578286811f0a8412d804080fb03f42ac405d8122023c03e8292808301740d3804080eb055403a851502a20c9400c80b309f101d60e2831f064a0c841fb81b90a820c7c19281d706420fdc03a840d0a8901d619083250806151411e84f9021a076c0f1854700ea208a086c155021a04fc20d415589aa0c7c19083f7064a090c0a1c1c50a8905060d88210802715ac009411d84f609b2064c1550661018e004842e80bf0c3c19c4043898200e60708056801f042c08384e28003002c1fc83f500720004007800500be20fc001818b10b9003e1fb800b001e004434a85c705f500060058039009e0624005803907f200440b78141000204740b64001801600e4008818902de05041fb83cb07860fd41fc886703e2010c02f80630192050c34a800103c20ddc1b48197027e133a0b7c3fd10e62214090411d87960f0c08e813306ee0b040b74189801600e4063416d823e13ca01cc3f507f200e4029883d04f1056e1a383df0bc620ec02a8189049e099a0a3c39302d902ce0c7810702b602cc23a41118222051a15bc397075e157415b85e70b0d0c8e20283b6819b034406680790041059e0b3851c8603206c1ee854c8197032c1ab42ff8cf61a04189864882d31004127409b813605a436b40998bf210c417f80990c690bfe2188626844f089c24d409d813a04c2096c3330ed21a940968780857b0d9415e82ff013618ec099863885ff0bfc33481330ce10af6390809b0c890a8e3bd8685026a1eca14ec109053909561bc830d104508e620f825505d508461518210845708ac41b82a8839708e40e542a38b2e083a0aac6a702aa056437b40f388fe03ca10ac84d042107f61e183ba83df00442274069822a01a20e2c0fd038a01a40d941bf864e07f20ddc32703dd05ee1fa81de81e303c4417407f909e01fa054c2bd015104060df817a80eb0e9c080402f864e00bc23b406981fa0d9c0dd806905460224180406983760f8c03a816b036208541ce87fb00d21222151c19700ea05ac1b0818710f2038c191816e837703f404481bb07cd08de0eb83b884530f9411441cb879e072c1ab41d3846e08c40e94089811205fe24681b2811302240d982a303ae0f8c0bf42a385460c8407e860510e10a8e044832903660fdc0dc417f865606340bf40898c1a) (q (ReplayFast.packedGroup 6 0xa40178335002e02540478043105e01fc19480ad0062204c0eb8183022a130400f8067076a01cc20a804500260c62056c613001901fe056800d016a01fc1da84150c2600c4188407f801a0f7419a83ad00fe208a05ac7f308da184a056c00d011e0f7419a82e9056201fc1914043801a0f7440d800d07ba0cd40218823076a01fe409848a808700bc00683dd060e0b2c0478225082a0ea419a8029064e0ab403f80430c25027e1fa808b0245023e1ee83f50176023a04ac00d008312343094017801a0f7408d848d045900360178083019e003408f81af091a035c23a844708820d4c2258095104a03740ed8017008212640a3400d819e00bc04185a9061a049c0928379001a004417682ef0bda01040dd809f015a02d40d581a1046e130a017c02f07c20e840a1856d045903a60d781f281bb07142aa4061838a018206dc1c502a9003e0e2800e81af071426f40cf838a13ea066c2cb0a7d032e18d853e8173032c04040b3855614fa04cc2990a7d019610c83eb044a174c239403f807e149a023c25907ba08e401482550c26011c2468064808f184c1ee823907ea011c105856d082e02641708246808f00a41da849f008e0c42034c623074e2082032c39f022a09641ee85b50bd2076c103820509f204e443280e3050a140c04f80b900ca01a425140218166008205fc79d0f320c4c3954069819a01a4137825b0d9e1d940ac879280d301a405f82630d9605643b040cd819a033c12e878d0ebe056436440cf8f2a1d9c0ac86d0819b1b343c881590ec5031615d80a6817f1d740ac86c6817b192c189868880d31e3c131878a805b01a401640bb80d208a2051c069014502ce0348492815701a426240a980d2089a053c06902d10296034817c80f701a403d409b80d20b1203fc06900fd0266034843a812701a4110408d80d20402045c06901f502260348564810b01a407b408180d20f5203ec2690a4d01ae1678526802b00542d2406980d201aa03bc0870a7101b61b4807c80d710a41eb83db0b4501a61eb81b0808301a402081b280d300cc03483dd0aa901a61ee83e10ab20d04163853c809700c40f481cf00d217a402581e9039e00c40a04069806207a40e7806901520bb4025c04b046d01a60f481cf028100c601883d707ea0f742f483f1062a087c0f488230152039409f87ef041a00a42468115027100c6014806b00d200c420f85270b6200fc1ee802507ae0fd41b6823b04660b6c20840478976011c10682550b6204e2018c02500d20f741eb83f504aa12ec10388230c46043403680db03de00c4144406d87ba082409c806d018901ae2da8207097501a618b82070965018608a80cc808300cc020404b841a0262023c15f03de03ac300824680831234034402d87ea08a414d4029806600b401480f1013900a6023847d00ee082c1cb804b008200a401980f5092e00940ca83d900c20c1c1c6835500d6033c21681df05460b8c17085470b72078c22a80850dbd01de23e8047008206542598127023e14ca025c025040608141248619078a07f417082a88083011c23e804b040a0102025c397092e018414b82f68083012c0238025056e0894014839708fa125c03581df0082018414b80f5032a00cc1ec8495085a0b8c17085b908aa09cc05880bb017a040c38d406b809e07c4094404b808e01261838024808f055c23e80290bba00cc076402980520412016c4a70bb900a6014802d08f60e6c3f94029805a0744246839b00520bc40c080470092012c18e83c907be01ac10d824f07d601541da815d061101ae0d7870b03660dd41d1846300d604cc3c3878504c614d2035c09b05e9012e014804700920e6c17881d1091a08ac0d9804b00d6028403b815b057e071a03bc1af060a152c147855880d707441cd814b05e2056c2ff404b891a00b413f83ab0bb9012606e81250736052c0c081d101ba215c04981c70bfe086c0b2404780520604118839b05e200b40e8848d0092012c088804703e9012e0248029036e012a024c029073607440c08231029600b42f8844d014a07340a280dd03a612340fa402987360f4403582d102b601ac01483d1010205fc03b844d015600b4246818d0092120c0d7871481030d241a3825307a201ac1688145078a0f3c1fc848d07b2117c0d9822d0ab207ec29a402987a201ac03b83c5005a029422681cb01d200a2035c02d091a09fc1e88347078a0fe41ec861f068e00b40e883d102e20f14246839b076206640408151045a02ca02cc5e50b9900b61cd84bd073605bc06e8121091a00b2025c3d9065a1182024c1d107f20cb41d94033821e00cc07f802d8c2600b2019c397017e043c24e4017802e11f2016c1b300b1005e02483970142005c0c28235031a126c3104017872e02842f28295020e00b400b832705960ab4112830b03b9005e0168017072e0ebc1d08107043a00cc185811d00de054a019c4b102c500b61cb804901420fd4019808d011611ac06b802d055100ce0538397008200cc0324041884601ac21e82a68067041c1cb85e501420a540538109002e10d412681f30066154200bc3970bca041c050824f014e042402580170a6a0e5c2f2845701a60bda00bc08901fa085c17b87a50f5a1bec362801705420b4c02040a7872e01242f280a6821303fc0da810781fe184a081c26b04ba1a3a024c0ff0366) (ReplayFast.packedGroup 5 0x3e0c38219003e031405580a7083a094c02a80590032003c02d80b8803f031c0b9803102ed006600c801f004200ac01680710c9900ae3dc83130e5d008602180310179007e00f804300621a3a00fc69f005a1efa00cc06d06e201140394013808a011c3db40058286075c25d8005042a123400c400582860cac0018249078e0a4425d8025060600dc010805f02860c0c03582190182015c033400382860cac0eb801302f610342ea80250606070406380610432116400180048027050c009802b07fa0cac0eb802505ca0ecc0c3801f087a03441da83a3074a00e2009c1430052004a015c14300f20094172832b03ae0834015401382860094181836d046601e41f683fd05b6061c049801280f3050c0128303096620dc19581d70382010603f804100f21e9203fc0410cf101ee259814280f3010c3d040278052050a010c0cd004203040708099004e20a415a4059819a0162033c2dd0182019c02c4057817e011417f404180ae0104025867c80af015c34140738e661f4418987cc80e31a64189869e801b00340ff406780ce1ea2037c079015d01b635282750c9d01a6021804b0c7d019e3d583130e5901860ba804b02ed016601080b280af011c3d6404d84b6149a025c2630a4d012612f8526808f0994293404584e2149a021c27d0a4d0106135852680670e14293403184de149a017c25d0a4d00b613b8526804f0ab429f4021864e14fa00fc00d03ed0076006854c801f0f34052400d801e003200bc34b04e6005c04b8637025e18e200bc1b902761b52007c00f07320162007c00f07ba050a007c02f0066003c00b84050096026a00bc1ad04920184041837b01b9003e0f685e5076e034c017800f07a6027c00e80330c26005a00ec3b70bd2066c3f94017822a06bc209400f805e0fd40548017029211940198115005e048c309800f035e1d5c3ad806d0e15005e0f6802f024e00cc00b82eb0bd210cc00e83b701a606b408a8412803b00cc08a802f03da049c1d681ad067d005e01981ed0032005c0f48415076a01c406a80d30022002401783f50152091c2b0836d048220bc074401780320bb400e8407002d00760088009038e02340e44017876e00cc0f681cf033a01bc1c88011005e0fd405482470ac202d4074401383460d44040400d801a0f7412481ad001a0f740178025002620bc29380470491004e0068049001a0f7425d8069002600b401283f501de028c0188029005e0cdc0cf881300ae0bac1008041076e101400b80e3050a008400f80b1003a045401381a70959009e06484d4802f01cc00b84eb009a12441444017880a0114013881101b201ea009c00d07ba))) (q (ReplayFast.packedGroup 4 0x3c04481388027050c002802500160fb40a1830303220b9416d801308b2086c2d58055002e09cc019802900c9005e0f2800f011204b2009c19104e601a402e400f88b6021408c400b828600140128303032212cc41b8040800b050c0128303000a140c01d803d082e1684004805100a6002c14887d70039002e0a180250606001420b8322800b050c0128303000a0fb403e4005828600941818005000610240e7800f007e086415c8059087e0062002c1430492001420286110286009400282d90606007c0168143004a0c0c01f814300260094181824f0022002c20280a1022e0b8c00b4013828600942028303084a00fa002c14300060094181803f043203cc15c8059000a00640378290800b050c01280030ff60c0c16680cd05ba0b7c002841d007d001600c8219000a0172007c01f014e00fa002c005008600c40258686800b004c348804d0d2d000e0a1802506060cac0eb800503820fb400180210056003c017804d008a1a5a017c7c900921a82007c143004a0c0c001800507da0cac0eb81c1001d00ae34887c1008e003c3db402182860094181832b03ae00140e083ed0006008401580430096003c343402d811604da015c68b026a04ec09e877d0ebe21b43c640218286009418180030656075c00281c107da00b401780310d26) (q (ReplayFast.packedGroup 3 0x4003800f0e22038c14280b70012005420b870b05061c5c229812f0eae006c35e40098002001c0058009024a0cfa005c00d0069001e01380e30046045406181d9095d0006007800101b6004c03d80190abe140c01e803b0016014400380af024e0cbc07c870a8033003c00080db00320b9403e4019802607ca000c02700f6004c04880770dd6000400c837b0df5000600081668033000406f40178c32050a009c00101cd003e1f981428017064428180ca800706b4000c1430052123400080750006021c2e8400584a201aa001c539000312340a18005004a0c0c005819107da0b6c001801300c608343fd80e50002) (ReplayFast.packedGroup 1 0x300f6000400780db013900060008007004e013c002811506c2005a002c007004e104c093812500aa00441b68004800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13454 : (runProg 6 (evenMask 217) (s13454,get4 s13454 0) p13454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h48 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4525 u38 38) u48 48) u102 102) u112 112)
  have u67 := (R (R (R (R Z4526 u38 38) u48 48) u102 102) u112 112)
  have u5 := (R (R (R (R Z4527 u38 38) u48 48) u102 102) u112 112)
  have u69 := (R (R (R (R Z4528 u38 38) u48 48) u102 102) u112 112)
  have u12 := (R (R (R (R (R Z4852 u38 38) u48 48) u76 76) u102 102) u112 112)
  have u27 := (R (R (R (R (R Z5457 u38 38) u48 48) u91 91) u102 102) u112 112)
  have u43 := (R (R (R (R (R Z5718 u38 38) u48 48) u102 102) u107 107) u112 112)
  have u53 := (R (R (R (R (R Z5734 u38 38) u48 48) u102 102) u112 112) u117 117)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s13454 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1633,(R u126 Z3199 126),(R Z6596 u116 116)⟩,⟨(R u65 Z431 65),Z1846,Z3859,(R Z6845 u28 28)⟩,⟨(R u65 Z856 65),Z2256,Z5560,(R (R (R Z7192 u11 11) u28 28) u75 75)⟩,⟨(R u71 Z1167 71),(R u20 Z2676 20),Z6048,(R Z7630 u116 116)⟩⟩,⟨⟨(R u65 Z63 65),(R u65 Z1695 65),Z3326,Z6713⟩,⟨(R Z621 u5 5),(R u7 Z1984 7),(R (R Z4926 u38 38) u102 102),(R (R Z6876 u104 104) u116 116)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u62 Z2354 62),(R (R Z5637 u48 48) u112 112),(R (R (R Z7288 u11 11) u75 75) u116 116)⟩,⟨(R u121 Z1280 121),(R u120 Z2856 120),(R (R Z6212 u11 11) u75 75),(R (R Z7749 u28 28) u104 104)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z1763 u102 102),Z3563,(R (R (R Z6759 u11 11) u75 75) u104 104)⟩,⟨Z679,(R (R (R Z2054 u38 38) u48 48) u56 56),Z5233,Z6978⟩,⟨(R u53 Z1038 53),(R u57 Z2509 57),(R (R (R (R Z5732 u38 38) u48 48) u102 102) u112 112),Z7490⟩,⟨Z1484,(R u121 Z2953 121),(R Z6332 u104 104),(R (R Z7810 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z1823,Z3651,Z6803⟩,⟨Z798,Z2173,(R (R Z5297 u48 48) u112 112),(R (R (R Z7051 u11 11) u75 75) u116 116)⟩,⟨Z1114,Z2611,Z5968,(R Z7544 u116 116)⟩,⟨(R u27 Z1560 27),(R u121 Z3055 121),Z6448,(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1640,(R u126 Z3209 126),Z6644⟩,⟨(R u26 Z459 26),(R (R Z1867 u104 104) u116 116),Z3866,Z6857⟩,⟨(R u20 Z877 20),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5570 u48 48) u112 112),(R (R Z7211 u11 11) u75 75)⟩,⟨(R u71 Z1174 71),(R u53 Z2735 53),(R Z6084 u104 104),(R (R Z7695 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z67 65),(R u65 Z1703 65),Z3380,Z6732⟩,⟨Z635,(R u7 Z1992 7),(R (R (R (R Z5005 u38 38) u48 48) u102 102) u112 112),Z6887⟩,⟨(R (R Z969 u67 67) u91 91),(R u126 Z2384 126),(R (R Z5665 u48 48) u112 112),Z7300⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u120 Z2860 120),(R (R Z6232 u11 11) u75 75),(R (R Z7754 u28 28) u104 104)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1788 u3 3),Z3570,(R Z6769 u28 28)⟩,⟨Z700,(R u57 (R u43 Z2095 43) 57),Z5245,(R Z7011 u104 104)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u121 Z2541 121),(R (R Z5768 u48 48) u112 112),(R Z7499 u116 116)⟩,⟨Z1496,(R u121 Z2957 121),Z6368,(R (R Z7825 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z1827,Z3715,Z6814⟩,⟨(R (R Z808 u79 79) u112 112),Z2183,Z5509,Z7068⟩,⟨Z1127,Z2623,Z5984,(R Z7564 u116 116)⟩,⟨Z1583,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6468,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1655 u128 128),(R (R (R Z3233 u59 59) u61 61) u64 64),Z6664⟩,⟨(R (R Z489 u76 76) u90 90),(R u53 Z1888 53),Z3876,(R Z6861 u116 116)⟩,⟨Z909,Z2297,(R (R Z5591 u48 48) u112 112),(R (R (R (R Z7252 u11 11) u28 28) u75 75) u104 104)⟩,⟨(R Z1206 u56 56),(R u62 (R u53 Z2777 53) 62),Z6144,(R Z7713 u104 104)⟩⟩,⟨⟨(R u65 Z71 65),Z1741,Z3386,Z6737⟩,⟨(R (R Z649 u69 69) u79 79),(R u7 Z1997 7),(R (R Z5029 u48 48) u112 112),Z6918⟩,⟨(R u20 Z976 20),(R u43 Z2413 43),(R (R Z5687 u48 48) u112 112),(R Z7375 u116 116)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6260,(R (R Z7768 u28 28) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1814 u67 67),Z3591,Z6779⟩,⟨Z704,(R u121 Z2126 121),Z5256,(R (R Z7029 u104 104) u116 116)⟩,⟨Z1076,(R Z2556 u117 117),(R (R Z5821 u48 48) u112 112),(R Z7520 u116 116)⟩,⟨(R u126 Z1535 126),(R u121 Z2962 121),(R Z6396 u116 116),(R (R Z7846 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z1831,Z3787,Z6835⟩,⟨(R u65 Z840 65),Z2188,(R (R Z5525 u48 48) u112 112),Z7084⟩,⟨(R u7 Z1145 7),(R Z2660 u116 116),Z6000,(R Z7588 u28 28)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z3119 u116 116) u128 128),(R Z6488 u116 116),(R (R Z1602 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u1 Z1672 1),(R Z3259 u128 128),(R (R Z6684 u104 104) u116 116)⟩,⟨(R u12 Z559 12),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3881,(R Z6869 u104 104)⟩,⟨(R Z915 u90 90),Z2344,Z5631,(R (R (R Z7270 u11 11) u75 75) u116 116)⟩,⟨(R u120 Z1224 120),(R u126 (R u120 Z2813 120) 126),(R (R Z6188 u11 11) u75 75),(R Z7742 u28 28)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1758,Z3443,(R (R Z6751 u11 11) u75 75)⟩,⟨Z653,(R u71 Z2021 71),(R (R Z5041 u48 48) u112 112),(R Z6936 u28 28)⟩,⟨(R u20 Z983 20),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R (R Z5710 u38 38) u48 48) u102 102) u112 112),(R Z7409 u116 116)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R Z6288 u116 116),(R Z7803 u104 104)⟩⟩,⟨⟨(R u7 Z335 7),Z1818,Z3619,Z6793⟩,⟨(R u7 Z720 7),Z2163,(R (R Z5266 u38 38) u102 102),(R (R (R Z7043 u11 11) u28 28) u75 75)⟩,⟨Z1088,Z2605,(R (R Z5845 u48 48) u112 112),(R Z7527 u28 28)⟩,⟨(R u126 Z1546 126),(R u126 (R u121 Z2996 121) 126),Z6424,(R u126 Z1546 126)⟩⟩,⟨⟨(R u65 Z418 65),Z1835,Z3830,(R Z6841 u28 28)⟩,⟨(R u65 Z849 65),(R u43 (R u12 Z2246 12) 43),(R (R (R (R Z5535 u38 38) u48 48) u102 102) u112 112),(R Z7126 u116 116)⟩,⟨(R u71 Z1158 71),(R Z2664 u116 116),Z6016,(R Z7596 u28 28)⟩,⟨Z1606,(R u126 (R u121 Z3157 121) 126),Z6576,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1634,(R u126 Z3204 126),Z6600⟩,⟨Z440,Z1853,Z3860,(R (R Z6846 u28 28) u116 116)⟩,⟨Z859,Z2282,Z5565,(R (R (R Z7197 u11 11) u75 75) u104 104)⟩,⟨(R u71 Z1169 71),(R u20 Z2681 20),Z6056,Z7639⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1698 65),Z3328,Z6715⟩,⟨(R Z625 u5 5),(R u7 Z1986 7),(R (R Z4930 u48 48) u112 112),(R Z6879 u116 116)⟩,⟨(R (R Z966 u67 67) u84 84),(R u62 Z2358 62),Z5642,(R (R (R Z7290 u11 11) u75 75) u116 116)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u120 Z2857 120),(R (R (R Z6216 u11 11) u75 75) u104 104),(R Z7750 u28 28)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R Z1764 u102 102),Z3564,(R (R Z6760 u11 11) u75 75)⟩,⟨Z680,(R (R Z2055 u48 48) u56 56),(R (R Z5236 u38 38) u102 102),Z6988⟩,⟨(R Z1044 u5 5),(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z5733 u38 38) u48 48) u102 102) u112 112),(R Z7491 u28 28)⟩,⟨Z1487,(R u121 Z2954 121),Z6340,(R Z7813 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z1824,Z3663,(R Z6804 u116 116)⟩,⟨(R (R Z805 u76 76) u79 79),Z2175,Z5301,Z7054⟩,⟨Z1118,(R Z2612 u116 116),Z5972,(R Z7547 u104 104)⟩,⟨(R u27 Z1566 27),Z3071,Z6452,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1643,(R (R u126 Z3210 126) u128 128),(R Z6648 u116 116)⟩,⟨Z473,(R (R Z1869 u104 104) u116 116),Z3868,(R Z6858 u104 104)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5571 u48 48) u112 112),(R (R (R Z7217 u11 11) u28 28) u75 75)⟩,⟨(R u71 Z1175 71),(R (R u53 Z2740 53) u61 61),Z6100,Z7705⟩⟩,⟨⟨(R u65 Z68 65),(R u65 Z1704 65),Z3382,Z6733⟩,⟨Z644,(R u7 Z1993 7),(R (R Z5006 u38 38) u102 102),(R Z6891 u28 28)⟩,⟨(R u20 Z971 20),(R u126 Z2393 126),Z5667,(R Z7354 u28 28)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R Z2877 u117 117),Z6236,(R (R Z7760 u28 28) u104 104)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z1792,Z3572,Z6771⟩,⟨Z701,(R u121 Z2115 121),(R (R Z5247 u38 38) u102 102),(R Z7014 u116 116)⟩,⟨(R (R Z1073 u69 69) u117 117),(R u121 Z2542 121),(R (R Z5772 u48 48) u112 112),Z7508⟩,⟨Z1497,(R u121 Z2958 121),Z6380,(R Z7828 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z1828,Z3754,Z6815⟩,⟨(R (R (R Z809 u76 76) u79 79) u112 112),Z2185,Z5513,(R Z7072 u28 28)⟩,⟨Z1128,Z2632,Z5988,(R Z7578 u28 28)⟩,⟨Z1588,(R (R (R Z3097 u28 28) u58 58) u64 64),Z6472,Z1588⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1656 u128 128),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6668 u116 116)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z1893 u5 5) u38 38),Z3877,(R Z6864 u104 104)⟩,⟨(R (R Z911 u84 84) u90 90),Z2310,Z5597,(R (R (R Z7253 u11 11) u28 28) u75 75)⟩,⟨(R u120 Z1212 120),(R u62 (R u53 Z2781 53) 62),(R (R Z6172 u11 11) u75 75),(R Z7716 u116 116)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1746,Z3388,(R Z6746 u116 116)⟩,⟨(R Z650 u69 69),(R u71 Z2016 71),Z5035,(R Z6922 u28 28)⟩,⟨(R u20 Z977 20),(R Z2425 u48 48),(R (R Z5688 u48 48) u112 112),(R (R Z7390 u104 104) u116 116)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6268,(R Z7794 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1815 u67 67) u107 107),Z3613,Z6780⟩,⟨(R u7 Z707 7),(R u121 Z2128 121),(R (R Z5258 u38 38) u102 102),(R (R Z7038 u11 11) u75 75)⟩,⟨Z1077,Z2576,(R (R Z5822 u48 48) u112 112),(R Z7522 u28 28)⟩,⟨(R u126 Z1536 126),(R u121 Z2963 121),Z6400,(R u126 Z1536 126)⟩⟩,⟨⟨(R Z386 u104 104),Z1832,Z3801,(R Z6837 u116 116)⟩,⟨(R u65 Z843 65),Z2242,Z5527,Z7096⟩,⟨(R u7 Z1146 7),(R Z2661 u116 116),Z6004,(R Z7589 u28 28)⟩,⟨(R Z1603 u79 79),(R (R Z3123 u116 116) u128 128),Z6492,(R Z1603 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u65 Z1689 65),(R Z3260 u128 128),(R Z6688 u104 104)⟩,⟨(R u12 Z561 12),(R (R Z1923 u69 69) u117 117),Z3882,(R Z6872 u116 116)⟩,⟨(R (R Z916 u84 84) u90 90),Z2345,(R (R Z5632 u48 48) u112 112),(R (R Z7275 u11 11) u75 75)⟩,⟨(R u120 Z1228 120),(R u126 Z2816 126),(R (R (R Z6196 u11 11) u28 28) u75 75),(R (R Z7743 u28 28) u104 104)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z1759 u102 102),Z3519,(R (R Z6753 u11 11) u75 75)⟩,⟨Z654,(R u71 Z2022 71),(R (R Z5224 u38 38) u102 102),Z6939⟩,⟨(R u20 Z986 20),(R (R Z2451 u79 79) u112 112),(R (R Z5711 u38 38) u102 102),Z7412⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z2949 121),Z6292,(R Z7806 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z1819,Z3620,Z6795⟩,⟨(R u7 Z725 7),Z2164,(R (R Z5292 u48 48) u112 112),(R (R (R Z7048 u11 11) u75 75) u104 104)⟩,⟨(R Z1098 u30 30),(R Z2607 u116 116),(R (R Z5852 u48 48) u112 112),(R (R Z7529 u28 28) u116 116)⟩,⟨Z1553,(R u126 (R u121 Z2997 121) 126),Z6428,Z1553⟩⟩,⟨⟨(R u65 Z421 65),Z1836,Z3833,(R Z6842 u28 28)⟩,⟨(R u65 Z851 65),(R u43 Z2250 43),(R (R Z5540 u38 38) u102 102),(R (R Z7135 u28 28) u116 116)⟩,⟨(R u71 Z1161 71),(R u20 Z2670 20),Z6020,Z7602⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6580,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1637,(R u126 Z3207 126),Z6632⟩,⟨(R u26 (R u12 Z452 12) 26),Z1859,Z3861,Z6853⟩,⟨Z864,(R (R Z2289 u107 107) u112 112),(R (R Z5566 u48 48) u112 112),(R (R Z7198 u11 11) u75 75)⟩,⟨(R u71 Z1171 71),(R u20 Z2682 20),Z6068,(R Z7690 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1700 65),Z3333,Z6716⟩,⟨Z631,(R u7 Z1987 7),Z4967,(R Z6881 u116 116)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u62 Z2367 62),Z5652,Z7293⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u120 Z2858 120),(R (R Z6224 u11 11) u75 75),(R (R Z7752 u28 28) u116 116)⟩⟩,⟨⟨Z284,Z1765,Z3566,(R (R (R Z6762 u11 11) u75 75) u116 116)⟩,⟨Z687,Z2083,(R (R Z5240 u48 48) u112 112),(R (R Z6999 u28 28) u116 116)⟩,⟨Z1051,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5736 u38 38) u48 48) u102 102) u112 112),Z7497⟩,⟨Z1490,(R u121 Z2955 121),Z6348,(R Z7815 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z1825,Z3689,Z6807⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z2177,Z5305,(R Z7058 u28 28)⟩,⟨Z1124,Z2613,Z5976,(R Z7550 u116 116)⟩,⟨Z1568,(R (R (R Z3092 u58 58) u59 59) u64 64),Z6460,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1649,Z3231,Z6652⟩,⟨Z484,(R (R Z1870 u104 104) u116 116),Z3874,Z6859⟩,⟨(R u26 Z882 26),(R (R Z2294 u76 76) u112 112),Z5576,(R (R Z7223 u11 11) u75 75)⟩,⟨Z1182,(R (R u53 Z2741 53) u61 61),Z6124,(R Z7707 u104 104)⟩⟩,⟨⟨(R u65 Z69 65),Z1712,Z3384,Z6734⟩,⟨(R (R Z646 u69 69) u79 79),(R u7 Z1995 7),Z5015,Z6894⟩,⟨(R u20 Z973 20),(R (R Z2396 u102 102) u112 112),Z5670,(R (R Z7357 u28 28) u104 104)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u120 Z2908 120),Z6244,(R (R (R Z7761 u28 28) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1797,Z3574,(R Z6774 u104 104)⟩,⟨Z702,(R u121 Z2117 121),Z5248,(R Z7017 u104 104)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u121 Z2547 121),(R (R Z5773 u48 48) u112 112),(R Z7512 u28 28)⟩,⟨Z1498,(R u121 Z2960 121),(R Z6384 u104 104),(R (R Z7835 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z1829,Z3776,(R Z6816 u116 116)⟩,⟨(R u1 Z817 1),Z2186,(R (R Z5514 u48 48) u112 112),Z7075⟩,⟨Z1129,(R Z2635 u59 59),(R Z5992 u28 28),Z7584⟩,⟨Z1594,Z3107,(R Z6476 u104 104),Z1594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1658 u128 128),Z3257,Z6672⟩,⟨(R (R Z492 u76 76) u90 90),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3879,Z6865⟩,⟨(R (R Z912 u84 84) u90 90),Z2334,(R (R (R (R Z5601 u38 38) u48 48) u102 102) u112 112),(R (R (R Z7254 u11 11) u28 28) u75 75)⟩,⟨(R u120 Z1217 120),(R u62 Z2790 62),(R (R Z6180 u11 11) u75 75),(R (R Z7725 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1752,Z3390,(R (R Z6749 u11 11) u75 75)⟩,⟨(R (R Z651 u69 69) u79 79),(R u71 Z2018 71),(R (R Z5036 u48 48) u112 112),Z6925⟩,⟨(R u20 Z980 20),Z2441,(R (R Z5691 u48 48) u112 112),Z7398⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6272,(R Z7798 u104 104)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1816 u67 67) u107 107),Z3615,Z6782⟩,⟨(R u7 Z713 7),(R Z2131 u107 107),(R (R (R (R Z5261 u38 38) u48 48) u102 102) u112 112),(R (R Z7039 u11 11) u75 75)⟩,⟨Z1079,(R Z2582 u58 58),(R (R Z5841 u48 48) u112 112),(R Z7523 u28 28)⟩,⟨(R u126 Z1541 126),(R u121 Z2964 121),Z6404,(R u126 Z1541 126)⟩⟩,⟨⟨Z387,Z1833,Z3805,(R Z6839 u28 28)⟩,⟨(R u65 Z845 65),(R u43 Z2244 43),Z5531,(R Z7105 u116 116)⟩,⟨(R u7 Z1148 7),(R Z2662 u116 116),Z6008,(R Z7593 u28 28)⟩,⟨(R (R Z1604 u79 79) u91 91),(R u126 (R u121 Z3151 121) 126),Z6500,(R (R Z1604 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u65 Z1692 65),(R Z3261 u128 128),(R Z6704 u116 116)⟩,⟨(R u12 Z564 12),Z1977,Z3883,(R Z6874 u104 104)⟩,⟨Z917,Z2346,(R (R Z5633 u48 48) u112 112),(R (R (R Z7281 u11 11) u75 75) u116 116)⟩,⟨(R Z1229 u84 84),Z2825,(R (R Z6200 u11 11) u75 75),(R Z7745 u28 28)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z1760 u102 102),Z3531,(R (R (R Z6754 u11 11) u28 28) u75 75)⟩,⟨Z657,(R u71 Z2023 71),Z5227,(R Z6949 u28 28)⟩,⟨(R u20 Z989 20),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R Z5715 u38 38) u102 102),(R Z7421 u116 116)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u121 Z2950 121),Z6304,(R Z7808 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),Z1821,Z3644,(R Z6796 u28 28)⟩,⟨Z758,Z2166,(R (R Z5293 u48 48) u112 112),(R (R Z7049 u11 11) u75 75)⟩,⟨Z1103,(R Z2608 u116 116),Z5956,Z7539⟩,⟨(R u27 Z1554 27),(R u121 Z3045 121),(R Z6432 u104 104),(R u27 Z1554 27)⟩⟩,⟨⟨(R u65 Z422 65),Z1837,Z3854,(R (R Z6843 u28 28) u104 104)⟩,⟨(R u65 Z853 65),(R u43 (R u12 Z2251 12) 43),(R (R Z5544 u48 48) u112 112),(R (R (R Z7186 u11 11) u75 75) u116 116)⟩,⟨(R u71 Z1163 71),Z2674,(R Z6024 u116 116),(R Z7607 u104 104)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3197 126),(R Z6584 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1638,(R u126 Z3208 126),(R Z6636 u104 104)⟩,⟨(R u26 (R u12 Z456 12) 26),(R (R Z1865 u104 104) u116 116),Z3864,Z6856⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5567 u48 48) u112 112),(R (R (R Z7200 u11 11) u75 75) u116 116)⟩,⟨(R u71 Z1172 71),(R u20 Z2686 20),Z6076,(R (R Z7692 u28 28) u104 104)⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1701 65),Z3372,(R (R Z6731 u11 11) u75 75)⟩,⟨Z632,(R u7 Z1990 7),Z4971,(R (R Z6884 u11 11) u75 75)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 Z2380 126),(R (R (R (R Z5656 u38 38) u48 48) u102 102) u112 112),(R Z7297 u28 28)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u120 Z2859 120),(R (R (R Z6228 u11 11) u75 75) u116 116),(R Z7753 u28 28)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u43 Z1773 43),Z3568,Z6764⟩,⟨Z699,(R u57 (R u43 Z2086 43) 57),Z5242,Z7009⟩,⟨Z1054,(R u121 Z2535 121),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u112 112),Z7498⟩,⟨Z1495,(R u121 Z2956 121),Z6356,(R Z7823 u104 104)⟩⟩,⟨⟨(R u71 Z361 71),Z1826,Z3696,(R Z6808 u28 28)⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z2180,Z5312,Z7061⟩,⟨Z1126,Z2620,Z5980,(R (R Z7559 u104 104) u116 116)⟩,⟨Z1581,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6464,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1654 u128 128),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z6656 u104 104)⟩,⟨(R (R Z487 u76 76) u90 90),Z1871,Z3875,Z6860⟩,⟨Z897,Z2295,Z5586,(R (R Z7244 u11 11) u75 75)⟩,⟨(R u20 Z1193 20),Z2772,Z6136,(R Z7710 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z1740,Z3385,Z6735⟩,⟨(R (R Z647 u69 69) u79 79),(R u7 Z1996 7),Z5016,(R (R (R Z6915 u11 11) u75 75) u116 116)⟩,⟨(R u20 Z974 20),Z2401,(R (R Z5680 u48 48) u112 112),(R Z7372 u104 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6248,(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z1813 u67 67) u107 107),Z3589,(R Z6777 u116 116)⟩,⟨Z703,(R u121 Z2119 121),Z5253,(R Z7020 u116 116)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u121 Z2548 121),(R (R Z5817 u48 48) u112 112),Z7518⟩,⟨(R u126 Z1530 126),(R u121 Z2961 121),Z6392,(R (R Z7844 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z1830,Z3780,(R Z6829 u28 28)⟩,⟨(R u1 Z823 1),Z2187,Z5515,Z7083⟩,⟨(R u7 Z1143 7),Z2658,Z5996,(R Z7586 u116 116)⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R Z3118 u116 116) u128 128),Z6484,(R (R Z1600 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1659,(R Z3258 u128 128),(R Z6680 u104 104)⟩,⟨(R u12 Z557 12),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3880,(R Z6867 u116 116)⟩,⟨(R (R Z914 u84 84) u90 90),Z2342,(R (R Z5610 u48 48) u112 112),(R (R (R (R Z7255 u11 11) u28 28) u75 75) u116 116)⟩,⟨(R u120 Z1223 120),(R u126 (R u120 Z2809 120) 126),(R (R Z6184 u11 11) u75 75),(R Z7741 u28 28)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1754,Z3441,(R (R Z6750 u11 11) u75 75)⟩,⟨Z652,(R u71 Z2019 71),(R (R Z5037 u48 48) u112 112),Z6932⟩,⟨(R u20 Z982 20),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R Z5692 u48 48) u112 112),Z7400⟩,⟨Z1461,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6276 u104 104),(R Z7801 u116 116)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z1817 u67 67) u107 107),Z3616,(R Z6791 u116 116)⟩,⟨(R u7 Z719 7),(R Z2159 u58 58),(R (R Z5262 u38 38) u102 102),(R (R Z7040 u11 11) u75 75)⟩,⟨Z1082,(R Z2585 u58 58),(R (R Z5842 u48 48) u112 112),(R Z7524 u28 28)⟩,⟨(R u126 Z1542 126),(R u126 (R u121 Z2992 121) 126),Z6416,(R u126 Z1542 126)⟩⟩,⟨⟨(R u1 Z392 1),Z1834,Z3823,(R Z6840 u28 28)⟩,⟨(R u65 Z847 65),(R u43 Z2245 43),(R (R Z5534 u38 38) u102 102),Z7107⟩,⟨(R u7 Z1149 7),(R Z2663 u116 116),(R Z6012 u104 104),(R (R Z7595 u28 28) u116 116)⟩,⟨(R (R Z1605 u79 79) u91 91),(R u126 (R u121 Z3156 121) 126),(R Z6554 u28 28),(R (R Z1605 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1694 65),Z3319,Z6708⟩,⟨Z599,(R u7 Z1981 7),Z3886,(R Z6875 u104 104)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2348,(R (R Z5636 u48 48) u112 112),(R (R (R (R Z7285 u11 11) u75 75) u104 104) u116 116)⟩,⟨(R u121 Z1279 121),(R u53 Z2836 53),(R (R Z6208 u11 11) u75 75),(R (R Z7746 u28 28) u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z1761 u102 102),Z3550,(R (R Z6757 u11 11) u75 75)⟩,⟨Z663,(R (R Z2052 u38 38) u48 48),Z5229,Z6955⟩,⟨(R u53 Z1032 53),(R (R Z2453 u79 79) u107 107),(R (R (R (R Z5725 u38 38) u48 48) u102 102) u112 112),(R (R Z7451 u28 28) u116 116)⟩,⟨Z1481,(R u121 Z2951 121),Z6316,(R Z7809 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),Z1822,Z3645,Z6802⟩,⟨(R u12 Z770 12),Z2171,(R (R Z5296 u48 48) u112 112),(R (R Z7050 u11 11) u75 75)⟩,⟨Z1105,(R Z2610 u116 116),(R (R Z5964 u11 11) u75 75),(R Z7541 u104 104)⟩,⟨Z1557,(R u121 Z3046 121),(R Z6444 u116 116),Z1557⟩⟩,⟨⟨(R u65 Z430 65),Z1838,Z3858,(R Z6844 u28 28)⟩,⟨(R u65 Z854 65),(R u43 (R u12 Z2252 12) 43),(R (R Z5559 u48 48) u112 112),(R (R Z7188 u11 11) u75 75)⟩,⟨(R u71 Z1165 71),(R u20 Z2675 20),Z6028,(R Z7616 u116 116)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3198 126),Z6592,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13454 ok13454)
