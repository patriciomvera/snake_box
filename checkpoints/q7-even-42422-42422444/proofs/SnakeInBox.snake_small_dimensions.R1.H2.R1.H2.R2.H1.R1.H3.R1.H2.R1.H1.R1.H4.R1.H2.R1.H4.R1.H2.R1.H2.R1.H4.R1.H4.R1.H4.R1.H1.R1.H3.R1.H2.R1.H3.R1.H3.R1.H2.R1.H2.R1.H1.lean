import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 7822338307344378200092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286981) (lf 1035953265466703944) (lf 5973286981) (lf 5973286981)) (node (lf 1941739) (lf 7453376408669798318116) (lf 1941739) (lf 1941739))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 954857684640104492) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 8781316788803793485836) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7305793459875714990136) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747780) (lf 15704342568) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 1053947873035026484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 7674584206371291693076) (lf 119311441649815) (lf 119311441649815)) (lf 3293463)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 954865381221662778) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635)) (lf 3490121))) (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 864785690750451752) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 7305739406784581795878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 954868683179196480) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 7527136367765052981292) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 6789140486433576091660) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 7674728344649111994430) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738724379) (lf 15301640244) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513974) (lf 1026937269984591924) (lf 16644513974) (lf 16644513974)) (node (lf 1549304248486510664) (lf 7969822183543728963604) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3162407)) (node (node (lf 12953329821) (lf 1035913683047612444) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 1026926274868215872) (lf 14161584323) (lf 14161584323)) (node (lf 15906676901) (lf 7305649331493499338784) (lf 15906676901) (lf 15906676901)) (lf 3375445))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 136347495333928) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1103490770289606676) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958065) (lf 7674755353052736733222) (lf 1958065) (lf 1958065))) (node (node (lf 11879456909) (lf 1053962168901124186) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 9150503889449974857772) (lf 34638441930791) (lf 34638441930791)) (node (lf 8043744303020015894674) (lf 7305739392490930634764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3252619) (lf 7969930297422576746566) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 12482838586) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 7527136373262611120182) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410617757850) (lf 972858889681436692) (lf 120410617757850) (lf 120410617757850)) (lf 3244337)) (node (node (lf 12013887651) (lf 954848888547082268) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8043744292016778559552) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 7674728328156437577760) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 17717329960) (lf 9060286504) (lf 17717329960) (lf 17717329960)) (node (lf 3154468903) (lf 136347495497768) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 1103500669920936016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 7305766433879904206896) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 963870381587218484) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 675621314274443284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453)) (node (node (lf 990879889489084564) (lf 14362001480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309487) (lf 8412634131997808754742) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832836769) (lf 7305793441184017317910) (lf 14832836769) (lf 14832836769)) (lf 3162431)) (node (node (lf 125355869642884) (lf 7084387479601361141788) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736550504451858498) (lf 1053954470104891464) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 61030076604459) (lf 7453250307880231714852) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 7896161312436369653788) (lf 3288670247) (lf 3288670247)) (node (lf 58829979623499) (lf 1117019159478976584) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941733) (lf 936838888755429412) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 125351036878859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681343016) (lf 1053936877918650412) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523156041) (lf 6125012663782550487052) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130775) (lf 7453376419664914595896) (lf 16712130775) (lf 16712130775))) (node (node (lf 1252047979033116695) (lf 11543314476) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 66524279136309) (lf 117653516124212) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068102) (lf 7231871355800711905300) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244315)) (node (node (lf 12819095703) (lf 126458467762266) (lf 12819095703) (lf 12819095703)) (node (lf 106115624206496) (lf 1035930175722291258) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 7453223280784909303834) (lf 15772442819) (lf 15772442819)) (lf 3342667))) (node (node (node (lf 1335435) (lf 1138728) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 963864884028997672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 9150621005030519259220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 828753597209968678) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695889) (lf 119856096297032) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 8412580083304722071596) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 7969732107153134878732) (lf 5704933395) (lf 5704933395)) (node (lf 16376496348) (lf 7969885260326791331908) (lf 16376496348) (lf 16376496348))) (node (node (lf 85232590957989897410068490) (lf 102266795671606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 981902372551442484) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 7674728321559367811092) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 7822338327135587500096) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 864793387331960872) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1103490770692259866) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906513073) (lf 7305703380186586021930) (lf 15906513073) (lf 15906513073))) (node (node (lf 14027202705) (lf 1117021359509012586) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 7305793435686459179020) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 8781623065464292442182) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 8412580088802280210486) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 6789095455934860443670) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 29140078370853) (lf 1035913683047710748) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 8634058116775067467840) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 7969885240535582031904) (lf 127008828350631) (lf 127008828350631)) (lf 3391845))) (node (node (node (lf 614411) (lf 119855827861544) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1053958868151468072) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 6051198665889813790732) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7453367408067613327408) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 11543085096) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1116992771199516724) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 7305604288900155785236) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 1302559) (lf 16643981384) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8486457137089800208438) (lf 12819325087) (lf 12819325087)) (node (lf 14765719712) (lf 882787996645490710) (lf 14765719712) (lf 14765719712)) (lf 3547567)) (node (node (lf 56628003282983) (lf 7527136358968959959068) (lf 56628003282983) (lf 56628003282983)) (node (lf 963883583311200390) (lf 1026937269984591944) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545428901930) (lf 7453277329477995986980) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 9150548916650155622428) (lf 3825606697) (lf 3825606697)) (node (lf 99740291233317385855918090) (lf 9150548943038434689100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 6789194543922755797030) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 864791193073483830) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 819749695013699628) (lf 11879702701) (lf 11879702701)) (node (lf 184723389923400) (lf 7305604284502109274124) (lf 184723389923400) (lf 184723389923400)) (node (lf 2023607) (lf 8781541992974418231352) (lf 2023607) (lf 2023607))) (node (node (lf 819742003734659206) (lf 12214255668) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953542185) (lf 128649974579252) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108004270018969750) (lf 747678908312502292) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3490077)) (node (node (lf 158331889238044) (lf 774704900767809564) (lf 158331889238044) (lf 158331889238044)) (node (lf 4765294659) (lf 8634031091878768312378) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 6789167515727921758234) (lf 195719848542276) (lf 195719848542276)) (lf 3490125))) (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 100059182432296) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 7453367402570055188518) (lf 1958063) (lf 1958063))) (node (node (lf 1302663) (lf 981896878281670732) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 918828887084433452) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 7969741114352389636108) (lf 14698586323) (lf 14698586323)) (node (lf 2015422) (lf 909834883177201732) (lf 2015422) (lf 2015422))) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 1053967664244621364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 7674737328758622568468) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 6644097059) (lf 7895981168451274506268) (lf 6644097059) (lf 6644097059)) (node (lf 42336097181763) (lf 8633995066380284166208) (lf 42336097181763) (lf 42336097181763)) (node (lf 13208400242012120989734) (lf 7231916398394055458848) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 954868679756480552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 1103490771497566246) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 7305793452179133595690) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 10469408796) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8486529189186280128556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 5682272796012252938260) (lf 119311307530437) (lf 119311307530437)) (lf 3227913)) (node (node (lf 1279039888305586188) (lf 116561118134336) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405495) (lf 954863182198407222) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 6789149499130388987926) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 55528894275589) (lf 7084369465202851627036) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839556) (lf 9150611986836148224064) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805189808295) (lf 6789149506826970382372) (lf 135805189808295) (lf 135805189808295)) (lf 3539301))) (node (node (node (lf 1663115) (lf 128651921014824) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1117012562409111592) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 6789068428839538032652) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7453376415266868084784) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 12885426216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 963872580610506804) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 7305631310497920057364) (lf 47834326425623) (lf 47834326425623)) (lf 3178773)) (node (node (lf 6375612447) (lf 136353133035596) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 891795195900248086) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 10847144907794660253730) (lf 9150449837458353291292) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8486466157489704943750) (lf 981902372551442504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 7674674287159932289060) (lf 131407411962027) (lf 131407411962027)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 9150611967044938924060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 9150621000632472748108) (lf 129206375243971) (lf 129206375243971)) (node (lf 1648378493627318350) (lf 7969786164642314584102) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 385055) (lf 1116992772206690358) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 8412535047308448284716) (lf 11879686289) (lf 11879686289)) (node (lf 1712333) (lf 7969714092754625363980) (lf 1712333) (lf 1712333)) (node (lf 2039929) (lf 7969930289725995352120) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 13690830900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 1053954470104891444) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 7674638249566820237332) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 10805829789) (lf 85766739132444) (lf 10805829789) (lf 10805829789)) (node (lf 6644359235) (lf 918839882200711232) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 7453313352777456877594) (lf 195719848296484) (lf 195719848296484)) (lf 3244369))) (node (node (node (lf 172037) (lf 1105992) (lf 172037) (lf 172037)) (node (lf 1351106279510458404) (lf 116553870114856) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 9150639029324633423974) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1958125) (lf 7453376409769309945894) (lf 1958125) (lf 1958125))) (node (node (lf 1695903) (lf 1117004867103031372) (lf 1695903) (lf 1695903)) (node (lf 1387139475112869908) (lf 1026915279751938092) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134467) (lf 7969759128750899150860) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7674755370644922777670) (lf 3162371) (lf 3162371))) (node (node (lf 6862900449933387776138) (lf 126456051843126) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 1117021358502264884) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960977617098) (lf 7674755343157132083220) (lf 120960977617098) (lf 120960977617098)) (lf 3457325)) (node (node (lf 15235063971) (lf 837755296490618908) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 8412670166292385923136) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 7674674284960909033504) (lf 16577847527) (lf 16577847527)) (lf 3473755))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 116553870278696) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 1103500669115629636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1666396739890462770) (lf 7674674293757002055728) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 10469572636) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 864791188308672564) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 6493929535256949604372) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 88521223348365) (lf 128655746220096) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372703) (lf 1035927976699035702) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312102422495262) (lf 7305739397988488773654) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3359035)) (node (node (lf 125355869642914) (lf 7896026204447548293148) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630151028807) (lf 963882476215304264) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040039) (lf 7969741127546529169444) (lf 2040039) (lf 2040039)) (lf 3457383))) (node (node (node (lf 9887797112474035109892) (lf 918828887084204043) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040452267) (lf 837764092583641132) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 7453151215494289850380) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7674755358550294872112) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 14362001448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 963875879145439284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 6493992585651732906004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (node (lf 35737953509409) (lf 864793387868880954) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913024067) (lf 936831192174034966) (lf 6913024067) (lf 6913024067)) (lf 3260743)) (node (node (lf 127005875298467) (lf 1026906483658915868) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 1026940568519524424) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690218) (lf 7305793448880598712356) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8486421093999130017820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352521) (lf 1053967664244621384) (lf 5973352521) (lf 5973352521)) (node (lf 15906726117) (lf 7674737337554715590692) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552868493) (lf 105562176487476) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365801) (lf 963864884029063212) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 5682272791614206427148) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 7674728341350577111096) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 16643981352) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1116998268757737524) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 738671709057744916) (lf 135804250415255) (lf 135804250415255)) (lf 3326231)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 963872580610621498) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 7969714100451206758426) (lf 15369789603) (lf 15369789603)) (lf 3162443))) (node (node (node (lf 1335431) (lf 10470121500) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 94562832187432) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 8634103163766457532500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943847) (lf 7453313359374526644262) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187975) (lf 954868683447631936) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 7822284272944942678060) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 7305649320498383061004) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 7674737351848366751806) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 15435874356) (lf 50031738740763) (lf 50031738740763)) (node (lf 136352328261814) (lf 1035944469373550644) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564384981) (lf 7305766418486741418004) (lf 14564384981) (lf 14564384981)) (lf 3211559)) (node (node (lf 12953329809) (lf 1116978477548240924) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 1035933474257174592) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 7453223284083444187168) (lf 15369543845) (lf 15369543845)) (lf 3391829))) (node (node (node (lf 4630618117) (lf 14362402902) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 100060390408232) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1103489670912180246) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 7969930279830390702118) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 1117012563415990362) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 7896161321232462676012) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 7969822179145682452492) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 936857580453101638) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 7822284278442500816950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810651) (lf 5903651740395191353366) (lf 1810651) (lf 1810651)) (lf 3309873)) (node (node (lf 15235113123) (lf 963856087936040988) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8486466149786613104704) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 882793494203629600) (lf 15503777959) (lf 15503777959)) (lf 3342687))) (node (node (node (lf 106507) (lf 112159246352424) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1117004865827602472) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 5534689831825006821388) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7674701315354766327856) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 6125012668180596998164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 14630469704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832771233) (lf 7453367393773962166294) (lf 14832771233) (lf 14832771233)) (lf 3277119)) (node (node (lf 1368103) (lf 837755297430192156) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854519879) (lf 1117004865827602504) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 58830516477995) (lf 7969759141945038684196) (lf 58830516477995) (lf 58830516477995)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 8043735265026314502172) (lf 3825541159) (lf 3825541159)) (node (lf 58829174300739) (lf 1117021358502264904) (lf 58829174300739) (lf 58829174300739)) (node (lf 1941709) (lf 6494019617145101828134) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 128649974415371) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879528) (lf 1116987273641361452) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513254010252525640) (lf 6272586616372495335436) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712130743) (lf 7674737348549831868472) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965458) (lf 116559775957036) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35737953558569) (lf 119852807815220) (lf 35737953558569) (lf 35737953558569)) (node (lf 972895731106496662) (lf 7305658332095684329492) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277083)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 1053944574500208698) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 6789149501329412243482) (lf 15772442787) (lf 15772442787)) (lf 3391821))) (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 1035922479140667432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 9150639019429028773972) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 8781478932684030279718) (lf 1958119) (lf 1958119))) (node (node (lf 1302667) (lf 125353654517832) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8486367059599694495788) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8781388846397831544844) (lf 6107619411) (lf 6107619411)) (node (lf 16577847487) (lf 891820484667686980) (lf 16577847487) (lf 16577847487))) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 1053959967663112244) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221012) (lf 7969876226739257507860) (lf 136354006221012) (lf 136354006221012)) (lf 3326247)) (node (node (lf 2885984291) (lf 774704902646890524) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8043699256020504772672) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 7969741125347505913888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 102259413696552) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1103490771094913056) (lf 130306155323589) (lf 130306155323589)) (node (lf 1712305) (lf 7969786166841337839658) (lf 1712305) (lf 1712305))) (node (node (lf 936845490254913676) (lf 1117021359777448042) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65425170161703) (lf 8634040091381441675308) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531272257522515988) (lf 7453376395475658784780) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 936859779476357194) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 136351925076026) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 8633941017687197483062) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810645) (lf 7305631311597431685142) (lf 1810645) (lf 1810645)) (lf 3473717)) (node (node (lf 55528357437477) (lf 1053928081825628188) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 9150566950839874437184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 7674755349754201849888) (lf 135805726941383) (lf 135805726941383)) (lf 3424613))) (node (node (node (lf 1155211) (lf 119856096297000) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 6124985642184786214924) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7674728336952530599984) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 426024) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642841239) (lf 864793387331960884) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775720983) (lf 7969687075554907602964) (lf 52232775720983) (lf 52232775720983)) (lf 3260687)) (node (node (lf 2214846491) (lf 116561923440716) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 8634031089679745056822) (lf 12819292335) (lf 12819292335)) (node (lf 14765654176) (lf 7453376400973216923670) (lf 14765654176) (lf 14765654176)) (lf 3457347)) (node (node (lf 56628540153895) (lf 7896071240443822080028) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 1035944469373550664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 7969786163542802956324) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3260783)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8486484144393913319452) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 9150566957436944203852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 7010555472807673069606) (lf 15906480301) (lf 15906480301))) (node (node (lf 253963) (lf 918834388870463542) (lf 253963) (lf 253963)) (node (lf 12953460911) (lf 7822239236948668891180) (lf 12953460911) (lf 12953460911)) (node (lf 14027448525) (lf 7969687071156861091852) (lf 14027448525) (lf 14027448525)) (node (lf 16577781975) (lf 7674755362948341383224) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 12482723892) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524816023605) (lf 136347495497780) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 7453250299084138692628) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522845)) (node (node (lf 1297071879269629980) (lf 85765396955164) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 7453250302382673575962) (lf 195719848542244) (lf 195719848542244)) (lf 3539277))) (node (node (node (lf 7158066364012550996100) (lf 12214951990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 102258474123304) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 9150639022727563657306) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943847) (lf 7674728331454972461094) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 1026932871938015243) (lf 1433735) (lf 1433735)) (node (lf 837769598262853778) (lf 954857684640268332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 6789167508031340363788) (lf 14295916739) (lf 14295916739)) (node (lf 1949886) (lf 7969930296323065118788) (lf 1949886) (lf 1949886))) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 1117018059967332404) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 7969885233938512265236) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309867)) (node (node (lf 11208532131) (lf 8633850931400998748188) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 9150503900445091135552) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911075) (lf 7305703374689027883040) (lf 16040911075) (lf 16040911075)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 918820095219302428) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1026926274868150312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 1103490772168654896) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 7674737340853250474026) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 9150611975841031946284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 5903633724897170210836) (lf 117112149942421) (lf 117112149942421)) (lf 3260681)) (node (node (lf 88521223397525) (lf 117660629778496) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 963870381587365942) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 7305658333195195957270) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 88255274378863047984037892) (lf 819740898920677404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8634112159970596012096) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 7231871364596804927524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079))) (node (node (node (lf 1155085) (lf 128652189450280) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 7010429357724455305228) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 7674737344151785357360) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645083369476) (lf 589864) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322647) (lf 105557948629044) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 7969714097152671875092) (lf 65427317907527) (lf 65427317907527)) (lf 3195157)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (node (lf 35738356228145) (lf 8634103147273783115830) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 7674755344256643710998) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 10847144912193109426215) (lf 954848888547246108) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 44535120453701) (lf 1035945568885194824) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 7969822192339821985828) (lf 131407411765419) (lf 131407411765419)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 8634112140179386712092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 9150639015030982262860) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 8781442903887011250214) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 102263910105146) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 9150404810258172526636) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 6125057699778824273932) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264353848) (lf 936849883871707192) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1269787) (lf 14227767348) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 1117004865827602484) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882121) (lf 7231952420594004721684) (lf 66526426882121) (lf 66526426882121)) (lf 3277089)) (node (node (lf 12953329823) (lf 918820090991149084) (lf 12953329823) (lf 12953329823)) (node (lf 97322144410151951708749891) (lf 954868679756546112) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789637) (lf 828747000140202010) (lf 15369789637) (lf 15369789637)) (lf 3260753))) (node (node (node (lf 303109) (lf 13691314252) (lf 303109) (lf 303109)) (node (lf 1351104630041640972) (lf 117653515960360) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 1103463281961631756) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960209) (lf 7674737338654227218470) (lf 16040960209) (lf 16040960209))) (node (node (lf 1695919) (lf 1117009264881107028) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 1035922479140896812) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 7231916387398939181068) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 7969903275824812474438) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 128655075131446) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 837769591081353270) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960977617050) (lf 909808494898135060) (lf 120960977617050) (lf 120960977617050)) (lf 3522861)) (node (node (lf 11476983971) (lf 864776894657495068) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 8486457142587358347328) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 7969822190140798730272) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 17717067780) (lf 94560953106443) (lf 17717067780) (lf 17717067780)) (node (lf 3288719399) (lf 117653516124200) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 1103496271203270726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 7969822198936891752496) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 100060390408244) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 7231799298206673846292) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 121506840682637) (lf 136352327729216) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575607) (lf 1053942375476953142) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422429726) (lf 7969822184643240591382) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3440955)) (node (node (lf 1026915284114751620) (lf 8486322014807327686684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 981896874993221704) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040037) (lf 6789167521225479897124) (lf 2040037) (lf 2040037)) (lf 3539303))) (node (node (node (lf 9887797121270128132100) (lf 954857684640038923) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819226791) (lf 864785690750517292) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7969930285327948841008) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747794) (lf 14630469672) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 981890277923356724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 7231862348601457147924) (lf 119311441748167) (lf 119311441748167)) (lf 3211543)) (node (node (lf 6375596055) (lf 128657088397396) (lf 6375596055) (lf 6375596055)) (node (lf 4362477601) (lf 7822284280641524072506) (lf 4362477601) (lf 4362477601)) (node (lf 7181459523) (lf 6125039693076896153626) (lf 7181459523) (lf 7181459523)) (lf 3293511)) (node (node (lf 819750800901554310) (lf 1035913683047874588) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416071) (lf 1035947767908483144) (lf 5436416071) (lf 5436416071)) (node (lf 1071986469458493610) (lf 7674728330355460833316) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8633995046589074866204) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 1117018059967332424) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726093) (lf 7969885242734605287460) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 105562444922932) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 1026915279751774252) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416656582) (lf 7305586270103599759372) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2040055) (lf 7969876246530466807864) (lf 2040055) (lf 2040055))) (node (node (lf 1252030385236402194) (lf 11543150636) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35737953558581) (lf 112155286896692) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 6494001592850987663380) (lf 118211661586583) (lf 118211661586583)) (lf 3162395)) (node (node (lf 10671579287) (lf 128657222615126) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272048) (lf 981886979388538938) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 6272631660065350516762) (lf 15772475619) (lf 15772475619)) (lf 3195211))) (node (node (node (lf 1597575) (lf 1105960) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 918828887084204072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 9150611997831264501844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1958123) (lf 7674674288259443916838) (lf 1958123) (lf 1958123))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 7896071249239915102252) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 7453223273088327909388) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 7453376426261984362564) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 15704342580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16644571321) (lf 1053958868151468084) (lf 16644571321) (lf 16644571321)) (node (lf 136903762043093) (lf 7305793440084505690132) (lf 136903762043093) (lf 136903762043093)) (lf 3227943)) (node (node (lf 864779649745649808) (lf 774704901304713244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 1053947873035092032) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 6789149504627947126816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 14362435670) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 954863182198259752) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 1103490770423824406) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941713) (lf 936839988267057190) (lf 1941713) (lf 1941713))) (node (node (lf 11879587985) (lf 1117012563684425818) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680295) (lf 8486457131592242069548) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 8781478918390379118604) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 8781587036667273412678) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 117660227125306) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 7896071254737473241142) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 6051225692985136201750) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 1351717) (lf 981870486713958428) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 9150548936441364922432) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 7453376406470775062560) (lf 131407143526599) (lf 131407143526599)) (lf 3514795))) (node (node (node (lf 221195) (lf 112159514787880) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 981901273039798312) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 5682263784414951669772) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 855780692532379696) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1035927976698888244) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 6789095454835348815892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 15301640264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325111) (lf 7896161326730020814902) (lf 12819325111) (lf 12819325111)) (node (lf 14564335777) (lf 7674728322658879438870) (lf 14564335777) (lf 14564335777)) (lf 3309887)) (node (node (lf 56627600613411) (lf 8043618171436002656284) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736550504854511682) (lf 963886874261880904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1630363545429098570) (lf 6789194542823244169252) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 8486457122796149047324) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 6789167522324991524902) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 136348502523956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381430824) (lf 6863008545114027376684) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513254010252525640) (lf 6789095450437302304780) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023655) (lf 7969885253729721565240) (lf 2023655) (lf 2023655))) (node (node (lf 100615985488019) (lf 117659287601196) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023607) (lf 125351037042740) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108004270019068054) (lf 7674593213570546450452) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326235)) (node (node (lf 35736342749213) (lf 136354877866086) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115221553312) (lf 1116994970222919738) (lf 106115221553312) (lf 106115221553312)) (node (lf 8634112179769926238370) (lf 7305658335394219212826) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440973))) (node (node (node (lf 1335443) (lf 1105972) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 1053936877918584872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 9150566962934502342742) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7305766428382346068006) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 128652189450312) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 8633941012189639344172) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 6789149493632830849036) (lf 5839151171) (lf 5839151171)) (node (lf 2015470) (lf 8781541999571487998020) (lf 2015470) (lf 2015470))) (node (node (lf 120407194837147) (lf 12214403126) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 1117010363385823284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 882786897133862932) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 8412634137495366893632) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 7305676353091263610912) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 105557948629032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 1103490771363348516) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723101360) (lf 7453313361573549899818) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1204243) (lf 10469310492) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 9150548925446248644652) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 7674737324360576057356) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 972888576495386698) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635348) (lf 12885491776) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732417495893935505438) (lf 9150449851752004452406) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810637) (lf 7231862349700968775702) (lf 1810637) (lf 1810637)) (lf 3506485)) (node (node (lf 55528894308389) (lf 1116978477548339228) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276495052932) (lf 8486529200181396406336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 936836689732173856) (lf 135805726941351) (lf 135805726941351)) (lf 3457381))) (node (node (node (lf 1269899) (lf 125351036780555) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 981902372551442472) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 6272559594774731063308) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7969876242132420296752) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122323) (lf 12214255656) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617327796375) (lf 102259413696564) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 693635712783958036) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 2214846487) (lf 117661435084876) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 9150539923744552026166) (lf 12819292319) (lf 12819292319)) (node (lf 14497218720) (lf 7674737329858134196246) (lf 14497218720) (lf 14497218720)) (lf 3195205)) (node (node (lf 56628540203047) (lf 8412580074508629049372) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1053958868151468104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245323) (lf 7231952429390097743908) (lf 131407546245323) (lf 131407546245323)) (lf 3285391)))) (node (node (node (node (lf 9518817198302440800260) (lf 3416479) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 58827831877675) (lf 9150566931048665137180) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 8486529206778466173004) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 7305703377987562766374) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 981884783653765174) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 7896026213243641315372) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 7231844329804901122060) (lf 14027448525) (lf 14027448525)) (node (lf 16577781943) (lf 7969903268128231079992) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 12885426228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119913) (lf 963882476215304244) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 6789194534027151147028) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 158333969637406) (lf 819740897712603164) (lf 158333969637406) (lf 158333969637406)) (node (lf 5033746499) (lf 9150611983537613340730) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7231952423892539605018) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833))) (node (node (node (lf 1089541) (lf 12483387450) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 105557411659816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 9150621013826612281444) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943823) (lf 7969876236634862157862) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 1053954470104891403) (lf 1695879) (lf 1695879)) (node (lf 31339638464533) (lf 963864884029227052) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 7305676342096147333132) (lf 14295916691) (lf 14295916691)) (node (lf 16510730430) (lf 936856480941473860) (lf 16510730430) (lf 16510730430))) (node (node (lf 120409073901723) (lf 119858981978166) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 1053968763756265524) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 891794096388620308) (lf 121510733373595) (lf 121510733373595)) (lf 3326251)) (node (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 7231952427191074488352) (lf 15504007367) (lf 15504007367)) (lf 3391835))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 1053947873035026472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 1103490772705525816) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 7231952435987167510576) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 9150638997438796218412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510599237829) (lf 6051207677487115059220) (lf 121510599237829) (lf 121510599237829)) (lf 3293449)) (node (node (lf 88521223397517) (lf 125357211287616) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 981884780365283382) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 7305703369191469744150) (lf 14832738461) (lf 14832738461)) (lf 3473719)) (node (node (lf 125905692565667) (lf 7527091322972686172188) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 9150639008433912496192) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892581) (lf 7305658340891777351716) (lf 1892581) (lf 1892581)) (lf 3408231))) (node (node (node (lf 42334217805837) (lf 136348502523944) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1117021358502264872) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 7969885249331675054128) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 13690830888) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 918839882200645684) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 720657310548230164) (lf 52232641372183) (lf 52232641372183)) (lf 3227925)) (node (node (lf 4228112411) (lf 119860995244116) (lf 4228112411) (lf 4228112411)) (node (lf 35738356228129) (lf 9150611981338590085174) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 909809594409762838) (lf 7181475939) (lf 7181475939)) (lf 3211591)) (node (node (lf 10847144912193109418018) (lf 963856087936204828) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 1053959967663112264) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 7305766427282834440228) (lf 129207851638955) (lf 129207851638955)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 112159246352395) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 9150638988642703196188) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 9150548947436481200212) (lf 120410416439491) (lf 120410416439491)) (node (lf 1648378493627121710) (lf 7010591501604692099110) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647215) (lf 1053944576715079738) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 837764093523214380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027432081) (lf 6272631652368769122316) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 1071957873766678584) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673631771) (lf 14362001460) (lf 32437673631771) (lf 32437673631771)) (node (lf 136352328261814) (lf 963886874261880884) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 7305739396888977145876) (lf 66526426865737) (lf 66526426865737)) (lf 3326241)) (node (node (lf 106113677893777) (lf 954848888546983964) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 963875879145504832) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 7305793443383040573466) (lf 15369789605) (lf 15369789605)) (lf 3293521))) (node (node (node (lf 565253) (lf 13691347020) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 126450682724392) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 1103490769752735756) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960177) (lf 7969885243834116915238) (lf 16040960177) (lf 16040960177))) (node (node (lf 7600842271574581133446) (lf 1117009265149542484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387139475112755220) (lf 1053936877918814252) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569923) (lf 7305703363693911605260) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 909835982688829510) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 136351656640566) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 7822257256844736544822) (lf 104466155454618) (lf 104466155454618)) (node (lf 120960977551514) (lf 7969930269934786052116) (lf 120960977551514) (lf 120960977551514)) (lf 3178801)) (node (node (lf 12013854883) (lf 85766739230748) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8634031095177303195712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 7305766425083811184672) (lf 16040911015) (lf 16040911015)) (lf 3162463))) (node (node (node (lf 17717329924) (lf 3489988619) (lf 17717329924) (lf 17717329924)) (node (lf 4228259887) (lf 119852807815208) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 1103500669249847366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 8781478938181588418608) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 7305586274501646270484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301)) (node (node (lf 121506572181645) (lf 13690830920) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 1116992771199664182) (lf 12953575599) (lf 12953575599)) (node (lf 1576312102153994270) (lf 828744801116946454) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3473723)) (node (node (lf 125355399856260) (lf 8633895967397272535068) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027664488512367419458) (lf 1026932871938015304) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16644882660) (lf 7231889378995314442276) (lf 16644882660) (lf 16644882660)) (lf 3359083))) (node (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 94562832252972) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7969660049559096819724) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 936845485825196080) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 15301640232) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 1026926274868150324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 7305649324896429572116) (lf 119311441748119) (lf 119311441748119)) (lf 3227927)) (node (node (lf 6375858207) (lf 136353669906516) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 8633941019886220738618) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 6789122479731647971354) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 1035923583015338118) (lf 1053928081825792028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1053962166686400584) (lf 5973286983) (lf 5973286983)) (node (lf 1062978719843958954) (lf 882795693226885156) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 9150503880653881835548) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1053968763756265544) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7969930278730879074340) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 117653515960331) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 1035922479140732972) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 6051225687487578062860) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 882806688343162936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1252047977422446610) (lf 105564659515436) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 31339772813353) (lf 116553870278708) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 6789149498030877360148) (lf 135804116066455) (lf 135804116066455)) (lf 3195163)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272032) (lf 1026922976333332538) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 7305649328194964455450) (lf 15504007331) (lf 15504007331)) (lf 3244363))) (node (node (node (lf 1204363) (lf 327691) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 954857684640038952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 8634112170965712289876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 7969822193439333613606) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433745) (lf 116557561364552) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 7674584201973245181964) (lf 5704933443) (lf 5704933443)) (node (lf 1941725) (lf 7674737355146901635140) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 16643981364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1117009263874179124) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 7453367392674450538516) (lf 16711885015) (lf 16711885015)) (lf 3260711)) (node (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1116998268757803072) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7231871362397781671968) (lf 1892455) (lf 1892455)) (lf 3473749))) (node (node (node (lf 4630683653) (lf 14630871130) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1035927976698888232) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1103500666028621846) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941681) (lf 6789194546121779052586) (lf 1941681) (lf 1941681))) (node (node (lf 14027071633) (lf 1053967666190827620) (lf 14027071633) (lf 14027071633)) (node (lf 30239992635415) (lf 8634031084182186917932) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 7305766414088694906892) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 972886377472131142) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 125356808634426) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 6125012669280108625942) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 29139809902627) (lf 1026906483658752028) (lf 29139809902627) (lf 29139809902627)) (node (lf 1026937276964839618) (lf 8412697187890150195264) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526567) (lf 7674737335355692335136) (lf 131407143526567) (lf 131407143526567)) (lf 3375461))) (node (node (node (lf 352267) (lf 117656804573224) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1035944469373550632) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 5903624713299868942348) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7305793455477668479024) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1053942375476805684) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7231817312605183361044) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 990879889489035404) (lf 15704342600) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325103) (lf 8043735279319965663286) (lf 12819325103) (lf 12819325103)) (node (lf 14765719760) (lf 7969876227838769135638) (lf 14765719760) (lf 14765719760)) (lf 3350935)) (node (node (lf 30239724216359) (lf 864776895194464284) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 981901273039798344) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 7305703376888051138596) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 8043744272225569259548) (lf 3825541157) (lf 3825541157)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 7231889380094826070054) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582794) (lf 136348770959412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 7084369473998944649260) (lf 106114751783085) (lf 106114751783085)) (node (lf 184723389923404) (lf 7231817308207136849932) (lf 184723389923404) (lf 184723389923404)) (node (lf 2023639) (lf 891813887597920312) (lf 2023639) (lf 2023639))) (node (node (lf 118209782145171) (lf 125355869110316) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136297) (lf 126450682888244) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076770979996205891734) (lf 7969741118750436147220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 1297071879269629980) (lf 136355146301546) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7969741122048971030554) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 1597587) (lf 1138740) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1116987273641295912) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 9150639020528540401750) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958095) (lf 7305793449980110340134) (lf 1958095) (lf 1958095))) (node (node (lf 1695883) (lf 136348502523976) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 9150449846254446313516) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 7305658327697637818380) (lf 14430150867) (lf 14430150867)) (node (lf 16510730430) (lf 7674755369545411149892) (lf 16510730430) (lf 16510730430))) (node (node (lf 102814874558611) (lf 112162400469046) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 1117012562409111604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 7453376399873705295892) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 3422871587) (lf 7822194192156302082076) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 8486421113790339317824) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 7453250305681208459296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 85771235426332) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 918839882200645672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301325) (lf 1103483074916057126) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 8781478934883053535274) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 9150566939844758159404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531272257522401300) (lf 7969885229540465754124) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 8781623067663315697738) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 112163071557696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 918834384642572342) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810589) (lf 7305649325995941199894) (lf 1810589) (lf 1810589)) (lf 3522869)) (node (node (lf 55528894341157) (lf 6863008536317934354460) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 8634103152771341254720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 6494001601647080685604) (lf 131407143297191) (lf 131407143297191)) (lf 3506533))) (node (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1053962166686400552) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 6493920523659648335884) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 882802290296651824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801187861) (lf 12482723880) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 954865381221548084) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 7231844334202947633172) (lf 52232641470535) (lf 52232641470535)) (lf 3326223)) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 9150548930943806783542) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120960776274080) (lf 7969885235038023893014) (lf 120960776274080) (lf 120960776274080)) (lf 3227973)) (node (node (lf 10846928735012546469922) (lf 8633941003393546321948) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575865442438) (lf 1117009263874179144) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962059) (lf 7305739405685070168100) (lf 131407411962059) (lf 131407411962059)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 8634103132980131954716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 9150611993433217990732) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076833839) (lf 7453277330577507614758) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647179) (lf 1053942377691824182) (lf 647179) (lf 647179)) (node (lf 12953460909) (lf 8043600165833586163756) (lf 12953460909) (lf 12953460909)) (node (lf 1712335) (lf 7305631306099873546252) (lf 1712335) (lf 1712335)) (node (lf 16577650871) (lf 8781560007372927746104) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851398) (lf 589876) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524816023593) (lf 1035940071326974004) (lf 66524816023593) (lf 66524816023593)) (node (lf 48934106603593) (lf 7305703368091958116372) (lf 48934106603593) (lf 48934106603593)) (lf 3211553)) (node (node (lf 158333969637404) (lf 864776894657396764) (lf 158333969637404) (lf 158333969637404)) (node (lf 5570617411) (lf 9150639005135377612858) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 7305739400187512029210) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601))) (node (node (node (lf 106501) (lf 12886007872) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 4832264232) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 9150639028225121796196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911055) (lf 882796792738512934) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 1053954472319729740) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869924) (lf 981879282807144492) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698602707) (lf 7453250294686092181516) (lf 14698602707) (lf 14698602707)) (node (lf 991297) (lf 972885277960503364) (lf 991297) (lf 991297))) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1117019159478976564) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 8781541973183208931348) (lf 120410684874907) (lf 120410684874907)) (lf 3375405)) (node (node (lf 12013838499) (lf 819740897712701468) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 8043735284817523802176) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 7305739403486046912544) (lf 15504007335) (lf 15504007335)) (lf 3440987))) (node (node (node (lf 1368199) (lf 1053928084040663068) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1116998268757737512) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1103490773510832196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 7453313364872084783152) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 837769590141796404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237781) (lf 6124994653782087483412) (lf 121510599237781) (lf 121510599237781)) (lf 3326217)) (node (node (lf 86322065875085) (lf 126456722931776) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 1026920777310076982) (lf 12953575611) (lf 12953575611)) (node (lf 12913148743045081579550) (lf 7231952421693516349462) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522871)) (node (node (lf 94569074278532) (lf 7822239228152575868956) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834058006599) (lf 954875276826345544) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711999717) (lf 7453232293481722200100) (lf 16711999717) (lf 16711999717)) (lf 3424615))) (node (node (node (lf 9887652997285959254020) (lf 94561490010123) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819226795) (lf 819749693805723692) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 7305577262904345001996) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 891809489551409200) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 14227767336) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 954868679756480564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 6125057704176870785044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277077)) (node (node (lf 6375596059) (lf 125358553464916) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 9150639002936354357302) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7969930271034297679894) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 127005338427555) (lf 981870486714122268) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1117010363385823304) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690250) (lf 7453340379872779288612) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 117656804573195) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 837764092583575592) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 8634058127770183745620) (lf 129207314800843) (lf 129207314800843)) (node (lf 1648378493358686254) (lf 7231952430489609371686) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1216014783430770698) (lf 1116994971498381370) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 1466419) (lf 864785691287486508) (lf 1466419) (lf 1466419)) (node (lf 1712273) (lf 6493992581253686394892) (lf 1712273) (lf 1712273)) (node (lf 16711884985) (lf 7305793463174249873470) (lf 16711884985) (lf 16711884985))) (node (node (lf 32437539397651) (lf 14630469684) (lf 32437539397651) (lf 32437539397651)) (node (lf 136352328261814) (lf 981901273039798324) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549287205854937160) (lf 7674674278363839266836) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3195173)) (node (node (lf 10805813393) (lf 963856087935942684) (lf 10805813393) (lf 10805813393)) (node (lf 13624713411) (lf 981890277923422272) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 7674737332057157451802) (lf 15906676933) (lf 15906676933)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 14228185172) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 128649974415400) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1103489670777962516) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958097) (lf 891803991993270310) (lf 1958097) (lf 1958097))) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 7969786150348663422988) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8781560015069509140550) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 105565599039546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 864791188845625398) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 936830092662407188) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211569)) (node (node (lf 15235080355) (lf 918820090991247388) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 9150539929242110165056) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 7305793446681575456800) (lf 16577781959) (lf 16577781959)) (lf 3277151))) (node (node (node (lf 145140367032324) (lf 100059182333963) (lf 145140367032324) (lf 145140367032324)) (node (lf 7449485359) (lf 128649974579240) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 134703462727750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 7231979457584931782704) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 954863182198259764) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 7674521155976508391444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260685)) (node (node (lf 720662262378037388) (lf 14227767368) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 7822338321638029361206) (lf 12953575583) (lf 12953575583)) (node (lf 14832836817) (lf 8781478923887937257494) (lf 14832836817) (lf 14832836817)) (lf 3522875)) (node (node (lf 1026915284114751620) (lf 9150404801462079504412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106405347394) (lf 1035940071326974024) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1925227) (lf 7305676355290286866468) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 95118293082253) (lf 1116987274648551468) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 918828887084269612) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 666609716973174796) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7969849224932702535736) (lf 7986798679) (lf 7986798679))) (node (node (lf 954848892909928580) (lf 15435874344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1035933474257109044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 7453223277486374420500) (lf 135804250415303) (lf 135804250415303)) (lf 3277079)) (node (node (lf 10805829787) (lf 119861129461846) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 918836583665827898) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 7231844337501482516506) (lf 15772459235) (lf 15772459235)) (lf 3408201)) (node (node (lf 1035927981061849222) (lf 1116978477548503068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 1117012562409111624) (lf 5436416069) (lf 5436416069)) (node (lf 1071985919098699946) (lf 8781532974780047196196) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p30051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93a399c25d06ee0a22397c2190e5e1ccc40987c10e7e1b84144807706e2409281dc61308ad40e62d183caa06f1e5424750358ac21aa21f8c05907e140ce31286b28ecb1f043b2503185861ca2817c6650d611e263b387888e0b2044382502d819e0412815c1b304fa409e02b90269f9b060405e4fbf9f7e086a04fc09f1f9a1efa375c6eb013d40a6064847b01791c86390807a8def1fb437b50278b7a07f27c0c7730d991b9604f8f810dc91b1603486c5201540960a181a4a007015c80147f78fee1f52800c39520013e467c8809e9ebf09847af5023819240823c2c8130f094086037826d017910960388424a03f027c37288110d9a017c00281e09f270a6405e4777813e3e4c08346e9813e1b94374881110021b343bb901d80ba406e00383dc885301c4214501980ae09bc05e501787fe122a809c17500ca404a80ac2c90e51404e06982c91f69404601b807a8ddb027c376900f8f821fbc30f500d9f721cc2805c465072a40261fd83dea00f027c37490059f72017a801c5c307dd1bbe377809ea00317842094fff9f721e627fec6e5013d3fee1fd84909ff308bc14541e183c207c23fbc8150fee19627fbc04f01ed3fd6103803b00b53fce14b83889fe33ee43a04f9f8412096c3944f6b86ee0a32394cf9f0f821ca40f7800f000a3daa7cfc6d50e023e7a7c8cf9103e51d8e3f687629eeb027c7ba81949fdf08bc14e4f7b802a027c7bd86bc9fdb1f043994feb87120c927f4c16f1ded3f9e3ca84908edf20043b74fe5836a09423bec7670ef93d2e7a58fc48e431c8404f4fe3809609047f0c1b503ad1b9e373809e9def11a404f84911dee1b927ddcfbb031d3e1e0d98f869fbf01dc02e8fdd9f721b7210bc32b042d3d5e02b8f569fb7019c10b4fd982da063c0828f950e313f5e3cf87670dc53f5639987c10dc13f4e060824705393f464f786b714393eb603580c1048e3eb24bdc97b01de23927e7c26f03f53f363f686ea8d931b243d44f5784de3d5a3dac8150f69201e40488069f971bb404f47a3902a1e8a7e4c2a305713f1e0d083889f8b0a8c15b46f38de6204c3674fc388fa02f27e0c1211f653d8602a81891ec13ece1518fb29f7f027c7bd872e8e5b20443964fbd835a16a40fa472590021c927ddc7191f7320043684fb784123ec27dac09f1f26042a7d9c2b71e860cba3acc8170eb13ec601c805a8db7204c36d4f5d9eba0a2a7d7c5931e67196479987c69f5b012c0444fab90261cba7c8cf910e493e9e0d0838c8e431b9440886d88d8f08dc14546c58efa027c36386ee8d771c8439486bb0d8a1b343bd8fa69f531ba404f46c1813e1b9437486bb0d821b343bb8fa79f1a017a7d2c8010eed3e8e0d681f09f430e5427a83e48dfb084404f86e50dd21aec36086cd0dfa3e7e02d800302093e7603b82890db6204c39f4f9b80e23e6623c80bc9f2f3e4c04f4f8f9f1e027a7cac8010df93e4e37e8f9190021ba27c7c6eb1e1e04123a1c6c50e853e3600383de8df3204437c4f8b80763e2602d8f5b813e3d6c3664f8784f6015c16f81fa8e171fb43854f679ece1c827c2c17302093e0e40887208e0f204c3834f818d763dfe3ca848c8ee720443b94f7d813e1c1c7bdc8130dcd3de60c78f77813e3dd67ad8714827b01b409e4f73814a0a727b8c09f0dca1aec7b7c71503213db606a81108dff1bfc3f687269ed7041402d8f698df23d9e40886cc9ecb204c3794f33902e1fd276cced91e661f827b1c6c50e511f7e40a87de9ec30b8408841e18e52027c36286ec83b3076400e81e0828301b40a04f5f835a07ba0a0c0dd02813d7604f873d1eb720443724f5980ae09ec7abc1b303f53d5626c80fc9ea7007c01881d69ea301b40a047578c561aba365c6cb0ead3d0e7a187589e9f19d429286a0837f06f40df866e8d931b244064f4d824205327a5c8050e8f20543a344f78cfe0f6c27b4f498d1619c418c86a09e8f06e40194f458096076a3a8c8170ea13d0e40b87449e83129426547f98ff2196279fc49d0c991c3e38787a590121e9279ec6850d5d3cee1be837f0c9a1a9c34f856e8f431e843d9c8170f653ce6062829c9e6f196c3544f35834215ba3dbc6590f6e3cce40487f88f5b205c3d64f31867a0cfc15782269e5f3c9c3374f2d8e1e1d2640487489e570a6c14980bc9e5318e43544f27805a00bc2c640818aaa02040cf81629e4b09dc1124f2384ea089a790c5171e3f128c2644f1d803600bc1e44f1b867a0d0403781b504ee089a78cc35706793bd61d28ef49e2f01c423f83a508513c5606a80f69e2703dc01681dc8ec320443b04f1180b20fac34983e89e1f1fb437f4f0d87d63c2e2da85bf0cdd3c2605780b5006506e60db81b90cdd142e349850b00b211fc1f54f0780b211fc1f44f058a9a1172781c6630cd21432780c465091d1ef640887bc9dff035407c4efd8a9a118277dc6130d513be633886850d413bde40887949deb01c423f84208a231444332850a9de7158c3544ef18a1a142c3498eee9dd701c41cf8eea9ddf11ec776c059073a0faa775c43b08f21082774c47b07d13b9e309865f1dcb15543544ee3837608922f4c4090bd11f2640a87c89dc3197c3098edf8a9a1aa276ec4090a653b6e2e78ed29db315d432c4ed781ca04ea25ac4b3096a00ca76ac2a7068e0cb2769c1bb04ea080a768c3db0809) (ReplayFast.packedGroup 6 0x193288fc2a3066144760da8226a23701a40339118900f201c3f051198aea17aa88bc60d0d5144562528532a2271dec7d28f6322233ea400581f0a21f01a423887c4a21b01ac05f80bca2170e741f447f78fee16b2884c04d0115441e2128429073e3bf2882c6db0ee9440e1ef91019f02017a87fc6f90db143f60a58076a1f709741bb834aa1f319cc0ee50f78b0a17da87ac25d06ee3f2c3b2834aa1e710c40218720a1e3153c0b350ef807a0fdc876c3df21d73e0402e50e9a1d239d42008e66a1d30fdc1fe8e6ca1cf037481250e5830a037409c50e38d1e1aba7efc185022115e61bb816f1f75129e0bc82c9020903ce1048fdf04c206b403380391f6e033c36686cf0d723e0c3968f651ebe3e8c10d868105860b1c16485791f660cbc079875b094e1fa2870c4b70a8614e286fc043086601ea86ec139027a039429c50db87f6205a2e5c5c50b9619ba86cc6750d51435e03581649aeb35cc2348d74a1ab154c35450d38d221ab2173c2dd05ce43461d483a70cdd433e3be83dc9f7f019c131832b1f7d056e227815b0115433623d83eaa0bb092482e50cb8c5e1ab2864c271018a0e0414e4f67894a14c274bc1a91fea3d9c0f74e8988d6119c74b8e890b760faa863c4690f8943160138110a18701540c480bca1831a3c35850bf806e0ffc21990bd80ba3f7403c50bb8806017485cc6d70f3e124285bc6470d5142d630285fc8da31b447fa50b38c6a1ab2858c6010d51410e30090429edf1be47b750af831209c41be82e106dd42b631285fa9f9b01547e650ab816e0692854c6490d51429e1328fa8a14b14b409450a3853a183412950a18c163b9284fc39107b9427631380bca137139c08950998c161aa284bc6d100b542563b3861aa127014c2d183cea123169c1f5508f822600bc1f4508d832201e436d8716a1170e841e642f385e60bac337439b87361daa821c57f0bf93b3e0b590429d5f3abc7768eb89d9b3b3c23b8ecca1131b4402e50299f721bd47ca902900b9421e01b805aa10b10cc03c50838aa2137a840c3cd0c1e3c1283fc4a320c900567878014a0fb056c83dc6450d5141e601e805aa0ef00c41e5501b8f8a1bbc366877d203541d62018060a0e71a7c295501ba036017a838c6710d5141be27a810aa0db1d7c32c5061a0c20dba397c25900ce08cc01b872ea0d700b400d81d6a0d30c9c092506789063bb2832c6c30e89418e15f831aa0c309fc35650378f8a40da82fc39107bd4176228808ca0b7120c05e50598b460f3282bc4e707d1415622786a8a0a71a741905051864e0dc41b75013806e404a827c39d07954136061844d0119412e2d19049873a0f32816c60704a140a60788517020d404e03b8fa19f421b72808c15b0d51092e12586a887430e8c1d0866e8497012c1258455011940260bb87c4a003016c7b48f849ffb11543544ff78d1e1ab27efc259007608c40d582190e623e867dc805a9f3f092c354404184b608140204f6b81fa154c0b14041808208dc7b542ff85fe044a7cec0d51fed0bfe34b82f885ef0bdc33382fe9f1711dc30f4f6b80c63e72390c0630e413c3602c8f0c8d8b11b43624f1382da3e2a285c50b0a19085e0338216902f11a4248481584ba3daa409c069200120461339012901311bc7d0480180c63f7a3ffc04f1e251ff60b6902c8ff7016481447f982da041a3f9c16d1f3d1fc623390088fdf018c80847ed809e075a092c065024901ee031807a8433019c10c412780ca049a094c065025101de0318076881f01a4207440d80d21032208c069082101e603180788437019c10d441380d2104a3f4c8090ff11f5e40487d68f9720243e5478b902a1e2a35fc8010d7d1bd640086f48f8b20447fe46b990221ae23c1c8110fd11da640887828ebf1da43af474f8ed21d3a39dc7690e751c4e3b487128f771f143dd47a98f8a1ea23c8c7c50f211e063e287808e231f14388439b8fe60e6a3f1c7f30fc51f663f987d88f1f1fcc3c747cd8fe61f32361c8170d851f7640b87dc8fa7205c3e947678ece1fc23e1c7670f851e7e3b3879e8ee31d9c3b847c18f821fba3dfc7ed0f7d1ec63f687b08e371fb438d46bd90261af23b6c8130ed91c7e409871e8cb31ffc32c47f58ffa19623b5c7fb0cb11b0e3fa865887371dac1cd40158d86005235fc6bf00291af635e80148d731ae400a5047865605d4131834aa08b09dc312835704593e160698f84a00711ec8014fcf80ae3f3a7a7c6891e9d3c8e0378f229e4b01bc7924ee980b23ba2210c071084102460358090811b01ac0464edb80ae3b6a0fdc05703f5108e0388422884f01c4213420380ae080a0ffc05703fd07f602b81fc8403015c100422d80de08b2112c06f0449089e0378226845301bc1144ee380de3b8a115c06f0455137e33a84de87d701641f5411180aa044208bc055022d046602a8118811701ac045408980d60222047c06b011d045602a81148227015408945a58ce61692272c67509c9138633a84e089bb19d426e44e38cea138a350c6710d413b5e0368ed6827701b409d413980da04e209fc06d027d0fb602c83ec87df01641f743e980b20fa2783c3a51e0d3b4e02b8ed28da31b4440087190321410e0a381909f773eec02d50418006016a81fc1811edb01547b6503d8da220043a0828c8e731fcc39c502580aa0604088473f8c26)) (q (ReplayFast.packedGroup 6 0x393631c8f3c9c3718ac6cac68d0d59364625786970cdd35f61dc8d7b8aea16426a3c64f0ca247926a1c54f0ad533963488ce386b61ac2668c4b70a7245642894cb7876e1642659c16302c201240464c8d8f221f3a645c6970a1132262ba91570bc9320e3e387dd0bc92316309808704a11c3e0a8870f09992196026809090b3387c1fb8e2090af383471185e11c5521062ba883d8b2620ce8a887d09057476c19748238bc2386a197c83510662104415884b10460cbc42b884b218a21640908ef900da01ac6418075004e006429480f910ca15842b2883d118301c4035802b0032420422c485990b2150c42348b78d0a1ac242ccce3108d2106425883310820cbc440885923e64314056807100d601bc014806d117201d445b8215119647b446281211906080c2c286330bfd22de035806f00da322c09091ed118922c62a886752131225e1a287578d1a1d5a44ac3450d5d224e6f68d4d0586374a435c1cb0b312196036806b190635ec67282c31a86334242bc0ad10ab00a40fd48538c721ab2428c52723a52106415884b1082214442991ed1129214e090806b00de01b46468897042a322c03a91f311252106862832f10562104429484f895e1a3c2864841909621042a5884e9083210433a884b10aa1aa42a8885690ab2104300860b10a9214e415884b1912214c19790c519c6351c42bcc8d10ab215c42a88c1042a21aa42bc06f00da22c443288b7042a364242ac0ad00d600a4036807503f6320a429c32f109f351c671885310aa213c42b8c8d8c0235f2427c07100de08544274c89865e20ac425807100de150c2a68c89042a323442a8853109f10244278e4c991b0854037806d10d622c46c88865861e2192435c07100d601bc03a8cb719661024187886a9913212c2a685430d4e3652641cc8d19060b0c6444d959b2a35f44604d95865e35f445b8d95061e21ca8ffc3bb23fb1fd48fdc7a9099147e63d487f4a3ef182435451f58aaa11726ccc1eb1b153656038806b005600640368c8d1b3210c41e48d94a3e715346a3c60b1a8d47c62c991ef8f9a1d2a8edc06b00de0a5c8ed51df85420ae27b5c54b0a4645126c6c7c11f95350e0a58d429163214c09088b09a8f01c4035849908b935160e590ac865f0cbc1904ce380e201b429e48c19182215a406c7a9101a1a6a197c32f109706847b548458aea08542f3432f815a00a40fd802705664314057802b065e208c67188331082009c00c80f7105e20d441488470242211442585291b19212e4148019005201b46a381eb040e212c6a285d703b9363618180af005601b48ef8d8f1af613b41bf8d8d07e216ec79e51df8592081c7d94ce38a4a19c425786891e1a143a420c07100da15148ef432f90820cbc4194841904620bc0778840865f208c41a8027003203dc8f690c5060602b401481fb054e01b44178847057204843a28cd119c61d64164832ea3db01c403691eb8a8614f28f4c575042a479e20485eaa3cb132c8f1c2b923c31d3c3d54f6b80d6009c00c806d1ed6057a8efc4b10a7d431605590c48b6716cc3374d7b80d601b46bd8ce3029632228eec06b003201bc01486a921f2094a8edc60d04a147663f1875ca3af1f342c851d58396458a856c5750b25230609088c09afb01c403790ac99cb01ac0368d7d191a052c672484f861e213a8e9c6890d414746312864c9933052464c51cf84ea06ec0fe51cd9ed204128e5c26f23854726026808ca38f07040e1866ea38b019c12c8fcaa38706cc0fe46b983521ae28e0c5a907c546fe0698776a37b108c214854722b546ee034846f0f8946e6133817d1f5146de1758110a36b030411f808ca367061c19b8138a36303148d7c18301793a6674283ff1d3146b668f83ff1a3546ae24183eea35318042fb51a784da08f40da8224a30f060c8c351a5830609c41c0836ea32f01548cb51a3896e44ea8d0c5750b2d467e8c180bd00da0d028cec42f085a31d28cdc3230d12149c8ccc31b0d4143ae87583dca32f0164288519589061ab2880c0c7017e31ea16bc46707f644041f142cf859e194416b5193806e10bc03c519187f60f8a8c7c52f08193f561198fd4a31b013c07e4fd580ee3f547ed518b8b9e080a8c4c17301a604928c3c27106dd46162f0861ca30701bc13b80bc8de7100426386f300b9460606780d318c91bce37980f088a31144306808ca01b40347ed517f846645f60d68fdaa2f7014c01951798d2a19ba8bbc2950c2645d60418250a2e709640d58231043145c60c280dd0231456623f9158a2df05b47cb8108a2db061c19b827706dd45ae19b8f24a2d3148c1e4516786a20aa419d51658aaa021c0b351638ae6164a8b0c7d30f8d3ebe2b98faea2bf152c354515d8a9613728adc4b70a75040606b813881f7040400d80faa2b30e941f551578b2245563e587e0a2a70aec32a859687a3181c35443c7878e007c1e851518e9e0ada8a7c5450962137a8a6c6550b21452e3d187c90b22194c26451498962138a8a3c4af09c1451625784de8e6f1f7439b514384460d028a0c57f0bed44fe2a3841b0a7144f62a4913b826614ea89cc4b10a7144de33285389f270a447c951358d6644ce318862f017a44b4898c49f0ad544be31880bca25b067c0cc80bca257062c2b55129a21a15aa893c0ef029d449611185f8a247088c19d5121852e) (ReplayFast.packedGroup 6 0x1534669817b216e12646808d1899a710ac239805519be11342b28c6319a605c466a864b19b1335602a803700ae335c00b80230412096c74387211a2e3352691c4531ff9340601b80571a1a005c011820904b63a1c3908d011a2f08bc67ec5a303b533761fd88259a66314c0d7805925124a2c69880591a2e1a7c02a8cdd02f611a402b8d0b004a005c41292211f521bbc392879f19fa0f2c215848e99fb168c67e820703523c4c0f78cf1057e0b2418f837f1a452096412805900aa337468b817b00ae342c21585471a6e31dc2218d2f0a7246ec25886cd1b023fd467e4d3780b2015466e8d1702f611a403190369a2f015c02c8d0b04b609a468b86411a6d488605a805900c601a463b92211a5d4a2e0d88c52a513314c2af8e0924d549167049269248934ce7048d3324d54a0e3d5874f057949c668e83fb1a3d34ce629805909aa34cc9418d1c9a67009400b8c5309aa0f242aa844900420fec07f8d1e98c319b4333851298bb0ff42008e8098a7314c0128021002e15342a7854b0792318407c8c5c8d931b242644c618042005c07c805907fa10046924c5d80b234cc1fb8d2a98a7159c62983fd24e1314e02c805718a6314483d4c5380b201546298c4520f5314e630805918ba43a4629926a98bb08240d791971a7a016462e907aa4e30fdc62c907a903f11cc0bd84f5103e4106104825b0f8a1ddc36690409a7b13ac4334c6198c2192c69e525989d6210a69ec0591a7a34cc2018d309a7b0ff41fd8d3c98c3350485b4c5f98ba100462b41e798b60ffc62b41af83ce06bc62f83f707fa318492c8eb698c3317c0d78c60a4bb06b40f04fa3a3de1662630c3f707fa316483d8c6098b3382462c4c6187fa0fdc1fd8c6124d63aca7d0c2611f453a5e1038e9698bf079c0d78c5e9bab370402c80571baa32bc01d82371f421fba6e0c2810412494a62fc0591d8e317c20084031d563b0c6e0907aa4b3009400b84db1eab15341e44e8784b606a411b872100f60f6436e8e6f8e4a07c2704c025002e19d433983cc9b83009400b844909b60f226b4c6a91a83008400b867501f934fe29180fc835f079c02c81af07fe0fdc94186750a9641ec76141af835e079a69ac6b7106d1b466df83fb1b8106be0d786d107f606c4688ceb50aca370a368c0591d5606c626c9282835f01640108017035e3d5475541af8a2a015c02a83fb0da24a0c291852909b2210c40c884d1ad23a1c71b83db07ae19ec278869b100606bc0d8825b1a07192c73746d180ae015401080171d6a35e472284d902da360407c8e0902861b4267ac2c91d4533b602c80571c7a33862018e3a909338142018e02904b016492e80571a16009400b83cb0b4633f4103882483cf016469a83f707fa0fec92c8c3f00ae01546a08d3f1a22338469685650abe33d4424842b089610ec0f38d3b19da11b41ca92710a5a14e420684d10f0e36047dc8ff51a05212601280170796175442441e781a605b4215843b089a34ec63f846d028e079a92ccc3f00ae015401280171ed6350469f8d1119c234b48b48d8124b210ec6818ff51032438469d803b03521b3c938839519da034c35e41b182da1bac7e5871b1ec605b40fa82bf06460dc40ca41af836206bc36152878d361b0c40152858ef23e947878fa90012041a941c021002e03f2940c267202949fe3a382bca4fb15448a24c3f804a005c33a8673079a30fa93dc44920f541667458e8387ee3a0a6c0c025002e41620f3c063006e01e436e86d91f723e543e2805b03ce0412648cc911b02052464b4c918296051464852798df204128fbc67323ed49de2cf86a8a4eb1aa430583caa4e702d40129266a37f05cc8df527181620084772813aa4df07347e2526d839e1662935c6a924d3009400b860b0b3e0f2a933c60b0c02108a932c013000a440a931c5730b2113de25184f6a4c30a5c1c6525f87f60ffc740525d80b2496e1fd83ff1a4944168828078a4b3009400b859f0799495e3cf848ca4ab184435450ef872243ba929c05900ae49466ea820d1c29493e83282b6a49b20cc8b1524b8d161a82924c1f50dfe042a923c4d70d51491622486a8a487154c2aa83c8a48308f414e523f86ae0e2291ec5490d5148ee8f08fc89093212441c83db108548e610482071bc948d61048824905b48e491a8831104a0c1c4165239905a20941888836a46f01641038deea46b015c02a835b05ed218628d8860a03b1b4c3bc83fb203943ee0b790faa467096c0f052318d7607c2917c1850a02044a916c39107ea0f72915c1a9245309a40f85227891640168028798896b007c012802b006212d42704f099e120faa912c48307d5488e2e191c2a443110c90fc39f08413de60b783751ef148760688149024d486e34886aea433097c7d45217837e07ea90ac0891dca0232909c52f02513f5612c8fd4a42305ec7e5520f86fe0cea906c0bf02aa0222905c3ad0cdd482613081f4a40f055c080520582f2042a84ac219212a1cd26c6cd8d0c350f161e2804f0b49213e0d1849b0ad5171624085ef075a108a175cff72182148c7b58569109e159c81f82eb095e19d428484dd1dde17143375203893648068968d42a3cb1f8c2f247b98fc61ee28abd1071e094546089830092ef1d3c407869a91c3248447080ef12ed431602b81fd005202f260ac5750aee3052840c0750e1d))) (q (q (ReplayFast.packedGroup 6 0x16402a8d4b019e015c6d480391f721bd47fa80f11b42130c6c0864b032f36fc1ff8dc68167016464b80551a96033c02b8da9007202cc05880a30042050c6488139064e06c46de817904ce0b2425390150e02081c3b28da106960dc414e822f047a065c6d641b1804202c409c83270166028c02c837d236636b47f7819780ae01646d481ad04c2018c01280171fb61cc47f68fb90d7e1b847fa87ef1b4210ac1d890391b7d06360d7805900aa03cc6a580cf00ae36a405880211f6e096c366872d0df2129c6de818d0286065c64b8c91236604e46d6832722fd065e0d780f300b206340a180571b523edc36a874304b6082405180171ff202220c6c05900aa352c06780e900ae36a47db86cd0df2129c6de86cf0e3e3d9436d803901e2130c0c68dc7032e36fc1da83b300f21fb464b8dad1fc6368435c8069103a10fc6e2419780b2009400b83c90856113403c8c96831b015c02c8da90412028c01280170046121c1ff86d11b020f241e68da10856163c0d4807903a6325c117823108a602246d6916b02c103ce0d7805900ae01540d880f3031a0b340b68d531aaa3edc369871b06f6065a166c1af0072016402b82cd1c7639cc1049096859b06bc01c805900ae01541ff81910e323ee437a805b18a60e6c7db8d53059a38ba1cdc05900aa399c6aa82cd9b02033c125c4c301e1063607981af0072016407480a300ae01540c682cd073631547108d5924be05b484b854f21e2092c91b439b859a0ffc0c680f3035e12b40b6839b06fa064438c8f9520c61ff21cdc18d059a0ffc20581af095a033c079803901d202cc02c839b06e215ec261855301e2059c37886f71fa61be436984a71fea37d22bdc1af01e60b341ff81b1031a102c25680cf07360dc402c80e90166028c0128017053a18348b283c903ce0b1a205c05900ae009400b8c51081638ba256c05900aa009400b8c451ac2102e92190b6873700e402c816d1fb2063c7dd82c90e32081c74f86f51bea03c42618d80859b063407981b1035e016402b80551d1638ec6b680cf059a0dc41be8cf51fb10b3605980a3053a183402c8c5b058f153c354418d904203ce0d881af0162028c02c805700aa008400b8143029605140798e3b1ada33346cf816d011204e41178327031a3eb411f8e031ca63fd40d482612019063601080b102720c9c02a80591ada015c71d8e7318ae3edc10490150d9a3a8c39691b322fa394a079c1af0296050c02c80a300ae015400b83ff189203cc6228d53190a3584045808908a6110c11790b71ad6355462b806908ca3edc10486cd0daa1f143a1818d051103ce0108143016206bc1ff8c490276052c0d880590146015c00b80f319da32bc717808b08aa016402b8cd518a21aa2079c16d035e033c058814300420ffc624813b080605140a5803900b220946648c3d199e335485b8cbd18ae3edc10487f3202a1b3436782cd058e331c37c91b30ff232d403380f30fda1f14256840b0af60e6a66ac025002e151c26a83c8904b06c441280a3002e022c04486130162008409d854700b2110c0f386a8904b028c00b808b0112184c05880210276151c412845698af0164010825b04ce098473091b31c9131260a2814300b2028c00b8c4919223674691808a836306c40b6805500b205c46b84c539b8201649298c4d840e379a0d8c1af18ae1c640d88c531f7200e402c805700aa31346a98c51019e40a46698e3c989b314c7fa8c4d1042153c83d4c4d80b2005c01190f9189906c60d780e921e206c44104c57832206c60588143004201640d78c53192204ec2a1814b0362016461e86a898a705140a180b10146008400b808b0a9a314c09d80a3002e022c21f854d18ae197c29c4c578146005c045854d20f5314e02c8c4920f531060a580788fdb019c0d686bc8e5f00fc0a480f089af009400b854b1ea9090e0a5908c83631a9c322856a835f314c02c8057035e1fb41ff81b11a1638ec62884d720f506c60d78c53048606c42af80591ad2310435441b184861fb41ff81af0362314c02c8d3103ce1cba61fc2c90fe5135e010801709ae153c07c472f8042005c92380fc84871fb41ff81af00b2008c61f872f035a06a43228e530486380a61fc0590c8a34c2397c7ed07fe06bc02c86470c8a39cc61f82090e5d30fe353856a903f08dc03d472f816602c40518059002e008c32286010c16183431c9273044e023475c8ec51ca61cbc66647ed835e06c4629805918ae207c61f8dbf0ac21aa402c80571c5e191c733820919a9090e12187ec99ab016402b8e2f016602c405180170046191c300860b0c1a18e49398e67044e02347568ea51ca233240d6872f8bc21cba61fc0591d021a7c692818b187e139c29584d70ad530fe01080171086148c6a180f8903f06c40d7805918a6335469241af87f60fdc0d88c53035e015466b8c3f1a82207c34f852b09ae210c27a907b1ac9207e66b83fb07ee06c40d7805900ae015482c8d571c3e207c3258e5499af0fec1fb81b118a6335c61fcc3f19a634a266bcc530042005c69f4cd59a82334e2af907a8363314c00b802503620f2c2cf83c909aa209670486a88363314c0d88c53035e209466e8cd309ea05ec2a684731c12015c85b8cd519b211342218d0d1a32335c69c4cd980ae31ec6358c6f087631e466bc0692081335670484730856) (ReplayFast.packedGroup 6 0x329c6518cab1936327c1fd85a90412209243ec85d0c1a023c43a842b00ca018c01881b50846120443e8c87066e1aca43ec60910b621722bcc5a91049023e42e888b011e030c35380bf0ad5023e30688750c1210ac046804b011e050c000809300ca01a403385791b2637840aa887d212e36ba2bcc42b011a0124025801d011e1624113827704da216c0a1806500d236246f48cff1bae37dc0aa82090af2368a621c1330a79222e42e88750856310c05480c3084600c400f860d10da217443a842b012218240ef888a988721d4215860d011e023400e801f0096108c05d8479044e222a61ec6a7116b04cc459c53b0cda0d02445c6a700ca019c304885b1b0a05542b5485b90b621f60e681c910f921b605380a9044e00c4211485b90da073c42d48898cce0cea11dc1cf047521e60d08d428d7f04cc35f4877836607ea43ac60910ea182c45948758c161834031806710f218040e788b504761cdc88d487185520be2434cc8b207d217630688770c122224300888b22361f843e585750b26072c42e486786b6486a431c26f04012186016801b03b91ba63748001001a43aa426c3cd24fa0f2a424c2db03fd210e0d981fe907f19b417e483b9ed2017241bc37f233515e601c85789063030c047473384621cca412d265246120860d69208903f1a3c25b8508903b013c07f4819877646823fec8db11b21474473437b86f632646c147ed8a96137a398c0c9018a15b238fc341047a3c6a37ac40309211bc611e86e18b4606d40ed46c98a861afe258853a8b0f19bc1d0858700651ae61ce8ee88cbb16ec912458983763c8a26bd2510412313220cd0d306dd0ece3028589083217da1d8c60d05390e6e06281a5053a092e2a7911683cf088c12741d38cc6197433481bf04de07f20d8c23f035f013404441978b5248a203bc197035e01dc02a83fd07ee359c26b856907fa01541fd8d7707ee359c9348c471de5065e0d78077032e0fdc66980551c12310a0cbc1af00ee06c49348077035e065c0d8c05507ee0fec6b241af80ee06c40f383f707f606bc688817b03a506be03b83f707f6079c0d7816d03a63ad20d7c1b10aca06bc40c807707ee079c06780570d7e05b40e98e3707360ecc1d841d3835e01dc1fb81b10a2a033c074847309ea03c442181d30e06149c41f87c3109a155c12586b88d7f015c6e18da702f611cc27a864b208236c235ec15501151ae634d867d0d6e4304418835b106d15ee2ea83cc89ab12942644243807e090a0cbce09032d12b60b687768913075c2d2440b9fb63fb48e243d7857e45b21d8c16d019e0ec47ca87190322052c3258cba876705b4051801703ce0ec47ca87190322050c24c808a876303c4681439b82da033c7db820904b61b347dc86f91f061fe41ed83d72221092e25286c8836301dc12581b086f7052c0a28c92836301dc1fe83f718b206c475b424b89ea016402a85111085079e70481b083a73dac42141b1a4d2065e26b86a8831b110435440f38abe1aa2078c17b09ea041a03bc05900ee03c4079818d24be1594745418d81e2016403b80f30ac2315493540f380aa01640788d591d1a465c92c8e8e81e301dc0d780e900b20154012801701e203cc0c681971cea35542018e73248a0f241e58f6b0b4639dc6298d3c832f06340798e0900ee06bc01c81e7019e06c40cb8ced1f6e1b3c7b28d230146009400b808b0792050c12541b181e200e402c839b19da08247db86cd0d9e1be436d871f06f621240d88ccd0806333a0d8c1a9004a005c0d882370856074c2c783ca873703a402c8025002e49a492283c907963dac31f85db229e168c2cd8eeb18a617dc433886310ea21a4438886108123aea0d8c059004601e403d8149103e08bc11981b11b0e45ac6ef437b802e008c124c5a303b9079e01c805900ae015400b80231aa635bc10484031ada016c36786d50db61d0c0cb8c8503ce10ac03d822f046e33f46a741e780aa016402b8d5304b6009400b83cb0b460a2c11b8d4e832f3824051801702b641ea0c6c1af00ee03c402c80f30492314c34f803900aa063402d86cd0df2079c91a8d55019e129c7308197057e39dc0bd810483cf0164124869f01e200e402b80551aa6385406781e68493382401280171b02168c26a927483cf015402c80571aa62064629805b0d9a1be40f38e2d04ba05e43e2848908ca20ec6ea84431c71079e02a805900ae354c0cb82bf020a05ec71f41b180b201546a78df5019e129a0cbc37f063d06360d7807700b2159407880571c7648d473940f380b206bc03b80f30166158434f80e9031a0dfc0cb90c10a55065e81784e2831b01dc02c80f301661a7c69a884c81e7016407986451de503ce2b28c5e81e3016432380f11c12192c0f340f181d23b7c320864b01e2158485b40f1816a0164012801719da02cc1d783c90796453c2d185d50b36108442485f7040e21c4431886908123abc2018eba816702cc20184011d4d02ce75483ff1d8101de0d7805901e636dc0c68db300ee02cc12480f10146005c045805918960b1a078c0b30492016462586a9089e114c0cb40b380b2312c0518017011202342aa90b680ef016402a8d4b019e015c6d48039004a005c64b8063016606c436e807700f208bc21582cd1b423fd40d486cf0d7a3d941d880f11b7e130c1e442cd802e008c0eb41b18166)) (q (ReplayFast.packedGroup 6 0x36fc4e848b5903e36044dd86b71b26273240fc549116a33fc115478d812e323440f84071b022a546d98de9077637d403a85430f1937d66c98ad49bd3364c60d4a95952a1adc5d88aad0a862a661dd80750f192a5635b8bce903f025c64680ef1b0235bc6a784071bd22a6454a8aa10776377c3a587a7099e133428a86570946207c15d81cf15492a862ba8bb316822a8434282a1039e1ab415d8615182b47943a54a959ade353c60a83bb1bbe1d2c3d384cf099a145432b84a3103e0ae415d8305039e2a526efc7cd1af530562ba8d811ade386c2038c15039e361c3388d910d0a108c35683ab075a185433785e5053e1f843a482ba9b0f2d8c60c82a1060a1a0415b874b0e8a1f8c36185e5094618547fb8c10982b364c5604a99880e386c6b78d81012e32340778de916c22a6403a8d9315a303bc6d68c3516ea15dc34082a123be150c6c34a9995a62b4454c86850aee2eb25b0cc15182e2d843428bad9bbe1d2a54cca9919a62aa25b0cb6119a62eb26f4c0ef1c361adc2a18db10aea37841dd878d00ea2a3c6668de7a3de35ea6f0cb41154233340e791f09b6303bc5a48aa9175a2f34150867d199a01d42bb8d878e8a1d3436187111b6132366c08e1b080e3234544cb1915122cc459a83bb00ea15cc6c34c8d880e375c6f08de7077637a403a8c8c9bd3364c5454de79b262c6a6f0cd931665377e3f186ad0c2a17926ebc6b715ea2bf453d8dd580ea0eec646c437191a35ea6e1cd91084537060258090907b15d40e782a1061220f26dfc1cf054236f61848833103122d62a488b49b67364c61b47938756482a3c6c0ef086e1e343c987a50e2613346d8d1270942046c29d4daf8f9a164a6d6cb75060a2f42244c031003e12226c8c0bb015236426d3c075086d361e21b8d870f19368e0e782a10575368615483510679367e332853a9b27150c8384d91853a3362244c3ad073e122266ac3c90b490d4e025808a812f0d4c66a80971b2222241b48d929b3b1f3c3e8874f0f52362415d4cb5862632d26c9c0710a8633fc2118025017a3e4c24f912904a1364605380bb0522108c128801f0115362632b84cc99331ea42674a57860e295a04bc5431b0a326432f80969b0f1f2c2c84d858a861aa266cc47919b1360e25f81370a7536061ab8c990d6214d46bbc6671e3135c623c84229adf0d946b4c6910d6135961dd8f1e9a9f0e9423f842299ab1524459c13319a90d4e2a3849d116a021624e8085016a22241b48d691a9d021624e85470d5219cc330833b010a22cc09a841500e20d9c6b280a306a610fc6b6c1a50ad535ae44186b7111935a6038848104fe35926b3d0cb0cce0d02444c8890d610d4e00b802303ba094a042c547082a01c4354829722ee197c330824f04a214ec19d8085026a0d4c05e802303b935967c99175017934de31f86ac90d321a4288487580e200cc07b8874993b1f843e58d7a915f22bc44c830500ed127664e8d37093a196c76f449d843a02d486586b108520ccc1b483ab075a0e7c337919f0d4a020c24e84609ac32ce435b8b009ab300bc00f80fc9aaf007c0ee4d55a3c213226a9c31306122d2205ac025016a10a26a7cedf1a97196c3564d418a9a41c269fc5270d12142269ec7a90f9d34de69b86b304ee08b401884290172125489084189a6f120413c822d006210a269ac2fb1a67061406e813a8f6f0a842bb87b69a4720143a387a30572195c2654d17a4fe2012688c0330562340e25d866e9a031a1486547a1894a44543d084c899ff3cdc8654cfd81de235a66fc369193129d6188831314e93366240864c993b336464e4cdd84ee480c8c14cd9810e10540388cdd19be151c66c4cdf825a337c116827719eb09e43594ceda23e3d0c7e24cdf804606d47c9825499bb151c0998cd99dce14ea66bc3b91e41327664e8cd69993159c23083af1991335e2a38cd58a76197c3544cd3860a477a666c30923bd332628a897b099d331e0bf80bc997b1d7c1984cbba2aa164a65ac309169532ae184831511d9327e94184ce993b327c6528c9c994f06ec13a822c994b029c052822d005a04e2651c0d701fd327620a85471939327e2a38337193132760388c9d193332643544c9d84ee46cc0c380210179326e33986a89933196c3584c9780a640e2649c1751f7d322e1059030990f018c90c4c8588d215720f3c60703cd1cbe068872e98bf082c91c482d860620b2460c54d1181316e0bb921298b319d46c844518186114262bc4752381315613891b098a700fc87e421784c6085a409c46d102531461328fbc900300dc4004c438a92310a35fc5450d7d21260de88488de3014c37841b1818206c2620c03f188131360c0811285d71a3c1754c4b81ba48ba624c27d2315311e2a491a2988b03747ef485d818641720adc0bf02b5216e301914083a716dc0e9409584ea3b8a047c601011e025403180690c1a182442e885b03b2329242dc6090c1a216a445c425084612c443ac39f09c508ae212842300620eac89d822a812b0254047806300ce2174306860903b2216c64e409590ba183443a842b0d4e1a8c445907b0129222e00e801f044e02ec211487d8d4e1ab43598665012f0cdc29d409590ba183443a842b012a00c443e8423017608a204ac85d0c1a1624304808f10ea10ac04b809500c6089c0ef80bb04f209b421183a510b6) (ReplayFast.packedGroup 6 0x15d435b8d87039e2b024f6d0cb0cce27b435385670682145408d8c150d6e293a60acb33165e305458d49eda196199c05c89ed160704ec1a04a4f95fa2bec60a8af493db153c67f4437812e10942408d6f1c3602ec21380310406432c32d86671fee0e7c00f802f0172101c30686a90a9e04ec07f831d0682084c21b8c830d6e27b42ba91190fc21f2c6bd85930776073452749ed979a2d2452989ed1aa62c0a641cc830aea44643f087cb1af6164c1dd81cd14c5320e61a8b75143236b45398b0381de07ac6834437863a320c5818afd15f22bd42518519086d320e35b8b33166e2ba458d8a4106160eec0f58e1e952b182454a4c3d89021092510c1cf039a2882557c3570d6622242408631155e10a224ec60b012e02d40388085093a337c67f8f92982b0eec3d040ed99f637746fe8df91a9a37fc076826502f62ee627a877691270eec4494bad860e0ada042c55501092a8623c8aa096e702d40388429220e007c05f9215241a02243308341067a066466e4b618236084c1a04b218776452a568c3bb0f1f377c3d384c8893b021424e88c4886f0eec26487a70f9a1e3c3f18819086e44640e280730426094a557c031044d2a8624c8424953336446a08424952b12246c88428951302a405d829c940b02fc044487d8a9a207a04bc0970d461a9c30686090c1621f46b78aa5164221b41ab8e1b139627c46148b6d159230945028bbe93e31adc5518bb917762d0c0e782a113bf0c2492649cb964e1adc57b49a998ee231e27a8c7e90fb025c30586090c1a1a9c35184071c362a94590886d06ae08ac43e88c71fa22a5460d8c3715322b52463ca89139521f604b860d0c1608ac3538aa510da0d5c3518b211ade18244638aa1135221f450c8a0713be27c40e78819150b47bc641487d8d6e32344f6422b8d4e30f4115848110f926a6939860d00e226a454289b49353183435b8a8513512a863538aa510da0d5c351860b164249cc0388a85139a1adc4dd4a858d4e2a9461e913310f9231e04b86a7154a21b41ab86a30c162c846b78e1b1a9e360c304860d080e2a1407788c7155e2b442ba81cf1532361c5504ad181de2d8403a8ad0955f03bc35b8db10aea2a646f048c781de231c5698ac115362abc1dd8de719a5231e35b88c7096e1a3c0888512950b182c304860d150a375c58d8dd5166521b630592730c1a01c43598889090218c443680bc950b2a145454b218d0a22dc68086ad084617141d5853b066a19ba542ca8514fe0eec6eb8d7b06ae1f1c44487dd1557084c88c4a1ba3c6133a50bc0ef1b3a46824eecc990f9d26961dd8d7a8ed71a2c18c82f88e930eec2c840978ed6151c64d876b0a8e26946c087491bea185404b840713ba2ee45de8a17154527763b589a50e9235bc70d809713ba2b1c6118c2716d6073c641874b0f9a475453449dd8a8e37d430a9071080e286c4ee4aa5826a0da4817853a9437285c35b8c24942f15d40e78bac93bb1adc56449c78d6e2db24d2c7490ed6151c6fa86151c36025c2038a81164a2c8c2bb85e50fc21f2c4d28c9b1641269670d8b2323aa28e23a4c76b0a8e326c3a448c781de2abc5558a8f154a333433e8577054241fa3a4c76b0a8e22cc6c08d6f1c36025c3a488c7139626cc50b89ef143628144ee48c78a8e37d430a88b31b02101c46389a50aea17943f087cb1c1235f44d549a5916627b435b90711431231e70d8407138e26944e485750bca1f843e591d513251d263b585471bea18c44598d811ade386c20a8097080e35ac0778749118e2dcc5568bd31696073c15082bb0e961f348b14b739ade151c83886b716ee2b5424c85670ad60c140e785150316364a463c0ef1ade2f3c4638b730d6e334c61b874d116e12642b587a906d2443466447498a8e37d430a8d6f20e21d225e8c2a10d021b0a3a4c0ef1c3637dc5e885750bca1f843a487cb182a2abc6d18b4c982b03bc6668e09151d2f465e88bcd169215dc60a8ccc9bef03bc70d86b71bee15d42f287e10e921f2c6698a9b1c13073c8564df7986a36b45ba8577182a477a6facf370d5935ae2a38d811ad641c46b04dc387a616aa6b5c54720e236042a38415093215ac48a8d811c3601c42038dc30d6e35ac5998b370aea37dc30a85e50fc21f2c6fa4df78d6631543264df5a3aa29026f4c67915c9370e35b8a8a9b7f19542f24db385420ada6d7d1ef0579364e07782bd193e1d341d7871108c201cc0a84bad99761792419c4990ad5207e24c85668f1b1a14356476b812e36043c6876b1ade386c40f8833158e309c5b58c23177a28160e7857323e2320a419cd811ade20cc5dc8aa31686073c1508bad0e960adc1838a50906735bc35b8833140a073c5d6874b1906364c5b64c8385420c1415b4bad8aea36ba502cd93159122d61508305039e0ada419cd931849207e04b8d810f1a1dac57b86b71b262c9a3c6c4891b851dae04b881f1b0235bc70d878d116a1dac50289b31436277450b89ef0776073c2b982a1060a20cc2cb476b903e36046b784071b661dac4f689f1135227a42ba8685039e1ab440c861519051dae2038d6f1b02207c6d98dbf0aea2eb41dd8ddf119e073c40c87c70fba179430a86ad0cee1a1434789df14220a84251876a9b7f207c6c98a18975b15d44d689d5140e073c15083050d0a2eb415b4db38d6e27b44d48c8d93d2)))) (q (q (q (ReplayFast.packedGroup 6 0x153c429907090ff2ec46c98c43045633d45a68aa50256224c45788c910fe226445f8dad8aea2f126bbc3670c621aba5e2c6831b5a22d2552cbb110da008c5524b4d9762310c1158cf5177e2f545e2857511262d3434182a123fa0ee45d34cf5911a2a9409588ae988702046198c21185a15d42518b2f112627b65b88db113d92a9619e88b386d222be2a791330d5922961b38cf50675126e45788a4845712942558c1c8267126c24980bc81032ec42a78133067a21b45528c4311660d9c011822b010235dc05e45538aa6137a3dcc7b91db938de0da8f449c5b195c5424a9586ae2d24357812b152937766ee82b69c2b3cac1c64dff8cfa37fa2c3c6930b0d2f2e3cf871c860b2f2c1828b709b0f361c5894a958c5e2a52704cf3322c534f67eb848a90330eec40c8d3d09a91da63b486d8993b32746d1440b84b2102a6ffc2a106124a1a6fec8030d3537de1508309249d379e34191fc9bc347842664a958c623cac54a80bc9bbf34f440c4ddda3de46826ebcd3d23411e3e1d7878e9bab47e42664dd38dd61efc2ab412f805a04ba6d8c6831b5b0a8483245258a4a45125e7cbcf060a0c444764da38aea179a6c9c671214136460e588ea9b0f0ee426a4d83839e21026c0c1eb0b5935de20a853c898300c42604d6d881210d2555c1cf1b651e8620483bb09aa1e843d3811b0fc62aac1a04d6ba1a20fc26b3c3bb09aa356e69e85989aa705840b1804901f9353e25c866e9a9b101c1d78456999b03f46664bad854207245d64d018bca33fe30a878c96930d5c5a44cdf876a3c8266ec6150d5933360b08165017e0232664c4a51db9326e00e803107913266339857d22f13236646830d12293236518831715b12da633e867916d1320e189831511e1295e18889029073295c4888915061a249a03bc07710712ec6036802910d9295e5b08bb114ad30fe6ad8e271cb636ec61f8e7e987b45c408c80b71e6130e6240878c986b19f433d8ae0984f0cf419f806f1819308e036806f067d04be097886c9127293c0978a4f112604ac0894c0d855e0ac40194bd380da435a5e7c92b060e23c25e6c67d0cf62d125a4c33f067a01bc3338b48978f35dc5924bb186260c1449e4a5794ae2d325b9c985081225b25b0c309062624aa5a4c3571e620cfc13c86ae91270aa41b2869111260c02592c3570d612c0e1cf8422955f19cc15785830cdd2a662a991f6952b06741c44a8583920ada53ac48307d129a619d833d0b1204ac097915094ab046c527c2a906ca0cf243ac2a906ca0cea244c39f084d02d60248088810b3ad41fb8ec2804b021433a8025016a152c550856b116210942138031005e007c1d5839f10ea138c0a986a90c1a12224f6cacf179622d45b849cb8caa0aea4e3c02f003e03da449c589067521b61a0833d04ee089a3dbc67d12ee0ada244c0bb044e359a012c0850cea12c42a2853b026a009424486a88e3f01441e5448986ae21b2012c0850a8a19d484c80850962151435f8d830a7604d424484230062009400f8874891302a423c8d6c86c30aa41b0833a886f151486c40978a2a137a042c0850c16025c44942d38d6e2ef2042c097084e0b4c042808f8c121222042c08f010a30341698ac7164a025c213839f075a0eac00f8031084a02ec61181df039e10dc615871f0bb22dac613820317da29a41db87b6886f021404786b7086e2ef2169c097011e0214212848108f218348908bbd0d6e34046154085886e02144e382d3012e182c54c4085938e182c1698671010a1aa24e3c2d3012e1fd668084248f6f07ac6e9471f8ce20aa4345866e85a710dc16945318c121094213847909024484244449d8c1a4482169c08f012e1edc70d8d6f0e3e2efc5dd8b43061215dc1508531152a12741694531811e35bc5a182a11c362eec2bb8309012e0b4c24e89f085a719f45db8407084a120486586b30d1e0d145da84ab0fea196436187bb0d96200c29882d309d61a6a38fc0970e3e1edc6b7808f012e272c24e89c70d6e309456481cf150a42b24e5cd6f080e109486586670cee1a3c35b8c21184a2db460e8575054212ac3fa87e90f761f842998b6122311ede4e5808f812e10dc38f87b7012e023c3058893893a2a842a6856b19fe2dca047c08f086e35bc70d8097084a109c05d80b908f2432c018802f0cce196c33b868f1126089c58185670a2a35844f686b7196a2ab45e78bd317922d2c0e78573094a0a8492749ed985e30e45bb8c371836128c2b982a123fd224e21280b9084e00bc08c80bb0062080c1cf801f0c1a1aa418e81dd0a9e03fc6b089ed179e29545a58bb1039a224a4f6c6b714ea30dc60d8a1d077603bc68d408f886e025c3db808f0e3f19cc3048a95093a1aa421284270a9e02e48658cd9005e0eb41cf866702761c7c2d247b7812e10dc68084250c16127454c4437812e0d5c55786b3093a30f2047c0971542023c305854d093a15ac6c88b7281db0ee46be91fb0f9d023e04b8aa11ade386c78b8407084a109c05d80b908c612048658031005e007c1cf8ff70cce19dc08c843703be089c4f68b030ad6159c28a8d91011e0d0408d813b02a6293c3db85751442164c07687c707761ecc88a8baa8f6f2f345e387b71691293e35b8c35149e0eec07687a1039e2b3a61acc31186a2dd43dbc4a50f6e4452581c54f160530562518c2c949f) (ReplayFast.packedGroup 6 0x2a9e01c805c917722ec62f8dd0953707247e24a9585fa2a3e070866e94e31a5c68149878bfa18a411242ab8556261a536c04d209929a616e866e94af02e41f549f18a0627b627e866e9177083445d4987855a00ca4adc27d03f923261b3895a917f021c8fa48bd9cfe396c1bb8dba9177317c70848b5924e295c4ad4317862e23aa459c93d0616240a452c30d062e23b2450c54f20e1224e06c80db0cdd22460d68c92910712fc29d483d8c4a17e240fcb6119192066339923c86cf0d9c28c89528d7f25d428c897e8c7b12f4211416182c225f231dc0170a2a153c40f44df8a3a25ca1b3cb9b0a362ed2157c517123905864b48517130d02067d182b680470c1c48140178102005c33a854f02c2199c011849b0d51008e0b082a90046005c33a852321420abc19dc6b7122905861b38161002e19d485086bf00461a6445a8b61063e1adc4ac802506763a54204894e86cf005c29181610cea428401188b5055f2d8435b8bcd0d3620143e4894f055e2e9455683b724d90abe2ba8cb7055d0cee41e8aa6855f2a7c4598b3e82c3005c0118bb1025622d42a782eb186a1a64646869b100a1f2435b8d6111062bcc2ba8cb6825f08dc80940f5839e07345174023802e19d42a786a901ea008c097866d0cce0abc26f8d770d5e089c31d8161067d04be2a786750d52008c72682eb176204bc19e833b116a30f42c486b10cca137c0a9831f107215bc8548c3e804719d42a786a90046199c24d40238a9e18f426f802302a615a2011c36906ce153c43680231122159a31ec54f0cea1aa4332849b8ace18ec356416182a615ba07ac8190cce1ac440c8667002e14a42a782eb1126126c19a80f517a622fc0b040f590320da415786671aee089c00b86750a52153c175889310720c7c24d86a9064e03d426c81df0286386c45786ad040601ac440888f0c7a073c4504819802e14a42a782eb1126126c5d8812b1032153c89a481982562ec400b85290a9e0bac449849b06ce224440c8d4306ce153c17588bf225a199434686ab004a121427188a3873a0fb240cc5290a9e0bac449849b02560d9c44888191a8522866e88de51942376c6f681ad00863f52448c497093e467a40cc367176222fc0a98565225a1a34355886d004a12143dbc03107d91e862ba85e4856310246084017802e02060d0854f0102198433382b10d51020642581a106ae020419d83890cb60a4c54a8023044d0b4e2518a6c810306842a78357071242a443c4017802e020415487a101020aa4330829f002e15d416986b7214223243db8891094a22ec5478b41039e2062448caa7168e2eac0e78dbc8f6f2bec56c8af5094a19f48ff42d38aea0204154866d002e1adc4518af7227a27c445083690ead020600b88b505a602043d0c6b716022ab45a581cf196a0a843db40818d6e22d404087a114f62a9c54784a511751e8645a812b01022ec441e84a50f42220c45d8891114a2d0245dc5751bfd220e57a8883114920f657d883d168d22ce1508d8285a7005c45982d2916b1a441b290c114d122ce00b8bb1010204ac2ba86b711412296850865b115d228657b8bb7154622840e788a5176a19ec2558df711262d0a452c68f115d067e402869a82cb12942518bc0802f153c0b286610cce005c354819f03420ac2429c3bb14e10ac61ab83890c7a1aba0cfc54f0cc21aa485082a90562199c14f866d227a35dc45288b310a622ec7fb90c10c760da46a1819f1169214e56a8c1b18662ddc5ea83bb10a522ee2ba89ed094a22ec5668ac1159e2a6a45dc4a50aea073c18283bb16c62ecc5e28c1091672c6c59c8ae9165e0eec2ba84a523fa1a0470d8b36914b22ec45e8b27114a22cc86048b58a9e22d408885130936416a4f6cc2d094627b2452cc1d159230ac5b68bbf184212ac6d64017914a153c83882b1002e354c19a8e4c802f153c15888b50cce22fc45b8017066a3332567c3bb1bcd2326336913c917f066445748b5803203f45e948a58cc24282429c8b523c213520b2cbb110a622940b288c9117d230e1ab90c082cb214c0b288a5159e311c5d88ff70256230c25287a101da2f8a461c54f118644ca567c853114a2ec445d88bf8a9e3fdc0959132914b153c83886391fed22667eb848e82cb0594429488d84263272182cdd709a905965d8812b21821a3c6b788bf02ca23244574165976204ac34788a51fee185486083571ade22fc5688c47060a126c0998d43094a05940768abe8937126c446416582ca055444c4165825e153c4368341003a084c07e8da302ca1f843f380730f4a1cec11d8d86860b2b3c5978b7117fe073c18282a107723772568c8bb115d22fe2a7852710a220dc2b448998c16126443fc0251e09214e095812f1762153c42981a106ae0e2419d826d044e0074011887f236a03f40b3487f826621e2429c8530d0a1a4443f8899045622fc6218c1d159230ac5df8dad16d922fe342887f113222fc342897c91331a1444c4aa589462b4243fc65b214104ae1b4812b0679214e43f8853113208ac5528b4d1126310e6218ad517aa306c5bb83bb1aaa22d2621c5750f422ecc5608c11178a2d8a5a6cc1d159230ac5df8575178a224c5b64aa590fe214c44c88bf164d29c61dc8be2917f2c6c3d08d60913302046198c21159e30b4609857509460eec26487a70f9a165c0e58a7090a7)) (q (ReplayFast.packedGroup 6 0x47fe34a82bf23fe061c901cf8518c947fe8659020a3fb019c92e51fb857e47e663691f5a2da31928f8c26904123e8e1fd85789ebb10ec7d1486d84b607847e58f5d034e06b43e0822f18da186c8b58f250bbe0ccc43651e382fa31fa8e0cf7318d946fe8e78c6c906f083463447eb988a31940b4816b02ea045c633883718e516e6135846b07d20fac27385a718fe05f430f8c850f7e1faa123c24714d916ce2dc85b280ff01fc0b34eb387ee0fec75951b189fe13ec33751a38ae616ba8cfc5070cdd242e34b850c919f242c46780ef12092b062a48ac0a337155422b431392e22464189894ea00b46746944d39a00a34e42188c7aa00b10cc2168c789d8740147615197890637cc2e7803107e133a60338ce8a31711dc3e2517d872645f26a5c6411a9545fe02480fea2fb10b476185e10f2e1e142074c51857e31428bcc05101fd3b0e2168ec2a2ef23ac47b80ef11991a963528566a2eb2e8435b8c04a2cb473c8e58252a2ab09948c251518eee4a148a5c01107b9450607181389ef728d45108a529dcb15d46fbc67d1bed33ae251851909950dee1bd8cea9b7f1f8c6df4ce984c63e3a21cc6131dc9047e03a8438823b047408f8f7a9923324467440ad815a02ac197836e8a7f150c29f513d89b20f3289dcc23105544d68ac90cd08b944be018802f056544a63069070847f08fc1388341030e02f2893c4150a71449603780712085448611181e7054b094c060808a81d70a9407582b8947f0c3c51f511f861e264a88dc171032944564889111926203bc4695105819e05ec08350eb828643aa32ac655056d43f63b987aea1f300c41e64f819f0239da799c1a10ad116467998590999b43047fb85670ad20d741af8ccca1eb113488450eb9cee10bc88243678d6e0d9a86cc2a321af08541984d818d02360286ac17f178d4286150868103d60c1c54285ad0fa61d1284bc67521a942360e6830705422102842c357070941fe1a2832ca0ef185444a506f87fa380a832c01d20ed418e02480909cdb0ffc736505d83d60a9c168505b84b21baa144cfbd041a0a2282cc5430a9e04ea826cf6b0a96148c02884dca073014407b4c3d8b0a30f2818c0d701b614ea814c62321ed15e623a8578a03b09e41164d7f88f60fba679ccb50d6132562b380c70ad1323e6478149028a3252647cc8f029635fa674cce918ed33ae63e8ceb028e33ca674ccf1028e33a280aca731482073c51750138392072c59948ad8bc222b242ac85501793ef601d8fbca01b00ec02e4ffd84121c9a7fcc54b21b13fc601583ca9fc7034c0834fdf81a6049a7ead1c704493f4e0c3833721b90e8e1d183ca85133fc41444fd184ba3dd27dfc5b70cdd3ef6106805a9f7700dc02e4fb78cfa19ec5a94fa388f22c0a7ccc01b005e0f2a7c5c031005e0acc1d047718ee21b8a7b9c1bb04ea07ea5e2c0dd17893d9623f83a507e13d56006801303c13d160e991cb0b4939ce3018e729e8711dc3104f238c1a093a00ac0151d813c6e2a1853a822b035408a4ee784fa0802771c189022d0c361868b4106262b72186c30d06122bd2762c0ef23bd3b0e232848c9d830b4416a8179020d3ae633686670a193ade30290708c4f336431385f69d6b014c4414c2780aa309c06e80329d5f05fc03680c71f313ab60bf81389d4f06fc0ff4e958b863bb2744c12719420172743c84907e235ac01882e503fd39fe239922c9cef11b41ca83dc845303440b58126838708a411281c30bed1bce01c86f29ceb05ec8374e738afe17e272dc1eb0b611dfe3d1877e9ca7199489e4e518be6108a725ce2109ea38a2724c2a30d8538fe8b085ae9c7313d46d64dff8c0e44926f9c5cf12b5379e233901c9bcb097c1464c3d8c0230f26f1c54322b504c62a481309bbb035462642eb8a960baa6edc26b1f15375e0b790f488b71194744445988b61a9c22c4dbd82da2d326ddc3ff1b6300f402e47278e4e1b4c02d800503e136b680e83fb1e1e1fe4008800321d5364e03291be851f0a5414780bc9b0f150c2b54d618f4e1f344354d5580a23c7407c4d538d0a1ab413f88b69a9f190c3594d0381de3f2267ac051079133360638fc29987068c65a4cbf8c5e44ba65cc6310d6532d61af835d017902562fc80950ba5010672d8df3198601047134ca980da01c429f4ca18e0e1b3a64ec5cd0cdd324e0d090f0991b12942664c838c4618b41164c5f82ce058c06b918c96c3014407e45838b062d8256ac6971a9d0a461298255052208b245ac8b5062f2b546418316988f18a45ea864c8473085411c4587895e161a621caf5076a2bca61fc6090ce60b1a61ec6230bf12eae3498d0296c318245b0488380e22eaa11ac8831c9632fc11a8dea9107220c11882371971220e65482331bc504c60988882985b09b41144c15811e108a5eac26d04e617e25e9c26d04492f3610a832c978b06140894bc1816e3dca021c04321092efe304857f0c8217e25d9c1871ea12ec610a8cec856330b41588c2e97570e7c0194b71873e33642104b63884e16041cf85a496c300740188cd4969b033c0834b4b852e09525a3c32124c12cfe14b824f07122ce613b822c8433178410c43ab8756108217cc2fd05f206240894ae984f607f256acc8312292b4619588ee85ff0bfc17b4acf9cd60fdc739422b845630546104ac1825a14ea556ccd90849) (ReplayFast.packedGroup 6 0x2ac63580b100ca00040048c65030a061c6318c731076129a058c0ab18d61b9464080b104b64a0a058c6e5190202c40558c6b02d2407c10492828dcb1cf463d80b1031231dc0558c6b02d202e41348fa9203e3ee41038dbb00ba31a463a803500060e742d183e920920f2c273927d0eee1404631461998de07b63208c808163169c0c48c770e7a31ec0b480b901620fac8ac839d18f201a48ce86e4816302ac635826703da07a463986190161062639e8c7b015631ac0b4881118c606240c28c7318ca31fc133806507f63bda7c6cf8d00b9471e01e8c74a3170fcc84f4811918e1cf463d881118ce119c6d648118e7a31ec23380ab18d605fc0c18c6518fe31cc27a88109e2711cc8e38c768e7b02ac63581690e7a31cc0c18189030e319c6318c65230231fc0328f1318ee471c8c58f0f0ff2139c32586b918de31d412d8209240700f47c4518b8e7a31cc63f81871e2631dc8e38c6500ca05a48c586eaa38f11dc23788159902205463c518b815631ac12d8dda9e271cf4639818718ca019463f818918c602ac635816908e613d48208dda8e7b1cf46ed4815874a197239ecf1318c60604633818518ca019463f80ab18d608240558c6b04ce05a431f88151902462c39e50a58c7e3202789c0ab18d63c4c1048dda9e2702ac63581692501376e3258c6e8c333da40304363a38e08b2086c22d08520c9c85240b18312061c9018c62815702ac1b1818118ce31fc0c48c730c3205a405b805b0daa3ee43a180b103f63dcc0d98c6d18d21ccc9148c6f08ee11a4640864318f502c61b1818118ce0624639861905c631c41ba8ce511e102ae1b180b7016202ac61d803b007a31a463a81b303fa07ec34a82ed021a45ea568c5c303f90d8e631836315a1287e6368c6918de09341188a1e95a3319c0c18c7318fe05fc63280b715a207f40fd92af0b4e0afc6408f850e021f046ed4ad198ce060c639817f18ca18640de81bb15a231b21b1c61906c6320495781b3037631a4636803b00b61b3436a86f90e863c4c9568c729e2705a40c3929b2302041a1b1c61902d249ac78992b10002000c01d8f8f18d2097c13292a318de0d8c63652b18c323c4c0b492b100b600248e652b18c3205a478990011f123194135818718e54aae01d8c689d0f11d4640461982d202dc30c91c3239e080463492ab18da0afc1069219041e3204033826518de318c63882df0c963a1c63d8c6720a205fc8c08f8e8c3305a42d385bd0b86320463b84750c32318c0c4818518e6319413590a380ca1bb230cc5bd1902170c63b84752146186463f50a3814a02dc0fd8f73036631a41068c6f2146083c638820d18de0e0c1be8e8718cd186663b84f51902169c0b480a5057e0424381877d07ca00340088f8f04d6097c1328c7318de186463652af816e409a568c34315a14ab63999282a55731a410692828ef313a473f855d0f7e1de2271c54b09c54aa663b85a707dd4a9e9478c6ea50b13d41f14f13857e3dcc636826500ce02dc0fd81b318d2080478984750b8631da743cc7302d202dc74382bf10ee3dcc1008c6918da170c2de820d18ee3204637847524523ee480683fb251d3a1e63980b918764a8c634820d041e31bc6388641190209ac9428c770b86473c7438c6d09ce019c63f847722dd4a160b4826b08ea231c942916f00ce4a960068c6d07ca169c8e752a3816e21dc8e186950b7a1ad2950cf7300ce31b294fc2bf03f50d8e7ab8363234d4a764638c62a53716f4273803113524a6624183f0a52f0994640825918de16f4922529384ba09ac949529584b20994949cc6f1902032423e9018a5231e7c381528f8c9631ea946c26f2396080490c8c689f9b03147e6528b88ca0e4c2075289803a07f2941c64118dd49fe2d3827518da09bc637827d1902095c93f45b9990202ec2dc527fa01e471293ac179059249247d48fb50e4a003c0fa52498012002c92445b987ce16e2919c067035a08249195273990249ae23b8c7e94470934118820d144549a61bb87c50e2a3f2c3b282bf05c643ec8238c63064e31947c7818f019a48ba92ec16d02de4966631925385de31ca547c0df151d49460d58261040e07c2927c0c9248f414463d5245819231ec82880c918f60314633924518d6029c9278c77248e07f2927c0c518ce032463d88c71b59491e01880a907d549160338261040e3c4c828c46918fd3f6e0888c6285130964118828920a23f6a921c4e709ea0462873c17b02ee05c46318c6521ce319a91ec27b187600b4071923d0cde29c43498202a47b00b413d85c703f948e637c9239057e0bbc0848c62a47316f476952378bbe08b291ac00f03e148c6193922f828604e2916c37502de019c13186eb1ef21d8c0a19047069631941938138a453019c1318fa8a047096c1308c6f204631b2910c3a51dd14866107820718e20b8c635517b874245ea90ac05718763ef402d8c69006a06cc01e8033074231d2909c37302f231c41718c62a41b31bc106825f239e0a2c1188c6ca41744041fd820d0076017a08cc11918c548262398c7ea3ff060c1cd4ffb84f212042f98423084a00c429a9117044d1e0e3c1879508ea3fea39ac5e122e61cd43b39154a12b21dc6344c8384ca425230cd1cf1ee6015c177861923fe318a30cc7010f823dcc8e785a703760d8c6538c7f1906177c64084770c31))) (q (q (ReplayFast.packedGroup 6 0xb2e1338c6b031a31b423180dd18ca019407383971902120463f8c7902ee14bc16586ea872f118c06e8c6501ce31fc2d4817723f9063606e8c65031a0b860bb8c7e858b0b843f5418d88c6099c63580dd18ca01940738c3b0dd63f2c7d486ef0e161f047d28789058a32041cb847f08f231dc63d85a90fe20e4463a818d0733177c30d418d819a00bc016822d044e0c9c094852d084e184c0c6439781ba319403280e708c61bac38586ef0f120b14066802d18f20bd4116832718b631fa17acc7908c6019407386ef0f12177c42d82f50a5e31fa17ac463005e006c2098411072610ac1e58c74858b118c066802d0906120463b8c7f18f214bc62d8395193905d606e8c6500ca037c07380cd005a0d140ba82c507321c2c17a8463090612043778c7718fe31e43c4852f18b60e54195839708250bd616280e101be30ec2d982c501ba319403280e702ea099c635802f01be03842e386ef0f120e643858345019a00b461d8c7f0b9231e42978c5b065631b417a85f10bbe19bc209839518ee141c94c45c998ca17242e5c4290846151c29d45c98bbe17cc4488c6c8b8f30ec63f847308de31dc63c839ba53246e48cf4399858a0374632817500ca038406f80e7005e1bac63f8c3b08e631dc2e59224872f177c17a8c6c85971efc2ad42c599020374632817504ce31ac03280e7073649ac7e586eb1f523d8c3df8fa50b8e139c2e48c770b52315c1f2801307320e5c0fa82c105960b1463886c310060ff434d8c7d0d3e26322e4c4e701ba31940ba802f18fe32148668c7a8b8f0374632806501ce05d41338c6b24d63f2c3e08f63005e31fc2e385a907da31da2e3c34504ce31ac06f80dd01ce00b40558f430bbe0bd46368821057e045a1cdc0ab112a1a4c34a811685eb0cf4116426781ba319403280e101be039c0558c3b204e0afc17a82ef05c619bc6398c7102ea172463b82670b8e16146408e39194e11d46368fcb0eca411c1b8837306ea31bc1cd8c668b93409c06f80e118760bd4337802d0b9207f22e8c5c90ba219ba64ec41318930c9c91b4a71987602ac08b86931f7d039e0738c9d1901099e01681fc81cf408c1338257005a185407381fd0c0243da073c26704ae00b40fd902304ca31b42fa825f18de09ac63980e718ee099c04e809904ae03340168c3b057e0ab417782f10cde318c25f81fd0b4e43bc0828c751e1e3bac37886d318f631a41fd900c81cf408c1338c3b01ce31e46248a7119013126017802d1892173c2f782ad250529c612b8267005a07ec0738c7908fe408c1328c6d0bea00bc61d82ad14e20fa2073d02304ce095c016840724ea0ab49428c7305de37cc0738c8104ca31b4792860721ee07f2073c02f0b9e4a6425d923d01cd4a16156902304ce00bc61d826b04c6320463685cf0be24a0e53892989be749d413382ef055a00bc01380ab1be631ec941847b18da0cdc07384bb07d137ce04c927504ce0bbc63182bf019a041478786d305e20ab4203802d250a37cc6405285a046099c00d802d0c2a099412f885b18da31bc11183a103be4aaa93ac26704ae409e01681faa047099c12b802d03f6099c64e8c8104ca31b4653826b06ca31ca71cc2ad01ba0bbc19e4c9d84ce095c01690268b8f171c64e426784ae0084013802d015631ac12d826118de31b494282671f26089a386cc3b0b65099e63f8c6b04c231b41348c810be631e42ef826718e638e419b8c65064e027404c80cd005e14bc62d870d0f121f0c2098557072a139c53a8c769c7331ac12d8c6f0156009c12b928504ce31cc0108c5518ce02f48118c7b04c231b41348c81013a00bc0168c3b045a3c942f8829506de0ab453892750c6631fc070929918c638e463b528598d609a4640848118f231fc1308c6d04ce31cc04e809904ae03340168635045a0c9c19b8c650a5e316c38687c30ab5408e1348c81015611f48115283a52a098463552758d5617c433751bf8d5a198c2fb51bd8f1a0c8a8dcc4810bde46f28d8c17d0fd60b84639519788d242ea88dc0ab02251ede7fb87b69def05c477b50ed88d611d42388c7b18ee31e403887faa03f05e47dc922918da1b3400487c504ce31ac2de91ce9f8705e47bb83a10d9a3ee43b986f902120414273800900223d7c640919718ee119c3f892290b4e46fa1d0cc3b1b7631d41d0805d07f6100c63b8c7d03a6170c8d883ec9eef05e40008007000600ec0828c690e063e548e5877d0b4e1fc463b85cf19023d7e235826b1f5132668f18c7298a3019c10582c11ebe1c948dc8c7e9077082402f4815841e31a2408c2731f851cf601e839108ea0fd42d390ec8d8311d413280670d8205f40b88c7318ce1b9413880ab18760e6a360c3fb08ea099403386eb0f8a1bbc78786cd0efa1cf436085a918d6472c4318c69057e00ec02f928d18c613d48a58e748d83019c13284750e7a3f2c7b186ef0efa0fec05586c1250a0f8c63184e7251a31ac62881168e7b1bbc3be83fb0156169c360928507c6318c2738113022e0ab407092191932218463446e586e20e0463381711eee446a10cc265043106268e78c6a8163170c63540ab81621cf463d818918ee02ac63580b908060ffc63e8c751dda442c2d385bb09ce140463f8c8118c63c4c13492751b2631cc0c38c64894f11ac232881481631cf463d9051016105a63cf88168163) (ReplayFast.packedGroup 6 0x2ac2de8c8121da43ba086c26f15a1039e0b891ba805300840148019005601c463c846d18ee16ec7844021804231dc90480e718fd042e30f8c8081cf00b41338c6b051a09ec94f826718d60a3413d810d18c605ec0108c7709ea042c63280e501c6039c066802d187639d4381877d1f6a019c034800d18da31e41f283370b4e329c10185f505e219ba146cc73004231dc066810d18c60a3473a87030efa3e541338c6b02f613d40738fb524524a92146c26718d60afc0868c6302f600b40ff927f03f5099e0868c6304ce0b241468c7284cf008463b8267190216a40868c6302f613d407380cd24923ed2146c2cb18de099c0868c63057e0b0c638837d2379099e1658c6f04e6099c0858c65005e00b4033806918da0a3463c42e18b52082409442cb821a318c0bd802118ee13d40858c6501ce00bc0168209025216a4640826700ce01a46368c7904f20a3624085f3045a04dc2144267821a318c073817b004231dc27a80cd0eed04a68898f5507c9042e0868c6302e6039c032810b0dde1f0c63f802118ee043463184f502e61572085c021241231da058ce7518fd00860868c630042009e0bd8c7e80430434631810b059631ac1618c71059231cc05881290b4e0afc073802f0036008401380ab18760b841338c6f06fa0dbc3468c0d0b6a16ec3378c8101ca428c6324267821a318c09485a701ce03340178209051a120c3938f0f04cd0a3607380b10252169c10491fd18da0434631810b059231cc15f8c8110da0a34032837123e90a36436828d001639bc3a042e184e209dc6378c6d041247f2165c5c3025102c605881290b8616ec6358c81041211ac95340b18136118c09485a7021a318c07380cd005e0fa427381071e1e1c9c0584267a0ae041a10dcc73230631b2094c02f07d6043463180e7019a118c23f8c7f18f205ec0348777005e139c1f6410b821631fc0868c6308c605ec06680e708fe31e40348f8e821704a4637802f07d212ec27383eb021a318c0668c7f02f6042c78785a7021a318c0738c3b1ffa31ac2e885cf01c6320463284771b2504a610d8c7b0042009c055812901922044939421b98fe00bc1f585a707d212ec273810d18c6039c0668c3b02f611a47da80652492319463580e30ba106360c6805e842f082441d818d800a07ba094c10d18c60334017812904de09c41368c6b18e631b41f483eb09ce169c90286ff104104a60868c6301ce03340178021004e02ac61d80bd018a319c0b68f8f00ca319407180e51e19043607380cd005e30ec06e80df01c23194032810d031a099c640827f04f231cc636832b05c204a463b8c7f073631e462d846f1ef904a60868267190209e463680e701ba319413f8c730656063403280cd042e04a438592090dd5085e0868267190209f4635827318de082413c8c6d059606b407381f1031a037463280650a5a085c36786e708da119c1ec8c7918f620ec77591c6842f14b40868267190209cc13f80df01ba09e41a18c6518e631b4195801b18de09f46358209143e06b407380bb005e00b47d5876d042e086c11785df03b610a42c785a318f231d41ca840907ee00f41de42cb821a099c640827d18d60374632827f18e609e4636832b035a063405d806501ce033401787230e4a3eac3838fa9043604a423685df05950b861338c8101c2037c386426784ce0374632818d00ca039c93586e684cf0374632810d04ce31bc1388c7304da31b4195826f18d606b40c680bb01ce03340178fab0e0e086c09485df0bc20b2e296842918f1099e08680bb01c2037c017802d1876099c63582cb18ee17441f8810f03fd0b2e06e8c65021a099c635827b18e609d4636832b031a019407384750dd61d8c1658c7106e60d32165c0df01c200b41718a7103fd099e1048c7f08ee063406e8c6500ca039c7d48fa51f963d8c055826718ee16a40cb8f9100260afc1f284e7022d099e08680bb01c2037c0178c3b1e19063606e817585c23192086c0dd18ca0b8401380210156063405e810d18ce44041658c811f9a31bc23582f502ea31cc1338c6b01ba3194032839910d904361658c8124d60374632816b07320e5c63c82cb19020bd40c6826718d6019407380cd005e00b43758fcb0e161f048fe862118da177c0864399873231dc0c6802f21210e661cb8c790596320417a8027004202ac0c680bd04ce31ac06e8c6500ca0384073802f0b5211d42088c6702d63f2c3e083990b950e5e1658c8105ea009c01080ab031a02f41338c6b01ba319403280e7019a00b4238839718ee16a42088c6702d61bac7e591fd0e161f0463f8c6d18b6312431044119f4644021cbc18d01c2037c0178c3b072e3c2c1f843978596320423880dd18ca019407384e718fe05dc2978dd285eb063407080df005e30ec17a8f0d18ed0bd601380210156063405e817518e6099c63580dd18ca019407380cd005e0b2c64085a9041211d46378c550192319c63d820b02d631c43758fcb0d8a42bc38587c118f20c9c094852d0c42177c21442cb805e037406f80e1031a30ec2d985c702ea31cc632806501ce1aac3378c7f02ee1bac3df82cb18f217bc2e542cb82ee14bc2ad418d82ea31cc1338c6b01ba037c0c682cb041231bc1058c71068242ba165c18d18da037463280e1059631dc23f848318fe150463c8c8102ee14bc2f082f514dd)) (q (ReplayFast.packedGroup 6 0x69c63d8123004202ac31f8c810352097c1ca846d00d200840558fa91f963e943b281e110120f94631924305c60bbc15f8c7118e60dcc1a741e184be443c36685a723863ef463441a9885205ec7ed41a7824605bc63b8467034e169c2de8c8104be1e0c30f41a782de31dc09182810156470c634803b041a0ec436a8743241a07f40d390c4832f0964277416f8b860de42e180ab09064312091cc6f024605bc635826f0b86098a0b7cddb18f631bc0918059015607840b7846b08ca320463c827300e202f20b7cc6f03da31bc149819718da09840b780671f521c9441082bf03c2048c02c8021015606a463c8071017a09c4133cc7304330b247ed41a998de0a4c0cb8c6d04c206a40b7c1e1032e31b40d6816f041631c4637812300b20a4c055809b193209c41be80bd0c820a740388c81045e31e42f08c8283c3065c636826102de082c6388c6f02460a4c231847f090631fc63c8c81035246c40bd8c62835317840338d8c832f05bc1058c71040e31a46ed8c7b18de048c02c80ab2042099c378847f09060e0c1be8c7518fe31e46408c6718e60ffc03482691fd105be637812300b20a4c055816f18e20864810819708c611fc2418c6918fe31e464081a900d248ac1348f63059a078210cc16f18e2376c63d8c6f0246016414980ab18da019c1308fa10e4a3d8c10c826d017a118c7e58c7f059b46c49088c6284db31b4038886f04da31e210ccc6d00ce09cc1388c8118e632647af416f9bb631ec637812300b20a4c055816f18d2065c6368fa10e463eac10c82cd18f201c405e827304e23204639846b18a10b360b78c69032e31b463782931f421c8c7d582191bb631ec09180590156101c2328c5118e609c405e886f04db16d42dd85ff190217844394219835a09840338c6f024602ec231847f0906314463f8c79190231cc10c86e51fdd065e6ed8c7b18de048c02c80ab20421bc423f8c7518f200f41ff8ec282df31bc0918059052602ac7fa86cd1f0649449158c6d1902120c81041238c9605bc63b8293015631ec1fd8467032e31e48058fa50f32048c636806f203231ac320848d190246741348fa30de2081c634412398ee0a4c63d819718f2402c3bd8f63059a048c635826110423e8413686c5057e082c631828d8fd631c2091c2cd042631dc1498c7b032e31e480587750f0a05bc055805703a609bc42a828d203217fc8b38c8100da09942f0881318ca1b14091889c859b084c0cb8c7918ee31ec1fd816f01560b3463581d3051a40642ff88ad19010b36149900b0eea3eac0d682610d8a19046408c99043209c47f74119857e0b2408c426d88ce0fec1308825041631c41be8c7319320b2491487251041065e0b780ab00e240646358c7b18ee190464082691f46081c6348197052e0b3479541978c82320463d82691f46081c634819704cf09b4920416f98ee140c353816f0c82192c6408c7b04ce31ac6ca916485af1e64248426784d23e8c1038c69047a065e2ad8c6c82df0a4c23186411902192c63d83fb02de1aec932819718d615e4634803b05ae099c63f416f8c9631ec1fd8a8908c6171c635857918d2083c638838306fa319c639839b02de3dcc636900d1f7248a22e3c3fb08c609a463f8817201e1e722bcd1cb0baa0762281cc3b216d099e27a826718c50ec61fd805e85274a3c14986411902140c63585a918ee169c8ac8c7908e201a41348c3b0af209b41d8829d047a31fc63486a9040e00ec2d98c7d1f1205c42b08c668b67100c85c805e8af31904640850318d616a463b85a722b231e4636834d18ea0e747fb83ec869b11c41ff917c8527140c63585a70c820a4c14b8c8104d216a463b80ab21da0dc48ac8c7918fe01a43728c7302fa1bac37787630ece0d3430e9155064e177c6168c6c8a074a3c2d391cf18da1904640850318ee156e3608c7e8a0709bc13144f3837e07f2277c2310515104e20981388817008488d432988ce0fcc82f418d98ee31ac12d8463004202ac8f88c81090231e463f8069072a0fec1948fcb0f8a3ea47b186cd1f4a0f7492182bf03190ca601080ab02f6318c1338e770ef61df47b186d7072e06320f1c17118cd069e640848118f231fc1fd839500d2069c23180210156078c0d981bb18d231b412c82310a063f2c7d4840b1fda3e948b983dd07be178c92184f309de13d43fb8c630652494a281d0e7085305ec0be925884c7098c24183798f6e2b42131c3f101564312014c2bf004202ac1bc8c6f04c631c49168029248d10461078c690b7a472a131c37918de09bc131806724ba0afc05582e30736318c63d802922de33a48c0806d0ff626a2014c0c904de02ac23190ed203200a4640437984c6019c92e80ab05020de4208926888270c9c87d44119e2631fa1bccc6f18e20de4108818b068a0e2c47843f190c6472c634803b018a319c0648c7b24ba0e6c638820f00b63ee48e7905118da48a4922925887370afc17182df05ca0b6c6318fc318e50e661048fb900c10e5e15f8110831311d463e825f07fa06246368067068631ac1048578868731f41fe8f87108631cc1718c6309da05e48a8418984be06248e7820918d50cae1fe840118ee3bbc63a42f58afe16920c4c3fd0af20622165c113022213f42818a6885870e7432e428d84fa16f48624267804202ac84d410d84de043463b81fd0b4e) (ReplayFast.packedGroup 6 0x493c8c8405780aa00342058c3b00ae31ac1f8869300b231f427e81bf1f9e015400680c518ce015c635871505de0b8c92e8c7318e20dd40ca405988160154006805718d60fc434986cd019231ec05180a1004230ec201900d1b7631a463a8f5703660bb48bd40578f5e1e543668055001a032463d840b09ce015c103820b18d231c402c8c7d080601746dd851f006a31d426186f10b4631b4824826118ee119c37482c51931016602a800d019231ec205850118ee436c63f405780aa00340648c7b081641d463e8501002731dc1fd8060801b102c637805718d608240068c770a0214142838c7d18fe004c366879500b231ec23486f480b3015405180a1004230ec0308fbd00b60cac634803507ce3d1a009c40b001a31dc2808c7d00b2100c0098c7a80b331fc637805718d60e643cc8013102e31ea009c7bd0816003463b8c7f18de015c635825b09ce01540638c6702e2039c63c855d0ab211dc2968c8122b218cc78b400d98de015c635825b0412102c27380590d9a1dcc7c1800d023205d40f8801307c1046620584e700b21b343b9800d18de015c635825b04123e0c01080ab18f6119c1ee8013072e07ba006c0590d9a31bc02b8c6b04b6102c27383fb18f605d40064059804202ac0888c6f00ae31ac20584e7057e31fc12d820900aa11cc02c817118ce44041fd83b1042e001c867872a80b304a40ba805918f5015e637840b00aa028401080ab02221a5c17182ed18e2084402b86cd242901661fd901b00020ec202bc05718dd00360068c7e80af1d84055802102220b8c63882ef18e60dcc12e82bf18fe10a41a7400d88e61dcc02a83e307ca0fec006910103c61f1202ac05902de102c02c816f031231ec08c805518ee015c63581230a0231f4201839905ad01660c48c7b0232015463b80590246015c635825b0412008405581a718da063463a803d07fe065c80386cd00d2002c7c18c7903de11fc15f918304cd063602a8c77073a069c636806f031231ec02a8c7700b202ac0c683eb230602f41f48c7304f216e20c6c11900aa31dc091805718d60824241847f190231e403481a907da169c0c6886d18e506a6273812300ae31ac12d811900aa31dc23f8c7900d21bbc3e1818918f6321463f41a7831231ec08c805518ee048c02b8c6b04b6082403391fd238a3ea42d387c11f72065c63a839d22b2489463c91851901065e01e83ff00bd062631f81891876191463f81711de6319a0c4c18918f201a402a8c7708f6046402c812300ae31ac12d82090156065c8fe818d0435065e091805718d6096c0c48c7900d2046402a8c770412169c777920318e9063608c812300ae31ac12d8209004202ac7c882bf0431062602a8c7703120e9423d8f110d69062602a8c77074a11ec08c80590246015c63582090156460c6368ee922b2169c1188fa1246631d47c1803d0d9a20ec2008c7d0a0205be0138c628233015463b8059015649ac6408c7f08d211bc63d8c791f3618b48ac410b8b7646aa02ac0210156015404d811880ab00840558055057e3f6c013816e80ab015c635805518f605d4091820904b607cc39587670c7e042a0b7c0210156046608c909b02dd05d62d490a482df482402a8c7b0246015c635825b05c2429208cc05518f64294091805718d6318c12d8475118e0b8202ac3d30246015c635825b041202ac8f8818d07f6119c640811918da01bc13c80bd00aa318c013881b02dd046602b8c6b024608248f88c8107a6063408c8c7304fe06240138c63218601b40ba418980ae31ac033846707f6048c12d820902df1f1436680608233015c63581ad00ce119c1fd812304b6082401080ab02de3ea480d872509ce04640f7416f88ce0fec091805718d6096c1048021015605e4631816f03de1cac7c186cd1076001c08984e7219d05be0bc8c6300ae31ac15f82c10519015e02b825704fa32040c48c7b08d606a463b878302de169c30f416f8246015c12b827d190209d4636827b18e6062463d81a918ee0fec0cb8c69050211ac033816f108631d401e81a7042231c41a1869f0bba182432641a787f611ac0d341a9831231ec02b827518da09f464080bb1d2a170c63a9159069a31e20d3c3b1200e1b5490987431bc9065e01d820d00be1b543a181968313015c13a8c6d00ce09ec639827d1902095c0918c3b031231dc2e19003219a45641d48c790bfe11c42f081a710860afc56a884905da31c463181790df9069e636828118d2093410681a88313015c13a8c6d00ce09ec639827d1902095c09184750312069c63c8f5d073e10ec2ef8e730796478c0298fcb18d23fb48b941a780ae09d4636827d1902062423a812302de1cd4634416f836605ba0c4cc7507ee069c02b827518da048c14081891086288c634418998ea0fdc01e81a700ae09f4640847504ea31b4033827b18e6095c091802918ce0784106821118d231c42b2818883c3401c90988671499069e02b827d190211d413a8c6d00ce09ec63982570246169c2db81f703c231e41188c75007a0e441fb81a7220508c661e8f5c83c3320463680670502101c2f083950bfe069c52f83f718ea05bc634824d035308c451641a78b4e11d401080ab187608341088c6918e205bc63a83f70e7a0f7c63e8fa505963ea40bc8c6282df014c124405780ae02ac0d38c7b1f3631e40b78c7718fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32463d800b18d600240068c630006027404c826b1eee320402d86cd203e49e2007c337236645ac7a8854900fd002e00580028013000c0048c6b0017096c13486188013000c04e8055014202ac0048c7304ba4a4c1358c6f18f6320402c839b082231c2004c003013a009c16f8009102a31c2002c003013a01540628c6f04b609746358c73000a009c106800918d100160018055018a31bc12e8c7304b231b412f8c8104b631ac04c800d18c6001463b800b0d9a231c91c400b80aa44040628c6f00260016001825d18e60964636825f1902096c635809900aa02a405080211876173c76d82e905e235ac273921524721b32001c055000a002c00190512201002e0498c6f0412002c6354003800a015c63c8c67241231dc0068c63001e31ac00186cd0df23e0c783915909ce169c91a87f880af11bc63f400398ce003c635800d18c6024c02a80cb18de00149048c7700b641e40018c751dde1ae42d384e71ffa3c3c3fc400f80ae01540539095012631bc02b8055014e02ac7de86cd0daa1cb43a1809b18da1ccc0078c728137015c002920918ee170c769400b812631bc002800b106d024e002924f00a9015e002920918ee0afc02b8c6b094e0034631805518f644040648c670fe631ba02bc2bf241231dc04d800d18c601540058c6920a231ec0648c6f1f7a1b3437c810909ce400a005c1b300aa029c0fe92230b7a3a1c63b400980aa029c0d981fd0d2a028c050802118760b7c1748c7122f6084463a810d18dd001602a80a30142008461d8009000a31ac005802705be0ba41788c710422083c6378c69036600a608c810d18e9009e0068c6300aa029c1008f5918d2083463780c9018a170c63d8c6718ee4a746d6400b8126002a007c1ab0511002e004800518d6002c0068c631f12000c01d8f8f18d20afc02b400b804202ac61d806700d201946368c7918ca06ec19b916b194e3d4430385350d510016005800f18de009c1b8903d0016016c04980010009009e0058009001a318c01480270009024e006816e800b003c637800b001a318c02a80a90f8a3ea47c490410d9a1c9400284e700c207c41ed92a880530034631806700ca024c6368c6507ae1ca2007c00b001200346318055018a319c0b68c8b0e5231c415f837d001e019c03291f8801f00346318055018a319c0b680c918f602a43e28f890d9a000c01e80610eee31d41fd84e70051002e004800d18c601540548209040e082c6378c6918e20324062837d18f6319c0b6800f0f8a3ea43668fa51b76002c63a800700063e3c3bb81eb09ce1fc4014d10b18ed003e0068c6300aa0314633816d00ce01948fd80288017015405480a30142008461d8dbb00ba31d420183fb0b46014c63e8c7720921a7c776910b073a0c8c1558586801300346318055015231cc0bc800b18de032463d800918d60b2474b800f18d100260058c6f001231cc02ccf5718d200ec02a83f1001a318c0648c7b02f23f3c7b981bd18da17049148fb90741002e004800b041a082402c8c69036631aa005c00d18c631cc0bc800b250231aa005c009001600ec63480578366015405381fa801700346318c7302f23e240048c73001a318c02a80a700ce00040058c6d00ae31a40da805900b61b347c180b110ee31aa058c2c903dd016602a80a7041207ec6354057801200346318c73041a015c63582c910bd015e9508009801a318c639817900aa028c01082bf00ae31ac02c806700d200246368c79037604a463a8eb518d202c463d80c9020a31ba058c02100ce31b40dd806918f201540518eb518d2002415f800d18c602a4243817518de032c09186cd0df24814273910b016231da091c0550152048a082c1051ed23ef20bac39b18e2083c413412980b2002400082bf001a318c0bc8055025231bc0648c7b07fe473402e412980b20194632806918f2019c6368009057e0034631817900aa008405581292202319c1bb81051fb21c040a18765082504a609487730376015405391cf15a20622094c3ff00aa02a461d86cd0f2a065c10891cf18e216dc34a82db0cde123429b842b0755016615f800d18c605e402a80a70f8a3ea436687151f4a3e540ba8059025231bc63a8197041a31a491191c3031331dc2d3832882eb0034631817900aa00840558c7b220203246338c6f1f0a0ddc6eb8c652462063a094c00d18c605e402a87c50d9a0afc05480a30142008461d848700b231bc06586fd18e20b6c172811918d2048e9058e9518ed04660d9917a80b301540068c6302f23ea47ca82bf004202ac06283f118ce1a541cd8f851f8631c463282a9245e3de202bc2bf001a318c639817900aa02a49408e97041231a463780c918f6003e01487c51f523e3c36687250006003c6dd805d03ea31d41fd85a71dda31da014c055019231ec0068c6300ce002463681050de23c3c63a86d31b750036006811918d5003602c82bf00ae1d8402a800d018a319c1f882ef05c649746398c7106ea00a4193834b04d616f4640402980aa00340628c6700b20bbc639802918da0b8c638837507e207e45e991a7052a31a490c88f080b300342058055023231ac1f8869300b1046602a800d0816046463b85010e61046602b877300aa00340648c7b0816139c1fd8c5703d9016602b877300aa00340648c7b0816139c0538c3b07e2169c90b850518ee) (ReplayFast.packedGroup 6 0xb426047af8cca42cc1d5479d96262c1c58781b3161a0a4c584441b8d6e279a048c09110ca012c0fc400f8a8e106c0078fd30a791e0e5f78853180917be2a186690cc614e42f786ac8f03150c31286011be91dfe48b81cf12c915164de81cf13f104de34285450a5204d603b91ed0b71028e592865b0cca0d5c3598889178e04dc09a85430a72028c3058ffa8ef714ac347915b188a33423bac6331b291dae3058efc8ecf0e048ff4765951e044a3b1c3f71c651d862a5852a8e8334141038cf88e7b0fdc6e34077905a01da39dd0451fe51cd62a190b08e6715148a447318c22425a15ccd89057101fe043807e8e5b0eec149472b8a96159a393c11b1e351c9607484e4804f1f1c3e887590e761d3c01347238cde0ce47ea46838d062fda386c4810d591c0633c867d148d1bfe77188b68dfb19cc5578d108a1f17c428746f586da4302379c42f0fdd1bc62f08e568ddb01b466342398e7608e22acc28901de1562374c48f1fae01ea372c54b09c91b162558bb688d711ac24845c38a8612dc34485c30a191b0629385668d7b114c88446bb802612046ff46b5893e19322c5c22919423ec2110c6070b1608842fc4695844640b232ac4811ca118ee03290088c6f13ac1a140e788ca039c7bf462d830e0cd48a045958ae607342ca46299e961a6a313c02507c5188625b850c82bf057c0b38549176518761118e7288af0eec4ee8748835f11740d784568c3703bc25183bb1ba918662558121042d101628b8f210efe10122ffc481243d17f62b98cb68adf37742b745f5862249ba289d1e11e8104f657d89bb02422baa072c13f027a34cc072802f01720fac28945f18d1e0e748ca83ea85570aac019858b18b1178e00c8ff08bbf15dc6c045d18306069a2e7c06b049903fe017801f01fd170e2b481810b8505360908d031e5a05322e6cad7139e03bc59e45cb80a6412a2e4c0650a5e11bc6e945c792ea03bc48f45c5895e45722e1cc95034a15a22e0c4af1de245722dcc6ad05971ac42b382cb0ad116de91d8f408b0f25f447380ef124d15e68a08f2f0271142e25b850a8a6b14d44aa450b8a7212dc8ad90e50a15156e2e285388ab3478415d45078a0e334229ac8fd06222482283d0e522b5140e3128ff689df199c330866d06c5137e6118f308597031c16544a780ce416a24dc6010c4d12362c7863a802f163c00b445b885a4a2a21bc467231510a61208e36882f150c8934413852e3c8a02fc03700bd10462748e7e84530514114440b8c0220f21f8c60d16950f9e2a6884e87c7151489c412382a6048a1f0c68f21950f7e300902887af12bc8264141830a05021d1c0c321e90e863068b3e8737153c89942ad855a2a521ccc601130d0a463068290872f182466a437988c6116a133c601188d0586133816086eb229445940238612008a1b9cf070d7211721a7c0bf22110d3605f86bc8697013c7a3434382e63f8a195c54d0add0ca6026839f08860f2a13cc2790be64472191c665107d0bee0be86ec816702cc1fe8eb285eb497c74542f18a9614a42b342938ae6146414942ef8c1a425a176c68307b615cc0f585ae85d31a0482e42e58c56219a0f8c60d052e07c45a5429385263c7a171c68307b6396a170c691149e0aa41b28d3485bf153c79a42db9e0e40ea16bc54f1e650b362b98d80859711f400442c9a18200247fb42c5892e127c65a863f0d650b0658886091662182c58c83b70d4e386c59a8573196e1f3c3c082c10ace126c243868f1656146c76842c18c122cc43058b191622386c59a8573196e1f3440586790a2a1a6c35b8b0119ca28fc573429d8a9a20ca149d1d70f4d0a362b985aa851303bc267427580a6077e87c81de829b03bc0a6426f9c9e33141198e5c84db42cc679426784ce146c26f426792be14644b0426380a244f2130d06b1039092689790d084630a8c15d421b83c2080413d8f3c843309ec101421788121ee42f241fb8ae61d220fcc60305e907de233848c83eb272c2c941f3839e1f243a386550b2507c60ec81dd0c1a3f92020c8bd008107be0b6819083db15cc33f865881030a8c04041e3996a43020f0c5bd1dcd074e34686370d5906f686883e88377029c85541b3961a2c141dd8b06835b238c4bc80ef124506ae3128866835311cc27483dd21fa147a0d3d0610d61063606886f2831311bc8c741758bce4764196416f8c1a10da094c0d70275048e06b811982fe04ea086c04901150426403869a8127073404982bc820b182c312841b237d02c672c83ff1ca902ae303822304a5028e82c86a8813b182c76f409b8c4a1aba04cc6292139024e8f7859480ff184c12a40598cca19b417d40578ce6495202ac297070900d6338868b1e921dac17d838503a627b45e240298c02216c1d185f6804f0a8c0e790d9042a08ec0a482ba804314646b240138c0e088c2fe400f883642d2006c613117d002e234817d0f89002613f91ae800b105c30290f68007002415f800b18d60034631800300aa00147ab8c69252e4702002c0050006003c02a4009800a000c02a8009001f31bc065825f214900260058c6b000600346318055014602840108c3b07e2004c639800918da4a5c1328c6919023d5c0d985cd05d200a2004c01318e6002c6358009001a318c0028055004202ac0dd800f18ca400401a803b18d208f40eb401380aa)) (q (ReplayFast.packedGroup 6 0x1dc70a473780ee3032396c07723051b0603b8c548c9301dc7c9463d80ee44322dcc07722590e6e03b839a8af301dc79540bd80ee02f2019c0770065141e30a834521c511864a68217001a141c10b800d08c20c8e03b84990c161a148658d770f1a0c8c45b44618af2003410b846101f625941e3895d077635bc0da86852332145426787ab0e9e1e3470d91ab0b722c246698b528b7322dc7718d251a5a13d466d4579801a085c23088d88a0f1a142938d6f233111863428671058e259400b85151c9a0d948cc4217842e2532191c29d06d21894886887e802f153c12590b1002d0a4e1b290c0842f1adc4b441b581de245a082c0770d0a149c2dc400d801a150c08281b50a0e00348f6878d0c4a1a14865867105261ac470d85790a9106d600685430a0e003410b8507001a041436080770d0a432c33881350d62354c70d85791e36152425e84bf0c16126414e81b5189a060c886869f08c20c8c94483cc8af3061c09c84bf0af1152678d863d0a79141e006861b020a003403b85490d0a432c8f685f50d6222bc6a9877f030e2b0490081b50a7a12f46b842c58f5233aa10bce1b0a0d04160068105042e151c70d887d0a0e14aa10bc00d020a1cdc295887c820b003408287f700ee229c10b410580ee041400691ed042f150c70d82c5042d174e81485851e0e174a30dc0770a9247b443c875f0d52192424f8497196a3f1a0bac62520661ab433286630d2214ec8b6840a820b00340ba85431c36141c08291750f3a0a8c30d86b70e5a2e6230dcbe317ee30244ff867f0ae6186a283c68f0a0d1e3e89b86ac82eb1b04082800d23da386c8ba875f04961cdc0ba877f80ee1a44358836d115d1cde03b91ed096e1a3c39b475f80ee47b432f865b0e6f2b0445741758e6e05d45cc8ba70e5b2e743968ba282eb1adc5fb8b5d1816128c1a381748e6f2a7c35b8abe8d8300342fac6250d5a17bc81986650d22102c8b68f1a8bc315cc33f8e08865b437429e41758aea08540ba421799ca1dec2b3419f9642067a082cb87042e00341968b7f170201dc2a386852196126409a8d53116e041414e86c10a2a2e2c0c18b83221a128c3c7876a865b2e0434285430f1a04d431285150a4e2e2c5528b82852701dc2a386851aa622dc1f3835f19e604cc61c91eb10f2437210bc00d0bc2085c2a38e1b19ca1dec43e4217801a2e1c2f08b7f00ee2e041dd8b8d1136150c70d8ce517120a4c5c1877b199907d6338809c801b0034338809d042d06d634288b70ba20a72006c217001a06d40fa8be717022fa45f78ab3087227cc5838121039e0cb418a8a58865b0a8c9268fb3112e2faa0fac00d042e07d403b85150a9a47cc6668160846315c4109840a83eb085c00681b503ea17d424c832d17f22adc4fb8b0b039e03bc151855904620ebc3a6876b0e2201cc0a8818b05390cb60068217036a07d419685f5842e10e400641f5970e2e1454e843913c62bb40e780ef03ea3d0221cc49910f109de184892c836b085c0068499093a18ac2ee400d801a1fda03fc4390cb6352c03f88c5036a17d4116901d04ee1aba2fac4390cb60c1631286ac801b178410b800d0ebe45d42fa83050ff517d62a684990be90c162a684990c9e126430587370d6e2bcc5d28305153d1cde5898abf18160c160e78215060a0ebc77e919b00e6101c11d873722311d7e2a684990c16189432686250ad640cc3568691230d003610b854d0932178400685f58d0617d43fd46838a9a1264327c5150acd17d62fa864f01de3d043d5871322563d32327c41b13fd17d658986b715e5003624c860b0872021c0068d4b19b2474488345e18fe22e32289c5551d6d0cb6484891711b21dfc0778513046107d63d387ab0f9a1d3c0fa40959e0e025211cc239215905d6153832d02ea1d6c30a87e91fee1a0a10bc8070d0a085c41085e117c22f6c5bf8bd717ba17d46718b4e8beb12942fa88150aea193c34088130c2a3cf41a2881a8bc3201c10b88210bc22fa45f68ce514b22d448468b068bc3201c10b88210fea1a141e3875f19c601dc3f387d717fa15d43428a5d11520eec3388b550bb22fec40481eb24c6128425187c71d4e2fc43e98e3107c2078c6c080a70bc20d8c70747d787761fac52f87d716b60c647a4835b0a2a01546b381cb15791f5e252880910491d7e5fc8b87180612942048e1b19ca30045ab864f8aee1d7a10bc21712b908e611c87d08beb17645ef4217900e17d45f38be910422fb44168b81042e12ac5f2864f094210242ba878d0c2a1e843f087d71b8634fa10bc217105b17645f542178aea10243af8b5100ee15d4453878d116e18541b6821702420e6c4f9475f854e1a043f487e11a0117d6403875f10421f9c4168b9f17fa0eec52e8d7b0fa21d3c2fa8b0a905b1fac4b348258bb2301a3f3cb850fd62e2a3afc5d9170e2e845fc84a51802208460185770f1a01dc20488ab0ce2185410b85e502421f9c45b89f90ebe092c1cd8ab906da085476a8b56904318943c6481b8aea1fa43ad88130bc20cb240ac2a31609204e3f486c30fc21f1c6d190ad042608540e2841315612046153867d0fd120262b982a70d021642403ce1b0bb91fee5ff86b7173d1fe62048c888fef2fbc35b8b9a8f6f1a3c3db47f18d6e2de23f7c0df1ec11fae1dd87bf881233fc64447b788120eec66e8c888983) (ReplayFast.packedGroup 6 0x38d41fb8e3c841f0844107820b1b9d1d8e3b183ff07f638ba3b1c7631c7524ae01c80370005208e70588231c2d0bd617a925f1d05242627a8e90919346ac3c648bd917a3a122a4c5430a91231e1dc89dd1af9231610a8ac8917f0ffc6da48bd87ee3a32459c3b91ab6335a17ecae905f922be1da8404915b1a4409a48ab8e8a1a442a18d6f0d5a0cb424084230a9222a601781388f431f243ef8d7b1a9a1e82453c6790cf62f0a2d9c4690b65146e5b2851b16a12296452880284fb09f435748a58aee392244ec5430ad1226e32984cc833f14640cf485f80de01ac12948198c222062429ca09141a0f6c4f946c58ed619ba0b2c1650d890b0635b885310be0b02429c6b705820bac429489591b6146446e485390a62532448c6b710bd0b0616086b712b10dd60e68db285830b0435b892a8583224416083750d6e19f434d88050e8e225448a48978c123fe244ac6091ff2477c444ccfd12a10dd634c83751111224661f82c091130c3c47842c18d6e19f440f869b100a1f244aa90ad0582224457b8d7d15e50b0633e869b100a1f243a382c1111122460e688f0911322245298aa9175a2bf2444d0ad14423dec0e58a7a910747943d3487f975210245db482d96f6085455141bb837618f2412c543105908c6305823085971a3c16540ad86ae02b22e1c5270b85170629185c08be317c4451476b8cce209218cc4990ed50476032811c806b0c6401a423f80d608fa43bc171218d1de6239877890e7181c890419382e2064a437cc23184d21b635b8af490bf254428e894c90ab250c28c8944904b19b44128f1a90a7146c4a9484f8d3214543f681608d8b1b145da45d18ba21ac2424c1a10a9e324c06b8162907f0a9c86b483d9a9e0e2241dc47d0d59078e35b88c8833b0f840f180a5033a1d7a41bc67d1bd120ce65588ea905b066c2b542fb88ee0bea2adc5430ab51d6e3ad824e8dfb03bc50d46938d6e2bfa2adc6630ab5171635b8bba87af02fc12843bf8afa1a4c257852307ae17141df86fc904b18b4358481b81860d4a3fdc6730c1e3b7a0d3c7fb025a069a40ad0c107ce1fc2408c0750f9703bc00142c59a0603bc162874c8ab719a42ad86ac8f7339cc821863508411d7644980f882cf012c027816686d70dac318921a8bf3473c4ad85f88eb70d4c12847458d220db435841db8062007c0ed45fb8036023202cc05909e5070e0e185fa8e7319a429c47278cea19ba376c675096219ba32cc36b017918e605e90592261161624f84970179151648d8519123904d62a18134883b14e420b8879083a107c6b843018552293c1b28bc506010ab615682f8887312946f08fc88657062c19543df8a461712195c49906550cc620390e085e319d42a585291df241c483d86391e763932160c6750a96445a0f6c311122d003600681ed056f1e3431f82f08477152c29487f6804f15d4013423185363cfa10bc5750eb61d743e587390fc6165c11d84310bd507b64b482170dda07b2013c0270b2507b64b28217128207b421c800d046224b415382c106620a9c0e78309056e49343a287591c36301c5fd90d909621c9a198c92506622c2a04ac6010c4a1a342c2809507bd0b062a58675216108c633a854b222e24220f6c217087225941608941001a19d42a5911705d63edc0f687b904621514090865909562c245fa81cf06122ec232cc121054e386c32c8925180e073c4ef4545937a27d42a289fd09563b92118c94112ca003417582c10a9619d488b81ed0f720a9c4088121046212ac58481cf0612493440d8fb2846304841188309122d08c648b81cf1bee08c467648118c0218944de89f50a8a0c242558df7249a15c440a89fa8f733edc56d8b530546073c2558e1b1f5e2d620f6cfb714fa2ad454884ab0612386c55d857303da2f4428a8dfc866308542588f1b07c6046c203833123b2446232cc575042a196230dc4ab0f7110e61ad84608583003433a82170a96445c17589650872186c84b90b119ca2094160896305463edc48481cf10220c24555874b0fc6259c2ba91e91bee12ac5ec481196a62d3c5ad84ab1db247a2160cb0914fa2c1458582c115b612ac8f4857510221f82412cb83153a2e145768b8b167612ac0e78ee483db19ec151857303d9206e44b8bf28c4f17d431347b98f7247a232cccbd0cb12056814868d0129204e3e387dd1b450b2e16586ac868f2e345d3834716b920261518d82815b0d6c05687f08ff72ecc35847259ea2058a0f6c1ed0b221d3c1d787251f911fde34282cb0f1906f689781bc83671fec2dc80bd018643c2006c1b3001a0d5c45b87f6836b06d446c432385360c8a3fbc00d03661bb61ab84618eae17720f1c3e103c50c8e3f386b283671bb4006832308c22964583867117d200344108bed0aea06cc2a1878d1c3635bc88b861517d62d448508ab2836711844108bed17ce00342308be917ae2c1c5cd85d917d6296418881cd036621043e3908d0cae1ecc5a88a551db91bb623087f68367498c8b181cd036501de03b86ec859701dc16546fd80ee1bf2155c07705550d2e03b834a859301dc164426d80ee09b23fdc0772401026603b809883c701dc0f147f580ee3e6a004c077001108fe03b823e851f01dc14747f180ee32d23f5c07719851fa603b8eae8fcf01dc65f47d780ee220a3cec077115d04ce03b81328ebf))) (q (q (ReplayFast.packedGroup 6 0x10602280150d3207e478e8c9b1aaa02442bf8603064a17e445a811f05ee0aa443882ff0d2e2f040c081850a5605841bd8040823f15fc301867315460e6439a8b7081d717ec075411b8342153c65940eb8342153c4248724808b339400acc3f002a20cc0228ab10029011600a8309061e23aa00ac897043e17542c181ff023e2da400a8adf148a2d7c0bc80eb008a0a5c02b83a10ac2278a075c515157a146a022ca9303922dac34d8629100a2cf43a387b51692028c542811b16ce195c76e4015802a05e428a88970b062afc10f4015843e0054209821305c605e42ea8897023e2da434d88050fbe1d1c2c186090ce6477c4bd896b008a299c2bb8d850bd610245324045852e07fc34c85b0802b0b8c0bc85d5112e047c5b4869b100a1d1c00a89af1339005634d88050e8e36cc8ef804511ee0f54559869b100a1d1c07582a110061d4440587d907aa071c5628ac710f600540f585770c2a0b545e885af1fee13c456142e382f2175444b811f16d21a6c40587d914722c8c49281eb0aee177c2d786151fee2c741ed8b06823f0b8c28c851d0882225c08f8583043e145455e8b5285c70b8c44b811f0baa160c0ff821f0d320cc414b86350b62265231ac0ef09510cc6171811f0baa0cc425480ef13aa0ed44e944a99a8e348c34d444185c6225c08f85d5043e07e41d78d550c6a2194198851d13a62d3c4088a9086630cc4402869b0ca219e437e89da86631d1c3d182890992265471689a685c7047c171851d15b50b8e08f8add02f224944db821f0baa2b9433c869b100a1f7c2bb86090ce60b8c53b84131b0a084c8f38ae285c7175457286790d3620143d1878b15b60ed479084d51b4e2b841988ae282f3225c2c182e3043d047e44b84410b06087c08f89bf05c6264c2ea89c90cfa087c492873b0d36201440587a30fb2177c4de8615076a3c847fb89c2823f225c2c1821f05c61104475821f0882225c2c1873b0cfa1a6c40287a310161f6440187510f1624942ea86090ce605e42ef8615023e12748ed849f1de6125c41e411f8bbe18547fb811f14fe29f466f8a8282f32c5c58783b5035a133a08fc60903d6177c30a8ff7023e0ebc2d286630d5e432c056829b0d69047e78f84c9162a221c32b84a9023e0b541688ec102f23e547af473b8a2a147428c8abd161118d614b83f107462a72220c21f112e160c39d82e38afe182431282e3088217dc14b8bd3011e1e041ab86348e7719f42ea88970b0607fc10f8acf0d36201440587470fb21cec7fb86151d8a477c4bd81ad0bbe233239dc67d0d3620143a38ec50f46160c304867313360f5440982970d52104c4f180f30ac21cec326499b9336267c66f8998959f087c28a8abf8d32058455ec8c31fee18c455d822d08252aee8608ff711860f8419789dd015a127c2b64ab98aee37da55bc0ef1bc23b122d8c32111750f5633e897717590b8e3128e72802b07ac401875110161f642d882e307aa005255ac833061e2ac618a891095572ca409089c293bb066c4ee454583460262220c57f0936180c89286250d6a1fc481942cb8a2a47b42a182cb0a89087e16081f90882087a13ec873009a02aa10fc2c10bea2aac16081f904fa088c1608aab03f209f4160821f14d31894534839f10b529a63128a6910b52aae16081f908822aaa4d7c9c1135e2eb44eb44418ce6189442d844121612aae16081f90c4a17d45554aaf95121932555c85b0c062aa43268a89243d2aa631f8eeb10b52a9628e84d495472f4c5df4a9f9ce6216c11280bb243d1a3631f80b2837f13040df46598c821a321b6c36d0cb1298e4c5840912e128be76b8d330a1926c623e86b280eb268c5318075145d26b61c489ab8c821aca346c63f01961f9a2e9c6250d1a174a409c9af135a26c466f89aa8a0f204c856440b8446102c18242e985d2141c1664a9d8c02474254ac68103d638fc8ea42d3894a0b4a547c35f027128865108ace8b270f6c2c947b9983a30a41ed8bee8f07227c3c1427d8f720e7c82142038406086413e440b8cc6102a538cd370ad50ec67b086b0807700ec1d846358c6a1082537c7450fcd29a621085ef8d6602e420c400f8bde44fc007902e8e7b145428881608da31b441ff873c94bf302c5f1840917fd297656080bc94ab02ec101443d81e610f429c45ab8d6e2d022c9c5730b5645842c948c5985623145c942a5854a093a44fc89f184a0ed41dc8c16913f0edc1dc8c0e9103220410a889e94a73ae41f641c387d648948ac80bb03850e6630083990bed18d631a86b29047093412a860706c51bc637888230422215a4fec9fd0a19293e1fb8e0293eb24bc0f5896e930f27d44c34a4da3ee17724e5c9cb0802100c7354a4789b2355251fc3fd1921282650483f707fe3a8a504cea107f63a7a471c1eb11c5000e64883f7191e000c504814719cd28b68ac922510b5288e92d8d2907ee34c2510c3ff07f6399a50fcd39200a349a504ccef07ee33c24fec0b91ed90f3601783cc82bf057c1c4483d8fe220f24fccf7303c239ca4fac403080238ca4f6ce2107f638924f1c9e3040e08246f549e39c3208346ec49df9c0e0fec70243a187420d5c7f949dd83461f9a4e5ce6d1cf526a66f783fb1be1261e71a83ff1c8522fe45f8db883bf168c0ef46f18412082c72386f11cb925d61fe8ce092cb38f41fd8e42925b) (ReplayFast.packedGroup 6 0xd61548351006a3682133c793084d08fe20a832c844f19a433682ac84431f248b1421f9bbe02aa095c3b90255043e08782aa843b420c1e584e0804f073c013412b87b619fc78f87a70fb204ac35641f39e0e0dcc22f41e79bf20fec6fd41e385520d9489141c798220f6c60c41af839e3642095c615051902562a68ca9082e02f2037c06f0b9d01fe04882c10042155404a808700fe1a546a5911680ff025403f8020812b02441608021012a181416386610aaa3cdc8f9812b0f39025634c80910582163c04a419f8cca10720b2c1651a9205ec6cd416582e605dc6ae40918042068414e8090829b00c46ab411b9f3e317a075c11b01d63d42048c6990b1e099c0ec807c80432ad401082c10a060f542c781c6804302444588020812f104c10e83f081230244010809d0cb62c92048c021033e06bc010832f02ca15d404b81e3012219f4150908d1b06289c31a82270a2a2aec4864091804202446c181cf054642b42e68dae81232a5c54680911526053428a832a83c7078c150908d1b0626420f1c9a71012273a0d7c1650aea008419781af03c630d40f9809703ce2a045778b1d163e0a9c09084ab043d079e2ba8221054e29e457885190d3620140f38a328443089c5788a8316522aac252821fa0da20fa0f9cc3514ee2b7c57085190d36201451881e78f9235120f1cc35137226dc4e089c3054e089a0d7c3e1102905960b28021033f184c2a691dd052e0a744ee837482cb0084458819f004206bc0b2893b03c626cc56388c30c6a146456541e38cfa07cc40286830d35059601091f302c906be01091f302ca24920cfc021093215340cf892512f624ec33e91df0e9e203c327869a833f0084197816589320a7454e819b07020c8a04bc499012e27746c34097893220948f9854d0c1608c432681af082a15e2048c9a70c6a2a4a010c58f004102060cd854480430084040830d0582024402081c50b560a8435b924d0eea2eba048c021010221b2010c6b70102207c04080210082025c16081d90eea181c0e286250a0617d4110809103ba013c02984e302ca0a849268bbb043e2f0a0b2cb43043e2d1204bc0810582010434c8ad90a0617d40ec8861063a28d41ea840b15fe210c09e813f1b310206020869904ce0762010c0970102025c0108041038a234c0b282a110822392010c02101030c24469402180820714010808113a1008601080819b661d2c3e683310b3100864eb83bb010216644e787cf11861ea401089d8812f26dc88f89b70cfa01040e28097124a42b43e6880b0d36067c33a854b222e07620cfc9c10596067c4e287b71385025e4db867d012e059602081e303b1025e4e0819f0a06270a048c6690121010635b80408027079c0098d4b0e69004e04b88730cd6007c009404180fa0054020895481331d1434880990d590106020869900fa22d2055c3bb09990106020807d0d6e253a04bc0ab10e6450c89181e7047e006c0c3813b20b21aec20f8738808301046b783a080831adc21c8041073201f44ac8575002a152c175893f02ca35ec3e387d10f9a1d3c4058fc901d2025c33d8952812f392434d84a1012d10e635b804107320e8403e8461054610e442081cd132e12a46bd87d10e9e340c52844a98776294221ccbbd13de22ac1dd80ef08722f22230cb7d13c22dec2ba83bb01de024c52440418d6e0e644928575074201f444289bb15d61a440208af7095229ec3a282eb08c20dac86586490c1a2be457d80bd0c32185435a44a995d60bac2308af915f604f430d4041924a26943e387b311560102230c6750962156c36244418d220c121eac601187a3dcc2e943a180fa0b041ccc0150d321dd42ee4387854216421bdc6331fed0dd68ed860d093a1ad424b87f10d650d9e1ae835f0b090cc62c78164862f15cc54a430f860e0dd2180c06d0c710bfe0bb85c885f709ac17d4217839e085a171c69106010b86051862685ab09c43b3423f818208fa152c8a91ae10a466cf86ac80fb339403e8699002a099e8ed826713ba2d1a133d1db052e183424e86b5092e1fc4230421d86ae08747f990d50c7a18bc4d8849c80fb339403e40958c4a3fdc04a85dc80fb1a6403e832f04ce074c3ab835f0fd609f6190875e84cf00540e342278a32128c943407d86ae308c6728227064602e4190807c844f0c84842421f8a3218d20fcc84b0a9e107452e401380261aec21041e38cea181c8af41c78d3217720b2c3b70019047e1fb8dee80fb44ec1c3819b0af101ae100827b070900562ea8c3f002901168f6879c802b225c00a404195ea04f46648afa802b011418b804500820d9c00a81c71ade011403580410d6e22ac4538bbd16f62eec57b8165114a1a6a035c04500820d9c022804100d619ec251869b100a1e8c35b811e80d71adc57c863513d5010634c80450082071c19285830c2200543398d8506d61bd47fb82e1045a0a44152806b00f9071e0208611008a19cc0fc857f04fa3614554826714d105e62e388de80fb01f43f34041808a1a6445a8179008a1a640f18045008205e400a86b7114e22ac34d88050f46059408f895082f3011434c88b50c12010433980451b0a2d8c2c18015112203ec35b836b0526089c48a888909522ef443f882d1a25047e26484cb188603bc4f383b513d102463d785f6808301040488365002902460fc8c9b023d)) (q (ReplayFast.packedGroup 6 0x21f439580190d1a042c24182c880570c9474c4019803200ac1e4865d0d19016639585670a9e0202009c5670a9e1cac43e856d0d4a004c03a809500b202060da895e80b3004c03a86a50ada21f439585670d4e02542a7805901022f5a04ac133012902062b685670d4e004c03a854f0e5621f404080598bb619041e38861029a076402c881d0852195450f40818ada159c00980750a9e1cac43e86a5010202ac099c5a3078d02ae04a85db17b9025604a868c8103163c04083b9001902062c783c701f634ac694840312b901d600981c50ace150c2a7872b10fa15b403a858f0f0604cc05588b9140e304c60784a501de133450b87ab18361d3c0408313057902ae099872b10fa01d42c78783002607142b3854f0b0e05440c580ab0ca636742cb418b97de062c3e8874f057a0aec02282a116d9062e8d085fd1856188c61441518f4e1eac3e6874f22a504ce03a8013038a159c2a1872b10fa2cbc58d8b27162604cc25280ab043e1e9c49287cd0c4617f459b40758026159c2a1854f0e5621f42b6818b00ea2ccc4e68b2f16362c9c58984a5076a04cc8408a8b03aa074452041338e56159c2a7858680eb1cac00981c50ace150c2a7887d00ea161c395897d10fa1cac2b38133002607142a7856d031608145f189ff01f609dc15e874d0e22054403984331a72347c08e837f0649081643e8133076a25c20fecc2118260ed45ff41338ace150c4c5872b0026159c2a7858702661eac646897c83a319042d185d503fa272c1048986826707143a782bd05760114150893c80eb1e0c50c8c31184a129407784cd0f561d3c15e82bb008a0a845ba40138ace150c2a786a70e5621f42b6818b0c2a01d4099878303a2286460b8b331862309425280ef0e1e133484080730f4e1eac56982530fc61c4c1098f4d0bd22e540098c3683a315b443e872b0ace153c03a81330f06150c30a81d1111e2cbc58d87f9124a020445a8325068d074643e872b00ea04cc3c183c70ace153c39580fb0b0e33ec6968d291a5607340e885b282670034352856d012a21f439583c701650256085865d23a61a2401784b90a1a0604173811080eb176c43e872b0b0617544ad85670a9e1a9c2b6864112d202541a78d5520ce095403a8a4113c603b61fe84d680eb03b453589a300ea1f2a076c2c513c6135c0e4897507f203b41028d18812b159c35389690b4a160432e80b2801f003c309854d0cbe196c29d86ad0d62061c13f80950266020c6528d87018a094220ac8f9060e24720c4c393086206243b480788817019c85343ad92ea25921a3c0fb078e01043c185871a3503d680a8347202603d4545434794e6404c5694277808a09dc4b4430b8a9e0412184c58f00190b164ef823d880641ba108c91111d60c2c48a420b864a0bd20f4c641047a39ca0f2c92b00b905be0228bce823b40cc20a839f075a18242d2841703aa10546b486b30d62009431f8481203a190433b868f084a206430485db02de20e418e82c1004a102c08e82f5068d05be02c8ff2823b18242d285d5108600940e285db071e102c504816f04220474104820b18122c3c5c48bf31cc23994274862882df28dc53089991496290c52d8309058a05bc52c411d838a08440f4820903ca07ac1058e5f1cc6398456d89d3167600f4233811d1f65084670982110642387220ac4150845105e60a841589021aca209c0bf06a5102e2ea915887c301a42368fa8841f083c45d41bd837a0fa2191c31f10720c8a1ebc0a7014a0dba19ac465085a405a159c335056507de1f981f687ab1be43b984f508e6452c07843cd898206e21d0c183116d0e667568f1a86eb238c469435b9ee6218c126433180360f32195c2711e790c8e62e88bc862311dc23a8e8e861b46ac356411f823e37b2113c665044d0bde71084731c510b4e44088ca859735fc1f791ab155d0aae574895b1e7907f630891cf03fa3d14053875a810b02141fd83ff1d550a367228dcd1cfa1fcc6bc405987ae1d6a022c04500b109a60298032808b339402285db0a6907b60fe84c109e5072e3eb845c81db2b2407789b4808b011402ccce5116901160768543225209a4181868b0d4214a402c832b03da03b428a8851061a072c17b87450089072e1dc886b0f9e1ea40e582891166247202cc3030b1e016208dc11b104509a6181868b10a21a8429485d90a2a0afc47b88f311fe0ee42b992630f8e1eb43e988f909460f6c33f84f709f216bc146817b04d103b6181868b0d42145442886710bb20b2c155833105a60d6c1dc80ed09920c8c41087a7124a1f34188435b86060c8c0f6c1ed12990c46188859512ad0c8e306903524c10b4e18188510b1e1a2c35083310a2a003402c83b9061a358426442ab8606163c34586a10a520b2c19580598d16176442886710e8a0dac1ad81ab05560162165c3030d16176435085290a2a2144338858f06ea0b4c00683b909921e9c3e683231042092c16543238646458c51e926d14550dd6181868b0d420dce29488f686631294251897e8657246c188895084d309a439443238646072c0e78a3b147204ac51e4323864607345408a8702562a0a191ca29145604ac513430d920e0c4448242f791ae0c4446840598d1619c402c82f6859723ac47b88cd11e6240407788c6855b23d41dd88f6835f06bc47481cd12090aae3b28f270225) (ReplayFast.packedGroup 6 0x389486f86f300f6387c711842b243d017e05280a7015218f40738cac809f029405380a90c7a32b401b80e31c5200ec333866d018e00cc71280a1189e03640918d8b02ee013c02f81b706960e3c0ee81d70b1e168c1178e1f0866437c3b883bc80bf029405380a90c7a32b40318037018a38440198e251c5211a4063820f1ba2017c80382370d9e097c12c86db1c563834379807b032e388a027c0c51c22029405380a90c7a32b406380331c4a013c028820f1ba2387c02f82371fba437a071c03b0cda00cc712852d0326038c6c5853b0d4e151c0be8cad028e05246d28d07018a38440f7804f00a2083c6e882551c3e08dc2198a2483df00ec296819301c6362c0be8cad0292341c36481430cd6199c627875c82fb00ec29680e30d92362c0c98143017e36940a28d0701b245fa071c193028600cc7128e2908d200ec05280e30c5a04e470e833902fa38340f78cad018202fc7088da5094e0ddc38d819483df00ec0c981430c5a387407180a502720ce47068e2902fa00cc712846901ce48a20c9c193057632b2021c4331a7a010a0c9c0331c4a38a4234803b014a030405f8e111b4a05c40f782c91c3a0ddc12e81930e2a1ef431d855704a2362a164c0df236d07be0198e251c5202fc6d280c7015235440f787190e2a1c747dc83d50f3e36c4710846b1c3e3bb42dd8e2a850300ec33586670cda029c627822f04661c8c706427988ca388a13bcc4f0d5106e618483bc807738a401d82811959065e21584330caa0e7c70f40e7818e3ee47dd403b8372388471480c70066389406080bf1c2236940cb8e2300d200ec715825f1ded00ee7118395017e36940608e110066389471480c70c2a039c01d8e1e81cf11a401e8335085a489c3cc879701ce08343b7878504b20ef4283845a8077388c03480bf1b4a030470880331c4a031c01d810f1c1900ee02680c10066389413b803b04821b8201dc20f007637420cbc19704ef1b5c3cf8276832f00cc7128469018e065c2484277818e00cc40b8e24832f02fc6d280331c4a031c0cb800084a3139c5e24197818238440548c4f04ba097c12c8e1d1c5638342f9819708461aac3c941978182384412c8e0d04be38ac01981971c4906e60198e251c5211a40dc82771c460e9415d8cad0182384412f825904a238ac70687990caa3ee40cbc083088609e470f820f032d0aee71482818066389423480c72172031c7dd42778066389423480c704ee1e643cb8fb90ede1e141408e1101820a4e7dd8cac8503097c12c8e2b018e00cc71282c31c3e00f421681970726116c1de820d0a0d09de06380331c4a122c217842d195a387c0608e1104be09da0dcc0331c4a38a423481b9195a02fc1288da50066389406380018f321e547dc887700020172128c0c70066124471241b9806638947148469018e02a403181b91aa205ec3e286ef0f2a1f0c245842b086610bc70f8e231dea14b42ab84e7221506e603180331c4a38a423480a9014e02840dc8da51f9a0a0431d800b1b16094470e4277858638aa128c0dd006e384406380331c4a3eec36786d70db61e7c13b82508503031c0198e250f2a122c13bc46b086638ac1618e1e8373018c0198e251c5211a40dc84e710ee031c0198e250f2a122c21782059e0e388a0dcce2902e2018c0198e2508d2031c3e28dd30f2a14b4245842b085e3bd471140c7818e00cc05481b90b7608120dcc0c7015206e470f8eed0b7e1ab210fc14b1ede36f20dcc03307fe3892063c9ed006700cc31f8e2a806738a40648e1104be030c656803700c6031c6d2847702e21b9c3e286db0e2a3e240198d070296314c143818e8067031c6d28171018632b403184770192384412f82811c4e087c70f8c871f723eec42c82770142313c02782931aa20b2427384fb09fe12b40dc80cd00660e9415d42c99dd23c1c15dce2321e608bc7a9429381520294280908e8503087c70f80c91c22097c0618cad006e018c0638da5080201743668e2908ee05c43e24269866e3832128c07b00f208cc0a191b31c19087e0648e1104be030c656803700c6031c6d2821f1c4211d41288e2707fa017436682630f89094610f8e2108ea0324708825f018632b403180c71b4a09a437386db04ee014c01b85a304a2076c117807b18a610ac68384d9026509de0318037041e3e22134c0c71b4a098e0b88e2884a30f2c131842b1882341a10fc0c91c22097c0618cad006e018c0638da501520284627839d0d723c44273821f0a0213ec7148d5108ee05c47c484ad041e03340dc8268843f1ae4054839d1e22031c6d284e70192384412f80c3195a018c0528e2908ee05c47b88dd30286051c2968a2f1b15081671289ed07fe3bb470f41d588ce122c3cc8fa51f723e320e8c2a3039e42b410a823910821f1c14083030eb241fc1c241b5805e3e64399842083171cdc277409b86ca1a44149887505c6026c2c4416786d21aca0a8c7a91135043e12c8ef6815706842a783f102ce07c204ac4af021e242a03ac045082a24ca02cc46f1d9900ae74e89091abd0066284851109764092009c62500ea1904015801900b215b443e85670a9e004c02084130a861a9c5568a1f12b901d62b3854f0e5603ea015c87d0ace153c00980410e5604ca00cc5670a9e21f400980410e5604cc395856d00261a6400c81a3116a224401540198ada)))) (q (q (q (ReplayFast.packedGroup 6 0x1c70f80951aa203540308e2502ba029c01d80a0814f152c1ef856e80c301847108007006e02d4053854b07be13742598ee8814f02546a880d5000e387c01b8e270802029a05ac0611c4211ec0038e1f006e389c36987b1016a0fa427384010a42001c01b8049012a35440308e2107d20f7c06a881d10fa010205ac049006e001c0308e21074e457400f8197012b001c70f80371c4e100404a40a780923eec050d17f1959025671480371c4e13ac0038e1f009236c436987b10a3e130c07d407b87aa38a2030c061000e00dc2618e1f0722389c1fa81a91c5101860248061195a01ec6a880d522fd01ee01b8e27000e387c1fa84ed12c200dc08183d30a21018601b8e27000e387c1fa8fbb0d9a1dcc0f74007806e389c0248051000e136c2a1807b1c4202540308e231dd63894714856d05ee13a40918eff02ca35440e08fe6812b01ec710803707fa389a03dc0070a9a136c1ce8cf480c3012401980070d7a32b401b80951c4d001e01b8e270092001c71080611c4a0e8c656807b1c46025608780c680f7001c71080371c4e0ff40308e25073e10ec02483a3195a001c7108fbb0da61ec403d84c319e901ee01b8e27021e147a030c0071c4200dc713804900660fe403087991f7201ec711829308860432030c0071c42018405080371c4e0fe42338051009202542458cad08563eec1e786d30f62168c020810f0a41028602480fe80f700dc71383f91f4a043c73b406180c2388401b81691c4d01862698037090e21a42b64007800e389424c8eef00a20282003c007195a01ec1ce8051006e012401d842b085e388c038847f0fae3bd4776917920ca0fa41df850a807700dc71384031f761b5c3cf803b0915001e01b8e27009200cc05a810d0746110c2158e251c46119420180950f321e5c7dc8785201a01740308dd1000e3eb4120840f05861bc203dc0371c4e033406a80d71aa2362c0b9807b195a05f408387030f3e025602483a31c4a00cc08680371c4e100c128407b873a03546a880d71b1605cc06d80d9019a00dc7138c4f02fa041c78786d31f76100c712847b1e1900de0248c4f014e03e401b8e1f00a213641ce9179209233d406c854d0c1e07cc89a857d175500de07c8cad006e018c04a8e250aca157c6d28e2902e2044c711846f072610c408a8d8b02ae065409487870f123ee4371807b0ddd04a67118049189e10342968129030e38741bb90a91c21055e01b843102e21c6438b87151f721b6c8dd807ba10e01ec14181478c96384208ac1470311044e04a8e25014e012478385010b8203ea04ac03b012903e60198049189e02d4086861301f203cc71240f980660124086854d016a029c24380f90a46136416d40f9809203ea053ce21014e38944f68467012a387c26c80f90856075424585a70f323ee47dd900d195a374422a854d0b4641c42ee40f9812a387c0248033221233d4656839f1f76388c36b842f24ad029e0538e1f00920e8c65684d900a238a42b28da50abe291c65180f90876362c8188e23028e14bc46f40a79c520bdc71083f7007a0174366877307aa427c6a884e701aa04543a28112812b01240ae8dbb1ffe405a024c143012a32b40ac81571b4a362c0b580491c3e029c712819101a71c647dc8dba814f02540538cac8093025465681591b4a055c6c5816b0092050c069844d0332388462781910e321c6c7dc82471ba240347de83fd1c22389c42e80f2848f29b412382411c22383417b84a684a310ac22182790915034e04a8cad02b2350a04ac0951a8602546d282511c3e014462780d31c4e1364079844b0b3e0f1a069c14301a6066471083fd046f3eec11b86d28333153c8fb904e81a700dc2158079046e1b7a050c5d5209d025601b82511c3e01440a18153033206846c580d31aa2035481f8ddd09ce378c12e8e250142098c85e842b085e45a47118071084e025407e42639c4a100c4f685011c4d09762b28eeb1c52389c71180c705fe14bc7108257108e11ec2dc40d382e6034c2b28e291c4e18dc37d87071fbe14b42978eeb1c45034e069817300c6389413186f904ba041c233846509ce081471042639c4a00dc36c86cd232601e47dd8e230856100c4f6839f1c4e45a4783425d82e61be438287c51f0a462412b8349057e0c9c1b78e1c84b338ac12f8e1084a3153c0a18c4f217e41ec71242378e3608ce131819083df104471441dd8c96083a0ebc257017907063b986f907ba0044083400182e21e643cd80011f721c6c7dd8061201a065465682851ba23eb470841b7a1fe0d0a0aec033085610cc0868cac814f057405341979dfe35420c9c59b112505f62758e2882d30fe44b0810f89d238a2073cb7312fd031e1fe80c681c70ff427680c79f023eea060c0fb01ee036c26e40a7989e41ea050c03700a2139c243839f073a388c71089ed21d63c5202fc5610025013e6268d50807711a47144033857632b40608e111c52013c6d280331c4a031c02f8e0d00760904107806102d21b5a02fc067021d00ee15d8cad01823844714804f1b4a05c40198e2508d200ec33586670cda029c62781c1044a1c8c1998d8b1c3a01941bb8fd0809f38a401d80a9014a029c31e80c5195a38440278d0700be1c24050822f04660a047068d8b02ee0704112814901a241a2050c05f0dba029405380a90c7a32b401b80e30066) (ReplayFast.packedGroup 6 0x1b40328e2110b2011a032c06500ee00047118e2908de05c40348033189e02847cb80d0808f01dc0038d0700da387c0238e2902e2000471183e11f720172050cee9003e114482a809588a20b1c045407b8862090a032ce2700da387c0008e231c5201a4237817100ca01de325863f04b101b67148171000e341c03b806d1aa201ec6de8f951e1e1c643698095031e02847d840959c5201b46a8807b000e341c06780011c4611bc0b880690eed01ee27384f5012901b603b80011c4638a4237817100d202d46c5806d030a0334713807b0a5a05047b8806d0066095c05e847d1c5609ac13282691c3903360008e231c5211bc0b880690066036c0eb8f7080f701ec05a8d8b0002388c714846f02e201a40668e2101f20f6c0698fcb0f8218fc30f8e2a81f302d46c580d30002388c714846f02e201a46e940d3830a01b40198257017a11f4715825f028d033628086b8816b001c68380770002388c714846f02e201a4297858b04521c2c38286eb0e2a063c050c285028d025635c8e2080f701dc7148171000e341c01c908880ef001c683814302960e8c65640719eb60172032c4011eb636c202dc0071a0e052c01f4001800201947144001800232b40388da5000e341c0a5803f01f2016c04a406580e236940b88001195a001c68380f91e0e139c280821f1aa100060898000801301940b581451ee100060388da500ee38940048e1f1c5205c403d819102860ffc000881680f700240698e1e80ef01c46d28c4f08f202541d2810c80e303e42b28e2500f604540048e1f1b761b5c3cf8fb900f601dc65680b51aa2313406e81810036362c03280a108ce002470f807100663ea412b80bd090238ac205825f1c1a07dc708842b236902d603d804f0012387c6dd86cd0df2035a027c0071a0e0334067804e80f7002470f807b0d9a36ea03dc4e70012387c07c87730df210dc71080d11c5101de03d84e700e6018c07c80071a0e00cc05a81491b16048c23f83a50a0201dc7148d5104ae033c0bd877708ee1974715412389ce002470f80071c4221640f286cd0ee60bdc84f40b581f2159401f407b801202d403180071a0e03746a880cf1c5205ec03d87e904ae3c1c71082f7177101ee06e8d511c52001c68380cf0012387c712807b022b3c1c710407b87e6119c008c0f109ea1c0c3be909e801303e40038d07022a32b40048f071c42004401f814b029236946c589ed03ca1b3406e807b1aa1037606e8c4c802303e408a8cad00123c1c0084115809a00cc221808b23920e7c1e487310651044e223844504ed043e1e8842281f3101c07c8e28821b3bd49338d8481f3389c71180071a0e00e407c91971c49041e263895e81f3031c71380071a0e00e470f8401098e017436686d30ee61ec4208851f1c42139c78340db800e341c01c847908f6388c71083fd09d203667c0805c818f031c6e880330c96126431f8e11041e38ac12f8fbd0daa1d0c363828b195a08bc8e440c7989e168c32286a90892152c1e3403f818e389c71280071a0e00fc8cb8e28818f38940038d07007e42fc70f80c71f7642f436b842f0f3e388c0048f071c42119c24840c79c4a42fc70f89ed018e0e747118379232610bc44c40d1800e341c2738501220a354203ccdd11c22083c097400989ce001c6838009018e14047148d5102f62d3478786d31f7500260048e25002310ec04a800b8aca3692004c0d11c42119c0038d07007e139c6f3805d0dee1c2c36686cf0ee61b6c1ee80111c52002c6d280091b1605dc0a4872f243a01e44008125098614b4215822f064e122464d83c70bfe2a7a005c0071a0e052c11b400989ce388406880071a0e00fc02e84670d9a1dcc1ee801101b235440c28e2909fa018c0388033188a036c24080bd0012095c0058e1c81b7001c683803f00ba1b340318e2b01b63874135800a81b7313c179859b001903666f38f0f01af03c471440d1890e27b2063ce29018e4564783800701a217547b583c681a33c1c273847f085610ec2218e25195a11a406882631aa1034603180071a0e00cc067817b0eee2d3412b86fb00ee1b6c6208da4818f3c1c27380071a0e00e46c580c7085610ec2218263195a35440a481b700f1031e8ac8ef50d9217541e340b5800e341c6c581491c3e42fc0c68e25014f159471340a182ee38a202dc0071a0e10fc0508cad0dba1b7c36d80631f2a1c6c7678d8b00b6312c9108d5109ce36f202dce21000e341c0198e2905ee05c402d86e7169a095c6a881850fe9025604a8e2108f2001c6838033014e1b3436987730e3608cc0a1814b195a022c1d18831003e387c42c84231c520bdc1c883d507ba3544273818521ca45c43fa822306c1029e0038d0700723ec402e8859073e325c0ee4095800e341c6c580d1028a05ac01c80a70e321c5c7dc870700ba049c04a8858814f001c6838d8b02d605140c840a1800e341c215843f188232b204ac52d1dd5016e27384f5178a3542024ce2500920e747838e2300c20fa4714806914ea38ac23188a30b4e001c68380390b960bec7808e1d0f321e5c7dc86db00b6083c04a8cad009a15ea04ac0071a0e1ba4620822f21923692030c42b085e0f240268cac806f0e741f48e290172228c7128c4f1c4e100c4b084eb006e3542024ce1f1c4a081401dcdbb1ffe0cd201bc5bf0b6a1d92003c049006e)) (q (ReplayFast.packedGroup 6 0x28542048a0680f7298c4c7407999ca0c8203bc49f0536032a036c0451569017e02f867300da0b54359406d8c82017e304806d0c9a017c8fb406d8ce6182477940658ce60274032406b8ada1d842b5406580d6007c2bf8065093619cc312885b0e6a1082035c065153a01ac2bf86090c7e39cc42d8fe1011e3fe41cb406b80d6176c032857f0936140c3048673049601b431f885b0c3a1cd47fc83ab084203fc01189690102258c48b895f1282213c2db406d80ca2a72035c5db0a0601ac3b091f680d70194304806b23ee158c009864c80d747dc2ed80650baa140c2bf849b07de4494304854300d6189442d86b516e20264191406b8bb601941c6838900d618942bf849b0c1239cc35a872c80d70d64190406580d6019414b864100da39cc00e8bd306ae0472036c06b052e023c2bf86090ce601b48af839680db190473981e91fc10196035806d0c1215fc5ea864b0c8237fc79c8a891b0e0192036c06b0afe18245ea86730c821cd42f7806480d7190442d40658afe1824210921f011e07a42d2406186aa0e2202ec20f1205016e31f8012806706bc019404f916a0b0418e80f5041e047c5304037808a00da011c045156a249c011893c80931ab407580478cca07e2008c1f5124e0cec6728049008e013c493807f124217540088923122223ac19081eb00d60002008c047009e249c03f89210baa248c488831f058218941d98a2d13f223ac0f58010809f2444417860b0bb2248c3408049122e011c2ed88eb043624840f5857300020c6c02786150c7e18942d689250faa1f243d08d7d0aa2246a027c60b0c9a3cf411884950fe1012602386410092244402785d91e7a248c475821b03d600041be831a809f01244888047124e01fc49085d511d6218c190892303d60002026c33b124d01261b58691105e153424c8745219602f4062856a808f01140238ab5124d011e2a68045060619c42ec8851123a445c02385db1241011e4828911124623ac18b83db122d00fe48d89231fee247448b803b8d0a0abc09540398bb6238201bcbcf042100ce4878921039223f2014c5b9000f1ab413f86b0800b03f40af4001802200047118069000e341c0028e1f0052139c714846f006610041ff8e271c4a14046a880cf02f601dc3bb40339c5200a40038d07002200cc0688f0f0da62a9a019c029000a387c0038d071c4e451c0834029805200dc71280051c3e011c6d28401014d00a601b8e25002200a41f4801f008e369462780331f7632b40ad907a806700047118033000a387c1c980071a0e00e4367876d037100ce01b8e25002200a41f4801f000a387c0008e230066313c2158431012a32b201bc0011c46001401d8e1e8053001470f80110002388c23d803b1c490016008800509ce386c4514005818e0044161839d0002313c014803f114601241f48037000a16fc2da83c309a202bc05d866f130a062c42b403f8052031c0238da50002001c68390e11ed601346568f05007e167c0a18149066204646c5404d800e3dac014854d0022011c6d28c4f009a11548249011008e369402b8a048053031c71280011c4600441618e2b08e2001c68380391c5242ec713802912da3c0494880d08053031c71280011c4600441618e2b08e2001c68380392176389c1ce842f00c232b429183e3009a00a4073401180b6313c008885924f6313c0238da5009e016c008885920fa32b40a186450c96425c099807880b727b4008c0011c4600447108e770efa1b5c03d404f809e38940008e231c4211b44f6805c809f002c0238da50aca158c714804f008e36940c080011c46001c6838117188a45148708d8b0a5e05e2027c0471b4a00cc005818119ca0692008c04f0022139c0238da5001606046278117044e016a02ec0471b4a000471180071a0e00e401d805d1c3e1b5c3cf848b085610bc1a78cac80b7001c3f68e27008e36940c080011a0e00cc0d28117178a36847a48d8b0a7e161c44a86bf02422152027c4e7008e369400580011c46313406e80e11b1638a42a085650a5e27b44b1401189ce011c6d2800b0002388c0038d07028600e4008804f01ba362c2b28e2913da05dc2978e888023389c27380471b4a002c0c08007189e045c113924b0aa60582005ce210002388c0038d070072004406c8011000e341c0058d51019e00047118e21072a11b403489ed0c7e38ac714817b01e21bec38187850efa103c1f286170eed00467258d508017001c6838d51019e00047118e2108da002c70f8859002238a2005cd5100b638947108065195a0004711800b01c6389a005c047001501966a8805b1c4a011c6d28c4f20fa0e8a02dc42b0002388c0238da5085e10b46568e1f009a0d3c1a681431b1605cc0038d07019e0004711805b0df61c1c093852f1c51016e0038d07019e035c7104047806638a40b8804700b632b40328e1f00da10ac884814303221c6405080471c4a016c65680651c3e00cc036842b2212013404680011c460e740308731079501b671480471c4a0004711846f02e201a481b804700b632b40328e1f1c5238940008e2308de05c403680a1058638ac12f82651c2238340d88143091e2f2c0c840a1808e27b47dc807b800e2a9c683406d808e38940008e230f323c02032c0471c4a000401d8e22808f01b470f8e2902e2000471180071a0e011c03d8cac808f) (ReplayFast.packedGroup 6 0xf44758921006a0164488403d9242018c0338033007a0bc448d406780c6244c4908917076e16643e387dd00ce246c2ec803d120a00fc30a863f0c822a74422892480cf248448b83b70b321f1c3e9875100c6244c4758ce512220194176891d1e9e0c0c174403d8d0a00f4032c5d91245018e490892700bf3394048405980b20edc48b405986ae3cf430a80590c56248a02cc2cd22c2498a01ec57307761d243e387d300b2244c1ab86af0c2a017c01e891080bf078c43a888d1249016667287d30ae6244434082a70d86128c48e8ff70c2a00f616688ea802b18fc3c64009854a4372001c6730c12361461f87fb007a005400483d300be019403180691ea63704213800319ca26b41af832f00ee02b432c84970909000e032805f007a018c61f87fb002a176c034906b027e01ac44b82611b82016449285a300120f4c16088b500ce000c31a8bec80d3019402f803d00c601642ed89250ff600540e2889700d20b0445a8d6900ce0d14035863517223f0460f40698ff600f400a805900ca249402f81c519ca498449d83030cfa36cc035897680b301ac01e88970baa01a433c805900e22da43808837062a18d2038c04519ca1a4c31a85c480d3019402f803d00c630fc3fd8015038a225c35b805900d20114672869b100a1d1c3da807115ea2bec57b813d199101c67e2863516f501a6032805f007a018c00483d30ff618241608531105626b41af806906ce1934242837d0ebd01a6032803d0582017c4d6835f00c620ac2ed862f04f9018e6b782c1247e0d5c4d540598ff600f400a85a3038a002444b85d5187e018c03380690a3a01c450189a113b627241da83150cfa203402c40718baa00f43fd8015038a30fc44b80090b46018c033806900ca0b0429888430aee01c44c989c5137e26dc20483b503d638c2038c00907b6019401e82c1187e1fec00a81c50bb6008c33c851d0d3618a403889e51186283a038c8050f46200c25284d517a20ed44ea406993ee27ec4de89d3094a2ae2033cc3f0bb61fec01e80150b4600243488ce50d5a18fc20d8ce5008a0f4c105406387a627cc500899d141a282c42989c10cf215dc2048ff7062a185434685e50a2a042202cc9fb154a284a01ec00907a6225c2ea85db0ff6017c01e8c1317c6303c0e38ff700ce2c6c31f814301de15b428a802301f616dc9388b8f1ade0c8201ec5db0baa2634004806500b20f6c0318c2f00ce00f449240638bb617544c6800900b20f6c031806700d22842033c5db112e1fec02f80651fee185431f856d1a8614540468023011d018e2ed85d5131a15dc004805907b6225c035803d165e2c9c5968409094a0ed47fb84c90c2a220a01ec5db004600242ed85d5131a00f4109805907b20f6c03388970ff60f4c02f860900e21904031863f00f6093c2d186d1010a28843b181710aba096c04f407b8bb6175444b80090ff601c40a183d300be019403d8d6f0e8a2314169865901de418c4328a2280f7050c1e9858701f60c849384071931a0f6c3568ff70d221ee41158b6f076a2ada035c5db112e017c28a856d0c7e029a02cc5db12d100f644b87fb0bb617544c6800900be019401e8bff18162fbc52f8b130aee12942f587e10fca1e943c887bb0a663d9c0bb80590ef23d0407789ff00d3153c52640599ada135424385150ad900f62ed88970baa263400483d300be01941ed803d186630ac6178925076a12947fb90c10c7e15b46a18515143a25ec01180fb156e49c42db8b77064a0d445cb403d8bb617544c6800907b6225c3fd805f00ca15dc02c82b108123fdc0fe86150c7e179c2b68d430fc214543d2803c80b3176c2ea898d0aee00242f587e50f220fdc00483fb086900f66108a1505122cba004c5db00be00f400480590c963fdc035405980121754304864d1fee35fa004c5d522b2225c2ed87fb00be019433986410c7e419c08580630cba15b46a184e709fe140400f83a9097219bc3ae802300d201c41c680010012016404c400980f6025416080b1117e46b415f82a904b600243f980e51a9101c619082d91fd5016605080af016a01c402c8e30816b016473440af80b2358a038c17b00e102866e58e791c8235cc0b680718412209c8204069804601c46ba809908d2372c73c8e411d2601a43f940999d963ac469d83ff010101c6011846508de0a3474d8069857e0c82031c5d52056160c4ad40599b760ffc85c403d912e176c3fd805f00ca02642b68569154218fc325854f014200542d1881b00b2371475e8ebf1d7639c47528ccb02e211dc12f8401007a018c0384059812a43a402c87fd0e7a10046998f9d191e349202cc0691d52333c7638dc91d9200f4218817100b2097c7c48721050e3dd2053cff702c102864be896912e201ec48183b51ce2083475285a31c0102662ed88970a561a3c304867301e6225c2ed852b014231843fd867300ca099c02f8d4301f6026400a858700f634ba04cc5db01f6008c2d180991a3a0bd404040a18142225c02f86090ce603cc6a180fa8143225c2ed852b00461fec02f86090ce60b1c0798d3301420054053809981320c82053c5871a39028601186730b4616744f880a11b6e34746cb82f5028a2362050c2dd064102666728324812b258c4b3840912b9023e2c38969131e25c44c588e7124e25f47a083b50f4e36fc37e408d943a))) (q (q (ReplayFast.packedGroup 6 0x1c47740279206000c47e86b700be23c2011c00311fa0084008802711ee0ab426787ab0e9e00f448180230d6e327c7e488f1038a00cc04b88ee807b00840208021000623f401382ad11ee133c3d387cd0022453450d4027804e00f47b588f8807b00f4181802100220adc48183250cf601f434d81c51a2d00f601380211c36000c01e85dd0a523482013c02700460084020c5d9007b008c47a800311fa23fc2b98457056e23da013c027120600f415b80fa807f176447f403d804e240c0108011000600f401982bd0e961f8c474867111ea000c47e8001002e1a1447d88ef060a47a4480403d804e240c338824a804f000c01086b711e201f40ec8861231a0bbc3ff4021804223c401386b71205009e2a686711df6000c0ec80330a9a20a408288f90d0a008447e860b0932176447f82cb001208f40958373058900860108903004e23a43098d40804f00844818685004e2c9447740278042240c01e80110546000c47e81cf119a20a42a68001020a23ec47c84ab0bc2009c47f87751201008600188fd007a3394010403d800623f401e8513120606ac03f403d800623f401e848d11de23a448081d1002100f60018087015500ae28b812a800f183447486011202085430588f50ae6163c0088033042e0a8c3428cbb000d00a6421835a804b014c0ef400f85be153c338907a8013000c0064007908a41dc5e64005839a0882000ce1b000a000431f8d86800b150c35686650a72434c3c680011b0e0024003889d000a1dec2fa829d111500262a1847908fa1e3a003c543000a05d4000829d0012150c81880011b0e003c356847d000e1522007cd870a86199429c89c71ae1001e00086b1000e003a004c001113a361c2a180090cca196c342868f0d22394c29c8ac11eca11e421e8f370f023d74211802900060092014c665158247b41cd4025800a1acc20c827104f618340ed804e801300046c386ad08fa001c358854320620024007c187060100260008d870d5a11f400285f5053a1522000d1ed0a86000400481531e3614f4332870d005100262a1800120620014004800f0ba219941cc400f80020b8407d400980021d146b781010d9203ea000c0011ade47b4348800f00521dac6b48009000a00ac8728ead005a0092015c54321a63c6c32f8f28804b0c9417e400f800218bc86940098002434c3128001115a47b42a18105026e19c4869869100061dfc537876b115602fc18c869f21160cc417c801d055500062a180010ce23ca43c64001800a17d416080030a86263401e818300123fdc356802b0cca196c29c8f1b004a3d941eb836f017609ec0d2800f116a0c7c0a180010622027483d85a91606222c7458cc11d02227c0214009807a060c00285f5058247b4317827f07361b041b788b5063e0b8410080010b0e0022015c183000a17d416085431fee1ab4332865b0a723c6c0128f6522e245b41eb91a506de02ec18f81a5001e22d4125802b04de2b3201ec0050bea47b42a186b10d66199432d862f0c6214e478d85b9004a3ab401790990845003e0aa81ba801334541048902800b47b401e800503361fac0d18cb90179001601e800f0146150c44e8d87000a00fc3c68ff70d5a0a44359866506be02b429c813902020f9c016800922d639cc0da852a807f00fc24f8d86807f003c01e80ad116e00fc03c838a807f190c6c340059b0e00147e386b10d6609cc0648046800b361c01e800f19ca02b40648fa7000a1e341904005807e47b41ae803d06be06cc00780ad07ce156c67280a30d56001402090970dda17b403440419b0e22742a18d590a561dec1bd8d70800b150c6c3800f007a02b40618163007e14dc1f3855b019204c467280a30ce204dc002866f003a0aca01fcd87001e00f4056889d01923e9c1f190e120e500f600780a30a8602ec05480b9007a361c23c849308fa0124196403d83a602e40078ce50146150c0d0823f065a120461c870d0d6619941cc837f070200b410c906b00820172007c0a323da150c02b803f007a0134007853900b202e423c841f090204e46c386b3005a006c1a683811672218412640598a86028c01f803d009a14e48f6800f00b20f4432d86b10d5a09b43f585f3052a361c061902c807b00fc67291ed10f204b4031828f1f4e414c03291ed10f200fc096803d06ba028c672806303660a3c7d392070342019c1904069a25e108a033c5430ce204dc08d406585ae47b443c803f025a018c1478fa7096212dc83940638a86067c41d400f8146150c0078efa80b3150c051803f009a14e4211802f02723ab4052883d1049013633284bf151e1ac201fc5431e3614f4148865f097a3b84240810e807b3f1c4d8828e80772a6433a92770a2a139426e80c10cd218241e24011802200d60018921007a249c01a8065122e245402686710076241412580631042249201dc6850b4e24642fe87cf0f221f1c3ee83b70076247c02c8925088218948cc8529007d0166342882f23d21fe420489130c2a369c0b3879d11a100ee34290cb0ce217d409a803b0a92016428a8131002e069a031c3710022176448c891712460edc01d87bf123d00ee2e18137123a00ec48d40598006249448a8921045e23ac01982870472026c489403d867600d62c7801112322484215803d006a249c048807d10ea219c0d581c5042618542838924806b) (ReplayFast.packedGroup 6 0x4401485db060e011449b816f039a00341818ef9060e14a4022801b06ae24a415183030bb224e44158ef90a2a1a1449883b90056156403a819d11a500a618380451279008e34f82f480331a14865829d104200648f983a11aa602f200fc745063500761b184c10459006e02283031e7a07842ed8641006e01540ec80208033127c306808322ad005e0f383ff149d001617882d70bb23be407d81f5000e001427383031e92005c78383ef0062228c1f68d7f0152007c0458019002200244c381eb2222010200bcef903ea00141818f49002e00660d68011001225bc49c897905420ed428b8a1a802f3be407d81f5000e00147a48017090e006c004801d07b60ebc64d8019080a07fc0f588db1a1632bc09984d702960e0c6d4401d890e07d400380051e9200241ed801903d6086c026401b890e07d400380051e92030c1d1808b003a07fc00483db009a07ac00cc92f115e24c200bcef903ea001c0028f49001e326c0ff800907b604cc26b83830ad9003e0598008800b001c2ec800f1e92005c01480e900a2001400c801b228e06b4040911503d6261c01d804c8037168c02981f103b1006600280e9009600642d1814d10990066002803d00a203a47a49147035a020488a81eb130e030c1a9844f20e100160168297004603a43448f490032001429291470d7a029408880df00b9001600c8051004600b47a481ad0102445408186891df20c0c7a4867103d61a0400d8389068a3d8400882cf0976037c3a987550cde00143ec857111c216bc2cd83d30099006e05f90250036016404582451a81006601686891df2008c07483031e92018c0d68011222207ac150868100321f543ed80050d96238416886111e06015c1a285a50712114c1a740199df21a240748063035a3d2400891110d020a840f5830300320e241a282d10ea6001401c40198d1203a403181ad0bb6006402188e0805b008c0748f49005a451c93e886480473be402d83f101d21a247a4802300c600b6467801100be1d2c5d6911080473be47a480491e923be43448051004600b462280df1e3100b6074804f076200b4017805d044a020405d89e307d603b2011c6891df20c0c7a48061188a01940278023009203a4344805d119e019c008405d897600bc00d805d228d013e33680df225e013c284406586821fbc19f406181d21a2477c830300c6233c00880670046018414f8065150901863448ef90ce2483c03083411e0619bc25b8ed680cf2a6c032c74b00bf1f3402f4063895e143c8a3405f835a475401c40299e92086c014405981121cfc0454029802e00a477c805900b70df4860405980b2144200cc6891e92006201ec5a1007901663448f491df2142425d8049a04a3d841c44029802e1a240078f490052271c07d83eb095e27f2014c0170d1200a42828f491df2012402c802f00b5016677c8f49204a3d847f9404980b231148ac8671009204448128f61016e02e41f583a904920e2426f864123510126338802d005e41ac06f80490cde0df42ed864710de070c2c640598036007c027ca57022100ee86685db029900a60078029002e1a2401d84b90a1900ee3388f491df20c0c34485f106ea00ec00490cd07d6294c05c850d0c423b5c19e837d0412272a01dd159007601cc12490cd0083287c22c89f4807700440118fc90e9a1c44310814f024226240f589348053005c344800f0ce200a401d8eef0082016481c40419a1e3434201800880771a2401d8d0f1a160ff40044029801e00a402680088077010407d40298012261c86689c71a12100468740179e9225844c1893303d6086c00b88a3009d005e7a48933130607ac10d8961009a3be41818011001e3d24499802923be1d2c3e6898303d60ebc2ca898104363be44b0801700760ff4685403b81f6136c01d40178ce2343c07d869d0782005a014c9831e9224cc0f5800f11ba004407480ef12e6019c03280630dca0e8c0148cb1029605246d58d8f02fe017a014ced31086218c01482351219019e1f688a30969018e77c800f13063d2449981eb00ca018c1bf88b680cb3d244b0821b0759018e4b088dd01d20044077897300ca018c1d186e480cb2374074801101de25cc02f8187116d018e0748a3e80bf453c09d8ed7003600bc2ed821c80bb1c9c2cd821c80b71974866849c80b30354781889280a33d2410d404f9afe261a026c92d08020ff4717403187da0fbc0188a5480931d04106820919ed011e139832a80870f4c8d14041895e142201fc69f00b63fda01ec60d03b1008e00189470046252c35b805f127d009e00a80128047000c4a3803d0012001c41a8011004e00dc0e68943004622cc1858944807b001c01e85d9129100f60018947002207348b187d10e9e0c3c6728928804f009c0018946804f19d42c7802712961adc49f854b05d6024488b894510ce0b94019867b0c2a25242c98008804f20d411d4023928623541dc80ef039a0af404981510e9900861078006802f01444e380f703261c7a003c027007e001c28a80230d420c0c010800311fa005c15688f711ea0044414857303f61f1c3e787d10f521d3c15c84c522ee2f4447687450f39008e010800311fa005c15688f7002219dc34386890d1623fc47c88ed0ae6128c1c34017856e009a003c0270046001c15b9176800f009c338800311fa176447f80171142)) (q (ReplayFast.packedGroup 4 0x842de8038802f003c0228013802a0024293878d0216008a008c0091ab200c453a8b610045003e013878c800b1e3431f8013002a149c00788c90bae0014293800f1192074c0a683e8801f0014007802d0a9a00242948005000e04cc011400f800a000429386850a5200f4004800f0022001c0114011878e014c198854d0c26072a007c0050012001c2d18022800b004414c80048017001c004869f24e226a4005820722ed001600880010d0a005c0028ef90c96007c2ed85d9219600fc00c86490bc60c3400740178022000434285290a4e00bc2a6854f0abe1ac486580fb0d4e217c0238685017a0db41b4803b002e006c129401780121af400b401b860a0072008c60d0022006c014401180223be4002806f00261a1406186b10f1a11f41b6831a802300ac2a5854f0abe1e346a985d9000e002407d852700021a1401c869f0022083c8bb40178046005c51182b5006900ae0158041000e0024294806f020a1a142ed83c70bb20c34011856514e1010603787f680371a9c12a401380261e32006c01b0019007600d801c807b006c1e6403b803606f201cc01b03d900de00d8f8a8063006c449402f8036445a016c01b1f3d00ae30980298d52006e32d8d371a961a8c326862b0ce619c42ee40118d3e042c938400d837e080a003c00700da) (q (ReplayFast.packedGroup 2 0x1e32000c00f0026149c00b86ff0d0a005429480010bae228c0068011164a21e401b80fb0ff6424c00540118002003c2948685002e149c2eb800d0026228c003878d002a002418d86410b46167c2cd820f002249c445091768027003c0038012802f003c29386850f1a354c29480050002005c34f80250c82) (ReplayFast.packedGroup 1 0x400188068003003c29380170f1a00540048529000a001c009800104ea002c18d810b006626a2005c0150026003c2948001078e15342b588c113ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30051 : (runProg 6 (evenMask 217) (s30051,get4 s30051 0) p30051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h4 h8 h12 h64 h76 h84 h90 h94 h100 h111 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),Z5002,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u4 Z1833 4),(R Z5693 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7546,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z288,Z4248,Z288,Z288⟩,⟨Z1182,(R Z5198 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6900,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7741,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1393,(R Z5348 u90 90),Z1393,Z1393⟩,⟨Z2224,Z7090,Z2224,Z2224⟩,Z3428⟩,⟨⟨(R u71 Z736 71),(R (R Z4870 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,(R Z5522 u100 100),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3974 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1056,(R Z5060 u84 84),Z1056,Z1056⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,⟨(R Z2851 u63 63),Z7590,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4430,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),Z5236,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6949,Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z7771,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z609,(R (R (R Z4793 u12 12) u76 76) u90 90),Z609,Z609⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5376 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7133,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3498⟩,⟨⟨(R u112 Z800 112),(R Z4916 u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1694 65),(R Z5592 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2599 116),Z7404,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4012 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5086 u84 84) u90 90),Z1108,Z1108⟩,⟨Z1955,Z6142,Z1955,Z1955⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7618,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4636,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨Z2131,Z6994,Z2131,Z2131⟩,⟨Z3322,Z7823,Z3322,Z3322⟩⟩,⟨⟨Z651,(R (R (R Z4814 u12 12) u76 76) u100 100),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z5432,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7167 u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3547⟩,⟨⟨(R u65 Z854 65),(R Z4942 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5617,Z1755,Z1755⟩,⟨(R u116 Z2648 116),Z7463,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R u4 (R Z166 u3 3) 4) u8 8) u12 12),(R (R Z4142 u84 84) u100 100),(R (R (R u4 (R Z166 u3 3) 4) u8 8) u12 12),(R (R (R u4 (R Z166 u3 3) 4) u8 8) u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,Z6674,Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z7698,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4745 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5318 u90 90),Z1373,Z1373⟩,⟨Z2186,(R Z7050 u111 111),Z2186,Z2186⟩,Z3378⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1590,Z5458,Z1590,Z1590⟩,⟨(R u112 Z2493 112),Z7265,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3606⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4966,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1789 u3 3),(R Z5659 u100 100),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2735,Z7506,Z2735,Z2735⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5012,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1879,(R Z5700 u100 100),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7558 u111 111),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z294,(R Z4291 u90 90),Z294,Z294⟩,⟨(R Z1203 u8 8),(R Z5204 u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2031,Z6919,Z2031,Z2031⟩,⟨(R u121 Z3047 121),Z7748,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1398,(R (R Z5354 u90 90) u100 100),Z1398,Z1398⟩,⟨(R Z2236 u111 111),Z7099,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3445⟩,⟨⟨(R u71 Z748 71),(R (R Z4878 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5527 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z7314,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,(R Z5064 u84 84),Z1073,Z1073⟩,⟨Z1923,Z5781,Z1923,Z1923⟩,⟨(R u120 Z2855 120),(R Z7594 u111 111),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4484 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5241,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),Z6955,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7799,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z625,(R (R Z4799 u12 12) u76 76),Z625,Z625⟩,⟨Z1458,(R Z5382 u90 90),Z1458,Z1458⟩,⟨(R u112 Z2280 112),Z7147,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5598,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4030 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R Z5102 u84 84),Z1118,Z1118⟩,⟨Z1961,Z6266,Z1961,Z1961⟩,⟨(R u120 Z2920 120),Z7636,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4714,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),Z7009,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,Z7829,Z3337,Z3337⟩⟩,⟨⟨Z657,(R (R Z4821 u12 12) u76 76),Z657,Z657⟩,⟨Z1564,Z5437,Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z7178,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566⟩,⟨⟨Z875,(R Z4947 u90 90),Z875,Z875⟩,⟨(R Z1760 u100 100),Z5628,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z7470,Z2655,Z2655⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5153 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6887,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7706,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R (R (R Z4751 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨Z1378,(R Z5325 u90 90),Z1378,Z1378⟩,⟨Z2194,Z7061,Z2194,Z2194⟩,Z3385⟩,⟨⟨Z705,(R (R (R Z4847 u12 12) u76 76) u100 100),Z705,Z705⟩,⟨(R u127 Z1595 127),Z5468,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7269 u111 111),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3620⟩,⟨⟨Z924,Z4980,Z924,Z924⟩,⟨(R Z1813 u100 100),(R Z5666 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7516,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),Z5027,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1895,Z5723,Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z7578,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z298,Z4318,Z298,Z298⟩,⟨(R u120 Z1212 120),(R Z5210 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z6925,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7753,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1405,(R (R Z5359 u90 90) u100 100),Z1405,Z1405⟩,⟨(R Z2240 u111 111),(R Z7104 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3456⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),(R Z4904 u84 84),(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨(R u1 Z1663 1),Z5547,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7333,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3990 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5073 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7606,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4524,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5247 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6967,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7805 u111 111),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R (R Z4803 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5404 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7153,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u1 Z827 1),Z4928,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1713,Z5604,Z1713,Z1713⟩,⟨(R Z2638 u52 52),Z7436,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z5117 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1966,Z6422,Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z7660,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,Z5298,Z1363,Z1363⟩,⟨Z2164,Z7037,Z2164,Z2164⟩,Z3353⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4828 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1580,(R Z5444 u100 100),Z1580,Z1580⟩,⟨(R u126 Z2391 126),Z7217,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨Z884,Z4953,Z884,Z884⟩,⟨(R Z1764 u100 100),Z5641,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2659,Z7491,Z2659,Z2659⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4174 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5170 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6891,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7712,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1385,(R Z5331 u90 90),Z1385,Z1385⟩,⟨Z2204,Z7075,Z2204,Z2204⟩,Z3412⟩,⟨⟨(R u7 Z714 7),(R (R Z4857 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨Z2507,(R Z7275 u111 111),Z2507,Z2507⟩,Z3641⟩,⟨⟨(R Z940 u3 3),Z4989,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1817,(R Z5672 u100 100),Z1817,Z1817⟩,⟨Z2758,Z7526,Z2758,Z2758⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3895 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,Z5045,Z1046,Z1046⟩,⟨Z1903,Z5745,Z1903,Z1903⟩,⟨(R (R Z2846 u56 56) u63 63),Z7584,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4362,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),Z5216,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6942,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3071,Z7759,Z3071,Z3071⟩⟩,⟨⟨Z545,(R (R (R Z4788 u12 12) u76 76) u90 90),Z545,Z545⟩,⟨Z1427,(R Z5369 u90 90),Z1427,Z1427⟩,⟨Z2245,Z7123,Z2245,Z2245⟩,Z3471⟩,⟨⟨(R u112 Z788 112),(R (R Z4909 u84 84) u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1675 1),(R Z5587 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7356,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5078 u84 84) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5864,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7612,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4548,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5252 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩,⟨⟨Z646,(R (R Z4808 u12 12) u76 76),Z646,Z646⟩,⟨Z1490,(R Z5413 u90 90),Z1490,Z1490⟩,⟨(R (R Z2342 u111 111) u125 125),Z7158,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3531⟩,⟨⟨(R u65 Z847 65),(R Z4938 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z5611,Z1726,Z1726⟩,⟨(R u116 Z2644 116),Z7448,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,Z6614,Z1972,Z1972⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7692,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z5314 u90 90),Z1368,Z1368⟩,⟨Z2177,Z7042,Z2177,Z2177⟩,Z3372⟩,⟨⟨Z689,(R (R Z4834 u12 12) u76 76),Z689,Z689⟩,⟨Z1585,(R Z5449 u100 100),Z1585,Z1585⟩,⟨(R (R Z2424 u48 48) u63 63),Z7250,(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,Z3589⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4957,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1771,(R Z5654 u100 100),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7497,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3789⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4211,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u71 Z1171 71),(R Z5194 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6895,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,(R Z5343 u90 90),Z1389,Z1389⟩,⟨Z2213,Z7084,Z2213,Z2213⟩,Z3422⟩,⟨⟨(R u7 Z722 7),(R (R Z4863 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1623,(R Z5509 u100 100),Z1623,Z1623⟩,⟨(R u57 Z2521 57),(R Z7284 u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩,⟨⟨Z958,(R Z4996 u100 100),Z958,Z958⟩,⟨Z1823,(R Z5681 u100 100),Z1823,Z1823⟩,⟨(R Z2767 u125 125),Z7539,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨(R u4 Z1836 4),(R Z5694 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u126 Z2803 126),Z7547,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z289,(R Z4262 u90 90),Z289,Z289⟩,⟨Z1183,(R Z5199 u90 90),Z1183,Z1183⟩,⟨(R u71 Z2022 71),Z6901,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z7743,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R (R (R Z4766 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨Z1394,(R Z5350 u90 90),Z1394,Z1394⟩,⟨Z2225,(R Z7092 u111 111),Z2225,Z2225⟩,Z3430⟩,⟨⟨(R u71 Z739 71),(R (R Z4871 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z5523 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z7303,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3976 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,(R (R Z5061 u84 84) u100 100),Z1058,Z1058⟩,⟨Z1920,Z5775,Z1920,Z1920⟩,⟨(R u120 Z2852 120),Z7591,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4432,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z5237,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6952,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),Z7777,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,(R (R (R Z4794 u12 12) u76 76) u90 90),Z615,Z615⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5377 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2269 112),Z7138,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3500⟩,⟨⟨(R u112 Z804 112),(R Z4919 u84 84),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1695 65),(R Z5593 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z7405,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4014 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R (R Z5090 u84 84) u100 100),Z1109,Z1109⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨(R u120 Z2914 120),Z7623,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4642,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨Z2136,Z6997,Z2136,Z2136⟩,⟨Z3323,(R Z7824 u111 111),Z3323,Z3323⟩⟩,⟨⟨Z652,(R (R Z4816 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1499 u125 125),Z5433,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7173,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3550⟩,⟨⟨(R u65 Z856 65),(R Z4943 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5620,Z1756,Z1756⟩,⟨(R u116 Z2649 116),(R Z7465 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5146 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7700,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4746 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨Z2187,Z7055,Z2187,Z2187⟩,Z3380⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨(R u112 Z2495 112),Z7266,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3610⟩,⟨⟨Z917,(R Z4967 u100 100),Z917,Z917⟩,⟨(R Z1790 u3 3),(R Z5661 u100 100),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2738,Z7508,Z2738,Z2738⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z5013,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1883,(R Z5703 u100 100),Z1883,Z1883⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7567,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z295,(R Z4299 u90 90),Z295,Z295⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5206 u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R (R Z2052 u8 8) u48 48),Z6920,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u121 Z3048 121),Z7749,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4774 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1399,(R (R Z5355 u90 90) u100 100),Z1399,Z1399⟩,⟨(R Z2237 u111 111),Z7100,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3446⟩,⟨⟨Z758,(R (R Z4881 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1657 u128 128),(R Z5528 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2551 121),Z7322,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3984 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R Z5068 u84 84),Z1074,Z1074⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7596,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4492 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5242,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3255 127),(R Z7800 u111 111),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z628,(R (R Z4800 u12 12) u76 76),Z628,Z628⟩,⟨Z1461,(R Z5386 u90 90),Z1461,Z1461⟩,⟨(R (R Z2292 u76 76) u100 100),Z7148,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3506⟩,⟨⟨(R u1 Z817 1),(R Z4925 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z7419,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4032 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z5103 u84 84) u100 100),Z1121,Z1121⟩,⟨Z1962,Z6322,Z1962,Z1962⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7639,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z386 u68 68),Z4716,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1359,Z5281,Z1359,Z1359⟩,⟨(R (R Z2159 u46 46) u58 58),Z7016,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,(R Z7834 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R Z4824 u12 12) u76 76),Z663,Z663⟩,⟨Z1574,Z5439,Z1574,Z1574⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7195,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3568⟩,⟨⟨Z877,(R Z4948 u90 90),Z877,Z877⟩,⟨(R Z1761 u100 100),Z5630,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,Z7474,Z2656,Z2656⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6888,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7707,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z446,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z446,Z446⟩,⟨Z1379,(R Z5327 u90 90),Z1379,Z1379⟩,⟨Z2196,Z7064,Z2196,Z2196⟩,Z3386⟩,⟨⟨(R u7 Z707 7),(R (R Z4849 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),Z5469,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z7272,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3627⟩,⟨⟨Z926,Z4982,Z926,Z926⟩,⟨(R Z1814 u100 100),(R Z5667 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7518,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5031,Z1023,Z1023⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z7579,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4328,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),Z5212,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u112 Z2058 112),Z6928,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z3058 121),Z7754,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1407,(R (R Z5361 u90 90) u100 100),Z1407,Z1407⟩,⟨(R Z2241 u111 111),Z7112,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3458⟩,⟨⟨(R (R Z782 u8 8) u48 48),(R (R Z4905 u84 84) u90 90),(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7337,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3992 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5074 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨(R u127 Z2862 127),Z7607,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u90 90),(R Z5248 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),Z6972,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7808,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z635,(R (R Z4804 u12 12) u76 76),Z635,Z635⟩,⟨Z1484,(R Z5406 u90 90),Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z7154,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u65 Z840 65),Z4933,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,Z5606,Z1714,Z1714⟩,⟨(R u116 Z2640 116),Z7437,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),(R Z5121 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1968,Z6506,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z7668,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4736 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,Z5301,Z1364,Z1364⟩,⟨Z2171,Z7038,Z2171,Z2171⟩,Z3355⟩,⟨⟨Z679,(R (R Z4829 u12 12) u76 76),Z679,Z679⟩,⟨Z1581,(R Z5445 u100 100),Z1581,Z1581⟩,⟨(R u126 Z2393 126),Z7220,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨Z887,(R Z4954 u100 100),Z887,Z887⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨Z2665,Z7493,Z2665,Z2665⟩,Z3784⟩⟩,⟨⟨⟨Z247,(R Z4176 u84 84),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6892,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7713,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1386,(R (R Z5340 u90 90) u100 100),Z1386,Z1386⟩,⟨Z2206,Z7078,Z2206,Z2206⟩,Z3413⟩,⟨⟨(R u7 Z716 7),(R (R Z4859 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1611,Z5495,Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z7278,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R Z942 u3 3),(R Z4992 u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1819,(R Z5675 u100 100),Z1819,Z1819⟩,⟨Z2761,Z7527,Z2761,Z2761⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z5047,Z1049,Z1049⟩,⟨Z1905,Z5748,Z1905,Z1905⟩,⟨(R Z2848 u56 56),Z7587,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4376 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z5220,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u112 Z2071 112),Z6946,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7760 u111 111),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z599,(R (R (R Z4789 u12 12) u76 76) u90 90),Z599,Z599⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5371 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2250,Z7129,Z2250,Z2250⟩,Z3472⟩,⟨⟨(R u112 Z794 112),(R Z4910 u84 84),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1680,(R Z5588 u100 100),Z1680,Z1680⟩,⟨(R u116 Z2589 116),(R Z7359 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4006 u12 12) u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5079 u84 84) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R u120 Z2907 120),Z7613,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4582,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5253 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7819,Z3318,Z3318⟩⟩,⟨⟨Z647,(R (R Z4809 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5419 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7160 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3534⟩,⟨⟨(R u65 Z849 65),(R Z4939 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5612,Z1729,Z1729⟩,⟨(R u116 Z2645 116),Z7449,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u3 3) 4) u8 8) u12 12),(R Z4123 u84 84),(R (R (R u4 (R Z162 u3 3) 4) u8 8) u12 12),(R (R (R u4 (R Z162 u3 3) 4) u8 8) u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5129 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6634,Z1973,Z1973⟩,⟨(R u121 Z2949 121),Z7693,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4741 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R (R Z5315 u90 90) u100 100),Z1369,Z1369⟩,⟨Z2180,Z7045,Z2180,Z2180⟩,Z3373⟩,⟨⟨Z693,(R (R Z4836 u12 12) u76 76),Z693,Z693⟩,⟨(R u127 Z1586 127),(R Z5450 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7253,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3593⟩,⟨⟨(R Z913 u84 84),Z4961,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,(R Z5655 u100 100),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7502,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3792⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4215,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u71 Z1172 71),(R Z5195 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6896,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7723,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1390,(R Z5344 u90 90),Z1390,Z1390⟩,⟨Z2217,Z7087,Z2217,Z2217⟩,Z3424⟩,⟨⟨(R u7 Z723 7),(R (R Z4864 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u64 Z1626 64),Z5511,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2524 57),Z7294,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3649⟩,⟨⟨(R Z964 u84 84),(R Z4997 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5682 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2769 u125 125),Z7541,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5008,Z971,Z971⟩,⟨(R Z1839 u52 52),(R Z5696 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2806 126),Z7548,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z292,(R Z4264 u90 90),Z292,Z292⟩,⟨Z1187,(R Z5202 u90 90),Z1187,Z1187⟩,⟨(R Z2024 u111 111),Z6910,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7744,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1395,(R (R Z5352 u90 90) u100 100),Z1395,Z1395⟩,⟨Z2230,Z7096,Z2230,Z2230⟩,Z3441⟩,⟨⟨(R u71 Z742 71),(R (R Z4872 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5524 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z7308,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R Z5062 u84 84),Z1070,Z1070⟩,⟨Z1921,Z5777,Z1921,Z1921⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7592,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),Z5238,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z6953,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7797,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,(R (R (R Z4795 u12 12) u76 76) u90 90),Z620,Z620⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5378 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2271,Z7145,Z2271,Z2271⟩,Z3501⟩,⟨⟨(R Z805 u76 76),(R Z4921 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5594 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z7413,Z2611,Z2611⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4016 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,(R Z5092 u84 84),Z1112,Z1112⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7624 u111 111),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4644,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1352,Z5272,Z1352,Z1352⟩,⟨Z2140,Z7000,Z2140,Z2140⟩,⟨Z3326,Z7826,Z3326,Z3326⟩⟩,⟨⟨Z653,(R (R Z4817 u12 12) u76 76),Z653,Z653⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z7174,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨Z864,(R Z4944 u90 90),Z864,Z864⟩,⟨Z1758,Z5623,Z1758,Z1758⟩,⟨Z2651,Z7468,Z2651,Z2651⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4148 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5149 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6885,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7702 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4747 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5322 u90 90),Z1376,Z1376⟩,⟨Z2188,Z7058,Z2188,Z2188⟩,Z3382⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1592 127),Z5464,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u112 Z2498 112),Z7267,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3611⟩,⟨⟨Z921,Z4971,Z921,Z921⟩,⟨(R Z1791 u3 3),(R Z5663 u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7512,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z5016,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7568,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z296,(R Z4306 u90 90),Z296,Z296⟩,⟨(R (R Z1207 u8 8) u56 56),Z5208,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6922,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7750,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z531,(R (R Z4775 u12 12) u76 76),Z531,Z531⟩,⟨Z1401,(R (R Z5357 u90 90) u100 100),Z1401,Z1401⟩,⟨(R Z2238 u111 111),Z7102,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3449⟩,⟨⟨Z761,(R (R Z4896 u12 12) u76 76),Z761,Z761⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5530 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2556,Z7325,Z2556,Z2556⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R Z5069 u84 84),Z1075,Z1075⟩,⟨Z1925,Z5794,Z1925,Z1925⟩,⟨(R u120 Z2858 120),Z7598,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4500 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5243,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z6961,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7802,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,(R (R (R Z4801 u12 12) u76 76) u100 100),Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5388 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R Z7149 u111 111),Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z7427,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4042 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R (R Z5115 u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1963,Z6374,Z1963,Z1963⟩,⟨(R (R u120 Z2928 120) u128 128),Z7646,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z387,(R (R (R Z4733 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨Z1361,Z5283,Z1361,Z1361⟩,⟨(R (R Z2161 u46 46) u58 58),Z7017,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R Z7837 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4826 u12 12) u76 76) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z5441,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7207,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3569⟩,⟨⟨Z879,(R Z4950 u90 90),Z879,Z879⟩,⟨(R Z1762 u100 100),Z5638,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,(R Z7480 u111 111),Z2657,Z2657⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4167 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5157 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6889,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z450,(R (R (R Z4753 u12 12) u76 76) u84 84),Z450,Z450⟩,⟨Z1381,(R (R Z5328 u90 90) u100 100),Z1381,Z1381⟩,⟨Z2198,(R Z7065 u111 111),Z2198,Z2198⟩,Z3388⟩,⟨⟨(R u7 Z710 7),(R (R Z4850 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),Z5471,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7273,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3633⟩,⟨⟨Z935,Z4985,Z935,Z935⟩,⟨(R Z1815 u100 100),(R Z5668 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2748,Z7523,Z2748,Z2748⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3875,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1032,Z5034,Z1032,Z1032⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨Z2825,Z7581,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),Z4340,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,Z5213,Z1222,Z1222⟩,⟨(R u120 Z2059 120),Z6938,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3059 121),Z7755,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1409,(R Z5364 u90 90),Z1409,Z1409⟩,⟨Z2242,Z7118,Z2242,Z2242⟩,Z3469⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R Z4906 u84 84),(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨(R u1 Z1672 1),Z5575,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7354,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3689⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u12 12) u76 76),Z35,Z35⟩,⟨Z1082,(R (R Z5075 u84 84) u90 90),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z5855,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z7608,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4539,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1302,(R Z5249 u100 100),Z1302,Z1302⟩,⟨(R u121 Z2119 121),Z6975,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7809 u111 111),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z641,(R (R Z4805 u12 12) u76 76),Z641,Z641⟩,⟨Z1485,(R Z5408 u90 90),Z1485,Z1485⟩,⟨Z2330,(R Z7155 u111 111),Z2330,Z2330⟩,Z3525⟩,⟨⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R u116 Z2642 116),Z7445,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5123 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,Z6542,Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z7689,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4737 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1365,Z5308,Z1365,Z1365⟩,⟨Z2173,Z7039,Z2173,Z2173⟩,Z3357⟩,⟨⟨Z680,(R (R Z4832 u12 12) u76 76),Z680,Z680⟩,⟨Z1582,(R Z5446 u100 100),Z1582,Z1582⟩,⟨(R u126 Z2394 126),Z7241,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3577⟩,⟨⟨Z897,Z4955,Z897,Z897⟩,⟨Z1768,Z5648,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7494,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3786⟩⟩,⟨⟨⟨Z267,(R Z4182 u84 84),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5188 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7714,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R (R (R Z4757 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨Z1387,(R Z5341 u90 90),Z1387,Z1387⟩,⟨Z2207,(R Z7079 u111 111),Z2207,Z2207⟩,Z3415⟩,⟨⟨(R u7 Z719 7),(R (R Z4860 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1612,Z5497,Z1612,Z1612⟩,⟨(R u57 Z2512 57),(R Z7280 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩,⟨⟨(R Z943 u3 3),(R Z4993 u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1820,(R Z5676 u100 100),Z1820,Z1820⟩,⟨Z2764,Z7532,Z2764,Z2764⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z5052,Z1051,Z1051⟩,⟨Z1908,Z5759,Z1908,Z1908⟩,⟨(R (R Z2849 u56 56) u63 63),Z7588,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z5223 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2072 120),Z6947,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u116 Z3106 116),(R Z7767 u111 111),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z602,(R (R (R Z4790 u12 12) u76 76) u90 90),Z602,Z602⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5373 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2256,Z7130,Z2256,Z2256⟩,Z3475⟩,⟨⟨Z798,(R Z4911 u84 84),Z798,Z798⟩,⟨(R u65 Z1689 65),(R Z5589 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z7370,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4008 u12 12) u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,(R (R Z5083 u84 84) u90 90),Z1103,Z1103⟩,⟨Z1953,Z6074,Z1953,Z1953⟩,⟨(R u120 Z2908 120),Z7614,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4584,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5254 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6985,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7820 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z649,(R (R Z4811 u12 12) u76 76),Z649,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),Z5421,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7163,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3545⟩,⟨⟨(R u65 Z851 65),(R (R Z4940 u90 90) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5613,Z1735,Z1735⟩,⟨(R u116 Z2646 116),Z7454,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u3 3) 4) u8 8) u12 12),(R (R Z4127 u84 84) u90 90),(R (R (R u4 (R Z163 u3 3) 4) u8 8) u12 12),(R (R (R u4 (R Z163 u3 3) 4) u8 8) u12 12)⟩,⟨(R u7 Z1137 7),(R (R Z5130 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,Z6638,Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z7696,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4742 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5316 u90 90),Z1370,Z1370⟩,⟨Z2183,Z7046,Z2183,Z2183⟩,Z3375⟩,⟨⟨Z696,(R (R (R Z4838 u12 12) u76 76) u100 100),Z696,Z696⟩,⟨(R u127 Z1588 127),(R Z5452 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7254 u111 111),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3594⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4962,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1787 u3 3),(R Z5657 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7504,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3801⟩⟩,⟨⟨⟨Z285,Z4231,Z285,Z285⟩,⟨(R u71 Z1174 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6897,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7724 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1391,(R Z5346 u90 90),Z1391,Z1391⟩,⟨Z2219,Z7088,Z2219,Z2219⟩,Z3425⟩,⟨⟨(R u7 Z725 7),(R (R Z4866 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5517,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7297,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R Z966 u84 84),(R Z4998 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1827 4),(R Z5683 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2770 u125 125),(R Z7543 u111 111),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z5010,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5698 u100 100),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z7557,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z293,(R Z4279 u90 90),Z293,Z293⟩,⟨Z1193,(R Z5203 u90 90),Z1193,Z1193⟩,⟨Z2030,Z6918,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z7745 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4771 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1396,(R (R Z5353 u90 90) u100 100),Z1396,Z1396⟩,⟨Z2235,Z7097,Z2235,Z2235⟩,Z3443⟩,⟨⟨(R u71 Z745 71),(R (R Z4874 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5526 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z7313,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R Z5063 u84 84),Z1072,Z1072⟩,⟨Z1922,Z5779,Z1922,Z1922⟩,⟨(R u120 Z2854 120),Z7593,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4476 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z6954,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3207 126),Z7798,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R (R (R Z4797 u12 12) u76 76) u90 90),Z621,Z621⟩,⟨Z1447,(R Z5380 u90 90),Z1447,Z1447⟩,⟨(R u112 Z2274 112),Z7146,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3503⟩,⟨⟨Z811,Z4922,Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5596 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7415,Z2613,Z2613⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4020 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5097 u84 84),Z1114,Z1114⟩,⟨Z1960,Z6218,Z1960,Z1960⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7633,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4678,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨Z2151,Z7002,Z2151,Z2151⟩,⟨Z3328,(R Z7827 u111 111),Z3328,Z3328⟩⟩,⟨⟨Z654,(R (R Z4820 u12 12) u76 76),Z654,Z654⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z7175,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨Z866,(R Z4946 u90 90),Z866,Z866⟩,⟨(R Z1759 u100 100),Z5626,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2652,Z7469,Z2652,Z2652⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5152 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6886,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7705,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R (R Z4749 u12 12) u76 76),Z436,Z436⟩,⟨Z1377,(R Z5323 u90 90),Z1377,Z1377⟩,⟨Z2189,Z7060,Z2189,Z2189⟩,Z3384⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1594 127),Z5465,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z7268,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,Z3613⟩,⟨⟨Z922,(R Z4979 u100 100),Z922,Z922⟩,⟨Z1805,(R Z5664 u100 100),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z7515,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z5021,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z7570,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z297,(R Z4308 u90 90),Z297,Z297⟩,⟨Z1210,Z5209,Z1210,Z1210⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),Z6924,(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7751 u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z535,(R (R Z4778 u12 12) u76 76),Z535,Z535⟩,⟨Z1403,(R (R Z5358 u90 90) u100 100),Z1403,Z1403⟩,⟨Z2239,Z7103,Z2239,Z2239⟩,Z3454⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z4899 u12 12) u76 76),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨Z2560,Z7328,Z2560,Z2560⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5071 u84 84),Z1076,Z1076⟩,⟨Z1928,Z5812,Z1928,Z1928⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7605,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4506 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5245,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6964,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7803,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4802 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5395 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z7152,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u1 Z825 1),Z4927,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z7428,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),(R Z5116 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1965,Z6410,Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z7651,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4734 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1362,Z5290,Z1362,Z1362⟩,⟨(R (R Z2162 u46 46) u58 58),Z7018,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,Z7839,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4827 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),(R Z5443 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7208,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3570⟩,⟨⟨Z882,Z4952,Z882,Z882⟩,⟨Z1763,Z5639,Z1763,Z1763⟩,⟨Z2658,Z7490,Z2658,Z2658⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5168 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7709 u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z459,(R (R (R Z4754 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨Z1384,(R Z5330 u90 90),Z1384,Z1384⟩,⟨Z2200,Z7074,Z2200,Z2200⟩,Z3390⟩,⟨⟨(R u7 Z713 7),(R (R Z4854 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z5479,Z1600,Z1600⟩,⟨(R (R u112 Z2506 112) u128 128),Z7274,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3635⟩,⟨⟨(R Z938 u3 3),Z4987,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1816 u100 100),(R Z5670 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2757,Z7524,Z2757,Z2757⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z5043,Z1044,Z1044⟩,⟨Z1900,Z5741,Z1900,Z1900⟩,⟨Z2838,Z7582,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z310 7),Z4356,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1223 120),Z5214,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6939,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z3060 121),Z7758,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1412,(R Z5368 u90 90),Z1412,Z1412⟩,⟨Z2244,Z7121,Z2244,Z2244⟩,Z3470⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),(R Z4908 u84 84),(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨(R u1 Z1674 1),Z5582,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7355,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3998 u12 12) u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5858,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z7609 u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4540,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5250 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7812 u111 111),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z644,(R (R Z4807 u12 12) u76 76),Z644,Z644⟩,⟨Z1487,(R Z5410 u90 90),Z1487,Z1487⟩,⟨Z2339,Z7157,Z2339,Z2339⟩,Z3527⟩,⟨⟨(R u65 Z845 65),(R Z4937 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5609,Z1724,Z1724⟩,⟨(R u116 Z2643 116),Z7446,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5125 u84 84),Z1129,Z1129⟩,⟨Z1971,Z6602,Z1971,Z1971⟩,⟨(R u57 Z2947 57),Z7691,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4738 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1366,(R Z5313 u90 90),Z1366,Z1366⟩,⟨Z2175,Z7040,Z2175,Z2175⟩,Z3359⟩,⟨⟨Z683,(R (R Z4833 u12 12) u76 76),Z683,Z683⟩,⟨(R u127 Z1583 127),(R Z5448 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2423 u48 48),Z7249,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3579⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4956,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1770,(R Z5653 u100 100),Z1770,Z1770⟩,⟨(R u116 Z2694 116),Z7495,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3787⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4191 u90 90),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1169 71),(R Z5193 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6894,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7715 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1388,(R Z5342 u90 90),Z1388,Z1388⟩,⟨Z2210,Z7082,Z2210,Z2210⟩,Z3417⟩,⟨⟨(R u7 Z720 7),(R (R Z4862 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5504,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z7283,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨Z956,(R Z4994 u100 100),Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z5678 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2766 u125 125),Z7533,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,(R Z5059 u84 84),Z1053,Z1053⟩,⟨Z1911,Z5764,Z1911,Z1911⟩,⟨(R (R Z2850 u56 56) u63 63),Z7589,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z4416,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨Z1235,(R Z5235 u100 100),Z1235,Z1235⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6948,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u116 Z3117 116),Z7769,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z605,(R (R (R Z4791 u12 12) u76 76) u90 90),Z605,Z605⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5374 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7132,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3489⟩,⟨⟨(R u112 Z799 112),(R Z4912 u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1692 65),(R Z5590 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z7378,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4010 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5084 u84 84) u90 90),Z1105,Z1105⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7615 u111 111),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4614,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R Z5256 u100 100),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7822,Z3321,Z3321⟩⟩,⟨⟨Z650,(R (R Z4813 u12 12) u76 76),Z650,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5431 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z7164 u111 111),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3546⟩,⟨⟨(R u65 Z853 65),(R Z4941 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5615,Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z7461,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3754⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u8 8),(R Z4131 u84 84),(R (R u4 (R Z164 u3 3) 4) u8 8),(R (R u4 (R Z164 u3 3) 4) u8 8)⟩,⟨(R u7 Z1139 7),(R (R Z5134 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R Z6642 u111 111),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z7697,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4743 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5317 u90 90),Z1372,Z1372⟩,⟨Z2185,Z7048,Z2185,Z2185⟩,Z3376⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1589 127),Z5454,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u112 Z2491 112),Z7256,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3596⟩,⟨⟨(R Z915 u90 90),Z4964,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1788 u3 3),(R Z5658 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2719,Z7505,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨Z287,Z4246,Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5197 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z6898 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z7737,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R Z5347 u90 90),Z1392,Z1392⟩,⟨Z2223,Z7089,Z2223,Z2223⟩,Z3427⟩,⟨⟨(R u71 Z733 71),(R (R Z4868 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R Z5521 u100 100),Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z7299,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3653⟩,⟨⟨(R Z967 u84 84),(R Z5000 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u4 Z1831 4),(R Z5685 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2771 u125 125),Z7545,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30051 ok30051)
