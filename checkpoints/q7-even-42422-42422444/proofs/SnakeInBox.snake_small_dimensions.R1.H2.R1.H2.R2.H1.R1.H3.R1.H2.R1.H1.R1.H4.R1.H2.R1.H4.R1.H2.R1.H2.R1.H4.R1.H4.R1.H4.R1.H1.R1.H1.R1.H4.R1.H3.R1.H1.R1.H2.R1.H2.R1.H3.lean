import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 1103473177566429196) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712016101) (lf 828750301493461000) (lf 16712016101) (lf 16712016101))) (node (node (lf 13758505101) (lf 1116987275789402136) (lf 13758505101) (lf 13758505101)) (node (lf 15637815461) (lf 119861129461846) (lf 15637815461) (lf 15637815461)) (node (lf 132506252353741) (lf 1103503964563554326) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 10182981044251920580612) (lf 8855464059666025971736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686383) (lf 8486511196778003169364) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275530) (lf 134701180977188) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640414) (lf 828759099599880230) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 828750302635278484) (lf 963870387895713846) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819284126) (lf 1035951068054077536) (lf 12819284126) (lf 12819284126)) (node (lf 9445746397716005126304) (lf 138002669437008) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309861) (lf 7674755369545411149892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 160535408844834) (lf 8265096208204882935862) (lf 160535408844834) (lf 160535408844834)) (node (lf 42336231399437) (lf 1130485979774369812) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1044909887320686600) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 7822239225953552613400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994736874783047434250) (lf 15033417824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134467) (lf 1103489671180615706) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 8560145016600784257046) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 119858848432218) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 9150666041026793046100) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305045) (lf 1130514568285077542) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 8560145027595900534826) (lf 3449251) (lf 3449251))) (node (node (lf 10403094669) (lf 16107602032) (lf 10403094669) (lf 10403094669)) (node (lf 1663171) (lf 9150666050922397696102) (lf 1663171) (lf 1663171)) (node (lf 1603338648727339076) (lf 1103509464806129726) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 8486511180285328752694) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 1103492969312894996) (lf 5436465227) (lf 5436465227)) (node (lf 131957436235982) (lf 8559955859918876213260) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288604689) (lf 7896125281440327368728) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 7896161338824648720460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098995421161226388) (lf 1103478676466827296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 7674593220167616217120) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 15436447846) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 8855464093750886432854) (lf 135802505339063) (lf 135802505339063)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 1071961177267748926) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 116560313008212) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 1130491476527284232) (lf 14295802051) (lf 14295802051)) (node (lf 135805726957799) (lf 1130531063375659082) (lf 135805726957799) (lf 135805726957799)) (lf 3342667))) (node (node (node (lf 1188963496369373188) (lf 14630469639) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503581351) (lf 117661435084876) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 1103473178237517846) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 7674593213570546450452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812111379) (lf 8412679151501408124952) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1035940072937799756) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1103509462792863776) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 8781587015776552484896) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48930482233353) (lf 119858311020634) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639129) (lf 9150593986731289870426) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 1130514568956166192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 1044957171689521246) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 1026943872423198816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1892559) (lf 1130514566271811592) (lf 1892559) (lf 1892559)) (node (lf 1621357445551800420) (lf 1130534363252768862) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342681)))) (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 125356540198966) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974505) (lf 8560009900915381501960) (lf 1974505) (lf 1974505))) (node (node (lf 918828891648401540) (lf 918833290231250968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589961) (lf 14362165334) (lf 12416589961) (lf 12416589961)) (node (lf 16174948497) (lf 1103512760656707606) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 8560009908611962896406) (lf 2056437) (lf 2056437))) (node (node (lf 14295408787) (lf 8855473066865280729112) (lf 14295408787) (lf 14295408787)) (node (lf 16174686353) (lf 1008922873220038740) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 1130531060825522212) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 936849888703545382) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 1035927981933772854) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 1117015861346893920) (lf 516145) (lf 516145)) (node (lf 7181475939) (lf 134705745166440) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 1071964470836396100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8855392018564662329398) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 1103472078591655956) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 5903624713299868942348) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 819738702179123224) (lf 1433759) (lf 1433759)) (node (lf 95669055742114) (lf 136354743648356) (lf 95669055742114) (lf 95669055742114)) (node (lf 8043744303020015894674) (lf 134700509888538) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 1071939182068957206) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 136351522848888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296204436) (lf 8412697199984778100822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810645) (lf 137999850078246) (lf 1810645) (lf 1810645)) (node (lf 3178761) (lf 855780692129726512) (lf 3178761) (lf 3178761))) (node (node (lf 14832377997) (lf 963882482523619404) (lf 14832377997) (lf 14832377997)) (node (lf 15235375299) (lf 131949851967594) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1130514570298343492) (lf 125909316706469) (lf 125909316706469)) (lf 3277119))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1026920777712959542) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 134700107235348) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 855760900920426508) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715085) (lf 8855355973274968883224) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 8486466156383682871372) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 1103486373048336416) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 855785095008075808) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870386419859607) (lf 1409150) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015642841255) (lf 9150621006130030886998) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195735) (lf 1103503965905731626) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293455) (lf 1044942878038360132) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 981902378591273046) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 1130494775062216712) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 1130525566220091472) (lf 15638257831) (lf 15638257831)) (lf 3244369))) (node (node (node (lf 10268844169) (lf 119855223881735) (lf 10268844169) (lf 10268844169)) (node (lf 11879637157) (lf 13691076684) (lf 11879637157) (lf 11879637157)) (node (lf 12396716465226540220432) (lf 1103478675795738646) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507057660081) (lf 101165002588180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 9150548914451132366872) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 1080976069211586636) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 1103473179177041956) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056411) (lf 8560289137286418513952) (lf 2056411) (lf 2056411))) (node (node (lf 88520954929301) (lf 1035953270164340836) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 8855473103149164445786) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457315920) (lf 138000521166896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 8191237178713918963774) (lf 3244315) (lf 3244315))) (node (node (lf 2214797329) (lf 123157382938720) (lf 2214797329) (lf 2214797329)) (node (lf 1712325) (lf 137997836812296) (lf 1712325) (lf 1712325)) (node (lf 132506789404901) (lf 5534689829625983565832) (lf 132506789404901) (lf 132506789404901)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 1130514566540247052) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 1008905282778824728) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 126458467762266) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 1103473178505953306) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 855785094336987158) (lf 2056439) (lf 2056439))) (node (node (lf 14295441557) (lf 83571340296216) (lf 14295441557) (lf 14295441557)) (node (lf 3691405331) (lf 1026937271729553492) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675210) (lf 1130496976098770982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 1270064574753816586) (lf 13691682892) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 175926021586976) (lf 1080989262411546724) (lf 175926021586976) (lf 175926021586976)) (node (lf 15369789635) (lf 1103489673596534846) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 999913472794493008) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 8486466144289054965814) (lf 125906229436579) (lf 125906229436579)) (node (lf 130306155323533) (lf 1130496974890811412) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076833871) (lf 6493920523659648335884) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (node (lf 11678343330) (lf 136354877866086) (lf 11678343330) (lf 11678343330)) (node (lf 48933972254741) (lf 1130531060154433562) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 882806692369694746) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421443301523) (lf 100067101720630) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 981902374967394390) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 1103512761730449446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 999895880608448560) (lf 3293449) (lf 3293449))) (node (node (lf 120957017735308) (lf 1080976072835465292) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042086981) (lf 1130480481410842632) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1130525565414785092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490115))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 8855473083357955145782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966989007) (lf 1130531059751780372) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 7674521155976508391444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 8412670144302153367576) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 9150593979034708475980) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856315822102) (lf 1103492970118201376) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2039929) (lf 1044936279357980704) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 116559776137300) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 117656200757334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099679) (lf 1130534359763107882) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 1044946176573243466) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 1080981570393604182) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1130500272620437512) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 134705073340504) (lf 16040911015) (lf 16040911015)) (lf 3391829))) (node (node (node (lf 221195) (lf 11543969816) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 117661971955796) (lf 12416589991) (lf 12416589991)) (node (lf 14027448525) (lf 1103486372377247766) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014928) (lf 7674728321559367811092) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 8412724187497681911832) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 8486466160781729382484) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1130500274499485732) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105589) (lf 1071957877390688292) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349911) (lf 1117019162968784998) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 119855224012890) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 1130531061630828592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178785) (lf 936853182003937342) (lf 3178785) (lf 3178785))) (node (node (lf 15100813471) (lf 125356406194276) (lf 15100813471) (lf 15100813471)) (node (lf 1712265) (lf 1130531058946473992) (lf 1712265) (lf 1712265)) (node (lf 16175145191) (lf 7674512142180183867400) (lf 16175145191) (lf 16175145191)) (lf 3293535)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8486421108292781178934) (lf 15235113123) (lf 15235113123)) (node (lf 119860593516738) (lf 1130525561656688652) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175177957) (lf 8191210127429340741640) (lf 16175177957) (lf 16175177957))) (node (node (lf 253959) (lf 1116991673835913240) (lf 253959) (lf 253959)) (node (lf 1044936280432230536) (lf 125359358771296) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 1044936278686892054) (lf 2056419) (lf 2056419))) (node (node (lf 14295670933) (lf 100067639132214) (lf 14295670933) (lf 14295670933)) (node (lf 12282388643) (lf 1035944470984310868) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 138001058676774) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 936839987864404006) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 15033860192) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1117018060370149476) (lf 1614019) (lf 1614019)) (node (lf 1035953273856082082) (lf 134702925807678) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178801) (lf 1044957166320730200) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 963870384271835190) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132620) (lf 138001058529300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 7453151215494289850380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 131951596797976) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 1032298) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 1103473178908606496) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800679) (lf 7453223284083444187168) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171548823) (lf 14362706006) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 8855446079352376918102) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 138001058709546) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 936853188446388286) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 981901279079645268) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512599404548) (lf 1130485978969063432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13208400242012188368994) (lf 134703731114058) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3342661))) (node (node (node (lf 1122313) (lf 117659824472071) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 100064014712886) (lf 11745419427) (lf 11745419427)) (node (lf 16040714443) (lf 1103469879702585366) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138928) (lf 7674566191972782178324) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14027202705) (lf 9150539907251877609496) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1026932873683042380) (lf 4228243495) (lf 4228243495)) (node (lf 16577716439) (lf 134700912541728) (lf 16577716439) (lf 16577716439)) (node (lf 206716307046488) (lf 8191210140623480274976) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48929945346057) (lf 1008923975818674262) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 8412724223781565628506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 1130507971886301232) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 1071971072872398928) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1026940573888315482) (lf 14966579355) (lf 14966579355)) (node (lf 1695939) (lf 1130507969201946632) (lf 1695939) (lf 1695939)) (node (lf 62129454243941) (lf 138004682096728) (lf 62129454243941) (lf 62129454243941)) (lf 3408215))) (node (node (node (lf 9887797105876965343236) (lf 1008900884732313624) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637880999) (lf 14227947604) (lf 15637880999) (lf 15637880999)) (node (lf 132506252353743) (lf 1103496267982045206) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464106941382832) (lf 8191291198819703324692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 9150593950447406153752) (lf 14161240211) (lf 14161240211)) (node (lf 7583703057) (lf 963886876946251860) (lf 7583703057) (lf 7583703057)) (node (lf 12691900407449987498008) (lf 1130507971080994852) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007261) (lf 8191291207615796346916) (lf 2007261) (lf 2007261))) (node (node (lf 101715094446217) (lf 136350985601144) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 8486529217773582450784) (lf 8523341855) (lf 8523341855)) (node (lf 141302345375905) (lf 138001461477438) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326241) (lf 1044939574134636606) (lf 3326241) (lf 3326241))) (node (node (lf 15100813457) (lf 1117024661063794800) (lf 15100813457) (lf 15100813457)) (node (lf 15638077577) (lf 1130484879725854732) (lf 15638077577) (lf 15638077577)) (node (lf 1908967) (lf 7010438362724686807048) (lf 1908967) (lf 1908967)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1130494775330652172) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908965) (lf 7010483398720960593928) (lf 1908965) (lf 1908965))) (node (node (lf 112711552868493) (lf 94568201568280) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416491657) (lf 123159664394326) (lf 12416491657) (lf 12416491657)) (node (lf 132505178579089) (lf 1130525562327777302) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 7010483406417541988374) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 9150611964845915668504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 1008922871877861460) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275482) (lf 1103503965503078436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640382) (lf 855785095410728998) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 828746454143238280) (lf 981884786405228598) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819218590) (lf 1080987063388291168) (lf 12819218590) (lf 12819218590)) (node (lf 1153045214564843680) (lf 16443179096) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162407) (lf 8191291225207982391364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 1315106069256880132) (lf 8412670160794827784246) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 1130488178797658132) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1071931485487562760) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 7896026202248525037592) (lf 1302673) (lf 1302673)) (node (lf 1342130966160039946) (lf 126459138850916) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14430134419) (lf 1130511268944838682) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8781505945485701529622) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 123157383315552) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098979476296319140) (lf 1080980467258097748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305037) (lf 1103496269055787046) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 936849889374634032) (lf 3482023) (lf 3482023))) (node (node (lf 14832328845) (lf 16644472952) (lf 14832328845) (lf 14832328845)) (node (lf 1728707) (lf 1080990362862747750) (lf 1728707) (lf 1728707)) (node (lf 1603338648727339044) (lf 1130531062570352702) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 1008906379203444790) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1130514567077117972) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 8781316788803793485836) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5436088337) (lf 8265060162915189489688) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 8265096220299510841420) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 1130500274231050272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7674638256163890004000) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003801809042) (lf 1409130) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101717107859607) (lf 9150611998930776129622) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424664121374) (lf 1130517867088445482) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 909834889216999492) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1080980470881976404) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 1103472077786349576) (lf 15369543875) (lf 15369543875)) (node (lf 16040927463) (lf 1130534361910591562) (lf 16040927463) (lf 16040927463)) (lf 3457357))) (node (node (node (lf 1188963496839159814) (lf 15435874315) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503646887) (lf 119860458373196) (lf 15503646887) (lf 15503646887)) (node (lf 53331750412365) (lf 1130494776001740822) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363505) (lf 7674638249566820237332) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812127763) (lf 8486466127796380549144) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1080976068272013388) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 1130531060557086752) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284664) (lf 999887084515426336) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421454868) (lf 1117012565899018330) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711622839) (lf 9150612001129799385178) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 1103496269726875696) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490073) (lf 1071978769453793374) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1035951071677956192) (lf 1318945) (lf 1318945)) (node (lf 1892567) (lf 1103496267042521096) (lf 1892567) (lf 1892567)) (node (lf 1621361843598311524) (lf 1103512766159634536) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040041) (lf 8560027915313891016712) (lf 2040041) (lf 2040041))) (node (node (lf 139271) (lf 954862087250280472) (lf 139271) (lf 139271)) (node (lf 15637881009) (lf 131955757547606) (lf 15637881009) (lf 15637881009)) (node (lf 8855446076609906966672) (lf 1130534358420930582) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 8560027923010472411158) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 9150620972045170425880) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328720) (lf 8486529211176512684116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 1103512761596231716) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952545) (lf 101166210547750) (lf 17248952545) (lf 17248952545))) (node (node (lf 1270031589404983306) (lf 100067638591542) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 516129) (lf 1035953265735155812) (lf 516129) (lf 516129)) (node (lf 7181492323) (lf 138004280049768) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 936859779073704010) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 9150539923744552026166) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 6051198665889813790732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695903) (lf 9150404799263056248856) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 15301853284) (lf 95669055742114) (lf 95669055742114)) (node (lf 1744981) (lf 137999044771866) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 6051252716781923729434) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546404981246148614) (lf 12081004670) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8486484176279750525014) (lf 1499191) (lf 1499191)) (node (lf 1810637) (lf 1130525563401519142) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 8191210149419573297200) (lf 3211529) (lf 3211529))) (node (node (lf 14832279693) (lf 1008918478797406284) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 136347898544234) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1103496271069052996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309887))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 8855464076158700388406) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 1103503964429336596) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 5903633724897170210836) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 9150503878454858579992) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 8855401037858544992332) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856315822162) (lf 1130507970812559392) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577781943) (lf 936849888300892192) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386419851410) (lf 963886880033259604) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642841239) (lf 1035945570495938646) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 1130525563669954602) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 1071964475802632260) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1008923976355545174) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 1103475376321282056) (lf 13758931077) (lf 13758931077)) (node (lf 16040911075) (lf 1103509466014089296) (lf 16040911075) (lf 16040911075)) (lf 3293521))) (node (node (node (lf 1187977) (lf 1117015860944044043) (lf 1187977) (lf 1187977)) (node (lf 12416508069) (lf 131955086458956) (lf 12416508069) (lf 12416508069)) (node (lf 101553901350691461298487312) (lf 1130500273559961622) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419314385) (lf 7674701299961603538964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 963853891597418520) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 8043744303011894837332) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 1130494776941264932) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105595) (lf 8781695102167609573408) (lf 2105595) (lf 2105595))) (node (node (lf 84122774184073) (lf 1117018063457157220) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614280857) (lf 1035947769519194202) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401457315872) (lf 1103503966308384816) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 8781532989073698357310) (lf 3277083) (lf 3277083))) (node (node (lf 6509830169) (lf 1035953270701211748) (lf 6509830169) (lf 6509830169)) (node (lf 1908933) (lf 1103503963624030216) (lf 1908933) (lf 1908933)) (node (lf 15638257893) (lf 5903624711100845686792) (lf 15638257893) (lf 15638257893)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 12214845494) (lf 12013854883) (lf 12013854883)) (node (lf 113263389532354) (lf 1103496267310956556) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630363545429098570) (lf 936849886690279432) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 1026919681288339480) (lf 253963) (lf 253963)) (node (lf 1044936280432230564) (lf 14630600794) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5704933395) (lf 1130494776270176282) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 909828289865531414) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 9150666008041444212760) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 1035944469642133588) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675162) (lf 1103478676869480486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 855775194571587622) (lf 3219847) (lf 3219847))) (node (node (lf 10404368998033136959498) (lf 14228553812) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1597507) (lf 125352782151780) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130511271360757822) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 1044949469739286608) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 963870382929657910) (lf 12148121765) (lf 12148121765)) (node (lf 130305886822541) (lf 1103478675661520916) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833839) (lf 828743704692031500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 15436071014) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 1130534358689366042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 936849887898239002) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 1116992774689718326) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 8412724221582542372950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1130534359494672422) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 1044931877553242160) (lf 3326217) (lf 3326217))) (node (node (lf 120956615032972) (lf 1117004869854494796) (lf 120956615032972) (lf 120956615032972)) (node (lf 55530505150469) (lf 1103463281693196296) (lf 55530505150469) (lf 55530505150469)) (node (lf 9003074085041038983332) (lf 1103509465208782916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205))) (node (node (node (lf 73735) (lf 918817891967762439) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 1035927978309894198) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040730831) (lf 1103512760522489876) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 675621313871790100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 8486457120597125791768) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 8486529206778466173004) (lf 3154468903) (lf 3154468903)) (node (lf 14967038163) (lf 1130514567882424352) (lf 14967038163) (lf 14967038163)) (node (lf 1693419988264484952) (lf 1071957877122252832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48929945346069) (lf 1080980470345105492) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 9150666042126304673878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708973774) (lf 134702523875376) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 114361558040656) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 1117010367412633686) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 134702523547656) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 138003608223832) (lf 16577781927) (lf 16577781927)) (lf 3424597))) (node (node (node (lf 352267) (lf 954857689203769368) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 123159530176596) (lf 11879637129) (lf 11879637129)) (node (lf 132505178595533) (lf 1130507970141470742) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014896) (lf 8560172037099036901396) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 8486511163792654336024) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 963886875604074580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769369) (lf 134702523777060) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105581) (lf 855774095059959844) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462601) (lf 126455380951142) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 9150666044325327929434) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 1103512762401538096) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 8191291221909447508030) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954585) (lf 1080990366486626406) (lf 123705863954585) (lf 123705863954585)) (node (lf 1908873) (lf 1103512759717183496) (lf 1908873) (lf 1908873)) (node (lf 16175145191) (lf 666607517547266056) (lf 16175145191) (lf 16175145191)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 918834386655871030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1103509461450686476) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 8560145008904202862600) (lf 16175177933) (lf 16175177933))) (node (node (lf 385055) (lf 98966248079384) (lf 385055) (lf 385055)) (node (lf 1044936280432214152) (lf 126458870415456) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14295916739) (lf 134702523695130) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1071957876451164182) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 1474732) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 1080980466318524500) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 1103486373450989606) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 1044926379995103270) (lf 3285391) (lf 3285391))) (node (node (lf 119857371898002) (lf 15302295652) (lf 119857371898002) (lf 119857371898002)) (node (lf 13624713411) (lf 1080990361923174502) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 138001460691006) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 1071978764487606360) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 8486484158687564480566) (lf 15369412773) (lf 15369412773)) (node (lf 8707854107422429315212) (lf 1103486372243030036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 7674512144379207122956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731785) (lf 136349643374616) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1130494776672829472) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 8191093047033168429088) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782161559) (lf 14631141466) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 9150593984532266614870) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 1103486373719425066) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 104465953390654) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 1008922876843917396) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 1103466580228128776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798886) (lf 138002265997386) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162443))) (node (node (node (lf 9739988966106397196292) (lf 117659824472075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 9150666024534118629430) (lf 12282290339) (lf 12282290339)) (node (lf 1827023) (lf 1130491477466808342) (lf 1827023) (lf 1827023)) (node (lf 1657386792259289136) (lf 720657310145576980) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7674638256168252833928) (lf 954846692342661144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1035940071595622476) (lf 7449468967) (lf 7449468967)) (node (lf 14967038103) (lf 137999447425056) (lf 14967038103) (lf 14967038103)) (node (lf 141303956299961) (lf 909815091565248544) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143619751945) (lf 1026938374328189014) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 8486511200076538052698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 1103489672657010736) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 122058139484248) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 1035947773143072858) (lf 12819095703) (lf 12819095703)) (node (lf 1761475) (lf 1103489669972656136) (lf 1761475) (lf 1761475)) (node (lf 66527500755045) (lf 1103509466953613406) (lf 66527500755045) (lf 66527500755045)) (lf 3424599))) (node (node (node (lf 9887797105876965343236) (lf 1035922482496585752) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637733513) (lf 131955623329876) (lf 15637733513) (lf 15637733513)) (node (lf 15101206733) (lf 1130517865746268182) (lf 15101206733) (lf 15101206733)) (node (lf 9445818463007429755056) (lf 8560226080294565445652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 1008889887871205400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155862660497424) (lf 8265123246295321624660) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12691900407449987481624) (lf 1103489671851704356) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1941725) (lf 999889283538681892) (lf 1941725) (lf 1941725))) (node (node (lf 101715631349897) (lf 12215287862) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732696719070564040734) (lf 9150612004428334268512) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1153045214564942032) (lf 134703329247300) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 1071961172301512766) (lf 3178789) (lf 3178789))) (node (node (lf 123705863905425) (lf 131953475960944) (lf 123705863905425) (lf 123705863905425)) (node (lf 127557309071496) (lf 1130485979237498892) (lf 127557309071496) (lf 127557309071496)) (node (lf 16175145189) (lf 7674521149379438624776) (lf 16175145189) (lf 16175145189)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 58829174300739) (lf 1130496974353940492) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712081641) (lf 7674566185375712411656) (lf 16712081641) (lf 16712081641))) (node (node (lf 11610988677) (lf 819754098428919832) (lf 11610988677) (lf 11610988677)) (node (lf 15637880997) (lf 125358687682646) (lf 15637880997) (lf 15637880997)) (node (lf 16175079633) (lf 1103509462121775126) (lf 16175079633) (lf 16175079633)) (node (lf 1666396739890462770) (lf 7674566193072293806102) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268876947) (lf 1026904286380720152) (lf 10268876947) (lf 10268876947)) (node (lf 16174686381) (lf 8855446078252865290324) (lf 16174686381) (lf 16174686381)) (node (lf 1558295504352788506) (lf 1130525563267301412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563509310) (lf 882806693175001126) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 828750302635278472) (lf 1008906384169500726) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015575691422) (lf 9150666047623862812768) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214430625952) (lf 134705074077790) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211559) (lf 999906875724726340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106663500726404) (lf 3375473) (lf 106663500726404) (lf 106663500726404)) (node (lf 1315106069256880132) (lf 8486457137089800208438) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495239061920104516) (lf 1103469879568367636) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080994217999302828) (lf 5534689831825006821388) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 10994736874783047434250) (lf 15301689444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 936831191771381782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30238650327059) (lf 126455918198886) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296319124) (lf 1117009264277127252) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843421) (lf 1130517866820010022) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 101166881636400) (lf 3514795) (lf 3514795))) (node (node (lf 10805747853) (lf 1474686) (lf 10805747853) (lf 10805747853)) (node (lf 1859779) (lf 1117019159881777254) (lf 1859779) (lf 1859779)) (node (lf 1603336999258325028) (lf 1103512763341062206) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 9150593966940080570422) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 1103496267847827476) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317645164718) (lf 828753600296828940) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 8412634115505134338072) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 9150539935839179931724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653250196) (lf 134702523744288) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130791) (lf 8560081971703559094304) (lf 16712130791) (lf 16712130791))) (node (node (lf 963857191877664914) (lf 16107536496) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 135802102669479) (lf 1026938371241181270) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424395685918) (lf 134701583630378) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 936856486981271620) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1117009267901005908) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1130493675550572552) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 134704133767248) (lf 131407277777063) (lf 131407277777063)) (lf 3178833))) (node (node (node (lf 10268778629) (lf 868359) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 123158993305676) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 1103475377260806166) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 855785094202769428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422773267) (lf 963853890255241240) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 112158642618444) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 1103512761327796256) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521933496) (lf 1044923081460219936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330573015638421454856) (lf 119858311184474) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 136901614297241) (lf 1026940570264436826) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332689952801) (lf 1130517867491098672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 1071984267011932264) (lf 3162395) (lf 3162395))) (node (node (lf 2214846489) (lf 1080987067951743072) (lf 2214846489) (lf 2214846489)) (node (lf 15503909071) (lf 1130517864806744072) (lf 15503909071) (lf 15503909071)) (node (lf 1621361844068098150) (lf 1130534363923857512) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3440987)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 12214681654) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 138001058463756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 828753600028393480) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253969) (lf 963869286505037848) (lf 253969) (lf 253969)) (node (lf 15637815433) (lf 14362329174) (lf 15637815433) (lf 15637815433)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 828753600967917590) (lf 2007251) (lf 2007251))) (node (node (lf 10268876933) (lf 1080947480969691160) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 8855464092651374805076) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 1130534359360454692) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303889133792) (lf 999900283486847014) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10404368998033136959498) (lf 1080963978207559734) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228259873) (lf 8855473108646722584676) (lf 4228259873) (lf 4228259873)) (node (lf 6913024067) (lf 134706147819630) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 999910174259609674) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 8265105215404137693238) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871693) (lf 1130494775867523092) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574823) (lf 6124985642184786214924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 819738703521300504) (lf 1695919) (lf 1695919)) (node (lf 11678351531) (lf 15435907174) (lf 11678351531) (lf 11678351531)) (node (lf 48933972369477) (lf 1130525562596212762) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007221) (lf 738675007189975066) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279848181766) (lf 12215222326) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 8855419057754612645974) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1103509463195516966) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 8781505959779352690736) (lf 3227913) (lf 3227913))) (node (node (lf 87971266199692) (lf 1026932877306921036) (lf 87971266199692) (lf 87971266199692)) (node (lf 55530505150531) (lf 1117024657439916144) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 134703328460868) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 9150611981338590085174) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 1130525562193559572) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 828744804740546580) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 7896161310237346398232) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 9150548943038434689100) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 1103489671583268896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 101165807894560) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1008922876307046484) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1080981565830152278) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162959) (lf 1103509463463952426) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 936859785516154954) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 1026938374865059926) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1130496974085505032) (lf 15369674949) (lf 15369674949)) (node (lf 15504007335) (lf 1103512764549021776) (lf 15504007335) (lf 15504007335)) (lf 3342673))) (node (node (node (lf 1253513) (lf 98967590469656) (lf 1253513) (lf 1253513)) (node (lf 11208532105) (lf 136353133035596) (lf 11208532105) (lf 11208532105)) (node (lf 12396716473473078771728) (lf 134702523662358) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506789224625) (lf 855765298966937620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 8265123213309972791320) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 8265105231896812109908) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1130496975964553252) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 828753601907441700) (lf 2056429) (lf 2056429))) (node (node (lf 101715094462613) (lf 126455380787302) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 1080983764853407834) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401054597152) (lf 1130525564072607792) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293467) (lf 909831584239665214) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884619280) (lf 1080989266974998628) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613961) (lf 1130525561388253192) (lf 1613961) (lf 1613961)) (node (lf 15638257893) (lf 828743704423596040) (lf 15638257893) (lf 15638257893)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 119860593524939) (lf 1130517865075179532) (lf 119860593524939) (lf 119860593524939)) (node (lf 1630363545429098538) (lf 101164197281800) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 1035926880543096856) (lf 385035) (lf 385035)) (node (lf 1044931881714614408) (lf 131956025983066) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 936849887629803542) (lf 2023635) (lf 2023635))) (node (node (lf 12147925125) (lf 1080947481909264408) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 8855473099850629562452) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 8191210143922015158310) (lf 3227907) (lf 3227907))) (node (node (lf 10671579283) (lf 14362771542) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 1071971067906162768) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 8855401025763917086774) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132676) (lf 1130500273425743892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 7010429357724455305228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731789) (lf 126454038577176) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 16107044970) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 1103472079396962336) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147479) (lf 7674728324857902694426) (lf 8121147479) (lf 8121147479))) (node (node (lf 118207768879251) (lf 13691617356) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512780695877238806) (lf 8486511197877514797142) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 1130500274902138922) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 1071953475720118320) (lf 3178765) (lf 3178765))) (node (node (lf 120957017686156) (lf 112162266660940) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042021381) (lf 1130484879457419272) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 1103512763743715396) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 188423) (lf 1474571) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 1080963973644107830) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695947) (lf 1130534358286712852) (lf 1695947) (lf 1695947)) (node (lf 62129454063665) (lf 7674539170375017906196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 954846691000483864) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 8855464088253328293964) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631447) (lf 1103496268653133856) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307161192) (lf 7674701306558673305632) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768329) (lf 1117009267364134996) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 1080981566769725526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265145767599913156766) (lf 138001058758704) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326229) (lf 999913478834339920) (lf 3326229) (lf 3326229))) (node (node (lf 10671579287) (lf 117659824799830) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 138001058430984) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 134705744511064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 614411) (lf 963864888458526744) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 125358553464916) (lf 15637815463) (lf 15637815463)) (node (lf 15101206735) (lf 1103489670912180246) (lf 15101206735) (lf 15101206735)) (node (lf 8892402629997261095088) (lf 7674755343157132083220) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 1008889886529028120) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8855401042256591503444) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565912) (lf 138001058660388) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105565) (lf 8781505953182282924068) (lf 2105565) (lf 2105565))) (node (node (lf 88520954912905) (lf 11543756906) (lf 88520954912905) (lf 88520954912905)) (node (lf 8523341879) (lf 1080983765792981082) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490593) (lf 1130534360165761072) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244321) (lf 8781587032269226901566) (lf 3244321) (lf 3244321))) (node (node (lf 10805780625) (lf 1117019163505655910) (lf 10805780625) (lf 10805780625)) (node (lf 14027366537) (lf 1130534357481406472) (lf 14027366537) (lf 14027366537)) (node (lf 16712016103) (lf 5903633718300100444168) (lf 16712016103) (lf 16712016103)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9150503894947532996662) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1130534357749841932) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 8781505937789120135176) (lf 16175177901) (lf 16175177901))) (node (node (lf 647199) (lf 100065759117336) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 15033253984) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 7674701301061115166742) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 116560313548884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 1117009263874359380) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832853197) (lf 1130507971215212582) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 1044936280029069354) (lf 3293443) (lf 3293443))) (node (node (lf 10805797013) (lf 15436513382) (lf 10805797013) (lf 10805797013)) (node (lf 14161584323) (lf 1117019159479009382) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 1103503967247908926) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244337) (lf 1071984262045827160) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 981884782781349942) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898083468) (lf 1130507970007253012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058063) (lf 666609716570521612) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473609) (lf 10201579544) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 16107159664) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364932) (lf 1103475377931894816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800631) (lf 8560027928508030550048) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488019) (lf 15033794656) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 1008923972731666518) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 1130507971483648042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 999903583229689918) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 1026937275353432148) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702276) (lf 1130488177992351752) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407277777123) (lf 1130525565817438282) (lf 131407277777123) (lf 131407277777123)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 12214255623) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 1080963974583681078) (lf 15503515811) (lf 15503515811)) (node (lf 1958095) (lf 1103472078725873686) (lf 1958095) (lf 1958095)) (node (lf 132507192107185) (lf 7674584206371291693076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 8043744270026546003992) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8855473095452583051340) (lf 7449600047) (lf 7449600047)) (node (lf 16577650839) (lf 1103503965234642976) (lf 16577650839) (lf 16577650839)) (node (lf 141303956185273) (lf 8191264183819008819232) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48930482233365) (lf 117659287765078) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639157) (lf 1008926170412744794) (lf 12416639157) (lf 12416639157)) (node (lf 1004422578034032798) (lf 1130511270421233712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 127555697705048) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 1080983769416859738) (lf 14966579351) (lf 14966579351)) (node (lf 1892547) (lf 1130511267736879112) (lf 1892547) (lf 1892547)) (node (lf 66528037642343) (lf 1130531064717836382) (lf 66528037642343) (lf 66528037642343)) (lf 3490135))) (node (node (node (lf 1207006482650996746) (lf 94568201404440) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12416589989) (lf 136353669906516) (lf 12416589989) (lf 12416589989)) (node (lf 16174948557) (lf 134700241453078) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 8781587009179482718228) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 8486529178191163850776) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 9150566961834990714964) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1130514568150859812) (lf 1794139) (lf 1794139)) (node (lf 1153058959936815324) (lf 1044925280483475492) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 6789122479188201341064) (lf 918834391621926966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015575691422) (lf 1026943868799320160) (lf 105015575691422) (lf 105015575691422)) (node (lf 1013431976714698912) (lf 138002266783818) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 8560289153779092930622) (lf 3195173) (lf 3195173))) (node (node (lf 1008894837821472912) (lf 136351522472056) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 675614716802023432) (lf 16175145189) (lf 16175145189)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 123157516910646) (lf 6644097059) (lf 6644097059)) (node (lf 58829979639883) (lf 1103478675124649996) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081641) (lf 720650713075810312) (lf 16712081641) (lf 16712081641))) (node (node (lf 13758734477) (lf 12080840728) (lf 13758734477) (lf 13758734477)) (node (lf 15637717129) (lf 126458199326806) (lf 15637717129) (lf 15637717129)) (node (lf 15101206673) (lf 1130531059885998102) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 720658409657204758) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 1035911484293300248) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 9150593983432754987092) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018097) (lf 909828290939273254) (lf 17249018097) (lf 17249018097))) (node (node (lf 828750302635262088) (lf 1026920782679015478) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015575691422) (lf 1080987064327864416) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 1044942872669519940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 954863183674900534) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1130491477332590612) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 8412535036313332006936) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 131956697071716) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698569875) (lf 1130517866014703642) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 1044917583902081046) (lf 2040053) (lf 2040053))) (node (node (lf 84022336846697872777953286) (lf 131953476337776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 8265123247394833252438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 134701315194918) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 1071957878195994672) (lf 3383707) (lf 3383707))) (node (node (lf 14832378005) (lf 954875283268862028) (lf 14832378005) (lf 14832378005)) (node (lf 14161633475) (lf 1117024657037197418) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 1130534361105285182) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244351))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8486529194683838267446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 1130517865612050452) (lf 6375989323) (lf 6375989323)) (node (lf 131957436039342) (lf 936849886958714892) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 9731940489) (lf 8486421091800106762264) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 8265105227498765598796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 138001058627616) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 8781442900588476366880) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386017198226) (lf 16644407416) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 1035945569153761366) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658223678075989245982) (lf 138000118513706) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 999906881764573252) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 116560313172052) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 1103473177297993736) (lf 14295867589) (lf 14295867589)) (node (lf 16577798375) (lf 1103503968455868496) (lf 16577798375) (lf 16577798375)) (lf 3211601))) (node (node (node (lf 1122437) (lf 119853881704455) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652258) (lf 125358016593996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502292496) (lf 1130496975025029142) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507057856721) (lf 936849887495585812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570256915) (lf 8855401009271242670104) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 9150666036628746534988) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 1130534359092019232) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410180968632) (lf 1071944679627096096) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10330573015638421438472) (lf 1117015864433901664) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416622745) (lf 1035947768177016922) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 134701986283568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 882809986475393086) (lf 3195163) (lf 3195163))) (node (node (lf 53328528793625) (lf 1117015864970772576) (lf 53328528793625) (lf 53328528793625)) (node (lf 126458200178882) (lf 134699301928968) (lf 126458200178882) (lf 126458200178882)) (node (lf 1621361844068098148) (lf 5460866824533992112136) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3473755)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 131953610063926) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1130507969470382092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 8560081958509419560968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 981883685014552600) (lf 385041) (lf 385041)) (node (lf 15637880969) (lf 123159932829786) (lf 15637880969) (lf 15637880969)) (node (lf 5839167571) (lf 1130493676758532122) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 8560081966206000955414) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 1116976278525526040) (lf 12147957909) (lf 12147957909)) (node (lf 3691405347) (lf 9150611997831264501844) (lf 3691405347) (lf 3691405347)) (node (lf 120410684874907) (lf 1103475378334548006) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075))) (node (node (lf 1270064574955216906) (lf 100067638755382) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 401441) (lf 1035953267077333092) (lf 401441) (lf 401441)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 1071967769371279434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8412679167994082541622) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 1103475377126588436) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 6272559594774731063308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 113261375897744) (lf 116558433779736) (lf 113261375897744) (lf 113261375897744)) (node (lf 11544125602) (lf 131956831289446) (lf 11544125602) (lf 11544125602)) (node (lf 48933972369429) (lf 1103509462390210586) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 954863188104085558) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 9150566962934502342742) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1130531060959739942) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 936845485422542896) (lf 3260681) (lf 3260681))) (node (node (lf 120957017735316) (lf 1035940076561678412) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042021443) (lf 1103458883646619656) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003056068993060733092) (lf 1103503967650562116) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1035927976967716918) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712335) (lf 1103509461987557396) (lf 1712335) (lf 1712335)) (node (lf 62129856913489) (lf 7010438369321756573716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715081) (lf 8265096191712208519192) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1008918473831350348) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419557713788950) (lf 1130511269347491872) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1117028512710705334) (lf 999900283084193824) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619768341) (lf 1035944474071318612) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 1117010363385987158) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162911) (lf 1130531061228175402) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 111063023157322) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 1035945574119817302) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1103478674856214536) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 1130534362313244752) (lf 16577847527) (lf 16577847527)) (lf 3375445))) (node (node (node (lf 106507) (lf 819749700382408728) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 13691240524) (lf 15637733541) (lf 15637733541)) (node (lf 12396716473473078755344) (lf 138001058545686) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 141303419117745) (lf 8781505944386189901844) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 981868290106933272) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 8412679184486756958292) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 1103478676735262756) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 936849888569327652) (lf 2056413) (lf 2056413))) (node (node (lf 88520954929289) (lf 1080990365949755494) (lf 88520954929289) (lf 88520954929289)) (node (lf 1116994424628740248) (lf 1117012562409242714) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025212113) (lf 1103509463866605616) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326235) (lf 8560199081786545356862) (lf 3326235) (lf 3326235))) (node (node (lf 10805829785) (lf 1117018063994028132) (lf 10805829785) (lf 10805829785)) (node (lf 1908945) (lf 1103509461182251016) (lf 1908945) (lf 1908945)) (node (lf 136905372803303) (lf 7010429355525432049672) (lf 136905372803303) (lf 136905372803303)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8043699250522946633782) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 134699570364428) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630361895557480490) (lf 855758701897170952) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647179) (lf 1080962876816883736) (lf 647179) (lf 647179)) (node (lf 1044936279761125512) (lf 14630764634) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14430150867) (lf 1103478676064174106) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 101165136805910) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 1116976278928293912) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 9150621005030519259220) (lf 12148170899) (lf 12148170899)) (node (lf 9224362949183415074970) (lf 134702523793446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 8781505954281794551846) (lf 3252619) (lf 3252619))) (node (node (lf 14698143899) (lf 14631207002) (lf 14698143899) (lf 14698143899)) (node (lf 11880144581317376901187) (lf 1080989263351119972) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 15504007331) (lf 1130517868430622782) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 8560289163674697580624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 9150548930943806783542) (lf 15369347237) (lf 15369347237)) (node (lf 8117504253868195217548) (lf 134702523645972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332567834670) (lf 7231790286609372577804) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288473613) (lf 10201415704) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 16643981418) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 1130493677161185312) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 1044919782925336602) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985504407) (lf 14228488276) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091763) (lf 1008923971389489238) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701855) (lf 134702523826218) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 882809992917844030) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 963886880570130516) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 1103464381204840456) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616103) (lf 1130517869235929162) (lf 61029942616103) (lf 61029942616103)) (lf 3260741))) (node (node (node (lf 319495) (lf 112162266251271) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1116992771199942710) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 1130488178931875862) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138960) (lf 7010483405318030360596) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14027071633) (lf 8855392002071987912728) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 9150611993433217990732) (lf 7449468971) (lf 7449468971)) (node (lf 14430134423) (lf 1130517866417356832) (lf 14430134423) (lf 14430134423)) (node (lf 206716307161176) (lf 855771896036704288) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233367) (lf 116559776301140) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 1117010363788755030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973726) (lf 1103486374122078256) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 1044949475108126800) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1008926175378800730) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1103486371437723656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 134706147213400) (lf 1908841) (lf 1908841)) (lf 3359063))) (node (node (node (lf 1206973497100812292) (lf 981879286968041496) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416508041) (lf 126458065109076) (lf 12416508041) (lf 12416508041)) (node (lf 16174948559) (lf 1130514567211335702) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 936830092259754004) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 8855446045267516456984) (lf 12013756563) (lf 12013756563)) (node (lf 7583703087) (lf 9150548947436481200212) (lf 7583703087) (lf 7583703087)) (node (lf 12691900403601495457816) (lf 1103486373316771876) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2007277) (lf 936838888352776228) (lf 2007277) (lf 2007277))) (node (node (lf 101715631349909) (lf 1117024660526923888) (lf 101715631349909) (lf 101715631349909)) (node (lf 8523341871) (lf 1117012562812010586) (lf 8523341871) (lf 8523341871)) (node (lf 123709890896033) (lf 134702926594110) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277089) (lf 999903577189843006) (lf 3277089) (lf 3277089))) (node (node (lf 15100813465) (lf 126455917822054) (lf 15100813465) (lf 15100813465)) (node (lf 15637979273) (lf 1103463281961631756) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 828744803935240200) (lf 16712016103) (lf 16712016103)) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 160531180961796) (lf 7896161326730020814902) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 999873890375893000) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 7527091320773662916632) (lf 647215) (lf 647215)) (node (lf 1342097980609806346) (lf 131956428636256) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 855766398478565398) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 117659825176662) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 116556689129556) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810651) (lf 1103489671985922086) (lf 1810651) (lf 1810651)) (node (lf 3318163) (lf 855777393594843178) (lf 3318163) (lf 3318163))) (node (node (lf 10805797005) (lf 1474666) (lf 10805797005) (lf 10805797005)) (node (lf 15235326147) (lf 126452293779558) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1130525565012131902) (lf 57731139018789) (lf 57731139018789)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 8412724203990356328502) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 1103489670777962516) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 8191020978444014092300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 7822338305145354944536) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 16644030584) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098999269653364884) (lf 1130496975696117792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798679) (lf 828753601639006240) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 15302230116) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 8486529212276024311894) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 1103489672254357546) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 1044939579503476798) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 1035944474608189524) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 1103469878763061256) (lf 13758931139) (lf 13758931139)) (node (lf 15638257891) (lf 1103509465611436106) (lf 15638257891) (lf 15638257891)) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 13690830855) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282355879) (lf 1116992771602710582) (lf 12282355879) (lf 12282355879)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074449) (lf 828753600833699860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 8265105198911463276568) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9150621000632472748108) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 1130525562998865952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 8560226086891635212320) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48929945329673) (lf 1117010366875762774) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 8855446081551400173658) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 1103492971191943216) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 130854232637528) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 119858848055386) (lf 14966841503) (lf 14966841503)) (node (lf 1761487) (lf 1103492968507588616) (lf 1761487) (lf 1761487)) (node (lf 66528037642341) (lf 1103512765488545886) (lf 66528037642341) (lf 66528037642341)) (lf 3277145))) (node (node (node (lf 11611021453) (lf 1080958478770372632) (lf 11611021453) (lf 11611021453)) (node (lf 11879620745) (lf 14228111444) (lf 11879620745) (lf 11879620745)) (node (lf 14027432081) (lf 137998776336406) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 1044916484390453268) (lf 974931) (lf 974931))) (node (node (lf 1243006692703223812) (lf 1026904285038542872) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 132503030849709) (lf 8412724220483030745172) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 1103496268921569316) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 720660063086346376) (lf 954863188640956470) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819284142) (lf 8855473106447699329120) (lf 12819284142) (lf 12819284142)) (node (lf 1153045214564941984) (lf 134704134553680) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 8781695118660283990078) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1130491476795719692) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 8559964864919107715080) (lf 16712016101) (lf 16712016101)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p39408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e04c82ed201e411c10181d103ae076c0ef81b701561bb4160902320e21ba404580c1018a409c66b903519a541c616b807320e21e64387874120e731bc6c3805508960282838c2d70dd20bec3298c6f1b02015481390351af9411e8118d388ed7207c3b5502785ae01cc37484490c1e258415087910e261d0c05080c1191a13fc66f500f84220ac204cd00f0131408e19e837e8133409c04c86ed208e06dc8118ce720a20b04837c2e90705411e699906f1aea0b8c83883830132411c15a8d5105a601cc02b81df1bc2405c05087450e2e1e1c8355071a0de35d48288ce701762fd482781db06fe1a74348828906ad41be8138d0d1a66080404c86ed05ea0b0417482b1003e4114659807120de41b4060904b19cd41be174905b087e405c05781df1bc141b6166805701421d1438b837f0f0e0cac1275027a08e026415b82b91aa235d403982cb204e06dc0ef81db03a237846458ce7202e015406080a10e8a1c5c3c3900f1a6641ae812906986560dfa807d00f06fd419e176838292c7258c3c150658382049a820c2ed06ad409e1bf832b208e026415c8d7520ca2fd405e8053204e339c15b8d5105960e0c17681a51a663154812802b0f061c3c394805b1b1e054419f8c8aa04f409c8328bf4a04f0e0c1768d3306fe411c04c82b91aea0adc6a8820505960cac8209026a0cb0a0c6c7506190821e0a823cc1d013241748288ce7016a01bc37690611aa20b1483381df03b6075c6f08c8b1966411c0aa9064a08f015480b9023208e028416982691a65419e04c904f20b9419613f8bf4a0c7210c3b35061983a026482e905119ce02d481182e300de1ba415982b11a1a007c0118033208a32cc03b87350e1e1d941c180ab03be076c20c8de11916370c071905f89fe063282ec6ed05860b1c1749056a0b7028c0528382a0b30b1c82bc20b056140de0e886e9206e157282ac18d0142414e3b388430e8541460e8904f85c60e0a826c77103d9411e0718055208d412e0e88382a093038c05090478e821d0c3a2870f0e261c5c3b887670eb607b40c6852f025141160eb9010a08703a40a1504180ae093c3c1870f0e5202f4811904102aa001402d504180ae0554093901b849e404e3ae881f0f114036093805b12cb1d5c4b1c8410e5120a63b9838190861d3a04cc37f07021ba4806896510520e0c176837f013240ac6a8869d0d220dc4645835720260d8c1b086bb12c621dc3818fad1f5120a637481df03ae378480d8828a01b40344a4503f909220b281ac42908294036806903501321ba464590411bc20e0c05682e90aba35442639013a07e03740719012a083322c81a80990dd214ec81c84ff1966066c81580dd1aa240fe02a837f07060cac16482ed025e34cc81ec75f040a093c81dc71f0f1540e63748828a06f02b41c150358dd2077c0eb8de1196640ce27f8828a063212c409c845102540be3c580a10e3e1d22816c6e9204140ae17482aca0530cfc1bf4099836e02641c15023836e1ba40dc81bb20454096102824e813306dc04d80990dd202b417682e9204a34cc6a88de1040a1574263837f0656093c3c4871b0eba40a4659819b01ba03c40758c8b18aa04ac0a98dd8a0530704813c3811915409637481c9038a408e6458cb3204303c40cd501f81421e6480ec8410e81406e65986e9203313fc49d50178dd2111c414cad71b851c8e3918828a02b1ac43818fad0da5404e65990118dd2066a404c45b0ab91c9e39388090b713ec63588fb0a01f0cf46c7500d86fe0e0619f8d8e86ff0e04054837ea0170bc432580ab0705085635583c70a4e12f2109c213042a1a92804c6a70bea1b7a803c4b50e4b1f5436b8725107d40068008846a00b04ec1ab50038d621c127ffc6ad1ffd400639388350dad3ffe18983249ffb02b42ad4ffb8d4e1c1c30386e08bdf1a9c38385ee9ff31ac436b4ff7841a00927fac6bd0e091e8e42487a29fe71aac24b8529022212fa199c12306651f4e41d87d28f4b03e407b86a48ec71c943b145ef8bde1b7a302c6a70c0a1b7a390c7210f4a0cca3ebc8490fad166600f80210b313fc609184cc904b1c0432b8847109220927f7c5690ff320e441d87f89fdb1aa42d586fb09793fae24784b29fd3082c17482aa9fcf136c26980fa9f930e847e44ad788aa0e8420c4ad595aa2b5c2ec85df15bd2b5e57385db15b92b5656b8ad50bba2b4a536ca6714da177c53546e78e121b9a000c00700020b341288fe585f61e0c42087989fc33f8437245c788b6077426d85548b7f207c3ae420f8b7e171c352420d841a083c3524fe388ae10627f0c6c70aa53f7e36f86c50d8e0f9a7eec6710cf63f6e1728fd988be02ba7ebc4511fab074c2aa4fd38d8a1b92235c44108d53f4627e8fc31f891fae42087ea9f9f1a9c3734fcd90821f127e5c2e50c913f2622a84109f8f1a4426f8a888ae315e42bb86fc8adf15c42b786fc9f8b2f8427f8bec8aaf1ab411d85b28aa7155c05585529f87074c2b984510ab13f0622684108463091411880249f7f14ac37e4fbd8daa168c7ddc837100321144004fb98a461bf27dbc4030a093ed62e88fa09f6711d424380ae9f631b547d7c7031f5b20d47d5c849108d3ea635a84eb0dad3e9e7d38b0509c62ce27d3c4e709da2bd27d2c6b70dad3e8e24d849d00493e8610882e704cd3e7e29784950a01) (ReplayFast.packedGroup 6 0xac4825801f03fe316c82280c118ae06e483650b380ea0b44376829d0c1e0814859828f050a2ee416080bd16ce0a844ba862d21731e44846d08d05f542ce37686eb0d321a4433985d5190e19442db8b9aa15f022c143907aa06f296452a862d149d33ae0458ceb1a31407e015805a99d70264045871b050e33ac688860f0dda407c14282c11285407e37686eb0ce634bc3288ab499d7318c02a844900ea0b4417482ad0562007c113904519d6324c0e0904b20f632ec060907517921c5c14786511a5d0a1e0459037050d2ea656b8d209707210c39b4717a03e0bea143c09901160a1c38b90af0e350a1e38b81db205a0a1c38d808b01321bbc37686eb0dd2183c8598c930b6e32c48398cad21720fbc33b8b6d175214c42bd8b82a173194c1f78ca6a167026438b81db050e022c859860f217241cc69550b98dda1bac37484ff16e218b45b686090ce542ce04c871703b640b483e90b30e3542d68398dc8a167081402b860f05a241ae15087910e261e14835503f8b461a1481f87fe8e2f076c816907d01321c6c168808b0dd2344464a805715ae41cc8598d411a9611240e284ff01421d0c3a287130e2e1d9c3c390b5216f41a412750b580220632143c1db205a026438d82d101161ba456b9073050e40dc6888d4b192a350422580752166015c0ed90731a96071405087450e2e0dfc3c3832b04a942ce06280bd1a8642c61f88bcca06f076c17482ad056240dc1c38227067e0fcc149428783b641cc81680990e360b4404590af0c1e2d9c64982871a552d9e0398057040a362c4b0c2a10f0a219e4218790850f0264045871b215e183c224829d00e60b4437686e90d321a440e284ff10ce2d9c4b085d505820a1414390b101421d1438b8d190f0e362a858c0bd17a942be03981db20e61ba456b902d194a34846de81c5040a112c83680c5017a36dc1f88be0a107420c3c350ad80ae362a855cd2117c2362c05e8fe4a1531d044208734a14f0124044503785d20ab481b905ca1472acc3158aaca1371bbc01e803f036525b64b6897392e618ac4b74d5d889a3572837c745014140de0ed82e9055a0e1c15b833f052140d60ff82b09b170814128471b8116026481b871b03b640b48378c991a6a362c81a8d6d1a2a426437486990d222b5c1f98d610baa183c27f8b66a13316dc1f98d70a06b076c8394d8b97a202fc6b2902907de0a626aec6e920691c6e81b808d1b1602640458d1505b6015c635909920de34d41028d5d17a202ec661819f20d2326412780e30f121c6c3ae812702a2069461a4d5d811602646c5909920de40dc0588d55007a345469a86ed0dd61a643488689051e0a0c33985d51ae233c42d682c10b6e02246ae8d650c9e25ba6aec42f085235746b0859f0c1e2e2a84cd03703a2330c06180bb2136359283dc69d0d220d5c1bf5037813242840458d1505b6015c81b80a9036e076c0eb81d1193201c405087450e2e1e1c6aa90991ae216dc12881ff040a0ac469a50379b16022c68a8099214e41bc69a8383015a40dc83d90a2a06f081416d80570dd240b464c90a904a216dc6b88ad71ac2183c81b8d6d09fe2dc4316860916d942a68168c9921420b6c02b87870e2e1d1405081c5206e35b2853c07100e6326469a901105d2429600f82b0a147428416d805701421d1438b878720d2428a84cc285051e4262851c057049e40940ff8d35212f0ba4158507ba12e41ec84ec19f1985362e6c5837ea12f06e40dd8c99205a31aa6c5c08b1a2a41748158d35040a302404c90a105b6015c195824f0f0e1c5c3a28d8b00de06dc0e880a1016a330a6c5d0971aca345482e902b1a6a081416d80570656093c3c4871b0eba1e1c38b8745181201bc8508d8b014202d484e8cc2a1431ba4224909f95ae358284ecc0900de1ba47e18d6d08960284059909b87e22f426c5c6e91b1640b464c81c5037235b47e18cc2a12f345482e902b1a6a081416d80570656093c3c4871b0eba1e1c38b8745181201bc05c8445014206dc6c5902d193207146b6805700de111416d87870e2e1d1405c80a1036e41ce22d90378dd2408e26d855c9b1706dc1958d1500ae31ac83d81bb039240446618d6d01ba03ac81b8c35098e04ac0a98d6881170bb404581b7070524563298909122a18bc486408b8132425c04582ed20960bb4811837f07060cac1a681df03ae355416b8073181a02dc6c38c6f0896015405087410e1e1e6417d865120e609ec6c55099998633c45e8907518d5425e045905d2056411a84ac75b024d424e56b8ca4a123016c0028126a11f1cdc846c8430f35422622680ae8117022c135808b05da403c04c9067036e077c0ed81d703a20dfc195826d18de42246aa508ba10a0282844d07d20e51e7e3cf80a0a10f20cc3ad50858eb6420e4198744a0e72f5402a82d1017a331c64e907302aa038c3cfc7470b7e049a38fc71f0f3d42060e081c5190541fe3078c76a0fb01c40398c9481170bb40458382a0f732640e08c6aa0f332540e08c66a0ef21043ab408b85da403c04c81b703be076c0eb81d1208e01cc16b808b19e2317c6478cb71a0a0304225904902aa33d413b8bc481170264176900f208e0b5c03981d103b6077c0db808b198631ac6b6844b20ea41dc5e8504980aa412283bc2771aa941d602a802d01760554838c05b204f028480ed01d0e51)) (q (ReplayFast.packedGroup 6 0x11b47e68740a24b0b9433851238056014c05d805d0e9e03fa890c0bb016632ec0cf8c0285670acc157510982a2442266dd0f919b5447e02980b300ee017488ecd090e71446e0718126a233075c827511780e60a7a889c63d0dd61bb4889511582be05646105113889e19c2888c2c7058a443e16f82b0a21b1d24050844719d6334a885d0870ee944260ad8c5aa1bf1bbc34886eb0d36437a883c7cd0f5a1cfa882c7970fe61cf2881c21105ce0ac2880c797002e43fe3f9871ca03b407402e50fd807a06d287dc81f0e8d43e687c8c5b02c22ee287cc15902ae2f0266dcc7f19b605545f450f38cca191a803c49109e2401a877c7f90ad5438635886d4a1bf158c264852d09be15fc59b47e3908a1f8a85ed0870f2520e641d8838a11b1d24050500f993e40b463949758fba1ff442847d1908a1f42150c6e912ea42f486f902d21c23564639805521de332c06081bb211a02a405581d91b3e0a8469e82b1201e008c1058d1d083233e41668d9500ea111c38b90751af219345ec8647051e369c3288da285430b2c1508da70c9616d45b385d11a390a8622582a0a11b40b48708c7321de332c0dd80551ab21bbc374819b003e008407581b521e634f484690f91b4e0a8421f844908323652150c2cb00e6030405087170e8635e432888431b461e4413c82a1040a347287cc45d21ef1bac37680af0c8e192c06690f58be619ea846cd591a7a0b2c03980c10dd202b420c8d9521ea0bbc68e8b67040a16d415086410f22193484650f59ab234f416580730182369c17984490e2e35e432882791b4543ce8168c730376030402a86e921a60ac415b8087015a0b241758cf9082a369c6ca807508921c5c83a8d790ca22f64878c28f1b4543be870902d18e601546ac86e9039a066c0cf801f004203ac6078c3d00de02dc01880770e6e1cd442188410e861e6c3c790ef056202b416482eb08320bec6d38d950ca611246cb80a11f8607246cf50ef981e01bc6ac8d3d05960a8410282031a3a33e41358d78a1db0ac469e50e1a05a1a7434886ed128643a41ad835504be403c87050e9a1d22ae2875c6531569437e85e8c9f15720dd45068c9d06ba267a85ec97521960a1c86f8c99217a324c02b82cd06fe0e0c805832b015607442da8647191a095432680c11fc9439e3c3824ea1c309ac16049758d3a1a4455c8943060a0bf455a897521c240b4875835521cd43ae55a8ab90d121a7434c86910dda09c413e828b06b616b45068aa506ea368c2ec8aad0baa117432350e195721a2434c86ed193e0dd45068c9d04fa0a2c1b18cb10b5a2adc2ef8aa492eb0e0c0eb8c9d20a232348658975051242dc87088b6a1d30dd450650e7941a0dd46bc50e5854a1e4c419878721c70dd481250e198ae05545de50dfa19643760eb8382a1b71aec2998704a1b333ac6ca50d79b2a11246d350d583ae0e1a869c2af055a007c0549010a1a300bc02f50cf8bb63ef20f3c0c30142079c233502d83aa40b2866c0290056303c0d08c3ca1970bc41718286a1930bc41c15003885e0222423c849108e400a3a7c74f10861caa863cc950c1e32927e2cfc51779431637486eb0dda3f0c22f867b0c8d430e1ab81db0705430622980aea17f001c02f50bd85ea0a1c1bf8263201542ee2238ba8a16f076c19f8386a167076c19f8142a15f42ec62b81b918b542ae420878ea0f71ba456b8d40a0f320cc3c3506b98ce30c45e6904582a2049a80fc0bd016e2ec2684c8330e5925b63748ad717c1258602b901e8e271ba42248ba88e1f01540509085025d0a1e04586e90e262ea4143808b0e1e41ea38dc0c501411c3e02b8713050e026438d82d101161bb437586990d2225d43878285050619cc2ea8ceb18ee2f846e086510b6e24240aa8cd320960ba48558d408e1f1c4c38d808b01321bb437586990d221c3c33985d512c233f468490450b6e0b044b649618d321a2437685ad12c20a52822c6e9208925863748ad71b8219442db8b8d0b3e1e0e1f68da88e1f015c4b08713050e026438d82d10dd20a3c56b8c7719fa2f8410080bd005a41ac17d862904a21e0c387872900b641b60ac8dbaa0d7015c3cc870f0f0642da4b0c713050e1ba44b0905d95ae31da4b0c08b0e361c4c82e837f06560264374805515ae01cc1688d21040a258282ec09919d6350469082e90562412c1c181ff19a606dc0ef81d7018236f4652844b00e241b2822c2e905620e0c01180ab083133ae3748ad69737030405e8bc092c32584812471381321c4c3078ceb00ea1c6c168820500ae41aa4bac36106fd1c4e04c871b050e01d42248ceb215e42cc5cd8713205602c406080c5017a02dc65f8d43179a30140e8817b007a022423d81fc8e2740ac4ba81bb20f21c4c65f497580ae0b4483687170402194467682851a9d1c4e81581d7202203ac618805705a2067c1bf8c05065600c403b87350e6e1c3c38987830f36095417d86290c5a25d25cdd0b3215e33ac02b8099089201d4143871b05a21bb482e8b9b05820a141418d4f179a194405e8717037641e40cf8cbe9737417485990af19d6026422480750e36022c37686eb0dd21a6434882e90562412c00f81ff208a42ec83680c1017a2f0414786730baa338c32885b716d22e6c201808715b942ee0dd81c1191942ce8578ceb0132112403a82870e36022c8598c6705d2) (q (ReplayFast.packedGroup 6 0x47c348869b142614ec26f8a0297531cb408f809501521ba434e8691192632ec82581d306b634746958ba922431ba48a78375152d2ea627f8ba8a1b3014c86c51099a121e7283ac0e300e244840c5472da0ea1cb48845165a04e018a876c0a903fe0814876472d82aa02ec0db916503da1dd4419872d22bd45960f1809506560dfc1978c9f01c6047c0f08155036e014c374855f0aa6131c094875710821ca48afc15522b702ec8a5c05300c5448637487690ece20cc421875b0ee604a40f684c70abe154a884d07506560dfc0aa80bb03c602540db80530dde324c68e807101c60dd445e81af031604443b4876714fe34a441988430eb61dcc09484e103d94366016805aa12b055405d82cd2019422e2da864aa0eb41d437781e3012a06c40298155036e422c88d875710821ca43ae881f0f12055405d81b7015602a4029900d00b60b3416982db000e00b482b8253225616d43258d50a117055405d8095036e02a480682cd05a632648958c94a0eb02540aa81b700a6324c03880e322362e6e3ad88330ed2062a04ac0ab01521ba434e8691205a075c0ec81cd012a456c83a8b9b06b6448468e8d2b197645a48b58d110562008c20c8d2100ea0e348a78d15229644ac40f8c030e7601da5cdc0ab0152440c86c908b22ca2e6a845c07300ea41ea5cdd10320ea456c0e681d7036e014c5cd8d3d197e02ec0aa910901421d148458833000a4252884d103015602a416e910d1aa1422e8ad81cd220632fc0aa80bb20392e6e8ad81cd03ae40b40db80531736422c8848155199645cc16a9151805202843a088410e6a01da845cb9b20ea456c0eb81b700a6454400290cd024e0b548454b9b839a016405d8b9b0166457c6615151839a01648bb915103ae45dc8bc81b722f7014c838517985aa0b2c6ac517783ae06dc05580a900a6447c8af901d014245d616a82d7221a369a80ec053203945ce5ff81a1184d457e0c482a1039a02ac05480bb017e335c5ff8d5d22be334a86cc1cd03b2075c6cf8cdf071a361c1388d6ca0eb456c04a81cd03b2075c0db86e921b234ac6cf8cdf2206352c6c3807305aa09ac682907522db45b48b8cad71b7945b605580a9089244346f050d9812a07340eb81b7015602a402986e921b2448468e8cbb217645a48b58d110562008c20c8d2100ea45b4421873700ee300c895916f871a34528b6c74306e602828b5c09522d242ec8ad81cd197605540eb8d1d224206dc029807305aa41c28b4c0290056300c0d08c2ca2cf014c017805ca1771ba485d50d9815602a486c91658896443480b516385ba35428afc60f21e6339a8aec6eb0dda174433950d98dd2457486c915f04d62b5c6be515f8dd22b5c67e50d983ae457486c910322be41ea8b0cad71b29457e039915d22b607340db86e905aa41d48a6515da206456c0c482a1039a075c0db807522ba183c69e8cbf05ba34e4135907519d94576195915d22be1744686826b1b1d457e05580a904ce192c1048d0ca2bb01d4881915b039a075c0db80ab015244346d38ce71aa20b5483a515b812a0624150902d18c6440c6338ceb18ee183c645913f815602a4886c5d10c9540d62b2846c812b07340ec81d7205a06dc0548053012a443462d8c73190602ec16c905d22b644fc050874510661e1c0549025049e40d4633515ba05a075c8868c73039a454e62d838d18d544360e6805922a644348a8c0bb1736330a886c095039a076481681b700a6454416c900d221205546138cdf03422ffc03791570f161fcc8865157815240941279035197d403602990910fe61e2c1278011000e40328a9c095039a07640db80a900a6454416c915722a6337c0aa90910fe61e2c812824f22b340d46a5509180a61cc43af9090a2af454416c8095039a06dc0548053017602cc5ff81a12256309c65f815101be40948098126a2a7454416c8095036e02ac054805322a6207c3a38789049e095400785b50142192c8aac44b202d454e8a88095205a075c34e869104920d6c8a9914b22aa284a841d08304a9455604a902d03ae1a74348824906b607340ec80ab01521bbc37586ff0a7614c4673864b0c8e19942c083e31459454e04a902d03ae1a74348824906b6453a8a8c095205a075c34e869104920d6c0e681d9036e014c37490cd1996367c05d815500b61ca4396872f108220cc40f87570eea452c0968a3d0a6607b28a7c6e91409453656b8cd2a2971ddc3ae81b700a6055409691498a5e07b28a3c747228b207c3d45141997e0acc65b4095812a07340eb902d18b631cc8a0838d226d450681681d9190641740eb8c7305b2073462d80bb036e02a4029913f01421d04420873522822fec8a1c02900ed450681681d9190641740eb8c7305b2073462d80bb036e014c054913f01421d04420872903423084015815b00b544fe039806f18ce44f68958bfaa0bb1ba4223905c812b07340eb80a900a60cbc8668ccb0176055402d87290e56210442187410e6e44f404a82cd05a6356469e912b00ee303a89ec1d7039a332c05d81d91b3e06dc02986e915ae365403a913b888e028289cc44721b144de6ac832f18d544d68438768a2671d2414f91318fe61e5a82bccf120ae34d2897c2e50c950ace10582b28f6b20cc3da512d81d242ca895c2b5055944a685480a0a24f1d0c05050538142414c0c54fcd8142) (ReplayFast.packedGroup 6 0x55409451a181ba062a8cfc0e3031546763969103012a466e15090c71965103e307840ea2c702543969103192a06dc02981dd20ea319a868c2d522c536c68688db0a3331bbc0d8507582aa41d28cbc5651f9945c668487c8a2df183c15280110315456616a8013002a064c20482a4a1db1124876513f8dd245c2876c6e9229e112c0e99170a0bb055488d50578e820282682d179059e34f2643d13f0e5b41740ed81cf0e5a32ec68e916f20ba073c3968cbb01760254649807120ae06dc0298c871a5642ec050874110821f1405580a91a0a191c3268665206a3492396d057015602a4682864b0b6a41740e78c87012a014c39690ed195a337c03880bb22b246541c68d6ca32b02ac05486470dd219946e4918f95ae11046de5159836e02843a288330f0e02a48178d8b22b143b682b80ab0152341432585b520ba073c04a81b700a61ba48768c8d0176424c8c682b1004607fc20c902f00ea32928c6d07d192a4536102902ea1271ba42239092a1db415c05580a91a0a192c2da864720ba073c0db80530dd201c4876905f230240bc223914ca30302f405f8cc30cca335a82fc0a903fe081482f50ed80e21cb482b80ab0152341432585b50c8e06dc02986e901762b5c87681ff00220814158907b22ff111c8bbc4ff20a943b68178443088e36dc332838d1ac11cb682b80ab0152341432585b520ba073c0ed8c870e5a06dc029900f199643b46cf8071017644e48175057815602a4682864720ba076c82b82d9059a0b4c69e90331ab1415e05580a91a0a191c82e81db1a3a0b541678d111a2a40ce18282ac9a0b41740ed8d05202f405c16d82dd1a39405e69982d91b4d34168bb8c871a0a378404a8cb300e206dc029901701421d0c42187670dd240cc0c74d05a2ee321c37490571a5634148a0c44922e134166828d4b040a02546568071036e014c37480a10e86210c3c882a50c1e45c2682c095195a01c40db80ab0152014c37482b10046082c20c8d051b7a00b4224918aa0af45dc82e81cf03b645048bf918d2302415c65d916f1a39415e8c781db039e02a40ff820121da0ac482b9191871a32fa8c7c44b036e014c03880a10e8e207c3f7874510661e1c3a088410f32076c0e7902f049e0cac8c8918f19a6464e27f9120a32316d422581b7015602a46ca8d3d1ab213fc158802307ce0bec263862d0a8d463e1c6912109fe35828c6d05d03b6073c04a9150a2ff41740ed81cf228202548bf9151993e32341c68c98a283112c8bb80950dd24504150915115ae431a8a8c095036e02a4029912b17fa01bc8a8518b814246163a088410e52017a8a0c44b22ee41740e781db036e02a4029807101421d043a28747108220cc40f87290f0e1fbc8bf9181230a32ec6658cd3197e450437f84ff056243642a3801f22ae0534263832b028d46162259177036e014c03880a122fe46043a3881f0fde1d04420873520ba076c054918b0dfe461427f8d412256450c608518b80e202a469e912b2286303a8c2d05d039e06dc2a185631a8e025405486ef225606c28c0c0ab01521ba41fe841900460ac483d517fa0ba073c0ed86e915ae1ba489e838b22fe365289ec6e9227945de82e81cf190e025405486e9017602f405980bf191a337c6738cc317fe335c8958d5d197e44f68bf8cd2a0bb321c3968095036e02a40298c5718c6320c038917720ba460463382b10046461464582db231640bc05e80b3227a31aa8c5c0ab0d221a6c2da918989be0f9a8c2c72d012a315c6438c83015602a48c08c6718c60ab482e917700e206dc029864b0c8e16d48c2902f059a0c14635502fa05e09428c0c72d190e320c82e8c6322ee025462b8071036e02ac054805305a64604645864b0c8e16d4128878b0fe61d240509185817a02fc635866518f546063968c871906025462b86e919d631dc8bfc4ff22fb183c5494c878e5a07746319177012a315c03881df18e60b640e98c5b01761a74348835b036e02ac05480530dd20e34874912118d6321c645864b0c8e16d4332825118f61e2c56b87f318ee1d2422080a0990f31bc1c68c6b22ee025462b807105b202ec0db8053190e1e2c3f987490142101c6758c76990f0b6412885b70516321a8bbc0a903fe08141588c66a29f1ba4224914ca28f451c050505f856232fa5d4c627050d1cb639680950152453c82f8ba9193e412c646505f83a6077c6654ba98152047c396914f22fa2ea405591772302417c16682d305b645fc89b505f81c601c40db80530dd246146cb80bf088602843a188430ece2b5c82f8d94a30f002402f5185a1da038c029918704a21e2c3f98ceb1b2a13fc8c25187815602a42da864b1b4e16dc1f78da2a30b01c40db876d0319460e422882f905e1a128c0d0ed036e014c8c0824f0f161fcc3af911b02b2366a8c0c0ab01520b3416982db1ab245fe69e8da722fe0ab28bbcba90e5a02ac054904b06fe0cac8bb82cd05a60b6c6618cbf19ce40ac8bfc3050c8d45de029811f036e01648bb517d9b3e412c66f514f97521cb408f80950d3a1a441b8835b21d2453c8b5917d065e0b640db80ab0152014c509917f0fe61e2c12a85b50c5e192c6f0517f80a61d7c88d81591ba545f619782d9023e06dc029805903a645de66d911b0eba207c3c49156a2d732b40e98c8ca29f0cbc8a750e79066439a8a7d14f0a5a)))) (q (q (ReplayFast.packedGroup 6 0x1d0c3a2884310661e443ad8db1216e36541c3808b065641761a6905121da417466950b79b6e370c37586ed0dfe02bc82480d5210319dc6b08abd8ca62af2824cdb70dde1bac2c08cd30aca2a826d8cd21040a0b5c038829e86cb014c88182b11a42082c16d8364890713fc6db80bf0802370c8aa81c500e2025402980a70906350416b80a10e8a1d1c419881f0f0e1ea46d891b3070e0cac8248d21067a35f2824c053204936c627f8dc31b6e1bac37686ff0cbe36c48d386769b632af4329864f1ac209d46e0465f838a0b5c37f837b09fe1bbc3758d2107160cbc66990ed1afa05c42bd81fc8907100427f8dc322aa0714038809500a6440c1588d21003e07fc10582db19fa028401687410e8a210441987290f0e016c127814d0656050c1c390ed065e3652200c6e915ae100403880531b7a120c32f82c905ca0bbc17882eb1ada34ac6cf8d4b017a08140e18db1080e439455c4db180a602843a0884107d21ca46d8465f8906114c2008dbd00e2025402c86470cca197c6b68ccf1a9641240e190811b3e42dc1c3834d0531412616580bd0c9616d4029910d1a5608146c5902f0f0e101c41987930549120e2008dbd00e2014c6e480bf0882120c05682c905ca0bbc17882eb1ada34ac6cf8d4b040a070c824478f8c82193438b44838802372404a845d0906352c3c781c321ed1e3e32585b5080236f422080bf00e2014c8868d2b05a64532241c6470c96025437586ed055a02bc18390f48803100424184ff00e21ba456b878ea0eb02f40598c088f1f0bac17782e50592014c6a08d611a4202f410283e91b5200bc02f872910821e3c14f440189060bc48d9848305de0b9416480ad09fe071403886e908022b5c83a510181421d0442087c508d141d60298db71ac2348405f8443040a41260508fc7a05e1d042da88410c821e6432682fa890713fc04a91011f8e114c323848320913f1e04a86ef0dd21bb422e8fc7220241d28c0d0511ac1440627f80952202114c3238665090602bc8b6cd6101ae44f61c68cd289071ba42414ccf8dda0ab415880af0416333a880c0950dde1ba4376840105aa440422c8fc7882a1064057839b1f8e10f2880c4ff038a01c40298db7017e110c050874510661e1c22e864b0b6a44346c58d20990f014c85f440189fe07140388401190e41ea200cdb70886100287bc3831b3d120e2418414a0eb13fc04a9049870636527e3c0cb21ed374e2da8d5d88ba192a241c483015d333e06682c6990f0bac15880230dd2116420c4b318c961cb62da902e8803014c6a08db722060bac05f8400885f0bac15844018562348410582d906cb33f4050802d2309025605480ab012a321c05e80b3017e0d9464c8bfd194e3574879919c86cb1cb405580a90dd210040e98ceb06ca4434598842f1b7a45f46f0442f96620d94675840103a21ba45498a97085e1bfc8d7442f86ca1ba405480ab0e5a443420081cf191610bc54084c91bb12cc605480ab0e5a44341b2840103a607440e791030dd234f46338d4b1aa21bfc2178b310992351a217c40103a6073c348869b09bd0d9664380b3017e02ac675840103a607440e7872d01521a4434d91b3085e443483f83651b7a1bfc26f8dbb09922a321b2c40103a602a4055872d190e02cc05f910d20fe440c8d881d12366073c217869d0d221a6c27f860f1ba63f1c0ac88b703e62a7487484e706aa0d9455b442fa1da2fec6ae8c7a8803321c05d80b317fe02fc66b8d5d19a61cb48818cbf2092339c30786e920ea0e545498ccf080210bc5345075990e02ec0598bff017e335c6ae8cd30e5a440c65f904919ce183c05e8cc3011e025483e913d19be077462d80e320ea09a465b507580a600b410191010549412664380bb015602a48c08646990f1cb405580a90dd2321c56b910d2339321e04a872d220641f40db80ab0152014c8248c8703a2074c8b1916d208f02843a188430ece063a643d049012a1cb4881907d036e02ac05480530dd2411c0ef81dd22c6321c56b818f0ece210c3a180a122ea2a5c54990750c6a339a8cfcc7318ee45668ac840ea08f1cb4881919f190e02a4055916301320b5c823519f8e5a45b48248095220641f40db805301421d0c421876720fa06dc0c7474b8e960282824c0950e5a440c83e81b7015602a402986e92092073c0e881d322c645b4050874310861d9c56b919f21db320c27f8c76a0ff378427f9038a0931cb40db80ab01521ba482481df03ba458c83f8ad7221a45d483a90eca2eb322c2248c76a0eb014c83a5163a2ea440c69e910d21a141fe82481dd012a1cb4881907d036e02ac05480530dd202843a188430ece1e4456b910d22c6062c00880e3054a41fc64551638e5a440c8b18cbea1db43b467351ada0f611246a851aba1a246b2824c0950e5a440c83e81b700a646c48b691b503c2321c04c82d701421d14419875b2092320c8d58cdea0931cb488191b1012a46d40f08c8701320b5c8b6907d036e1ba427f8ad719a631dc0aa9048a36b1cb48b691032362025483e81b700a6076c8d982d501421d0c42187670316001404a872d220641f40db918b80a6462a8b6c0ab01521ba4886915522d946ce3748d9f15ae13fc6ca51b1a0f613fc6a551af8c1e36528d6cd3d05ae369a8d5c15520d2446a8d4c6ff06f5469e13a8670a34b054402e51a380a6) (q (ReplayFast.packedGroup 6 0x41cc7e190f9037231cc07191a30eae2104826408ba35a17148e3919d0f5211148b1808b1ab20b448e15163a35a0d9437480950ab2471c23086ef0dd60b848b190510b09458e2e291ad238e46743d4844522c6470a8e3c0950b8a471c3d48445239a413c14351cda02e470a8e5d07318e6366c07181c102b2472605090850251471e23091ad06ca1bac37690e7238e0b24323906d0c95471e2e286e9238a470c56b84411b29471604a90c8a3870d9404a85c500e2014c8398c731b3607040ac9164a1cf1ba404a90e6a3831ba46cb8fc319950e1e1a68386a37b193455c862d214546b622d8364a147428c5574ceb8ca61c5a2e2c365012a1ba434e869106e2171405880bb017a02cc05f91af235a116c8dd8ceb237a3f0c6698cbb20e643dc1ad8c5b19ce46fe197860f141946f61b8852d0d3a1a446db90b5237234941ad832f21ee28343078dcea3770b8405751af8dd2330c7e18d64a35b1ba48d38fc3197e43945ff51a7982a43946a1516f9aa2439460e515d8ece1e448b745c58dd22b5c2e250e38dd61bb4230844520721c4e17791a70c8d171638981c306ca025437485c5087e438c8398c771b7605648ae919d1b8611146db8fc319a60e346b082e1236d457663b82d522da3482871c3650e26171421f82d5038601c4224840721c646746ec875d103e1e5415150e386e2025434e8691235d41b62e1867a8b8b1c4c16a81c306ca01c404a80530dd202843a18745108620cc3b387910eb617148b7907308b631dc2ae80e3098e41b409445c58e260b5403881c300a602843a288330eb60d9404a86e908b615742638dd90b8a34a4871840120e631da2e2c2ef0c8e192c8dd85c522b93766374809508b615742638053235a038c09481591bb146ee170910ca1c71ba41b2809508b615642af855d098e1c4c16a80710386014c050874510661e1c3ad874310861e443a088410f8a14b46948205054a100c20091ad0e5a1904326846b237212048718a6ea37342d463d472d80a61cb28d6d073191510060e1807108012cc60298b30a30f014c8c3516f85aa070c038916ea34f192c2e2867aa2eb157c2364d4788a2117c6e747138dd22b5c0e18365012a1ba48c291a71a8e111422491ad20e636dc88191751f861c4c1978cd3212a46e46b04d47a34e0b740e1836500e2025402986e901421d14419875b2376440c839845b18ce157407184c7025205646a351bba34e0d948d091bb06ca070c16e807100a602843a288330eb646f4694c09500a61ba4839845b18c6157407184c70252056469451bd85ba014c050874510661d6c1b880950dd246f4056855d098e41cc1c48d6980a644dc6b48c6b02b204b28dec0950dde1ba437586ed055a0ac410582c708b615640578ccf019216128ddc365012a46e616f91b78dde1ba4375845b0ab202bc06c80d50b09468616e8071038602543748d1120e6116c8d08c66a36b11442ae51a786ca46141b880950d3a1a446a88dc32206469c20391afa0e60d6c87451a79aa2440c6998371202e070c03880950dd241cc22d8c8b23431574071832f098e1c3a8c2c45f230a4676177910ca30b025422f81c321ee4534839912b1a22351c633918182b245b6197900ca29b0b3c16c8d14a2871ba422f855d098e070c0389073225634442008c66a2571bac37682eb0c8e192c2e18ccf0cf543de374845f21cf156437786eb05ca191c332858521030354057440181c60cbc38743658dd22b5c20083651bc201c404a8dbd210202c405e80b3017e35b460c8dc921ca352c30790e705c243d622780aea1cf2ae405e8d6d016630648728d4b017e37240478de11a560814152879310661e1c873862d0b6e2ad43368ddca1cf023c0298d8aa1cb0b7c895508186ca36f48408d9f08020a1c85bc095209d420620083651bc21124038805303860b74050874310861d9c3c89081220645bc6a5508188020d946f0844900e2070c02982dd01421d0c42187911a5642046a5860f040a0a92840c3650802378422480710386014c16e80a121020e246b650818e82210439a836500e20b7c8959143183111fe23f80aea0bb0cac1c34db18736032c21e4da7889a2af606c80ae8f5302646d3465f810e10f2241c02900f50d963748ad709fe0d9484084ff06ca120c17083891ac1120e20084ff1b861bfc2418d4106ca0b248aa81c500e202540298d21040a197c05080bb19a61ea4195832f21da35f40b888bd028603a46dd815f18851ea6029837b21ce1e9a32fc4ff1a420814038913289070d94164840109fe370c8aa81c500e2025402982e922060b7c6ca8d211ac21bfc05e80a10e861d1c421881f0ece1ea41bd832b065e0e348768d7d19a605c48d0814286cb120c20084ff1b8645540e28071012a014c1b28d4105ae2af482e8d95070e0cac85b80a10e861d1442188330f221d6c32f8db0a16f02ec05e918119a5417605780d922d92af622784828cbf41740454365880213fc6e19155038a01c41b280bd016635848958c108907100427f9155038a01c404a80531b6e02fc24182c901421d1c40f87a9157a350432f9081a196365232fc0a509fe36dc6e186eb0dda1bfc32f82e12101197e27f865f1b852af66db8dc30dd61bb417482df1b2a19dc6b086ff1579120e27f8db7017e10046e19155038a01c404a805309060d946a082d70142) (ReplayFast.packedGroup 6 0x18d48264a9581ce039437490f881cb039c21f919d213e039c04e843f01ca025402980590dd22db489c8d9f0aba47047e184db098e31cc66d80e323461d5c420872900b600bc54a4b6d8116025434e869123422db285ad07306b52db6873808b16da039c890808b216a34aa873cb6d0116039c85d9121011642d604e809f214301c4029832b204a1e2c3f9876d031d427e073843f01ca0d9404580950dd21a743488d970e26349456b8db7088e46e485a832f06b628125b6c0e706ca1ba45b69155199e35a48408449227e3f0c8a78ad7071a3652840c6e90f5241366f090479f860e346734d9386c20d4a6b4c0e701ca1ba46e784491a532b5c6db4ccfa14235d25b6c0e706ca02545b68d3d20f6111c8c28d4a96db10fc89547bd9aca34d41758cce81cf0d940738287238a039a308c65116e9039e07287bd00e2014c308836501ce440c6828d28952b0fa46c940e781ca1ef46b480e50f7a0d94073917921cd202e54a902481cf11741b2809501ce44ac69e40e781ca1ef407386108f7b070c0dc91c1239518461b28611050e4714308c0e506ca3594045807100a635640e18b6d1aea0b7405087430e8a210c41987670f221ef43ad86111016440c8ac8d349017113c6ac8d750386022c37586ed1a2a202c6b686ff208e0fbc33950478dd22dc434c869116ea18a41f790238baa2daa5b6c36501ca3594229919d06ca35640e1808b00e2014c8a6904681cb0d94072843f088a110481c90e3238a11048c7808b012a1ba434e869115ae41cc6ca8d2106b631dc417c32f14091846374909e81cb0d94072828701ca184488191ab00e2014c045846106ca1bac3768677105e2db40e18d288c23413404a86e90c22408a826c82f08c20d9437586ed01ca19dc045904d220646ac8e98b6d8dd21ea469e865315ae2db2826c45b2396408e0728d69a02e439a54ac32b2241211637486530dfe2dd2417c46106ca1bac37680e50cee022c54a480b812a1ba42ae84db098e35a2072d1c508c20d94072845d0e25039604a86e908ba0394308c1c30382472c8118c7281cb1184072845d06ca01c404a80530c22347489582cd1a7a08143c7c72d0f1d184623080e501cf0b3c87340e58c4e0d940458071012a014c37486eb0dda35640e18ad708ba44ac6b0919d1a6a34548a6820515262a5c39680a10c22190454887430cf61ae442185d70b721d9c4058193108a039c072882e8e271bac376871296db36543078b6c952b1ba46ba8a93152e18ac54a4b698dd22dd45b6862f16d12af66ac91d11ae90d961b2910305c22af421f910d22aa45f255ec36505c202541c1904d06ca0b84881808b012a42048868abd22c646b255ecabd1b2d458e8e89162a103116c22e91d92282474484051d988ba113c6e751d5889e350a8b1c0af01b2373a826d1d922c60d94826919d235b0b84881917d811602548db90818dd2352c6f08ad722fa36f2826c3652206022c3749081209a4752840d163233a0d92826d16306ca0b8404a90810a5a022c37491ad2099458e8b191d986ca02541708382a3af1ba454b8a8f0a662a028b1d16308b6472a8b1c3652206117404586e922c6475669e87a915ae45f46ca516386ca440c22e91ab00e2458a8e8c6e92359472e0e181c51b3d0d9604a904f06c9420e84180a096630b4c812436586ca2cc46cb80d90116025437491cb21e61ea456b8d95015e0b7c8be8d3ca1e70b9487951cb86ca2cc48a0c44f1b2d2cc61b2808b012a1a743488b3123421ba48e59155228237828e5c43f0dd20b943238ad70cca37242238db696632cc404a808b0d3a1a448d0d07306b644828c3c16103d92cc60e1807106ca461c59891d4a33f03648e34b31812a0b943238665238634946a182d9040a2cc28c3c36501161ba422e844f1b9246b46e750e780e2014c694c0a10e86210c3b3808b031d0d961b28d29087e111422090e7207134a6694836500e2025402986e908b6157487384c7202e472a6ecc8430f7934a61b280951a52111422090f7207134a60e1836508c2022c038809500a61bbc37486eb230e15742ac84c721ee405c05087430e8a210c41987670f221ef43ad8dd91a522b5c8398401233e16148d080d5238f0b7c057518788b60d96045807100a61ba41b2918f23a2367c68e81c515ae36548eb90170f5202843a087431082210c39487bd230e471a8ebc09505ca191c32591c30b6a34f416991cca31f1ba4221918ea3a30d948e891d5a02e474e03881c322c7014c8b151d18386022c038809500a61ba417286470c9619342da91c323a234ac68882d501422a5c3a083e310822a043e2853308d947460e191cf80e20b648e6c05301421d04420872900be001c81751c3855a0c1e18380ae86cb022c03880530dd210fc8e18d9f038a2b5c22e8d95202e1ea4050874310861d9c3de8365238f103c2058d3d083e439460751c3887e01c402981c308ba405c8b1d163014146b637f8a96a2c71d0c42187670386022c833c071031d151e37f8546a09b118437586ef0b02022c3748de11753339c2e2c565151d0d96009818c811702541b285c5011602ec05e80bf2382413c8d7408b812a2ea4833808a975341348b18ba9216e458e82686270b8a1ba48e690f995ae435a826c5c50f524714045c3650b8a46b437480950aba1564045855f098e01646cb8d9b2382))) (q (ReplayFast.packedGroup 6 0x318c8d28c2c8f3301d402980a10e8a20cc3c3874110821e6439a808b05420bec3149121205e0954201800704020cbc03d8c5f056e2fea64ac05318d630d46948d14980b1ba404a819b01d603748168c052079016e04580951966369c64c8ca5192601d4224805b1907071c0728c23a0e6315a02dc0bd01160a8402980a10e821d1442088330e521e1c02d8c57065e420c314871680b702f4045805b01d2308c4b0815f1955016e04580531906436402d8c8f004e00bc10580250732328a641c09500a605340a1832b217e093a610d04519151e3e6b08d350c1e35d2396c45d233a117414380950dd21e3c816819b01d61cb404981c7037a308462d802b033e31fc5fd9115223d1cb6143845d0f1e40b404a8abd0dd2066c0758c9505d603748a6805319061574263872d1a22318c6168d2100e60544094875d103e1d1c66d80a08e5b117437480951906156414386eb0dda1cb43208485182b182433d472d88ba1ba404a8c830aba131c143878f205a2af40cd80eb192a0bac06e914d00a616d460a8d8b00e608143c5872d0fe61d7c66d8c77065e04ba66dc69d0d220d6c04582a1080e4482641c28708ba1e3c8168095157a1ba40cd80eb192a0bac8a68053190634448b48c63185a34ac0398151217641c2641c28708ba1e3c8168095157a1ba40cd80eb192a0bac010914d182a351c6418cda9a8f1a4434d91889907081403980530b6a1cb46c584470f16320c62687f3065e05448484c95812a1bac376864b0c8e02bc83686ef1a8d30566188c1518cd1e3e8a6808b012a1ba464c8ca5192602f43c7855d09b6315c65581c723011e3e0458095225632541028075193202f402980e5195a424c3c74d4781ae03340da4d059a42336e63b8c43182b0cbc0a8900c957b02ec05e909d20e92a568bc8d051a691ef62b08caa850f022c150809500a61ba454a87bd193e403c3d4819b219a00840758c3d02a20a1c03982d70c1e365420c843f089a115c60a8d9f039241c2143c7bd050e0b7c69e47bd952a025437786e90dda1ef455e910305c2336c6a38da708c2105420c8db123752af63748ad7152a405c3de808b0542025402986e90d3a1a44842902d0336336c1ad80dd01d60b7c55e855d098e40f484f860f1a4231dc6218205065e00ac0a88dbb02561d5c3ae8841103e1d343c4810104ae12c42db8da907d6370284fd02d1a82319c0e38c04a07b014c6458d511a66071c197903d20d52af616f902d0116039455e8c05227e348463b86ff065e284a602c6e9012a066c07580dd205a022c150805300ea11243078d111862319c0a8832f024e1d7440f8747014202ec0598cbf033e301255ec08b01ca1ba404a819b01d6037481680531aa23784835807322aa1d7440f8747157a0282842c0951b4e0b7c156907b860602ba55ec0bb01662af266dc6ef0dd2336a6d3c08b23351ef604582a10dd241ec3de910323b247543078ad7089e36da6a3c08b054202546538cb31b4e431a3dec08b20f6351c07280ad152a02543749017210a40b40cd801f01ba03ac1588ad70f7a113c60a5085889e329a6a3c0ad01160a8404a86e908a2351c22b8ca71b6e066c307801f0562350a83dc0ad152a022c04a86e908b60394842910321a241ec816819b003e0f8482550858116116c0728a95202e02fc05680950dd241ec816819b003e037407582b115ae1ef621f808b0542014c3de807301421d14419875b20d6183c6908c771a52310a835c053191631546948d328f7b10fc056805300b21ef46888c6700ea0cbc050908520d541ee05f843f01160a8402986e919662b5c8638ca50566439403a8c8f17fa0284016841f215201ea826c1c7191631dc822c60f18cd34a61979044957b339c0cf8c1c952b022c04a86ef0dd20b9455e8a9705ca022c04a86ef0dd21174694845d05ca02548268a95236e463a826c2e5209a191a54ac2e508ba191c32585b5152a2a5c60a808b012a014c34e8691236e470c072912106b640b464982d92319413604a83092375412e34e869104ce09c41aa4d6985b2344254ac2e50116025437786e9152a2af664f819b01d6117455e4a95952e0b9404580950dde1ba422e8a951a53329c66dc19b01d62af655e80ae952b11748ce86e9152e305422e8ad705ca191c32585b5152a0b54039808b012a014c87b80e5231e02843a088410f8a336c8e68d2099b7193454b8c1501160a842018468982b022c05d80b3017e335c60a819f194d2db601591a4952b2a5c04580950dde1ba454a9103192a066c075845d23762af606580d503692a5e22990f2850f022c04a86e9193e0a1c69e4a95952a0b94045809508ba192c32385b5238641ec6a18d1100ea110416c91b701ca473254ac0b3017e469a3dec08b012a1ba46528d41050f42940cd40e5838e072c641902d1959022e07280bb017a022c3de8cc3050e0bc482547bda16e022e07280bf017a02ec04587bd152a46bc55e8d6c952b1ba404a80e50162022c05f87bd017a02cc54a844f015e0bf449d4a958dd235946e791a71526183c69447bd952a114c87980e5017a022c6ac9121012a2a5422990f301ca02fc05e87bd011602c405782ef1a2a023404790a0952b039405f80bd016202546b2836585ca039e22e80ae81cb0d940728287238a0396073836501161ba40729155199e35a454a8a93152e) (q (ReplayFast.packedGroup 6 0x31545318de119be3724224860f22ba030c421874310ca0282531c4ff23a22ea23adc071050e06dc05580a9152e192c32385b50c9a298c690805705b21d6c63b80e3065e2e6c10282570f161fcc3b6818a973740cc6a0475b9b6e06dc0e781dd19a61d6c6de918f232d298e14380ab0152191c819869d0d22298c1ad8287015202ac32585b5152e01c40db87131736074c6418cbf18c6349465d805501c611040619052997f074c02d8cbf065e336c5dc4cbf840a015c05480ab0c9616d454b81b70dde1ba43768b5d141a281412b8435080e1e2c3f9874901420fb43ab4c8383a601c40db8d43197e344463384410186015c197908297371a743488a6306b62a5c02d86ef0dda44847e28b9b18ff2d7455ec3ed0869298e14380ab0152191c819828703ba2a5c0e780710e26298c62a91931a56081402b81dd039e02a4055864b0b6a2a5c0db919519be2af46e44c558dd61bbc2c086e91a8632fc8d885c51a9530c637586ef0b02016c3748fc517da2f942e28bc096bb1ba45068a05080627fa531c28703ba2a5c37586ef039e160434e869102820d4c144805b1f8a475c5f64a3b80b620ba50cd0e503611d4e02d8c5517990a1e3a9805b050d1d4e5ae875305be016c37586ed14322f643d480d1015e46dc63d828d186246cc8a086711b46193c5b44a1980e22d743a982df21ca0acc14e869d0d221bac37681c3236e31ec63f8a3b06b630c41468671142e37046908dc31b6e44fc32785b70dfe2e8a50bc6eb0dda19c4377843914c6285c50c8b9b065e2da4692864f1a5d286650c90370c5e18a452e4a179a660cbc50b4c318d321a446184a178dd2373c8b7907f083e285a63fc05b10ba2f8263dc0d921e928ee3a982df0562007c87286ef0d3a1a4463d485d80b62fd42248bc900ae217250cc6e91476293c2018a1898f70a241a9814302d606ca639c0d917f711440574b5d8ea6117416f91c30c8d298e37686ef08721ba48768c7b17f6107c531485d80b62f245f28bc517620b64019841f017201ee894807a8ea71d4c42e8c83193d21760e181c123961d768398c728ea741f402d875316ba466c3ae882f0d3a1a441ad87130dd221746908c771b86015c10280e3065e284c50686ff0c5e36f412b845b0aba1e2c26387f30ebe04ba42ec69d0d220d6c62a885d18fe0cbc66dc28918dd32568908b9b89fe43b41978d2a90bb1ba442e8a05141a13fc610860f01c6378422d855d098e2e6c097482f905e2f6263fcd3318bf183c8744c5580b62f245dc91bf17e91d765ae919b0d3a1a443a9835b0e26016c3748bcd1a7a34446338d5100ae038c1978c2d08b61574263812f0eba207c3c4827f19da08041274c31851a1752616c6e91a9646c45b6c6ff14792d7617287530dd211743258b5d07c615725aec2e512c21e62417c2891af11e6634e869106b6016c3748bc917722f647e2882e8ea71bbc37587530f322db4068907316ba05bc0fe83f10af52d763a98799233641cc5b68713185a36548d987a90c1e0fc46cf8ccb0dde1ba437585811b2e15945ae4c2da0e6466c83e8c2d186244fc37f83f1209130c6839811f0dd211243078865152613fc8ae8cdf10861d0c05080c307e246e2616d07320fe0fc45d4cde10dde1bac5d44c0f860202ba5d4c5811752373a602c60f237a2ad25d4c6e923a22ea25b6c05b0dd22f845fa860f152641cc7e2479985ca1e6406a80e6831f1d9c27f818e8f332a5c17287530e2641f422e864b20e616d43cc8d2b1b7a337c6e48057040a110455ec0c3205d1e6683982e500b61e644b08fc48f332a5c37586ef20e616043cc496181a202ba3ccca9705ca016c3748a8f015e03445f4856117c91d6e6db80c319a51d5e02d8bc101862f923a9c05b179a0a2469c47138e260b541698d1c8e2735a469e4287977a0a2464e409588be1c4a045c81f0ea5016e02d90cb012a0e0c02dc6e900b64584045805b201e327c3748095033603ac61e8151050e2af486682a100ea1d5c68e91031a7a2a5430787a90eb645ec0e481bb1b3e332c22f8fc30e251d6e21f919c8eaf01d4045805b201e327c3748095033603ac61e8151050e2af486689610e56210c39b8757039206ec6cf8ccb2382067c607841f00f11d5e143805b1ab2022c8078c9f0dd202540cd80eb187a054455e89610e5221043ab8741059a01d406e8053014204a421f8447098e15746cf405b8dd22b5c02d472d8ca611a202dc08b05421cb402d91031b4e40b4826872d00b6440c6d386e9012a066c0758287157a40b404582a10f1e4344029875b207231dc6218d4100560544039901d014210fc87191551b6e36f47e1838d229d1d6e396805b2206369c3748095033603ac1438abd205a022c150878f21a2014c03a875b0142111c22484411bc2411c6e7475b81160a848818c2100a61d0442087290eb6183c5b68c308eb71d04420872900a62db462a405b8e5a0a1c04580950dde1ba437586ed202e016c816819b01d61d6c0e381bd01ca31ac6458c7718b6116c2ac8fc3033e07dc33b8c7b08722fec63f8653083e4454464475b850e1cb480b805b0dd202540cd80eb157a40b4682872d202e0a1c02d902d0d3a1a441ad8c050eb6333c2238449088242046e7475ba1a601d43748095033603ac06e8abd205a014c05087410e8a210441987290eb641ac64a879922d2) (ReplayFast.packedGroup 6 0x1bb43cb429f83d2063c143805b0fe2184414f82f317da1dbc1478d868edf34ac34c86910dd61bb433985d51bba1d1e2db90a285e711248a681c30d3a1a6434886eb0dda13fc37f8bfd22420d6c0e781710f1e01c402d82f3019207f40d2855f176a150c07087f5031a1eb43b742f38dd221a4179901f014a02840fe87470abe207c3f78542853f0a1c0c781e90fe2202c42e829f1a552176143818f03d21fc427f91d09017016c5d446119ada13fc3088bfc8fe345340e1807100b61a743488bf51a663784067805722aa13fc5fe912102f60a0c195835b1a1a073c10081fd049e157c3c587f30eda1fc40c6854101ba131c0a247978ce617546e086510b6e2e8a3c7c28f0ce6175437484ff0dfe2da45b8862916d518466ba8d6d09fe1bfc02d8bd11aea345437486990d220a3c84c9022853f0fc451d41e9850e30b414f86eb050e063c02d869d0d221bb40f481dd06b60e2c65d8bc119ce316c19790e9198e0a3c50986730c56283a200c78f21d107a6143818f00b618445e88d151986333c6ba8d6d00ae07a214fc287185a1bac143818f229a070c038805b0dde1ba414f84010c220e3465d8bc119ce202c02b914f08a2335c0628cea8c230a1c0c78797071a1bac37486ed19ce337c27f86ff17fa0a3c339861119c510068a681c300b61ba45e88d151986333c6ba805703d235b4200845b0aba131c42e907318d644dc071901b025d21760ff8201055e0adc67845c580ae0942200c6e9181202d417980ad0aba131c200907318d50bce3769059055907a68a681c300e21ba434e869109fe1bfc5fe912106b605cc47781eb03d2150c05090fb0fdd0a7e143818f05e60a7c2e287972332031c22d80ae8f3319546f245c5850e063c602914d16da298c695429f8d3a1a443c78d7515721bfc87490b51ad9063e14386ed031e0bac15682b104160b1c14f80c90b8a039a3b3c28f1af917163768287031e0bac14f869d0d221bac05581cf0c96191c1ad876703a6016c7e29120853f0a1c61686eb050e1bb40c782eb053e02ac325885d0c8d0a7e37682eb055a0ac410582c700b60a7c22f80af018e285a14fc29f0f2e031c073429f80b61bbc37486eb17a2330c6b680c709fe02bc22985810b8a35920c7c18f015602a4323864b050e1bac376829f039e074c3b38798853f063c05580a90c8e0a7c325485d98061d9e2f983f10cf50a7e37582870dda17cc602867a831f0a1c8a681c300e2016c37486ed031e2f846908d4100ae0814616829f0ece3f0c55e82c1050635f23b3c05b17c2348402b8d61229a070c0388dbd0ece210c3a1878307e236da3c8c17b1af91e0e062844301411d9e0388767034a2174621429f9a82358402d8be10dde1ba437682c3182202dc49d829f12921e444218743014214f46de8fc31b6e10e449a84230f0530b689e8d60901715643a9c3f10b09063e3a98c2d189a0fc43748fc3050e45340e1807100b62f247e28bed00ae063c42187851015315e160893a989b016c858479780b61e5a616cc050ea530761fa843a98331d1c0504c05850e0fc4601c05b142f2f443cbc38d17811d4e14386ed142e1d4c3cb8c03157a0b041418d189807349437786ed058610e45cd8c028f2f1d4c1438d15071a32ea3a9c287142e45340e180710dda015c3a98a3b183230141028abd0582307414f82830f2e1fcc3a48d810e37110438d4abd807a033c55e4c1d8dda0b041418d54980b453469a8d43018a301260cc6e90dde1bb41618439128624ec2018934980b11048a14a3b80ae45340e18c05147637242208c189477301401e80cf0dde1bb427f8bfd05060b0451d4c1980e235b406280a10e86210c3b381a510ba3132602c6ef0dd21bb41618439180a2e6c80c8dc8980b1bb416186e9203230625fec69d0d220d4c8904b9b883e24d23a9c287229a1bbc37486eb0ea62db602b81c300e22864102913316da359466b8dc9018244ea5b6c441014203140618cc295ab031c55ec6ef0dda28ee55e80889433464469a4a17a29a070c038805b17922f945e68bd100ae031422082052266028242ec0e103151d4e22f85850ab10a1e34e86910d360a1c0db8753193e3294649807500ae0b6442e919b19660acc8728449191e2ff40198a1700f602d48b58c8d0a5a1bfc0e7835b18ae32ac26f832f099228e250bc05b177a108420f8ca307ea329a42ecc9305b2015c6528075036e02ac0548a970c96329c2da8441142e43941588bfd03fe217250bcca5152e329c22080a90156192c2da8c9300b62ef40db869d0d321a6c50c80b901862ff4646803d039e285a50cc2d900ae46323a9c7531475285e0d2827f01f60f7410d802490bb02e481747538ea6016c5f082891af91d4e14386ef10ba074c50c87528eb71bac37686711b9e30746f2841f15a91d4e143885d0d3a1a445cd835b0eb6405c3a983f10ea61a6434886eb0dda0a3433885d5142e301437686ef1a66322c1978c7e942f35446888c830b6e353a42ec69d0d222e6c1ad875b050e06dc616829d0566439442e83f100b61ba45e48bb917ea3f145f6832f16d9217603886990d22217414685d5142d30b66168c95197d30b66a88d1118ce0cbc6164b9b8eb60a1c0ee8b9b07e2315265fc6e9141a2814307907e98ab016c5fa8ba99f8a47445f64b9b850e07740e7875b202e06dc3778a1900e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2438e80a1016e45cc06f81e88cdb071c8a6902d05e61d040d0866c8e831d041c68c0919e200cc03d4743a05a0bcc8a687370dd2066c06e80eb0e8632ec65b8c27065e080401b824f0e8b005c87f878a8e871ba40cd80eb038e4534816866d871a0bcc68a8c3519e244dc100901b0cd91cde81691528e37016c5ec8c030e2701d40ce819f205a016c3748bd11772407c5d88bb5059e01540e3803100ee1cdc42187430e3602845f284471f862fb2336c0df029e049a0f3c05b03ce09c41398bd4877f00841eb41e9806e005a0f3c095205a016c34e869106b6079c41786e9039a066c00f910f01aa067c0c482a1205a07a4336836507e21bbc3768439077d07a614481e888031004637466d80b62f520f4c05b0dde1bb45e48be117722f34197860f16ba2fd454b843883cf016c4178095205a1a74348835b0dde1a240f48713051209fc19181e721ca0b7c158801f036a1d1c37786ed087219b20f3c095205a1a74348835b03d20a2413f874503cd1d1e03686ef0d121a6c1fa84bd02391d161f881e88e2700fc38943bf877e35f2389c6ef21f90efe6108b5d065e34443078d3283cf0254816869d0d220d6c3898d7d0d321a7410d9121205a0bcc0c482a10dde1bb403a84070812100c69c8c6f038e10045ae8439086a068401e8d19040a40943c587f30e921c743e58745077e009406e801703ce309c01b8cb683cf079c6c047458e921d7c050812701be309c0618c468cdb35f46378b5d08030cbc68c42f380aa015c63141e983120a84816805b0dd22f245f08bc11772015c16c8075037a0cbc0728bf50892183c5e682b321ca0b7c1588bc51762007c05a803300f6404420181d9147a1bfc5f640e580ea015c02d82e5152e2f943ab844101421d14419878701ca095c0ff820505622f32072c2e51ba5025602d80e5012a2ef413b8c9c812b039402d840103d20394881869d0d221bb4336876f012a09ec13b826d058235f417987990f1e0d543a3479985de4312179c6e92032361a04ac66d03d20394881805b05e602543cc826b17a91e6637486ed18ad1e460e787838686050a04ac05b1f8a3f4404a42f380b62f445f086e90dd61bb45fa880b1f8619dc179476f81ca440c02d8bcd04ee34e2336c0e504e619b23aec1cf015d1d6e01183d68cdb016c1388bd483d307a4072805b08032f6413b8d7883d307a461681e918060fc42004611826603ea200c61101ca07a460191030dda426c13682c10cda2b54200466d888211246e744018dde1ba4376843908022184432840310bd1006072910303d21bac601826d0d1209dc348827b0dc2184450c81c3152a41f43ad866d04c6100462f87991b011d6e34c86890dda16b437784390eb619b430791bc8e8f317c6c7466d8cda1d0466180b717fd1d0606080b5181119b6050874110821cd438b8cf1181211ae019807683d3039402d81e908d50a1e20e8ace83d3039402d82870c2207a4072910320fa09cc0e1910323560b8402d86890d321bb45fa8bcd0892183c432915d10861d0c40d80a10eae31cc0ee87470c9a19b431c8bf10b6a412c1f4820917ba16ac5e2859f15491d1e02d9103179a183c55a91bd04c6317a308c18f01c907a6072805b03d211ae1398bd8850f09cc5f041e981ca07a41398c5483d3039454b82731861063e22e919c81cb1ba437586ed050e063c652861101ca3f0c0f48677193a32cc649805b177a1a64348828f0baa1d1c65841e999321ba47e18ca703a6324c02b8075193e45340f4871b038e308a0f4c6e91f86329c062844103a6016c5de874110821f140f48c9d02f61dba072c611031e324c02b8ca500ea0a1c64f914d01ca32b43c88cb30dfe11ac64e8cb31932016c5de86890d321bac37682830eba0fd46478673196216b465186510b3e2e5a235ccb3194a01d464c82a10dd61bb433b8ca7108a03143c1865308061d0442087c50f7a11aa3c8c79100b60fc45de4791995a424c64f80e51926015c8a68c9900b62ef437586ed194e03143c1874110821f1464e817b05061d74647867b1962080432a902f0ede16d405486428ebb016c1478bbc8c23063c143915083d3117c32686550c82170c658418f850e01c40c78d951a3a35640f481e30f221ea486b861103a64704062875d1af2016c5ec828319f208041668057205e16dc87846118c221e460f18d1d1ab2016c5ec879103a647043f88cf9050635e23f8c45f00e21e5c3aec1c10eb91e5e10080c508820b3402b8fc70e351e4668e80712396367c2238d7900b62f641f88d59059a015c6cb8d59018a016c5ec87170caa43c20f4c18f050e07a2308c05b17b2367c27f8611051e35e2308c7a91ab21a6434886eb0dda19cc2ea8da30ca22da214fc2eb0c9507a6665838f1ab1063e038828700b61ba40e1914d031e07a414f81d31f8618445f08d211ac2370c6db8057088a031432980a10e8221043e287910edf033c8ba81fc8c23063c14386e903d20a7c7e181d30ede0e24308478f83a641ca308c6111aa91dbe8a681c300e235d46998dcf00ae110406280a10e8221043e28d8f018a016c5fa80cf02f60a3c0fe8de50abe1d9e32a846c8c231bac37686e91f8619dc02d86990d222f4468a828f0baa1d1c6b842f380b62f345f2860f21d50a7e0c7828700b60a7c5f08dc31b7a1bfc3b38dc31ac2348434c86910dd6) (ReplayFast.packedGroup 6 0x294323457d8b061bd42be4bb980ee2ee40f64c4d838e0cbc0934c47893e14642a485109887061c0a14ba3817200d45d148458406211261ec1cf03f930d60e881fc986313240974c2d8cca0c2a613c5cb0b9e1a92611c2e3061530861d283a30d49307603982d520a5005e3c080169823258c2e24405865e1014809824e981b0cbc06f87972026049a604c00500c1301624b84bc90cb0aec4324c03a17a0a925ffc20121b2258c1274bfd86260c8a5fac45b07cd2fc622187f497db076c0574be98ae607f25f2c02908462f8602e8bdda23a01e25ecc7330f7a11b25eac1dd02852f46059802900ba19be3958b8300ed19a633786690df92f36059802900b92f2616b906e978b0b8c0ef8c729753077c5d44bc1892e08525dec0e902951c4e0ed871297732e0c3b94bb588be24ea5d8c2cd0b6e194431c4ba985e23f625d1c42300f119ae2b381ec8ccf19ac33386fc96e302940518384857b0af437e4b6d8ace452c5b4c72f0eee07b25b3c563099207b4885812896bb0b342db86511fca1712598c01f048d2b56083822900492b3e2588100957b077c4174ab9825244d40c9471981161c6254bc39907cd2a560148076952713f40c94a63898e28f62da83e6947708341234a19805a017a50bd03b0e62452a4b6c6ad0d4e0dba49dc2f10c9121a622783e690cb10c40444861890a19ea42fc2f101cd21760188076909311f433d4845859642e415248438e52452a420c0cd200520ee4b2805c873f0e7c1ce86a4906707143fa483180ba25943c7482f85e20e12416c0bd059600b410182a5103e1e4a415c7071f9d208e3f88568904301dc40f873886b305543c7435186a21a5c1ac481f9a12017a031c05300c50bce0e582f29037015c817481980ae420a396c0c50e59205e05f84669023110c81a440f80ea103a2a3c44b0a8d203e0709122901b1a9c7ef480b8d4e3f82402c1bb2345200e0dd9094890701bc24147fd85a62d9a02fc05300bd0186029806080bb014c02e418b80e2062a127c057049d064e038819280ef01bc03b440d80ea1032129c05704a5095e02b825684ab015c12a412f80aa04ba094c055025104ae02a812a825b0154096412780aa049a205c075081501e6037807880fb01bc03e42a580e60a92151c07305450646038819088131a9c204479182e21e423edc83b0fb51fee41d88028e2b20cc38a477f90661dfa3a8c8330ea11fd642090568fe7210440c47bb90821eea1cbc7fd072d1fc63fe87fa8fd31ff43f447dd8ffa1f723eac7fd0fa91fbe41588168fc320ac40647c390561f0a3efc82b10091c76424871c8f5b1eb441147cd8f5a20423e5c7ad0fe91f063d687e08f7b1eb43e647b98f5a1ee23d9c7f310411ec63f9880e8f031fcc3c047ab903e1fba3d4c81f0fbd1dde40f87768e23210c388479990861eca3bec8430ef91a1641886848e3b20b434243978f620e5a00bc71d002d1c6638c80168e2b1c5400b47118e22005a3cbc05716611e3e071805520c91e2e36290088c0b1c1c30246e78d4e1b9a3c3c6a71fa516b635485ac864f1ab419346df8d4e1b7a25fc6ab097d144e37485128a2b1ba428a45178dd2145a288c6e90a2116ae35485aa8b671aa42d945af8d5216ba2d8c6a90b61131635584c489831aac26044bd8d5612f2261c6ab09850c96356832486531ab419443238d5a0c8a370c6a70dc11b9635386e48dc71a9c371409587fa025202dc05b12d91dbe0b6912c8bdf1b142f7476580b62fd23abc05b17d91d2602d8be88e8f016c5f0474380b62f323a0c05b17811cf602d8bb88e6f016c5ec471b80b62fc2389c2f121811a260e78171028519b60e78169208514f6218857088d7188c16044098d8e1b7a202c1c300ae0cbc88d44018ae63f5a031c0bd00c50bce179870f025e14f43af81e906f50bce29d8539228e0dea150c1d30ab907a63f987aa812b01ec88c807b06fe01ec171869d0d220254861418d8f5a1f0204ac2890129028623e8434812b0cac04a807b05c60e0c0ef805b0dd23f145494095812a01ec171838303be414481490af00ea028415990e50512016c5de8bc11f8a2f145d880e3006602d403b818d03cf1cd4072c8410ec9028603d9051205242bc144805b17922f34169860f01ca2fd204ac07b2052016c1448bb880f702846be807b014235e203dc2f3012a06740cf807503121a74348902d01420d5415081e70e264484203840303d2440c54a8c6f00aa071c200826d19ea30e46068037016e01ea200c1e7014235520f4c0950d3a1a4481680a106aa079c1798713033e1bbc376840103d22d72179c0a11af202840f38d55071a331a0f4cc1d087102860f38095205a016c0508be11b2a358463b82770506453402a8d2119fa0cbc100824f0f161fcc39e81e9033e3044128c06f016e11aa0f4c09503ce02846168d94814340b4344869d0d221c6c13b828f05060d6c050817b033a0c9c34486910dd61b7c1b740a1a05a0bcc38d8075031202848078d1d199635646d18cf903760b34060820103d2404405480ab03b2367c89c902f0b6a16dc32587a883d30804166807503120a8406e80eb187a00dc0f4902f04a210143a241e980ea16dc3d4845d07e21e5c6cb40a1a05a0bcc34e869106b601d40c482a1229a4484203840908061cdc0e387430cda330c65d8cb7065e417c8ab878b0fe6)) (q (ReplayFast.packedGroup 6 0x370285cc6b50dad42de102881aa16b16dc83f50ad85a642b2858c77d0f351d1e30e86fc812b02543a350af96d24362854c71d106942963568fbea1470b648b646678cce19a414c50a18d621c0232fc6230cbd427e10090829dbb070476e509d8fe215aa84dc6190b55426631086fca12b4364394824d0fe9424e88482faa123182c372508f9c2a055c6fb4dfb9bf6053c6f848238e0a208c428508582aa056c7285083859a206a840c69f0d46086a83fc20105b6171283eccb1023941d6233881f903e1f22839c01d00463e8c26047bf8882107420583b70f6a1efa1c3c2ed070d35f605380a50c951db61cd84108a17142c0cd418b8eda062c00280111af91db63b6876b22621cec88b800700ed41b627f8192a0d7072c16e91a89afb0b2c6be50658382038c097505f89420ea4352505982d2051282bc50d1f9119e616982568ceb19d43798678a0a703d426b814aa09b071c09747fd8c1e1ff2824d0490d49412e7d9857aa09311641d48412a08f20dc40085a0a08b16242c58ad2a07f1b34352486990d20fea81ec5890b4140e636684dea06f14942c0503586be3ffa818c1d11ad91a0629890350d0219fc30990310e0140d629886af204940ce35886d2a05f1bec0d881af008a022280bc58f202d1fee31585890ff6184a816c31702160c9a812c5310a01408e314858b0c25407e3118087058540761e183d100490efe00c83bea0373bfc783860f1e21406611982be9823304402f50178bd616aa808c0fd0969403e0368184a00f1f542594f9f88063e7a801c52b08713fd62c485a29fdb1a841934fe5880614027f0c49109690cce36183329fbf123c27284b49faf100c30b45bd8b7a1a92390c72110993f4e0148be09fa31bc43758fc7842e08643524fc580e60b2c846439d873a125c2f583d69f1b03642454edd81c6353a76dc413083214746904de580ea111c3fa4de185b2072c8374ddd8402087a6e9c1590259373e2b085449b9337247c685651db537262b085671db9370e06582b50111370635c87029b7b03546aa4dbb81aa36de0e980ae908f211c41a4db18b123ef26d4cfbb0da9369e1ed80249907149424b8c828b4b16242d24da3883e107471b4d9f991e185232cc6591b2f1c8c41e4d959c7a05647124d8f81ae032471d4d758d8e35d26c5c60f1089361e014841f00f13606025811c9afb01dc88291169af317441334d758c161b7a6b8c1c101c6062a567c039159d35b617480ae9ad31cbc02e474f89621d3c02e4d6581be038c713474f8e9e0402218c431011218742454d6197b201726acc7110e5535560e880ae9a9f01548e44d478b2a34be36586a495230b2c10182a48fd3423c17d47e783aa03c40a546af8fd221443f387ef0c56184c33e870085770aec2b4c0cb011112de295808703690dae36284b715221a5c1b586c90d8e1abc34386910d2a0dfc4d2891b132a25ec1ba8d2f133214cc86d884b10a21f443f187f11a8e15a437e86db097e264c2708f3a8ad314a4295851f132626442b489969a8f18743118621134226446a3899a9a5f1a5c25b836b123626943628a910d5e1a1c34887090a4a07dc69786fd0b0a14b430e862108c226846aa899a9a8f17646ac4569891e13842598f9f083a15a21b5c36b06492a1e6a785330f9e3eac38044b79ac2351c4d28a8701fa1b2436386af0d0e1a444ca897b13420dd431687031236212c08887d11326353c2478999096e1c2429286fd0c4618844c883b1133535866a389a501fa1b2436386870d221c1c4ca897b06ea246c30e81110dfa264c2928d331331356631684651049355631685d91049351e34b8d469aa3161c2d14d4f891e138425a4d33891e34ca6a5c587207d34e6270853321b634d62b587f110a134ce27090db096a1f4c4264d2f8a4a15fa543c6c5133a1b14543811314ed2a465488d2f14ed2a464ce8a878d2e2a1c1b48324950f34cc3638a87091e1b245058ab301fa12d43e78fab15222a6e1ba8ff495231b1c5438ab30d2a14b429d853315222a6c28c85130e1206742bf4d339a722ac434b8d47116a34cc69a8a769a8f0dac6a1c10f064934e634b8d3914ee13c445a8d3d1339350611983229a7b043c1b383249a73267469ac6950a52320a699c4f109ca2ac43638a869a5f1a54695c529097d34a629084bc9a4b1ac48034d21893e144a68ec62b0e05345625e869f0b55344624c82149a1b126425e4d0588be192240ac0cd09151fee2d087fb102933f604382c699f31c1c37e4cf58c3219ea678c0cd011133b628d8499097d33ae3e888010b421a042594ce7891e338e3e884b299bf09041934cdb8bf616aa66bc2ef0c95334e3668354999f0f342624ccb81aa15ec0e98fdc998f1c2c37e4cc380da061a65fc70b090a161265dc497097d32de1e985b099670f347f64cb18a5212f2656c06d07f532ae41f86d6994f07ac2b64ca5822e130a651c5930b220092183c4610ad90bfe17f8306993f07e40f880ae993b04641934c99822212fa3e1c7c30fcd3256175820b0555324e03a80731915323e41c8814991b20e436b4c8b8b12185a641c119097d31fe17490d498ef01d422487f498e703240574c6f88b60734269850b03f21552635c1d301ae2fea633c02f18c702f402f4c5f816e108401a807898b714940da4c5785ca1994229864498ab188c21d4583814e) (q (ReplayFast.packedGroup 6 0x49363ed84cc88ff115c2aa447188e211fa925c52f0ad5492661083e6a48f137c22d8558a48b06bc0d89243808a04727d7cfaf0dad490607a8146a47f035c0fe923d8156122a91dc60323f148e607e8326a3f308ec2d747e58c5647e2122c115048a0c9a3e9c7e50fa643a291bd21f009206ca91ac62b0e0548ce1b186e4a463100c811522f8d2a145a916c629170148ae22b84128e3346bc28b40ff86220c3c38c80fea4530d84802522784061c543c99116a44b1bcc2d952238b1e16ba2f4c6190bd1488630c85b28e4b1adc39290e89fdf3fbc36b521f835e06cc0648088a43b010c14a4d2f8d52163c697521b847a16ca6cfcd9f0da9486635b86b31449485e58484f311b53ec63158fb0a42b1acc4fb4f999f263b942b28f9894a71ac435b86b314a5484e2c586290c29484635b86b51301483e90789df0a5e2752907c5330a622722357c4030d5d4836906889109d6272a906c4f309ce22328f8c23d23e1482e29484c4a4132204274895e9db3029c2aa4ed59daa3dcc2b38ed89dab158c2b08ed49eef3b5c7b885651eed481e0d781b3019207f28d2d1a50875481611e85ae99b7186466d52038736104a900c62b214147fe24b8cb08d03100c34051ef8a5247ba8fec6cb04c6163c2f685d4a3f714ec85051f98cb243828c2c61f23091abe24a853b0d5e1402282c1890a0947de2fb8786a3eb0ea42d551f38736105a3edc7db0fc947c61158fa2a3df04442624b298a622ca28f6c37521b547ae36585970d4947a629d8531167546a629491a8a3cf14ec59951e59f761b4a8f1c593045616b28f0c6b10d662b82803c4590ce936a66d4903c900f401c40351df8922123c59751dd8e16476e292857aa3b318bc35c8700a3af0ec467551c58a4647128eac6270ce9474e24286748fab1f5440351d18a661c02867c5870d66433a8e5c3090cf5472627689e2a24b449433d512fa25e19ea370c7070dc14716240857a981f0c24607518d88fa4632370c6c90c0e0d8c37051c389c613b459951c18bfa19c28dfc58b0c5e184a8dec4850ce146ae18291aa8fab1f5425c45e98b1e17a42d651b9889a116433b51b7889a104a8d9cb7b09c22d0a8d8c3b11fd546be1d091ad88aa104a8d5c237058146a67d184bd097e0e6c8d3c1090049469620c844d0879468e1828674a34302ac1c247f98ad61fe43694b298a662ca2646c6b119194676010801d0239466e1e4865ea1d71a9c87544a1894200928ccc305058d4656230865e8e071af41ba8702a32707bc05751918e1615ea8c7c0d7036146362f98670a3130eac32f50a98b161acc85451878faa201a10cc219041616b2647c6b3191e408a41cc839109946161e49016a30320dc36c517d9026209e4138656a2f31ae43168700a2e72c6c3168b1296ff18ac3178b7ea2df18ac3178b1495d714c42998aeaa2d718ac31789f29e633cc479a86ff1e5140962489024a2d314ec59a51638c1219d2880c0c5220133e63538cf88b031c2c2c051618e4a12e28aec20b0096009288ad1150309456611a8024a2af02a40fe51558ada1fe436c51538c522c628a8c8470dad453e35a89d4a29b11ec2bd4dc19f5637028a3c5ed0b59213e3f7884f0e0520e641c90e09b8318b46e05143839a02ba8a0c5fd0b5944fe11b85b2a27b20dc369513b8bfa16ca89cc06d02fd233627388cc90931824424430386060b1a899d1330ac2159c66e513785d6191a89ac4ed09c2274a899ccd90aca3742898c4ed09de226283ac0bf20e9062e167818a977302d45dc4c4383ba310a56ac23915a92d9e0df8b66983b070c60e4b6d817e2db2896c4591db5411e2ed9046a17b1ae485e47bf872a1efa6f0c0571bc144ae05d9186950f1aec5434dcf8886373a606c1c71819101616c8404a253111439650df823e437a882c6b52209448e06a8c3ca24300cc03c471180ae1c42340c62b0d0141b60e2906c986307246184431819a10c26eec02d1bb936f61718dbc90c31c2c43048498c3621225f2c0b917c920460618810881f112420745478396151a407c15b101d202e373880a8817110420550d78062435a32fc52b0cbd41660e79058870f076c1c34d518bb235426bcc2ef1af121960668864890702cc241450b83b2142a88fc10f20694476144828f0ce9446e22f82eb015d323e64786d6a2330554851511582922ef40c3510f88b2442e1758644a213117c0ef85588cf3081433c4aa38bbe17745514f1d9ea23d943078f1c8b4b0ec42d2510589c6123c26750ff8a4212fa87ec6bf0d6a1aec5d248c9920223241d888d6a1f71b3426d835695bf2c5c1d88ade9013134c404450b81f2142a87cc20105b2093a87bc4990a2543ce2cb802488170e5420e840a8a1f03e4287819a877300ec2cf83b8a0fb03c485947478a4a1c2c3a3505f803a0e6c82f831320f9190e10482668c83190405686429f9b19547e650f18efa1e12876c4e509d213ac58350478d66161c82386d4a15342a436a50eb8e121bf2874c491096540068008700a1cf445c8988fc4a1cb0cac63f47af8fe21eba871c65305f532ae0e390a28fbb1ad426587dd195543160dd80bb21891c4603982050e21435e05a8078a1ab1b341ad50d18a5232ea866c1010ea21da2865c69f0985431e1978802a18b05545b4cb6900b9430e394805ca17f080412750bd8c5a16e285dc62d06ea) (ReplayFast.packedGroup 6 0x13b4439495592aa259c2778880a69f13cc278894c9fe34a4c7f847ed8a82064c83187eca6673e8c25e47ef8b121f7c3f793330b4545f68be86129ca7013c7294815885220529a6c7090dbd339e2718ce71ff14d2e27f8eaea693073406b9088a68f06a437e5345818a0bec23487bd0f414c4601580e10176064c988805ca68707242648e86a683034c5fdc1df17f54cfe17380ae97c310845f0533d8ac606fc895474f80561d3a99dc1c102514ce625883b6a1ef146c87b47218d761c8486d5337849a16ea6cbcd970da94cd6186871c9ab3356402f5333a4aa087414e82c099cf339c41b50cb8c42432c2d8435f86be0c923a2c2010e8a43e28a6c5232299437e0f190dea63317cc98c4c55810e315264cc5291931028629380a0996f187c65b5121816e448242ec0b510b94bf628c92fca61318849844d0d8a36343282cc0e920b10266374809915ae01ea82fc3a720bd425602b909485e70154179479f80aa1e7a857c0bb215d3b760388edc808301047fb533184c21752997c5ab23c64072996c31706494cae06b90c0a65308742d3532785ca36ea897d12f0ce14c96036813b0305481618d83190b1e0f7480e9205258d40ce7348e1502a23a5a423c84720654c8e05480ab0c8d4c8609f8356a63f0d54135835aa63b04cc1ab531b84da0d5a98cc3010c7e19d298bc6950d2e03ea98ac0c70111062e05b818aa627414403d5311a0c61caa987c1df07054c3609c8184a5870f54961530b893212740cd53098b2608bc2d6421984320ac2983c63f05614c160529156a60707340cd51e9836a06c40758d8096c3013408e4afba3d22bec5b05301a5c2009297fc1d103594a7620a807aa1fb43f494e50258fce060a3e9c7d320494bf62a48d20a41348244b351b9a37201ea8a0c11119d90f161e2849b0985401e30c91409f133e247b34f379e6e3d1c37f8f4a88e711cc80352fb86ea24b297cc4510ab53e267c286ff1f110ab616f82aca07f127c81f52f783aa051297ac20b055d396e0ea80f10285394e1cd80249be737f472d8df302aa394a979c129001a1fd2743c0df025137f67038dfd02b63a1a703c14f02a2381a978c60f05494bbe1ab835325db076c0a2527b814649ea975c14106ad4ba6178864aa5c3147c97052e7894603ea972cf3b1eb61bfc7af52e1894e066497092e3a456145a970c51f0a26066401252df832e144a8dcd1b9082923b64768e6ca5bb1b2c96386a4a5b70e649664c43988605f296cc49925454b5e1ab92d581ea1a92969d2c706a54b462d686a10b22164c19392cf820e0092966c315062e0092961c3c525854b1e18c92c69083012442052cb83ba0612964c13302fd4b1e18d8024a58b192c33a500ba01601ea7d7c6b11f5d40063589000a587046495f4b6d82c22db2597cf390ace3b2257dc533165d2bae5758afaa583066428b52bfa05a0c9c18a8024a57b2adc3178ab0a5773d6437f8f38940b1b34251831b0d491c065028700a21314a47d18025021212fa663c525198d435688485590aa6077486a4a058e06281c2988a04a00b1b348025003810e400a95cc10f06514ade351835294070dd450152b589da2802959c1f70af923b64768e9ea5633cec792838d1d992bee576853b15f523b60a88e1691bb2374476853b11bd23be477852f11d54abe1ba8a10a55b07741a850eb8a4a43aa955c0ed01de1a9293fc6b124fd4aa605380ab03f94a9e0e9855aa32707d48c94c558a563152952c6f5035d4a8e28f8510a54307f40d6529f8daa438435a929d8d662d2a90ac6d521c2485241cc83921414a6e29d9150a01f07dc09d8361201d2bce57984e309e2239294cc4eb11ad4a5e590891309ca2d4a94ac9d51fe6226a7d8c3750bbe3ec2949d29309c613c443a5293929613ac4394af395e613ac46a44379a2210da948c7e702fd3fc64aa895f09ca22023edc123126514063618495080614ec7f887db0a014a3e3048f5c94bb1ac435b8a5ca51b1f9c0d74fe38bb6177c4f944378a4a0f1c23d8215098a126c21b86f3087a10d40d28fe30af910de29285850af606947f18436a5170a741fe8616a51307dc2c252878b12184a7f8c53b1fe14a1652986d2a507048c74b5163890a458a940c2e30709404693483229fe312547f848278756411a0f3c1e71ae11f6640088268a071aec9378700899b123c36181230a0613340c487d9035e1f44808527f8d761af451b527d9bb21f1a804c6c50e12402293dc0a70ab949e627988d0a4ef139c5775275823243428eac60923a943ce1e080248b2b165487940a18c360f1c050527389c62cf2938c4eb11f52a6e35d8123153649be4ba84cca2a3177c41c9200991b1ac48a8484da1b63234426526d89ce13b44a5526b875647ba934c229047200928c6c61b231948a63669228a4cf441c2335187876216948c390e8a1cf0b2c8735265818a194c1688716a4bf0c2424486749f771b4c7dd8ff4a49b13c427188de8f8720043e88ff524be12d2281c6c30246493428144258f861092931cc190f561502916c84b0fa23f7a5bfcb7f245a2e1a69acd350e092cc60258b30a4c307ac277856aa4bf03f410e8326a4bb1b1c302525b86d2424292cc36d21212cb629885331659495e35d86bd13012376298853311b9213e42792558b121852929c16d02e206ba928c3c723dd493e00d801f0239)))) (q (q (ReplayFast.packedGroup 6 0x4e485784b10d521a9c35691311132274c4f789e71b8e0f8c4fc89f513fa161c35c862d0b421c9c3ff48998d5a1aa4278888d1132224a857c13903ea1aa435386ab0d5a222c4db89c5137a13cc4dd8dc707c6271c4e189bf0b0e4384743c83d0fc242f26e3c6091995226635686a711320f8c82388949ab3080469fc2cd0b892a465f78397850a2f4a09cc06d029a04e407e817f030e0d841cb828507de07d42fc8d3f0df21bc42c283eb152248646668cfb1b5e1a140df90ae9a7f1be4378858501fa05fc35586ad09622a444dd8685a2661a1466a4a918df21a3426d85c70fce4dac28b46858ac6159c6e3458d88560f5a1cbc14d03ea01b45f7802b00c21cbc3bb80fd02fe0e5c26d80fd27590e5e6ed933d19c10cc61f483ef1b6504e69e080fd277a4c94036814d03ea116c26d8183027212c4257921900560184394873120ee1c7c1988db3190a0fa474393c51b96026c0468da1157a36f46f190e31add0cc601580610e52418483b90ab00a60fac1f78279050a0a2c63a8dab1a3e33ec6ad80df1d0e4cec09593c5017e0cb410082cd012632841988d911ab2171463f8abd0b1a34fc6da86851522183c1cb521997de0fac5ed4139a78600ac9e180fd277a0f8c9928139029a07d435486ab0d5a0184395872f07021df43d484f724321b5441b8801137e270c08189bd1aa2004410f53c5838e3a1a9e1c06d01fa4ef49e084db03064c9409c814d03ea2fbc5db83eb07de09e4142828b01be2f6c5f18bc717862f3c9e1808b159d4f0e10082cd0d561ab43c4824f065e2f5c55e8bf30ca6270a9e0d3bd00da05340fa86870d1a137c0b893c11b122f4c6c283ef005601846bf872f0ac21ea427a53c1896236241f58d7aa77b1aac35693bd136d4efe06a82c6a77b07dc35393bd0d5a44d29dec6ad13954ed605f9166a747107c83a532b82fe0a3c0c051cba76e43d209cc1f5239605340368609166a2fbc01580610e5241dc09c932b015e06dc0e78e8719094cae0a686f10dee0c0433982eb05de0bc46a68d2d053236846068171190904e60fa806d0c122cd48e586f10dee338409c80af060235bc339838d05e2368209cc0fd02fe04e49d651cb8c12472a073c6f10dee19c489280e683eb07d435486a70d5a4cac1f19279277a4ed49d153af8d521a9c35593aea77b175c1f192790d4e1aac66593bd14fa1a9c35684ef13cd4ef635386ad11314eee25889c4a76f1a1c34681d3039e137a9d5c3df015d412e37c86f12756327c0f8854d20954eae37c86f10afe16142a78fb2a4f3175c354927909e24edc66593ab11fa4ee62ee8900a76f13c427693b30bb623c293cc5d70d521aac9468ccb1602176c93c8afe96032c0427988d2a76b27bc2ec89f8a76713b427888f2a7574a342ef85db27554ec627684f111ed4ebe5878b21162f176458b53ab89e22422995c1f507c61a9c356932b13ea175c35486ad275627ac3568fe2a7571aac3568ccb2393472453b532b83ea4cac9d0c6a70d5a268a992c36126494cae2ed932b0d521aac35689bca65703f403686a909da2a6437c86f103ee05fc26d857ea51b1aa4355928d0bba177c585528d8d521aac58acb0d0bb62c528e5c6f10dee12248e541f58d4e07d435689d2966b1bc437b847708ba19c246fc30104be0a620fac0fd275613c437c86a903ea237c0368b35030e05fc1b0928c966b1aa49d584f111be13b459a85df03ee470a59ac1f71671237e47085df11cd07d69d584f109da175c9d781f51996237a0fac1f70bae1aa434586871666176c0f781f5166a4e8423b932b266202ba9d7c4ed01fa1be465f924d00da4eb65a4818702fe0d843f353ab8d561ab44db4ccb8df21bc437b8ccaa7534c9c3384ccb890a21846658cbea74f13c447053a5891219ea9d1c6a70d5a27d2995c63f26554e8637886f7224a19c431e919291df1be4378848703f6161246ec8dd11de23ea9cfc6cb06b5367e2c586290bba367a1d3c3a70a1210629cecceb22794e6e37d84bca73308dc9cbc6210b594e5629383d309794c9e22f9326a38318648e0534785260a54036836e88671aa49a384330c42429a9c9c1c1037237d29c8c053017a0b2c60c526f8a62428286dc48f0d76436c29984e124dd4cce2949332a62b00f498a538f808e33c2392c4ed0e493f963588da8892b12547f24009801202fc02f87310e3e438a9c6c61f0b654e2e07580ef0a254e261ae8bfc904b176431686b910494e1e175932a96931be40d7490b9692242c2728b16a70b0b6412a52b78d2a4ada9c1c0b300bd4e0629384c4899f1a0c2674d979b2e196a9bfc2f10c8d423e847816102aa3a5a9bec0e302514dee0718192a6f33f1c154537788ae14343b653758c8e17524afc44d240522060ee81488fb722043ed895ea6e71ee439f50918d920d8c8484f77819e30f2335c0c30cd53b5676a8f76a40f481c9b8c1cf035d4bde07892f6a6df00fc08e536d819e07f29b5c45507420f9a2f0c5b720fe1e343e685e0a6d30e6c91551478b1e451a19ac05500ae0cd29b3c6f305814d9630e82c0a6c705b49b0c0e9028d4d7e0ed8148a6bb04ec0c2535b817a424c02f475b809e1d6c1235359888211a29abc70908114d5636386e4909b139c42651918a4212148c8535382323ffa1d4c69f0a26145c1d4922aa6a3115c208534f823233b24b3d34f10f2) (q (ReplayFast.packedGroup 6 0x18ec71f8e3b1c7202fc829853708d9513e05f918aa89b174426380232891512e2e8944988ba0f9aa23c1db029551160169428a88711940f654418f7a1d82a1fc0d50eb950f61ca840ca1630bbc22e8644a1170fcc7204c3180d2178613b8e3280d301a471e4257818a19549ac406980d20fb42f08e2d019e11746188e2f05a6081485880af0eba074c0e881cd1c4a38fc71a8e2709920cbc8458256a163178471685c11c820b9471880c50caa507410282d31c6e38ac9e1803b05f642c411145e187da17047208e2d1c8650f4a0e85e0a87b170472086512185178671593c30bc150ee1458e3298631174067903105d638d4057875d05b2074c0e68e251c7e0cbc6b28c310ebe40ec85f9426986330c471e485f8b6e217c721463985ce38bc03982e11c620bbc7218055059202b405480c5088a194c3a591270f5a418c31c863b0c1e1bfc71c8e3f0aba13f42868e271aca064a809c073040a420a12bc25720264192880c65322010d36712834d1c694b5607992d4a873131c9245175a2ea156a9fecbf917ee11042218e391c7e4ff49b55437828638922a2c4c71c5238f40bf856709b638fc22181bf0a8950d61659116a86702f439487c5229605847148d8f088615843b3543189b638fa8cbc443232d50be0588e3b1b1e034c714942d9bce38f40b0914aa857111471d53c1a7821572a14ce3304d638aaa13d41d1c554bce3e487c5210e4bca9c2c07305aa41ba032c065270a50960b88e32a5a7258c12a519f859a0b4c718919f1c5d0196032806987e238ea032c173027611042228e391c860e849b580690d96174403292d2a70b061c1a18e2d1bce04ec0a6832b012210fc5fc8bf7030e0d1c19d833f1c6a452c92487290b6a41849c240698886111471f8e4300d22ea2a11c02d268150862228e42a68302fc02f50c39c620a247194767818a1d9a85bc3431c65323619e8e32976301cc85b495f9c5e31fc71347cd84aa206483080032185109e213895e8c6f143456b4507811a16dc856878d0f5a18dc3078e390a0e2b5a31bc3710ca216dc1668bb10c6e11142258e3b1c7e077c5ae82051c5e0ba463593411c52379c3e6905d04a91f363c690610f9a1ca42f2914b02c23232a0fc6510e2e003c5ae4717859a015c38b53eb8b6e206c9f54507836e0ea4230941f1b1e38a40dc81bf0a0d507e22a8d6d1c5e08145ae541d850638ca1d4c5b7013a06dc71d845507422b5ca0d8e35075235b471790ad0f1a1ef4396841b0825506e0e581c30a0f38fc2868e26875338ec1d0845505ea175c2db809d036e0b341248bf917ee506c71381b9038207147148e251c7e136c284850726d650740a2814900320cac96e82550f1a0ea43de841b0e59507606781710531506e2868e3f039206fc7128e29014a464ca0cd07d1c6530465d48e349037000c0078c10879716d40e9845b0ba238b4166881b18d602bc71d80cf1bce414c1e58e38a0a701d422091cc8797033c6f385d11c5a16d40e98bf917ee506471a90531c4a0f2c1978e37270a258c633505387ba0f8c2e585b520a60cac9c290610e52452c02f814d004e051407a92dca8330f8c06785c303a6116c5fc8bf724f6156c1fd850903f60f2c613834b0291206e2e18e410ba238b416685b505d638bc0398205215a206c3c687bd03a6116c1f1855b0abe15cc71d8655088211bc71c9417883646ba864c08d038e389426d92f7029a05bc254d14b1bcd0f2e1cc8e252456174471693271c620b342138e3b018a12a471a81c7079512a60e990c8879738d42e88e2d0736074c5fc8bf709520f2c91544a9a2da0fb46f343cb8b960e6c1e583c707c6414c96e80f50a1212a2829c14b20a603cc613516d9c4a36548b65415a81a38caa09c38d1c6950461358e32a81f09e4719540da81a38a434480f11c4e070c1bf8e34a81b06e40df8e271c7e502e26d87e68b830a3c71945bd8b8216f2a04c07f0369501e2b385611d75501627884f315fd500e30e8305277950061ba8a08a7ff0dd450552fba5f625229fec4d309b2084a740c643053538067668e0102b23a02957d2af157d4ad69f283752569392e0ac815f02c2392a9fdcbcf071a2f5a4aac96712a94fe69638cd2a7ef050481c52df8a3e4b7a9fac52b086939d69fa8e75084238ea9fac423083a38e240fc0bf103e4d629f9c1550259441e8838076a7e311146b053ef809e0f5a7e9c0b31fa5163602486a90d5616326ecc41d26b2183c3e38dd9081916361cd858ca6b310749ac53ed8df21aac346851115d636129f5c2db239945260e085bf0ed61ddc09491490325358605f8d60a20f441c23453e9885246ba9f3c1f30afd4f961ba8a06a7c7074c0fe53e187d216aa9efc52503ee32fa9eec26305314f6e2928cbea7b311942b653d7891e138c25a53d586ba3ffa9e9c3cd18094f462908ccea79f0eac60253cd860a19ca7dfc6231f7d4f2e76481551d2148ce3649232a7930fd488e53c78f9a1e329e1ce2b0b3e38da9e0c55b23cb146428b4cf984664ae23fdc61d19f110f68f2903c887310f421c83ab07fa1fea9dec23305814eb62bd86fb0ce148661d8903ca263195467050e391f2119446550bd8d4e1ab44fc4c158de21bdc60a50af8bb624224fec9650255274e7f189eb0bba27b244cc0bf017a358a393d1bb0ba9094e100825283eb0e641eb413983ea) (ReplayFast.packedGroup 6 0x63426380f11c4e070c03484db1c7e38f437f85471b9e13f427f8e3b1c7211c47e4418d81e2389c03882ab0386174c716805728be1d2c0c694611c7e1e542db8e4126d60fbc71c83eb1c7613fc2058e36a8c300845fa545f81e603c422584491c7e38e47f3936aa8b316d4721879581e2389c0e185d31c5a015c155801f056238bc1028795054a183c71c8bb128ab0084034843f088a104c2388e3a8f2b01c415580dd0f2a219c3b591270326112427e910d95ae38e22e9d0b701ea03cc00f8bf917ee099c2e6c5cd0ba61a92169c0d321e90aae15582d31c860b4482942d388ba0b4a17fc5d106121912169c2ab05924432155c2c9003e01a471682db059a0b4c7218e311c5e515415582ff0c8d515671682db08ba390a8cfc2db1c8601a4229919ea05336548148e32a88b072ca06833f1c6950662b084430a721ef43e584670ece106c7208fc907d613f471b94190a814e166f38561088614e49c28e31288a39041f58e3722ce506439487330fd61ef42a0881709fa106c7e454458a72452c22a84430a721ccc3de846d0c9a193c7e58e42a70b379c2b084430a724e1471b83eb1c82452c8b88766a70b379c0298561088614e4017916728aa35846848e352832193432993851c86443c71754198ac214e40e481c5037e072c7128e271c5238d4078941922ce1ccc3de90c108aa36f4718944507c65152a0cc14d2831515622a802f0ac2110c6b0864d0ca624ec721544580d250940a247ad837e465a29bc5b705b617143c687bd0f5a14da9f8c44518f638ea978c44505ba41ba8e7c7cb2293159c29c91491c7e110c0df88110ece119c3298e410836390c7e485c309fa4dac2638540a29338dc2b391cf07e645246f38e43005e058432993f0a39f159c29c8e410caa505c237514983c6118417a83f301b644665d49412a18314e42308e391cea1104233508388ba01a417289609bc30b948604d658176315e0b0805c877b0b5c978408f888a06ec02a85390ace193c979846c80d30ef471d853900d2110c71f808f2232379a047c3bd1c7601a42218e3f03be38d40e98c5680d30ef471d853900d238a40478e3503b6075c0ef8e251aca38fc41d8b671c79023e0478de700d2315e714838d218520ee0ab8e3c811f01a471483bd1c7614e40478e2d18ae01c4001800d1c4e07540eb8e251c6a055441d8c4c98af01a471483bd1c7614e462b808f1c5a06dc88c91cd1c7e0b6471a81db03ae37847128e271aca452c8a4872e80d30ef471d853918ae023c71681b700d207340e88de71c4e473c71a4539817e030c29c4c578b6a023c71680ab0152315c6f383f31c8216dc3258e4298af315c0478e2d05b2093471a8de11db6515262bce3d288a315c00190828f1f192472143bd877a0fc46f343bd877a0fbc72043bd811e38b41de80bb1c52073c0e681d11c4a389c71a832f288a1e3c20285bf000e4cee39780609db725948a54de183a2076c71481551c49315e0478e2d2232315c71f43bd877a38e403a808f1c5a446471f8edb1c7a511462bd14b0e52342483b8de11c6a076c0eb8e251c4e13246b2933a877b023c7168edb036e0fa4a228e37229600bc39587310f321ec49e18e4321060b4c1668e2f1c620ef462b5083a88a023c7168057036e41c40388e2703aa075c84153c385b64faa1dec3e30b6a0fa471b8e3d235e106c23d918528ae082c9e185e323860ef2a2bc0a90561514e7e382b09db7024476d8729288a452a88cc08f1c5a06dc0ee81df03a6389488c8e34a10745b471a4edba0c2039483b809f011e38b476d85b50b8a095400894531c4a0cbc71a81d103be38a48418e3ea8a706dc05581d503ba389c71f84471c720e84549ca9308313b6e83b8091011e38b40db94531c6a3b6c71f81dd03a6389488cd1191c51514e0e881db03ae077c7148e251aca38fc4028447098e4dac71c4edb8122027c0478e2d036e02ac29684471c720e849b5916d03aa3b6aa26cd951bcd023ea2d944520a6023c418c0c1017a14e67148c311bcd0dce1c68e28811f38cc13b808f1bce5164a2b8e3f1a12014ca2f80e520ee514c1b98e28811f517c83b8831036e076c0eb8e251aca023c0948e43289a35e21b9c1b7039e07340e8878f1c4a389c6b28e3506e604a403881930a7241baa2fc72928b65166031905290635044715883120a51e3e0e781cd1c4a1e3c71348318bc2379c016832b017a0174394907728aa38cc1a18e2510625162a2ac1d103b6075c71494551c495176221918aa8af077c0e99456a88b38f46ca8161039e38a2047d44503a238a4047815528b717846f354458bc2511403894599c4e0734a2bd4531c5151166f38e3505ba06dca2281551c6638a4138826b03a638c47158e3f017a00b4225918aa88b379c71a82dd28a638a40e681d31c4e38fc2259457005a38ac1349445017a38c2a2bc1d31c7e112c16e8055036e41c405e9053a8a238c2047c5e103be38fc22581d71c4e379c05d808f20a5514ea289452a8ab0d647135453a82638c2a28c2711c65511603881b722f751148bd408f8156028c6f3808f05ae0b741688e2f1c6a38c481881db03ae077c7148e251aca38fc0aa82691c5600b402e872920ee420e42f8804a0a73b7442fc4c91c79141e0578d6d05da0b8c7178e2d1c6201cc102885f017a141c841453785b610fc22d844f08aa))) (q (ReplayFast.packedGroup 6 0x18dc1d380fa825f01a409782e123764fc40f44199880e379c09585bf0e5e1d7c81d82ab079606647188091025d101e09587610f7a30c41f883ed1c5238ec71b8e3d0ace43048e78e31025e420ca1041998556066402f43cb98c60666003824e825703c4712802100d22fe45fb84071c6a0f2c046809d039206ec0e08e3f1c52389c61880f701f2379c0cc8e2d02560f9c20c8c271c76363c721847187de141c720412b81e2389406e84c71b2a04aa20cc12f1c620aac010806917f22fdc1f385b5184e0954721878d0ca61ef48ba4199811a0bb40cc43cb81e2389406e83ca880f03c471280dd038e0f2e09383a985fe51321bdc81b10310bfe618883b1c5104be0788e2500aa0aac06e802105fe0b9417082e305be390c7168e351c5e071c039812f20de14e471d83ef1c8216dc33c903b07e21d7c6f38d9518990bfe0788e250556037403480af12c202c406a8de71c5205540dd81270f3e0bce2df80031ad1066603480af01e2389406e802117f22fdc0e481bb038238fc7148e27186231bc07b8de70b9a0f9c2638d9513fa452a0c4c1891c620664152d4511c5907a617f8e42833303c471281c700e60154155832f033210fc22d845d183238fc721914520d506660788e25065e08140c48e31038e01cc02a82ab01ba0084034812f0f261e9c83782a506f618d472182e5210602bc6f380d51c520554806418981e238940e3807300aa0aac06e80210312389c1798e39075238b419781e9025e41bc1c68441088e38a471d8e3f03323f0a0f4c43f08b611747e28e3f03d2390a1d4c1891c4e03e407b80f11c4a071c02a801f17f22fdc2e683a9015a10fc22d845d04ce3f1471f8e43065607a60f4906a87532fdc5fc81891c4e03dc07c85cd05e638e40398021003e0f9c23884c708920ea4721832b1af10bce0c48e2701f203dc0398021003e2fe45fb845505e638b42e683e708e2131c1d4832b1af2390c22586371c7d0ea60788e25038e0aac06e904d0eb21d7c2df886703d21cbc1bd838d1c5230c46f383a9190e0a921d4c63519ae390a179c4550312389c0788e25038e01cc02a82ab01ba0084197812f0f4e41bc1bd86370f2e38fc3c4853f0b7e4132097d08720f204bc5318678831303c471281c701ba0ea40c984fd221a03740788e25038e0ea40c982ab00e613f420c81891c5a0cbc1798e3f040a00841e583e7098e1c3c832840718050f2e2da87fd1c860f2c1b9441988b6115471f84ff1c7106260398189083211c60788e25038e0154155906f1a1238cc13b826b1bce2864715441981e2008400f843f083235e42e8831b25ce0f9a20cce43089244321d4c0f11c4a071c039805505561da43b58d09210e30641d48e2d08320bbc72184451c760fa41f88e3718ce379a20cc43f01e23894010801f00d202bc20c85d11c861114a17441984ce0f9c19584c720c90ea63b49079040a0636197824e81e30aac06e802101e2389c038818d08e20ea472182e505de38c4716883100ae10643d58e3f225a45fc71c44198752390c07a80f317f22fdc61343a9831a0ea471882df05c238bc71684190f0a1c5c2da90ac8e2f06341d48e3105c238b402b847101e2389c03882ab0832517c89385391c760b8c71a80f3015a00841f38fe707de38fc72086ff0b6e2aca20cc0f11c4e06341d48e3105be38bc1708e2d040a11c405682ab01ba00844339063054a064c307841887530ea471687171bce014c0788e27031a0bb471a82e71c5e20c406e826128be307238bc18d075238b417687171c690ea6418847101e2389c03883a91c7e112c5498de720da16dc845506d9062427ca134a9388e203c4713807105561e568c593c3005e39041f58e36875320c415583a9088a38ec1f483f107de38dc6f38e410ca2174e8498c66875320c4238818d01ea03cc01083a91c6a174c6f3871798620dca2e9c47101e2389c03882ab031a02b401084db07ce16d48e643a9906202b4052941f1c8217041d44471831a02b405280f11c4e03d40798021013a07140dc81c31c7e38a471a8ba91862390c1d4cde700d22fe45fb850709b6390410783e6831b03c471380f501e600840348bf917ee174c7168471015e063472187951c722a4c71480d7287e38c438b81c51c7e136c1f383a9041e390238bc06908e202bc5498e291b1e0634721943f1c62194c22280b10ba638b40788e2700e21c5a549c7951c720634721945501e2389c0dc87951c7201a423880af0162174c716805700e20aac06e802118321dac5494795831a390c224806908e202bc05885d31c5a015c0788e2700e203cc15580dd20da3f9c3ca8e3ea0db0634721844907fa01a423880af0162174c71680f11c4e03d415580dd20da4f0471f418d88e2063471a80f501e62fe45fb8c2725d141b602b80710f2b07148bb44718f2a14e42384795831a38d43ca8e33067e50323cac45501e2389c03882ab087e174c716805718321dac06e8e3920da116c71f418d831a03d40798bf917ee309c3ca441989fa106471c4795804206343ca80f11c4e174c716805728b2037400f82b1183a38baa30c4190826147428954598f5638fc2238e39225b44b4a2447ab89b651223cac069016214e405784531c750636034818d0a8f02c429c80af08e3113c71d418d9c8603c471381c30ba638b402b807105565164a2f8c190f56) (q (ReplayFast.packedGroup 6 0x4d02097c7810e610236152808d00d216dc1b28e42811b0a941a68e43012e01a420391c7015e38bc04682e3215a38d43c49061228a1ca404b8de7229605340978d94880f025c6f38069015a31ec71d864f0a6e081471782b3040238aa1a6c06906c90d16a188e2483d300941cc83a11c6e4d6471c4097a186507404b8e431c5607a42e08e41106208045ae4097812e38ec0698069089e02bc6188e2905e2504a04bc1e9012e38946188e29011e0e3471a8e3302e642ca04bc345012e30c471481bb059a015c2e08e410caa20c48cb8e3f00d60d3422291191c850d3616680571f99025e6188e2903760b3402b88310b82390403a8097001e38e41d084551c7a055c3b387c925e641e42638a3d0b890d166188e290ace38f2108ce310caa20c422e84551c8638e41a28209042238ac6c58e2e868b115471c845b1c7e11747218831011e099c1a282d328b50d160e481cb06990b4e029807505a210fc880918b1b46009c1cc80248257514422d805300d238c416983e709b638946ca84191a120d1409580ae868b14e417682e705de38d47178e43038e01cc97842d3873238dc01783a11c72116c29c805f103e19543298e411c860bbc16943399c623234a09412b880e023c0348e311c6604ac0a687831b2904ae39490ab011e121c71a83391c4a0d0c3c8812b037a38a219cc7292156121c71a9077014e2fe45fb81c702560cac1a28339287204b2095c0b1014a04ac13393fd1b1e0dca243c0a5067a099c7d081ff286a38ba203d429005a0f2e058805e87530b34418808f00d2342483c914b079605346ca832b02850e9e3b383eb1c810df672085c31c85049671b802f08c20164387881f1c720fec004c7330f7a1ca483b82cd106201a49b583eb098e38dca0c8e3f09b638941798e350e1e0024092905d1ba5049604e81c10cf2389a004c02f0e52418439582cd1062014c17482f11c5e390c0398797088a1fd400481250e210bce71281c722d90b4e39987bd08820fac71b8da3005e207c396864d0f1d0aaea1d8e40811b379c4188e3105c238b41728e430b6e0b7c71790ad0f1245141718e35017638a40469425025f023c03481450286136c195906b1c7d02367128d95106238c41708e2d05c638d419782e51c8616dc16f8e2f215a418439487890b7e023460481268257014c7d086431c5e38ac03982d5005a41c207cc0d91bc103c68518e2c81231dd46848d64811f03c4712805505562fe45fb812b011e16d4048812f1c5a17442e48e431c8203e4713807103820b4c84687b305e638d4a288e310ca20dd431d42f3811e04bc716826102560cac034837c85a7023c0978e2d04c201a42a340f981ee03e42e6412f825e379c04785b502560cac0788e25065e0b4c71a808d038204847138c7f1c5e285c85642d381e23894095832f1c6a0aac04785b5012204bc6f382d3065601a41d38e3118f638ec29c8bb105e638ba1d3c12f1bce024404785b5055620c440d91cc85e731fc713807123990b4e17182e91c6238bc4188bb0825f04ac0788e2505e607a4034808f012203c47128c311c5206ec09782d31c7614e42da8bf917ee38cc1448283051e38c47158e41213e507c0388e431c4e173c2e587a4825f16d4171826105d238c47168e2f1062404a048c0911bce04ac0788e25025e0bce71a832f03d31784716412f8122379c21f806900d602bc1788e4307e250aa048c0f11b2a04bc048914a825f10fc095832b01e238940978e3b088211142218e391c8638fc0f48e2d065e062655e8e34825f10fc06e809d01e2389439490770252131c0348e3d099238fc09784870ab504be3949061012210fc03480af025e38b4176933f1c6a0624717412f811e16d409580f11c4a01a419790ad1c6a35b4717408f81e2389406e8021025e0f9c263808f1c760fc46f38d9505e60274048812912ca0e9a179c021025e023c71d83f11bce0fa471b802f01e236541f384c71c4a03741798e3f039204a42df933a85e7023c71d812f025603c4712806905e638c45e280d91c6a46ec1978e2c85e704bc0478e3b07e2379c1f78e4101e23894034883105e606ec0e38e291c6a363c5d485071c85023e09780f11c4a0aac2308539075238fc0478de71b2a101c04e81bb038e07047148e351c4e36f4718863507d638dc8b387330f7a1c3c234841b20ae39d2387c64d0ca62ed47214679805e14e440f84691c72106c82b46359bce14e4720914b0caa424a203c021025e0f9c078808f1bce365429c84c71c4a037417fcedb0251023e010812f07ce38f426380f11c4a0aac06e8c3107e60fb417f8e291c8238dc0dd8567011e04a4721876121061ef43e58e31229243021d4c53908c2008409783e70946131c0788e2500aa0aac06e852d0392110c1798de718620fcc17f8e291c8238f426f857d1a9e4bcc40885630d8e218c2ee886a85e7008409783e7098e03c471282ab01ba0ea409482f31a9d0ea60788d94825f03c471282ab01ba10fc22d8455089e38fc71c8e3b039201d429c812f1a9e06661d48e24825f03c4712845b10be38fa095c0f11c4a0aac06e812b087e116c22a844f1c7e38e471d81c900ea14e442f870e825703c409585bf0e5e101c6f381991c5a04bc7188d95083114fe6338e36883320c48a543a787d236548b38e3683d303c400f84450886390c71f8d790636) (ReplayFast.packedGroup 6 0xc006805d0e5241dc82e8126801f025c6f3808f1c56080400380b101b602343949061049e0cac00790ab033238c4a1a8e2f0b8a002471281e918fe42540e08e26801f023c7158201011a1ca4830824f01b6001c05880971bce014c090800f0fe902360478e2b012e379c016808c811f002404b8de71b2a023a007c07300e2003c7178e2721ca093a047c1991c62036c0f480f104121ca439990610f7a001c0048e25037638a46c781c91c7e070471380db014e025c6f3808f17f22fdc63782111c6e19e432a865306fa1c3a108c04f073200940ff820d0b8a13642da8a968413001c0588097095103c6078800683d3002471280070162025c6f3807300e2024c7178e2721ca40320ccc0db0012389400380b1012e379c06a8e2903764034195812500e601c44af41258012389400380d51c5206ec078c0b1012e379c029916481b7002471280070162025c6f38e35038e036c71880d51c520554078905301b70e2471a408d8796001a032c1990013001c04b8de700120354714806502c238f2032c0db1c5a0234830806506561e5c717800700120acc71590f920b638d206dd0b700cb00241528069011e050c04687eb000e002406a8e2901b238ec03284c70162029404b8de709b638f40c38e3f037e373c13e83851c5638d41bb837517fd023639480070012035471480b1012e50b2004c06509b638fc71e80971bce38c40468e2d000e02c41d487c901b638ec221856108ce11b41d387671b46194c71b8e411c72390c13285c30011036e718800701ae38a4719838d1c6a0cfc5b8408d811e01a404690b7028502367188065000e029404b8de700d22fe45fb813b09ae137426d8e3d042638fc1338d790b6a17247218e4108960b44a1986510fe618ec37f83851c690196047806902960514032814d0656001c05880a7012e379c5fc8bf7011a38ec6c780d91c52061c7188343067e0d1c19d8e2d1c6a492416681bd0b6a1f32046c08f00d2052c0a280650656001c05880a7012e379c5fc8bf7011a38c406a8e29030e09c419f8347067638b471a924905b206f42da837a811b025c230808f00d2051400382f5284a036a003c2d3000e116c1558e3e800f025c6f380071b2a02340f48e2d05a6001c71281c71c6a072471f8ba91c86082471d8653059a20c48498344800f04941048e3b042202340f48e2d059a025c6f3808f00d2052c0a2832b029a0d1439490610f2e093c12a8e2f000e16d49b58a97015e38e471b82eb080e390a1a2c0971bce1064046412587c60d1471a82d3041238ec10880971bce02340f48e2d106201a41b98e25039238fc5d48e3d1b2a390c283914b1c820fac0924373868a38d426382091c7608440f48e2d011a20c404b8de709b638f471f90290ac24e141d48e390f92119c1d38da2868b0b4c0e381cb06890b4e1048e3b042202340f48e2d059a025c6f38831011e01a41b98e2f05a638dc01782652316206c3948075001e16d483087eb1c724dac1278455065635b471a832f1c6638940a1868906ea1512169c3731c5e084404681e91c5a0b3404b8de71062014c03482d320de01d471c8455015e0bac72183790b6a206a1bcc1e91c5a0fac43185b71c810dce108808d03d238b416680971bce20c4029807320de0b4e04b8de7011a07a41d48e2c84cb00bc9a04209842202340f48e2d059a025c6f3883100a601a422782d3015e0bac7178073041241bc684826484130b4c2278069015e0bc471a82eb1c5e07a471681cb038606f41048e3f1c4e38a43cb896321910b9e0dd8e2885a70b4c71c80751c86113c108808d03d238b416680971bce20c403483ef07521e54720881d0ca216dc283863b06f238d2169ce43042202340f48e2d059a025c6f3883105a638d4173936b07de390417993eb09b6072c71f42e783d2023472182d31c6a084471682cd012e379c41885b510361e54a0d8ad685a7113c10880971bce01a42384211811a07a471682cd012e379c4188069087e08441798d951c6a35b471782d31c760b9c72183e91c6e00bc02e83ef0e52390483085b721590b4e1698e3f011a07a471682cd1062025c6f3821105e638d42228ba91c850b9e1698e3f011a07a471682cd1062025c6f3821105e63042169c08d03d238b41668831012e379c10882f31c6a01a4221844b088e38ec7218e3905e24222108c0971bce02340f48e2d011e01a41088143028a0cac26d8e3f0886112c2238e3b1c8638e484482eb1c5e1e5c830872904cb319c1f48e3684230234047806900ca052c26d8e3f0886112c71d8e430e2638d4719817106e50486195808f00d2053409094368413071c712832b282907a610882ef1c8602341698e3b0ca611141738e2f00e60bb471a82c91062025c6f3808f00d20f94715820903d238fc09585b507c609940a58e25038e18e20f4c0971bce014c04781cb28ba1fd401387c503d10f96016820300be1ca4855911685a708441738e2f05de390c0468831012e379ca078e410ca250447158845090e183c3ce8e391a12109c29f4211842238ec03490f4855710347194211811a0bd4034940f1c8202bc10880971bce0234418808f00d2174422d845507ca390c71f8e3904c609740a582ab05a5121e16582fa881b5114155c1c91c490236718808d0555101e2308e75103e0e549a086290e521eec206434d97b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41ba3c4c78d0f11302631085fb18124c2480e4c878d46126c24e926919391f561d887d5074d31fe34b86a10ba931be0438623234930c69ca869f196d30b62a793f6983b37bc0ac8e4e9833055c6f44c09981216aa608c6a10d3e04fc07d4c099946090c2d94c0387de4f825f8d2c717e12fe603884ff088e498a5fbc22722b12fc6366904127f12fa624b8d2897b30dd44bd4bc5978a3b0c3288ee0978b19543278ec697632e142778b20975718049cc4ba784ee0d6a16ac2d905aa3bfa5d2c2fd20f52e8611b913a973b50045554b778ce60fe433b4b758d2e1a3c34e86a328a52d9e079944696bf1a8434b869d0d463f1c881842f0ba9211e35b86b114711fe693f86c314bd0e2e423838b0ff12d7657d8b76913b06e444e47818d721e022e0c6070b8117360dc85cc96b700bc048418d85b206325aac1bb27e52cbe35d91d0965701cc9c84a6383a62fa20e1c01f14c5062e0e1818a8f57188c3d540d98ba242c2032c0d900c92c061b38cf893fb4a349d7481580524e0a0b7c16f1eed1e4622688148eaf116489b474982a64d0a3a1c60924bd1d0636889fc8e7b1c248a6441583aa40821c3c45d0dd22b5c9bf807a8133035c3c8405b8d3217c434886ed0dd619c41f885d522261ba48c6841500f60e1c24283e30aa61d5c33993130e82016c04c91030e86183c3a490df0e79133627284cc95db1b3482f4ab986364b5a549c45f21a92a1e222926494c700649704a3d82a6381a50bc6e9207d27f635890fc92c713b4926495f8c4246aa467c31923d523367408298868b14341a248bd80963fda44ec0b503d921ae0e0937c90c700841ed814690bf148c2c286f3086921460eb8d6c8fd3055c5b340b7816e1fa403b48458a421c242bd483b822e04242ca48318a46187c23d83c9086920a638591c490470ec4276939c903f14a40888cce903b0e3c8aa481ba31233aa32dc2f508c2196a40cc5331045058e09181628ffb18642fd93a48fe743bc85c47d9952e0fea3e6c3cf09811ece3118cfc885b10b491543e58c060f9232cc6590da91eae1e487a78c0644fa3d2c6030a8d1e7e290857a8f2b1aa484c479188a6026a3c7c4eb25051e363c68ba10c5e2e9a3c6c62b0c5a2e723c4cba5175a18a45d54783a79638423c0c58b0c5e16ea2cbc59705611dae30e82370bd20a7c8d5475f8792336a3accaf909e223aa3a2c62b0fb240f2396d3a90cf5149e29384bc8e2f2cbc79d471181aa07f2387c6190b591a2675f8e8d02aa383233ccdc10ffd198e0878cc28cbb00d41db937300f1190e1fe92d88c77139c85c463985e24c3a31ac1bb03d91786331865d0df9173e0ae8ace8b9b056c98845cb8d420c6c18c901d2135170638393cc8a8f0f249c64545a07204fc6d3453f822a041c2ca453986423602048c091267914de0ae866b10522b3a283c0e10e9d140e0258047036512a602982cd20e1128607784a08483328c12082a4890f2bec5c4447f8a964b7a238c3672571115e35d91d10a062a1c428814f2139109665185ae8833119432b440d8c361c2c7dc44078c3a08d48cc43e5a65e478c651901d24350f2e966832687533fb42d743a7876216820b1c6d902c61d8c41f4385860a1874430437d84664e221bbd0ed06ee13c42798aec86f74ecc580437988ae36da1bbd0ed167643b42778af686e714bc5aa4349965614cc5ad434796be2cb45ba4339867223e446c84e111d10d160ec847e868307640cd433ba0660cec726815f1bed0cee0ac81531bd90ce619c924d119d0ce627688cc866f22fc46184ed11950bce70f8e230dfe385a173c403084a1252169d08f1c010ace18b810719bd0aae1e39380854b18842d842538d261a54659421181c62ae2104c3ab07fa31520f4c4e32361066619383ab265106261b88fae825b0eac673412b83be156a093c23f02360c9a092c62320050486350869306a503c63108237228d036e22181cb0fe9026e1788d54812f22741ba88bc811f037c1978744811b1bd40da406983ae4bfa032c2e51859003e2148cf1003a46da004c0c317e1001e0038e2d28a20192003ce33001e0b6471a82db1c86001c8cf8e3b0012389404b8de700d238a40aa809f013602c40468e2b005a436439787330eee1ef40478abd1c7e1594408944320e9023e00780091c4a025c6f380691c52055400380b1011a38ac86c872920c241dc16c8e350136029c5fc8bf706560d0419b812d04a6131c2da9248811b003c166827d1c6101a600380d500cb38c400782cf1c6a0b2c71782d11c860b347168c8d1f69003e00480070162025c6f3800f011a01a46c78443088a019471f8e431c5a0bcc0c440699c5201a4718808d000e0e345b88e3480d30234007809d0012389400380b1014a025c6f3806901b203549f88e3b1c52390c221806502aa38fc7168abd214638d2046c00f06560234716809d0012389400380b1012e379c6ca900c811b001c0328e3b1b1e036419c8e2880cb025c6f38443088a38fc72185d10255003e03280091c4a023c173808f01b6003c716808d0692001c6c780091c4a072471f81c11c4e025c6f38bf917ee04ac63785cc811b023c10487292156002471281c11c4e036c0078e2d011a04947188c7f1c5e50a4049c2032869023e06d800f1c5a023400380b1012e45ec6f3408d8012389400380b1014a025c6f380690126) (ReplayFast.packedGroup 6 0xd840998105030516ae9108869050618642d5922110d21a4c98d4c0384764e22575c4ed09c62b1a04ac17d0c320f9400c85d723c61b443af85cb0d52405c36585e90b1e0f8413191fd01e20f8c1d58d9507da08ec3b68627180602546978f97091a0ce4575892a812b1bac04a8cf4997f04149644ca59612139c57c4aeb9ff2400441b8ce315d51d7e2eb85cb0c320f248c2875f0a8e11f434983e527ea0fec141826d26424daa5acce151cd2056c7664b3d8a5e2e02597c09902fd16662cc92aa95ff13ac4594ad59ba64e9c5774a9395262bc427588d2952713c427188e2951f12143858cad152e116c22e93ac9503139c4e6497591e213b4468417d82fa266c1be893e82fb176c0be8969933a0df44a0496380da0d849ae83df2325237e28c86fc8cb7335c5ac4127824e196a467c477091202ba41dc3ab1fd51d6693b8afe85e70bcc7c485d31e61046e37b86f10cf5042e08d810a8c87156c0ec85168c7714a47dc45519c7a06d22a7c04f243905f61f1817c89a3153c2a88a9287070e0c44584eb136d0e0e27184f1111905f64b483e102fa121498c818886371d6427184eb11b506262928c9f197d05f60c4817d15aa272a0bec31b02fa06241c18ad5241a27844dd8fc30c4e190a0c4c17d06360e0c2688ad5241a26dc7e188df0c4e0622268c4d1063718ec18d8ad513a918ee56a89e886370c6c47583830c7620fc3f883dd0d962b544e3889b0d5625d40f5924b13be1ba424c88cf10761a9218dc3dd0bae25a4365826306c20c6c03693dd052e0c14934892a89a3175c13184e71ff220d43eb8fab0d622134597853306e2189c63f84d091d7258c59e84f311d5258e27392708c873fe441a8fab106e204c80091fb0a5a2a745478643250d237e1318ff9106a3eac1ee8a711f8625d4313939f200249bc97b852d21ee2a02268d39f023e13421c1c17d07060d744b189a513323fe441f87f1110e3ed44ca44cb87c202ba0bec17d12d10e0e56a896902fa258c1ee82630d9616d4326832b0bae3c2c1c18f2527ba0b340338255258e41e41ab879d02de3b3406082fa8707175c1318305123e24ac265892282fb0f7413185d706c201b446f93dd061232943659051070604dc1ab817d021a4b1a652c36104c60d441f08f6e92df077c0574969994a25a42ef85db1fc60df44b74ca592d2177c56a89a08997123c29984e70d96132a4bac5290d464b1c1e78ca48997132c350812106ae0dc408f90da89971ac436585d50c4e132c4ba90a09f8714a413186cb0bae17547dcc69f107612fa7dac53324c13eb67d68b3909d623da7d6c4f309ce239a0fdc5d702760d84036935d03f607cc9d5825f06a2413c14c4fa7809e0a527cbc36106363dde61080248217042c012454b8a3216142bf854b1f65374e27584e311a10c6e18d931c92d325a45534ad58d96447c1898dd306ba098c1a9835707c64bb2467c6ab0dd2126446784c1079e0f1c1e0930092d3266c2ee93d506fa4e2456a83dd12d10dde084837695732ae49774f6f826e02ba621c317188532ce2a48cb2988714940fb8c5b0e8e10349c793151886160279ac119190e43fa797c10f06ce0602790c0870a5606c2390c1230e41141629585049dd319547b84ee1805a4312714ce9f1c2e055476b47f398d61cb2261c4e70fe508fe2618e29093a126c11f822d00493b6e0e781489d8f14a467684bf093a38fe71f81b28cb708b47d141ef8cb6197a0a5c187030607bc0a54ec39cb6481a750c11927a91fce29787f2894b145425291b69d1f08747fa4e81867e4d7a403c29d05ea407a2d0c3b1104619f433f88070b4139d68eb913c9c9f0eac8ca856c8a0b021c62a81b307fa1412726c21d08e1390e31180870589170630e85c09c83032c1854e3fa60606d271ec115259d38ee38591bc9c7303a40a24e37a5aa05120b1c4eb02c538a671483269c6b046464e86a3098138ce08c8c9d0d4612fa717ce2f064d38c62728fea9c5f1a8c87f4e2da69a1a5487f4e2ba0c21ca46314e118bba3842714c6a30985389e1198c9c9c4b1aa431085709c4704649054e118d66384270fc629133d384631486589c0f188487547af86ea34e21c8c7af072125964b2886a9c03046426086a3064937de07e93d69bdf18a432b4b758b0e17642d042e985d22dd268ac5ff079a1b7c37986f51a2937b62ff92250bfe1b7c34985ae9bd318a46f3c6130cad37867bf8f6f0c1e3c824a6d26d12b2138c4a64dd380424f5456a93888907107c2414dcf8dee1bc43384dc18c9e195479a4cdba2060b024ebd20f19b6275a6dbc6f10df215ea6d3cee90ace3e5a423c6b5108d368e29084c486ef3e8c261433986ee0ce26cfce891d420e3474743bb896200e41dd4d958dd21a94253c4a7094a00926c7c1bb0cd5362e222865308d935a62c281d30af535563598d9e9a9f3e9c5c28b5309c22c8217fc15905fd33f6271929890671164209407180e220ca67cc07120a9339e264886a99bf0b3405e800126b5174e05e85d299b727a429d89ca99af479c5be4613883a184a661cfa51f5a1c0a65bccb71dbe15847cc4cb78ac63e62659c49f09bd28de4ea84e3138d228e6598a371156138c4514a3789ca13c451b4cb39142287c2758a2a97133e543288f2e92ef2c942778b8892e325c44bb85d912d5323601580bb02b601723c6c0730596)) (q (ReplayFast.packedGroup 6 0x468a0f0c0690312175c2d2837f02621ab430e8305070a08cc5809403263228c433d8675058e2d7c158806b0dd60c9c00f80af01fa06840d287a707c6189c42381470dae078441b852d184e1f44800848d0fba12d457c45a5826206242eb861d060a08cc252c3f1146104c60c480690da2175c2038197026212240358743156635f20cbc3050c3a03c411b82f28263062420385d7070a0c1409886750c4e065c0fa883113ee176c4f841f58bae21340fa8cac832f062418285d7026219d4313861d0cf61bd4203838500d21b4498c863d015e299411381970b4a12920cbc197094e1c62252c21d00d2267c25286b11ff220d47d587008b4b2acc036861e894b277c4e389b5230e27c2098c1311336176c4ce42f3a68e3e84160413187c6062423b84070bae0e14182861d00d21b448d781310a3e299411384a70c864a8a098c1890262175c1c282f30da20ce403685b5060a187432680690aa60dfc53292b513ae3cac79e8e1904d6337c78a42f3994a13b4939413187c6175c0348189060a0dfc1c284770c9a04c4057855b059218fc1f883e905e62692098c0690312211c2eb86d10c3a0c14532821d070a118405481310a3e129429686d7106e20047f785a4826306242eb86d100d218741828a6508ee175c1c2830507e201a405486d10bae2c1414c83dd06de2fdc8c98105026244e2582c55304d6275c7ad4407810a101a559c3fb07ba0f5a532ccdb268d20c64188fae9463336c14a4a17860a187416382c3044e4c1a502d3ff156527962ed88e092eb04d489c4759a3861d622d5c6b30b5516be2eb89748313062430c85d70b5e246a4bac23b25a1258e45284f114410d261a4853122d1248608c8c871a5506260c489410bb624fa426c37b0bb61ff2418c069173a176c9ff47fda80a25d23e9c1191c020c943b5c3cf07824b323afcff30222326424e814a8d031dac11c82290ebd12964678197094a4b7a0c4c681090a4c641f081888f4f1b441f1833906ce198a3b5c32306520454966475f9c7a4b34192470f87ba38f22d2ca6514e62a642d28a9c8d0301a497d893d129221341f189388c3f0f8c19c40a18142344456b45cb8c3216be11d92d10e1e1a8412245ab8d6a1adc51843c58a5204641e28e33097e127411845a9847611c22c9cb650a5e2d122acc1d90ab5151e1ba8d1c88b31184959438786ce1ab469e810f08e21a74621429b8b2a175212fc621058107ee172829282fb0a6c19e829482770c243fe40fb847603ea034c06902fa0f3429485d7035a47c425e412d9a5247c40d6408d8a524f4a034c13b00d205f409685dd03f6300c04689be83f705f4601812d0bba04ec0be81fb04bd04b6034817d025a300c4e1412d82fa300c0be8069027627ec4e8812d124d097e4e789f7124a04b6096813c83f704ec034808d02f904f631087a6811b47f42eb86cb04c611749bf8387240a364c046413b80d205f41f18641027604f40fd85dd0a8e1564278825f180608f44cf89f7135e276c315840308b115660be83e303f6177460189be8a8f300c44a41fb82fa01a409e813b07c61904601899f138627ec44b916b09e2097c11e81fb08b346bc7c7425f8d9a187c1d483e5027e32ca11ed1af188d04f60be806907c604f411d8237124e1774492413d82fa0f8c09e823d0bba4e242eb85470b22267c4f189af13ee1a044ed89250c42070c1f2423d80d204ec115938900d205f42eb8547027a164411e86210b660f941d589c313ca27ec0e189dd03f61f4a11ec069124d04f60be86a90bae16b437686cd0b5e0f441e192c70d4a135c09e422ba7622c1427988d683f726c44cf840313b904f60be85d70b5e1aa42d686ed140a407412d86cd07a20f0c963813d06b504ee09d83610d9a05f435485d704be08f411581fb00da4c940c284a109be0f7c1ed81d3258e2fc42ac8a1718d616a41fd425f86c2175c036829704be258a1afc31302260d7a1d4cad7106102362c786cb0d5217541f0808c867703bc5b041ad8b5e16cc34f939a827b0f442eb901d19464c24815821a81f7175c2d783a90b22164c0854095814a02b4245408d8d964c8c9bf8e37273d01a60be86190bae01a443084851c76172c3859125011a1aa4385912f08b2402c663408d861218641f286cb0bd20f84131827d015e04f41ab406982fa18642eb91e307ca006403483cd1f460424260406982fa175c03483050c322e841f4867508ba1daa034c17d012a18641f2802100321d7c2eb8ce319ea01a497b80e9027a023407d931502de06b2046c48919e24a82034c5d702fa172c30c83e50042025467a86d119c616ac19c91e31a5e00643af81c3124203f419d806901f601ac1418277223a4c5414485ad0cf61a4c046835b2552026a07dc7d9014e4aa4a248d2480d305f43af8ce30bae18648f183e5004234bc2e581c3124203f400c8cf11b2a065403480fb262e1a7c98f90069b2b175c0be85cb0c320f94010809519ea1b4467185ab07ea12243af91e31a5e0ce40e1892103fa37f4443433b81fa154c7ad88dd07da0cea697ce3d27a933d60be875f0c320f9401081c30bae478c00c86cd19ea0d74251813f19c6172c9238545032a3f9c07e89209a4b4704044808c9243221c4d289211a4a247267ac5d70b9618641f2813f19a6008400c8bf10946478c987854499c705f430c83e500da) (q (ReplayFast.packedGroup 6 0x1682535c0c51b151fe635a87f894c71a3c5af45ff81662a5225ac5fb09690cee25d833a870b18241c242538bfe094a52ec0d714c5070e01081c293b70d2c5b3408f80ae023a4ecc4411bb126760108aec895302f42544975806a2f823f6c1c50fd9141e0af8506801306fc004490b9526242a219c0c90865254e06b91ca8e9f057c3a7494f8da20dbc07d8f5c916f4d8476148b19c864a2c62a48a388e203ec2fc86d106de3d723ffc9f1130e29444f6458f936225f452889b4895f4d84996814688e303ec2c788a31602250c2d4911f1a7a043c238893f125a1a8c186821d0472162435b8c991fea24dc3ff871d095e12b42fc92db1ce5228e2c780fb1146250c2d4911f08e224fc496821d0d6e3eea451cb010b1d1f767508119190e24b426086b7075610f449f823b258517b62f692228b1f0f8c16c416781fa059a16cc0fb05b2250c451858f12424a4a16cc2d90da208cc3ee8a6506711f7616c80f104660df453280fb108e1b4c41a8fab0fba2a645048a8523da2aaa3eec0fb108e1b4c41f87f1106a3eac41b87dd11620c0c5398a0123da29fa181c589060522c607d8a9d14f222dc2d08ceb03d6393c53447dd90022a244588a71150640f40f591d7075615b48ca8a6085b303ec16c894311461f742c748a38d960c4c131835d1ffe0d4c1ab810725d9163e42386d3106e1f443e1893f0bda163c11d91f907564b0c407c9371fd624e23e1c847087a0eac7dd821d1c6a16243698835106e24dc49c8303891e4cd43e142d986060b623eecf350cc7198c27184f11161198e45784eb14e10c0e2f9838485b30df411980f10b6a3cd4181880f0fba1ecc31f86630516007c0a382d886071e9c56a830315e5203e42380fb0da620d47d588a3101e22e645c8a7b1cea29aa45cc8b91cea27fc5288a6e917329fc5288a00914703ec423887f94d229e473a8aa4901f2a9c5ce8d1d15550c0e368831b1f62228a041c62301060c0a3eec2331a820c5431fce430f660bf415842d9908e0dfc07d86d5106a3eac3ee82d9075618fa3eec8470da21e9c18d88a30a8e2bca36bc04d07ad0b6678d8f791dfa3e1c10082d90076087c87885c48cc708cc881827108d518fe1bf80fb1d4e3c6c7bc832f173a10f4506461fa26e17522eeca7f06ea28022c8cee5071a3de2267ce350ed63272212ce8f08e10cce75b8e7f1dca203c71042418b0a0ce20f4c1230665042e1e783c102163e8c87f41319b822e2207dc13101f6268407d81e900d2175c2ee8425103e0904492930927321eac09e85910756407408281c3099e07dc4ba8186899f26fc4f189890e4a276a212c5dd01f607a403485d70da20dbc1208925046e4c2409e862105e60bf413383ed052d0906078891a81f707a409880690bae03ec4ce823b0ad20c9c07e84cf048a041c120842512a60eac52e916109e221fa267c1e90476175c2b4832701fa267407d85dd048a041c12084250756187c31f85dd00d2294c36b88370fa212e42678a248c7f21ec278894e8c3f175c0f4856904760c9c0838245084a0eac12080fd133a03ec03483e3108e4a4c36b88370fa212e449784cf92a229444ab41e993b207a409884cf0c3e198c09884cf13b21f7409884cf13b207a430f8f35162a13c431f89630bb62aba267c13113b226840f4866303d23cd41f188b88667133c19948b9826227645538945046604c44ec87a700d2297450788b9156a29ec5458fa50b12123c41b91830fa20c3491c8fde94db20c43c749d98bbe266c55181e913b22c0479a83e314d92a7e5288b4494db177c0348a090bbe2b545528a51155527662ef893e83d307a40348131141e01a42ef8a0903d307a4536813113b22512282c3ab0a09276658089a0935b49448a089ad1f3e2762536ca6d0bbe266a536c1e90bbe299e580893e83d307a45338a6d0bb604c45574a6d82622a9c533caa303d304c40f489a103d201a42ef89e107c6224c27986d106de07ac4e68ecd1db61e3a0f4c13114ce2514490822b154e2a7c1f186d11f4a20dc41f8a7b11722a2c3e887f103d63fac0f4856d075646545364a678bbe24fc1198a650ffa0f8c54c86b70dae20fc3f888370fa229d44598a8503d63fac2b693d90756118432f8a6694cb389c71a902d062a0f3c879490591fe48d44824a518c56330a331c36703ee198a50bc8bf09d62b02120d30905664074120418780da14940fb9139030e277e3f39252933b08ec2b483670645258e5c88b8d172e239e3178cc28ad31a8418a8317203a47e215cc2b90ad103ee1e680fa9063051c9b0849d21fd1f7685789008f4f33f457a84f111cd1d0e4b184ed09e6228238cc4e3168d1c064c284ed12fd18fe0348a4b0bb629420c4c2ef031118f627684e31395187e7f189ec8b5f2c342718b40842b085424d886888a718ac5c7429f893634a20c4c4530c8d04c60c48131053e16962948119047e0f3c1e08233257d12d61e6922088e70b349ad440783ae20ba0f0c1e122110a7e2eb81890da20c14098861d00d2101c53282271f4634ac0848bf703c30f0499941318312175c09881e103eb11f40928305203e19d4239829e83c304c40c4847d0bae021c1828a170ce904c60c485d70b4a0784098861d00d20c141c28407280619d42d781f5053a189c52986d7106e204c4188aab0bb649545cf41e18312175c0f084770c7a) (ReplayFast.packedGroup 6 0xb6431383f10ce90b6638186150b162e3a127c16501f61ffc368836f251d05960b280fb049e11c412786b71cea16247d28837102615a410f82d915c2294456e42d99f4a20f43f086b711ce16e4574424f8da20dbc35b8e751f4a20dc4098569251e163a110c5b91361087e11086d282cb087c49b8165043e29d407d84711f4a1adc11088371026092e2b488b8844320f41198305280618743048fa10fde0a4c14a862707e2447210fc16503eb49d407a41e587b64b320b2c91b01f605944de86b70da620fc3f888371026200481e888b0b121adc2b481e5070a270c52889c683cb269c4dd81eb27b215b44e184610c260c148ea416581ea03ec368836f1eba182435b86d3106e20042948c05075640f43ff40f58b4a03d40b288a914663ea441b87d103ca24b40fa8a2683cb07940b280f51466169451388a91f5220dc16c8a4f0b5603ec52491d7143624b407d82330f660bd41828a550cb218b452c416581ea087c4ae821f03ca059407d82d90b5603d436988370fa216941258950843f079411d816483eb20ec09e4167a1762c7a0b2c0f51286169407a81e505b203ec2d586d3106a3eac0b38165168e2d3485d8b5082cb169407a81e505b203ec2d586d302ce20d47d58165120e243485d891082cb169407a81e505b203ec2d586d314f220dc091823301f607d472187b302ca3a5c1458ea683eb03ec55291d714d1059e53c80fb0b561b4c41f8763106e08cc1829403070a18247d082951e3601640b28ea7065a0cbc7bc81f505d2239459b832703d6059a0fac48f0246460c483858711fd079607a899e82cb051c0a4801f28ad03d607a892d02ca07d40f280fb05b216ac3698837102603d4119823b043e390c2b4829d1496484c523421f8b5608843698835043e20da110c5ab0da620f43f08837066628ba10fc303141107d607d80f502ca0b640f2892d0c1216ac119830528063e8477e8f1b1e660804166824f0f0a1df4110821f076a10f20f2c16505b203d42d28a250b1603ec2d586d3107a1c8c41b881303ca28a4497823b100e288c50a8de908790796512858b0b5618240f281f5125d079650a892f0c12287c45080fb0da620dc4098385060a500c1598a21053a288c79981eb103a185c21e83b309861efa0b2c0f513021b441b780fb02c6059435a80fb01ea079448d86d9106e204c4c385699f76162421e84af843a09161d588b083cb1b6441b898723ae25f20b2c0f50b4a25fa07ac0fb0b4a3e9441b8801102620f439180f502ca0b640f28245095e24e411dc23b0c06155e3108890895f12bc2ab8b41167e201c4ad45579f4a20dc40986b701f63eec2c4843d043a0eac45887c2895f3e9441e87e1106e1adc07d8333153e2d02199c58923ae2b2c2dc8ac8848b2bd4578858b1aaa38444a5829d05ea08cc23593bd158218846f4903d15dd07960b280f50b4a29c43048fa5106e1f442d281e50566155c1d5880e83cb03d416c8a850d6e03ec21e83ab03ca186c23e852b26d610d20f2c0fb1f4a20dc8eb8a6082cb03d44ca41638c063d7207acfa5107a1c8c41b88131002169407d80f505b2058c0b281e5091e3e9441b87d1048a092e11d85691bee0c9a122c8b501f642a4188830f1166162c7d2883710261adc07d8fbb087a324c8eb83af076a0eac4388017843a22c410f8853002d079646988d70b1635547088873053a0bd4119846b277a22fc3108de9207a23420b2c8af0c123e9441a88370d6e03ec0b283030b9623f20b2c48f0c1203ec854830d048a03ec35b8fa5106e20d418188b282c73e9441a87d70246441407a82d90b4a03ec0b28a7b02c629da0b2c12301ea03ec30481651d4e05243f3935f26c6073c2c8833305123cca0b2c4af1d3103d6368836f02ca123c4a781e511463e9441e87e101f6225c125860301ea3a6444a86b70b1618a4854832d0b75092e07d88971f4a20f439188951bde11847d288371026408c1fe886d112604948eb888883cb253c368836f1146048c07d81e501ea3a620f2c78f153205249af81cf051a4ac20b2c8a30b4a03ec4a7888b138626fc0b1c1231f4a20fc3b1883d0e461f8435b858b0c6618c46aa86291c2237bc2dd82f900ae092c873911703ca1e4c0b181651a1200ac9a045578c32155a122c23b0c320914968494f8c12253a322c1490fce4d849b840f5828e05243f38881003e008407a80a901560ac4a3086451e3916e631485b895331e3c0a49361039e2d62448c55707a24b42159c2b318111f762fe92208b4b2a2444885a51492228c527899f104e388a2d2ca9901f616943ee4a999122261c48d8891114616ac07d86d3106e204c4008ff50b1240f410e83ab1162262407d88a30b561b4c41b8801207a162444888a30b5603ec369883d0e4620dc409894f12fa18246f4898c95271874182860905e522464488a89879a0f1409e891a91232a0c448891b01f61f72536c3ab1c4522465368529114616ac36888b70b4a0dbc4ca80fb0da620d47d5878f112247b444d4a83928616944cf4a6d91461b4479a836f01f610dc2d586d3106e20044cf80fb1eba2a0c53683eb1a52343424d84171e9e2224201888e95072a0c1d5903d13992a0e6948d0d0936105c7a789a908062722318c58b0c6216e2319c58b0c664cda403cd55100e38424bac0b312e915a63018568870f447c1c345a189da)))) (q (q (ReplayFast.packedGroup 6 0x4f5c48e4337802e03fc0cb8621030e04141f24197832e03fc125c7ab1235065e48d80ff032e0acc35b80fb0daa20dc3e8813d07560cb47f589cb1352092c4e8432d9376269c12589c2862317ec1e4847d1959065e07f85fb0da2065c48d424b88ca092a159c0ff103e005a07fc01701f60acc07f8311139a138c4de43118d6e1b5441b8813100216246d48fbd0756087418884e3074e26a4458891e86231adc36a88351f560c3e0b193df13860b6691a8a3682c718f44db84e7137503fe159816301fe005c35b80fb0daa20dc3e889bd139a07d69eb80fd030d058e07f8017056603ec4ca818701fa4f7c35b81f514a21b5441b87d127ae271a07fc99b05661adc07d86d5106e005c0a689951f76087421e803b0756204c6498589106a3eac3e8891b1162058c8f689c7091e39d41d793d70e3a215c07f42b3802e093c35b80fb0daa20dc3f181110a5213141d58da9139a26b44f0424f8222061a125c81d1b2d08b611683ca84871824547423182260f3466784c120e61bec34f849d046216c2085cda3021608b4717422f8a4a07dc64c8111036a06bc90587e707aa0f4c0bf8fa3262a4cac98441678b52005a07ac6b70da620dc4008424811b126497190f680b708741d58e34802f03d400b805b115213ac27884f31466289c521852117d20f8c9e983ab149e411c524405b811a005c07a805b11aa13b447a89110d6e03ec36a88351f56267c43e82b3121a42ec2388906811b1adc00b80fb01ea13c402d86d5106a3eac2798b03133e25441c2847102cd016e5418017802e016c04688a7110a08ec437408d80b6005c04688a101f622b435885891b521b547de83ab076220dc10e889f102622c4437408d80b6005c490888480b703d4278805b002e280202dc0f5002e13ac294892100b64f4c4c0405b81ea248429480fb002e13ac279805b011a2fa41d58165930e3f944c7408d89d6260202dca3f145a0f8c60288271481005e04680170d6e03ec36a88351f56016c44187030c5e0f8c43d405b802e016c94980f4811b03d4278805b002e24da02dc05b002e2484436405b802e03d427584f300b6023429093d301ea005c27584f300b6023479a891e811b02344ac405b9242090a00bc165047608bc02d86b701f61b5441a8fab01ea059449083850496005c4828900802f1adc36a8837102616246498da91f7a0ec41d5803b075e12b48c18311061e005a125c8db0a8e235a117c05b0d6e03ec36a883710261b4407a8165124208ec3fe85891b523ef41d5821d11620cdc1d888ae80b71adc0b280fb01ea08bc27886d5106a3eac49086ad14fe0dd43818d1d0c4e18bc53d8a7700b61d1a117c0f509e613c44908a7282cb1adc07a80fb0da20dbc36a88351f5608bc0b2838311361c0c31783e31129059635b80fb0daa20d47d585290496093c4498165112e151c44d424f81f61b5441b88130fc616246d48fbd075608749058be91a5234344589361111a126c44784171112125420184c91d25092e35b86d5106e20049068497097a0f341d5903d112508be07a84f1132603d4294824304960f349e88d29022e1a7c999822f0549092e9e9920c848714a407a84eb0d6e03ec36a883710021b441b7824b086e090c5f483ab207a266a121c6b701f61b5441b87e3106227344d4885910b616241218da91f7a1a0c188830f075600ec1d68d291a1a1c5424d89c90ed2105c2018fb71ae23a4a125c4f30d6e1b5441b8801241a125c25e83ab207a2782121c6d5106e16246d491830756090a0fac6d3106e204c49381f51385090e2468d28843f03ec35b86d3106e204c4e189ed03eb39d42b489b083df045c0848ca282cb14a42fd84b518120f34984824306ed058e4dd8e75135503d60b280f503ea058c2388a4f03de08ec49841ef8d66295407d86d9107a1c8c41b8801149235445ba821d0756388c5138e75143624c40f787b283eb059407a86d103ea093c49841f582ca03d45248931060a059407a80fb02c611c411982b3149e1ecc52186b31436208c8238a6d144d058e0b2898b01eb0594496821f01ea058c0fa847102ca08ec07d9285106e204c5298c8304962822159c70b0d5a08cc3a383050c3a1ba43d9837f237107d60b2892d043e07d40b2816308e203ec11d8a091402281c5058a0f0b42201c4ff421f82ca24b40b2816308e203ec1598a53043e28220fac1f502c7059448c80fb02ca1b6441b86d106de0b640b18813100203ec4c38589207a3fd41d5821d116225fc1d3897c85b303ec368836f02c603d407d8165130e14a436c883710024f3c81e416582ca250c16c823b05b208cc238832d02ca0ecc07d86b70da620d47d5883702ce106473a83c50f660bd455a8d9708c2206a20ccb91171642ec5c943c595c62b6c85d8ae482cf2c6c0b38b12865b059416c8471078a0cb21d9c16512860c1407d86b702ca1b4412782d908e208cc3d9887f065b388c1d58aa5208e2ab216cc99f02cb0594196823b05b10cb6368836f01f6058c0b2424f8bfa08dc0788557152505960b2824f05b311c44a088e71291093e48d816581ea03ec7d2883d0e460594127847105b2258c5288b8f0c52323c40383fd065a10642018b7d188e2d92199cd971c2211945bc42d9849e08cc238816528063e8414e83051f4a20d47d588371026182416c8294865b2b644738ad285b3) (q (ReplayFast.packedGroup 6 0x100c07e8329064a08741868d4a821f0e64700807b06fe0f741ed860b07de003c95787891ed63dd47bd843d09620ce40878e6e89872c2c588862d161912be4a289430c522502243c4871a810e8e25783a3128912be6f08942885f02944664403973a177450285870806105e2ec894488071f5449a43a38bb2250203dc37f096a01ec1d1852b0d020e64261861b214a198421a43a38d0212d41cc8e0109860eb4011842f2806003c1d183a507320dfc03d86ad255e0f6c1ee860924761b3c257833512d630842a984031efa24dc1868f69109616748ef83b1082e460a261c3dd0c8112d61d08680895f147c951851708be1562256c60b06461a5c3724495814a029c324449385ca0c2a246c37f25f63db47b88b9b1c91121e34b925a88b3280c54644539646454c58f443d960e2c842328ac4884b3bcc7b3859f1ef1106658a8b20882f478456f86c11439100e19a897924fe1c121d7c00f0c820eba1eacb21170a2d4c6998bac87a7176448943cb922623e4474891721c61fe440c43c994b6048c5a943c58e121b8a1dac6e911bd0ece95783af8f123d021d6c60710550e2e05480a306150cde5bd8d331685092e19b824a870713c450b437789e223ea1b9c62908a50d264bb8916868f2ec44894337866e0d1c2ec8b290b250d1e1a48b6b0a5e2d2a19bc3370bb2196a19bc34917010cd657d848716ba14bc5ab433389d613cc563432d96c614ec5a1431189fe2c9a187cf0b02b23a32181d44f231602cc723412f825e3772179cee51c42055475342d9805600a4003424f96862d8c29d8b98826304c47ce8f330ca63e4a125c24b049d0b5e57b812314550ace35d8d1d10961f44718424f96722e1c29d834684972cb41b98346847b182c37342318a424d5c1f58c04845b1ba428f8794825b180c1e6812c83eb429c678927b0af9059e2908d290e1612148c88d691011059624c808d0736145a07acd4700b7165496e40178d6a1ac494a400f802e003c506401782ce003c48c816500b6005c23d919a802f0594078800f002e016c07a80fb14a61b5441b8813047a26344be89892462260a00bc01727be016a07ac0f502cf059c0b240f581ea016c007801701f607d20b2c0fb002e003c0b28a09045a1ac4509422d8b1239347de416581f6003c07a8165130e246411686b1131d05964c3816512fe08861d8897c83eb07d441b92110da907d63e8897f03ea260207ac01700b63fcc127405b80b6003c00b8b011259016e02d824b0441016e02d800f0e0203d202dc05b044103d6110800f01f61b6441b88131002261c48d858901ea40f2110c23102ce0882118c00f12f50886007892d002e2c0400780fb0442261c4bf89850b4225f2110c0171fe6003c07d8847130226144c784e70a660e2a007c221001e250a110c0171602003c4cf405ba4a2005a007c6b701f61b5441a8fab00b6003c4a292351291003e00787ab044108be7f090e901fa141202dc017001e0c441178017021e003c295822101f6016c49f861b0d6e1b5441a87a3106e204c40085891b523fd41d583b5075e0874193847d061a10d419a918307fa124c16b405b802e016c7f98221126d08be48d8221801e03ec00b86b7045a2c044cd421f8b1236a407ac4af1fe9003e02d801701ea087c11081f70a4a043c62d81af262a05fc20a8c470a92003c959421f802e087c2d4822184421adc07d86d5106a3eac4d292351341087e16c80fb002e016c7f9822113261adc36a88351f56087c4da92351361087e35b86d5106a3eac41b88012432087c91a89ec844303d49ef8016843f1adc36a8837100248644f841878c5620f441c87230a5a116432b40ff86fe01ea07ac0ff01ea016c00b8ff3126e13b449e40ff802e2c0435b80f5002e016c7f980fb0daa20dc40986d1043e061c07f80f1239208842768998844326e420191bf138d087e4d384ed1355061e35b86d5106e20044c984ed2432278207ac187002e087c2d480f4843f246c0c3c0171602087c0c386d101fe04f41d589990e4a265a10fc187002e016c7f9821f01e226fa10fcff311ce271a0c3c01700b63fcc35b80fb030e087c196822107c6016a110cfa5107e1fc441e87e10d6e08bc4d79045044108be73a833313c20e3c9ec4187802e016c35b80fb030e0f8c07d822f135e239c4da422f8d6e39d44f588e713e1061e182861d1fe61b444de8fbb0c1208741f182f281ff188435486e90a3e070c37e8c090e19016e00b80ff00b6061c117852303ee043c0d787e71e5d08be07d85a9045e253435b822f0eb208b62c48fbd043a36a41d586d5106e204c4584187845a005c07f82b3045a016c4a6818701fe08c400b4187845a016c07f8017030e0ace0fb8525021e316c15981ae830f253435b80fb030e133c10e8db0830f1adc0c3875880b703fc00b85a9002e03fc02d8b010d6e03ec36a8835106e24dc49f8303127103d607d80f5127d0b5e649928719160b5c91342d99602005a159d3152521016e00b80ff0462016a117c113055508b600b8b0101fd016e00b86b701fe03ec533843d00b63eea0c3c11301f647bc64c84cf07560f04027849d1b520094116893e81ff061c07f8017056608bc15986b701f61b5441a8fab061e138c9ef82d913a10ace40f8162832f2b0c2738ac0830f065c15980fb002e0cdc35b818701fa1b5441b87d1123e) (ReplayFast.packedGroup 6 0x44440998339027e151438681951fce06ac3ca413f8d9a04fc251924683470df409e837d0da20a6c090870d045a03ec36c88370fa2188400783ab07a2180c9cb9309070e328c88881a3035630441e4412186fa17ec3ee8621001e0c144af8a310432048417593c882670d8408281330c22067c0c0429b8536003c1da837d054a198c09e862107a2180c9cb93090d3e1514616854d07da2e9451842a586fa04f41bb83b5001e403c0fb807b01f60f441528ca3197e0fd4959852d07950a96152837c87971d0436a88351f5626844d2883922f2480438c83a2876b0df409e837d06ee03ec36c88370fa2003c1d583d1076a180c9cb8ca303860f2603d864101f63e741d190e91fd627221dac3d10c4214942af8603272e4c241c38efd0d3e328c2a2813f0aea3a9c1f68ee51dc23882090d103272e4c2484b8120874b156c97c845f0ced0e1e35485ad0d321bf21c1ca170706138c460437d80f6246a10cc60304310a96301939683df14a415281ef21950dde30c86a9198e1a64803436989da0dda1b3c70b07690d7628c8512866f028c91e432d80fe463a0cdc3251c7e011c0cd421b8d4a086c7d142f985f24822194c6190bf62182193c0a31db10c96281921e8573011c15c43238be2474a18bc2a70f3d0c567d98584855f0abc56842fda3662c3a17cc2f909e6139c43a42f990f213ac4ac42d79d7a3a2c0aa8e0a855f138456642ad88f63f020f2cb0707622b42087c52b18dd020e71f81e5246d01ee087807b01061b2492d4083821e01ec1be8082854f116c3ec429b879a180c0d64243a10a37ea11dc01b04cd041e58784ef16f5020e4a3810706fa020a119c025094203a426f4107820e300c007410788e2020c1198313021e4f5408383db202108ce041810f26a608cc04186d104760a6c12192928537447c19c423b846618240418069021e3d7211cd0dd261e144a119c083021e4d4c08782330472105c9494239a23e020a119c47101060c4c0878323043a01a48c08801128a24fc6a889408453161c2dd41e58092066a087c35d010701ec1b4800f128e08ec041807b06d2003c9578ab7128e08cc182861d28060a745088aa9157e1af44278627021e17cc2528674825f4f945504083810601ec1b4823b0749020e03d8369001e2aec041800f00f60da43c4837f255e19041d282331dea079411485d91efe0a2c13c828f1e5a3c5c70e82f9005a04bc02f4229801e2ac20f2c00f1551020e03d8369001e2afc2fc82ad0452020c18a831714c614941ee83e1004a021480c83290aa1020e2fc807b06d20ab411983270a7e08a4041852506ce299400792af07c60f741f091af1c7a097410d829d054e0c9464f81e508fe145c2a58ba503421bcc1634083846617e415780830f66390c23d81250036007c12e82fd0eae0a6c56b869508fe132a114c07b06d217e4156823306ce299400792af06fe0f8c356870d0672366c7bc8ef31f7e0f2c11c936105ae08a474f4239801e01ec1b38369064e39b418b81471d3e08e40a8814f1c2e3b5c035828925524db4245932302610b5e93f8339001e4abc1bf80fd26c20f5474f82d7066e167c25c8a110f9e048c7d58d1d169d0c9634f86952206187a0f2c32d24fe0794192884f0c56296c5a98b7315ce4a5c280432594ae2c745a7832516dd0cb64818b0f149a2e645a18b63065a1332156c00f00f60da4156837f255e0f8c1b483670b6a0c84141827d04d64bd44908ff1070d0ab603d8369001e4abc1bf836712420ab412e870f064e0c5c1f181471fe2100a156c07b06ce0da4490800f255e0dfc1e485f908320c9c08383e3028e0ab414a8ff108190ab6193853f055a086c38744198bf231fc2c183dd09264b340338294881b10947bc8e9f1e520fd4774823888071f6c74f43c9801e25aa1d9c3b302c2055c6fc43b39c06056474143879e2639b47948e171e3e00ac71590ac86831e9c94b432983e22e92192c53b09990c7e5d2829484730f2448941e5921e0794427890284532d5c48b812314bd079648789130c56245a08ad2cb222902261ba89fe80f701ec35683b3001e1c2c1bf8115011210343488ffb255e1cdc13f884881130454119807b07660e1c20b852504721c2c11e84850fa61824201808903ca0c9490f8c5b062e4c0c2bd850d1fe212320f2c3b30c12045411c8403082e01ec11e86cf0d5a003c957822906fe041c18f81e504fe21843768f7683cb1cdc7bb419b833638fa08ac07b0d5a0ecc1948323020e1a8c34e8747198e103408a868103ca4f6c0ce83a123c90796242870b0a4a07940f883d90aba15ea0f2c5250b0249ec1a0902e822b0c8c194811503c9105e1ed86808767100c03d837f001e190411e83b281130ae40449315085d066e04480a30335100e1ee8680875f130c20c85df162d0c3605691a080f71a0403d830d075e08cc182940322060a4a1d7c07b075a0e960078946861b182403d410fa57a2afa03dc07b021e008c15783dd061a0dfc2578f408747114c8b79172861b043c01192fb055f08cc31f410f86fe0e641d2810f23f20f741ed830d055e08cc25683ae855f0e6408783a523f224fc1bf83a50732043c8fc802307ba0f6c03d84b5061a0abc1d1430d801e380495785dd08b2100c2438a051c022e7420b830c8807139492d80970d2e350a186ca0508b21afc2ee848f173a))) (q (ReplayFast.packedGroup 6 0x11fe786800300aa3c1c1d0847f1c1a03440678f011d7e0b441658f111dfe20cc20d8ad72242435c28e8eed1cbe4e2c8ae447f81a63c2422184f31e02035423f44f3867a1f24684881488ff3afc23f872f0eee129699e8f0a88ff129475f405581a63c2422180550f921f1c6848b8308fe3c0406580d501a23914253cebf1c1a12960148d651e1511fe0698f09059e0b2c781847f1c8a2e8c7828815092b0fb4706447f9dfe034c78480c71c1a508c77682b71fd110e61328f0480ab034c78480b108ce107c20e8e451e0a032c21c8f008007034c7848f0d0886015472280c701960324780833d1c1a3afc0698f0901620cec02987c90f8a3424004800300b90cf60698f09016211b453587670c9a3c4478785c3092901560698f091e1a110c058806f067a3a3402a81c90fea1d2c3e287cb08ce106c20f8f071f9213f42a0846b89923c2a19ec0d31e123c3422180b1014e029419e8ebf019e50fc7068f010052017c83a873308461ef478284398ece109e1f58f0e87cb383401480d31e12110c9d1433d80de034c7848f0d08860f9419e800887cb034c78480b10e521f1423384231e0a3c2c1f68e0d0052315a19ec05300d6383219dc1611e15034e78580b101a6033472280d71d7e3834014866f1ac90c5e75f8e0d0d12056c8218e5e860f314462786fc84131624043843908c20822173c07b13790afe25392c100490ace11b813284bf175422e9136847f14a408c823e84b31bd4379807f277e5022125d29d0df9085603d89f4835b01ec4cf4195807a21942b741178a1a4d42046c2a723b5019e138826b067a019c183836d06c6023408b4121a6ae1cf423d82a6822f01ec1f284a51f42045c4f589f3124a26241ba89bf08d60b040ca86f3133e0acc6ba89ce822f01ec4d0807b0bb2266a046c30706c63e8403d827104d6097c48d4067867a0484135827900f6019c16b83cd0359019e13b8279011a019c1e3821480cf09e413b808d00f60cf41b6822d094a0f941b1837f0a52019c384934d1c5a0c5c23a88310d2a045c23084bd03c20eac12c8fb3193e11fc2bf83b30a5a28145ce842708b2267c41282e713b9023629486ab08121b1c24b83db19761bac1098419234d019e03d833d06da08b425283e506c60dfc7d0852904e209dc135827906760b0402882bf116e1bcc0f0864100ce1b7c0118695097e06940d083b3011a1164097824b0aa613a47cd44a5912622542ec8896867701ec19e822d07ca0db413b827906750f964fb89fb0bb227c219dc22d0d56190403386250eca0f94041811703c2008c109833b10d10f9629486ab0db61bf219ec26b060e09c41b18fa126ca0df2183c12100f6268a16bc3e513dd092644a81eb13c50486090822986c2003a090c07b094a27dc12486d1024227c4359826b01f61b5441e87e10452189c138827704f20dbc44d833d06860b5c18384f322c627ea279c07b1c3e27da183c6270d6603ec36a883f0fe20c1c70f89fa860f226c4f484f3060e19d2090c26b0241129607d86b100f6092436a883d0fc2003c4b48781133d0b5e0f184a503d60b5c6cf8ee11c351416368806906dd01ce0398bc88a0735e4011944a8a031dcc8318775210e038c4358193098e133627e85528977045c7d1449d81f61f92213c08913690da62668743145613bc522434986d20d22157c2af158903de352820d01ee394a1cfd1b7084e47d20edc2cd217d06d61cf88bc833706d40d880eb26dd010e07d800f0d96010a041c52919da34ac905849d010502860ed8e388087003c29485f304c618ec2ea8043097a059c24b84990c4e01ec4d289d71071010e00782630be6028431d85d50732010c34d8499093a12ec1e783ed221214a435585e1052a089c0cd40438be6003c131863b0a521aac28080430a9e1c6c2f0450187324b741f6871a89cf055c0ac8e08891f0744388445789c214cc2478456899b1d0c45544c5898649f420544c38882107440b4325805e01749da80bb1d810af615e832489734aa424a91570c9112d66f98e4b096a28f40ae8df4896b392c60c8dea895f23ec1ba88a487670ecc71444ad91da30740af81531bf112360da848d036512966cf838d02aa383a251c4c1098a1a5437a86de8943396470281511d090f1636483c485a703a416941218f4a048220bc695082d006600f8019048d124e5e28edf1dd6194c762448d839a1c42243c5210b0911c65d492ad1fb9114e9b592d8887b1ae469a442f8c5a2e4a09fd251228204fa104c745041245f2212c1e10833045c3e644178d3e1a8c55c440d8c164d52201c67916e90f964fc85d913e90f564f3913513890f4609b81f303090f2ea038ef8832f2bac0cb43c98096091a033d16b133d0146042823500ce0f3c08b8050827f47bc0888ff3079e04fa1dac52525110da61b49216870f396c26f437781d24912152c76f20fa06ba14dc72b00c1094e27e8fc882cb146c0b2408d8a360232116c2531a2907a636181e8843301ec51d41f5a1a64de2047c1c517f100de01b808e83df030c3d641c3872a27620d1c52d196d06564d783b1137d059e6868166826704840788132827f07dc0fa8c5a8267003c09085e90bda17ac13191fd0b060fb4249829482430df409083cd03dd04861be813d034604841be86210536003c36883c307a24b1c30183e5272e4c240e1869f0d32) (q (ReplayFast.packedGroup 6 0x324722827f002a3bb2065c44508863c449938f0c802b167c211803517461ce43bf87b50772005411240c99e1e391421180b91e0219540658eaf01da032423440ed8882110c78380d38c6e3c32065c655084602e402c8ebf0006032412b912908d23c1c788843f0886026c7868f0306f20bac0c58efe81931f1c063cb831745016602c854480df108c32e405980b2397c0ae8f0a80b30cec706814d1a2e3464074807b26de14a41f684bd23fe105c920405580f60472018c053037e110c3c68d0922b5000e001847f1c8a031c70680cb1e02034c78480311e1a110c02a8ebf037e01643bb8b2b1dfe085c052807f0551016623f8e4500b2032c78080c700623c3402a8ebf037e034c7848565000602c405181ed071a0534781834b062d01560378739014602940538c731c8a033c706802900aa034c78480b11746120c03c8f051e0e106c3b6406f80de397c05180a5014e31cc72280cf1c1a34245e6808182be3c2a037c0311e1a067475781c50006028c05280a718e6391403780cf1c1a00a406a8f0101a63c240188f0d08860c0c16782cb1e060ba477f405589fa034c78480311e1a0cf40408ebf019e0324722803100aa3c32040c0d31e1200c47868443000602c40518565037e03b478180811d1a050c2a087cb0ef207b40ab8f0a828700c42358f0c81e7108c9338ba281db00c478680ed071a3c0406884a51c1903b60188f0d037e034c784856508861dc43bc87eb0f7a150c40886ff0c9a160c78840c981a63c240188f0d0886000c05880a3019603247808ebf0aca0164269808181e606fc4ed834b098e050c2a0814d0f961de40f6405981a63c240188f0d01923afc2b280c701623a3434486350eea3424286404189fa102a018c0311e0a147475f80d31e1201640408eaf00623c14001839d0a3a3afc02080d31e1202c4706853f064a2f94394872f1c8a03943bb80cb03da3c042af838d064e3c0c27e89db0326038c746408180623c14001839d0a3a3afc02086970d46034c78480b1014a345c0768e0d0a7e014c1928be51a123914065807f01023c040fa90571dfe3c1c220878c81db00c4782851d1d7e034c784805981a2031c7808e4508462e8c39f87bd22523c4431c84d280633c2c02c8e0d01da0e6401840ed81a63c2421c851d1d7e000c1ce80410ace016470680c717723912020c1bd03763c0c4ed8e8c8063031c72280030d2e1a8c68b8d19006600c47768e5f01da010221cc51d1d7e0e7400186a10d2e028c68b8d19029a055c71b8e8c80b3147475f80d31e12016429f84f31d1a06ec21c8f0a8a93173475744f380060e744ed8f030a3a13cc75f453f8a3a0e7400186a10d2e028c68b8d19029a38dc344451d873a000c35086970146345c68c80cf1c1a147405380a5014631cc72280cf0a472f44706451d829a38dc187446f8a7e3c2a1cec0d31e12131c1ce8f050a3a11bc70693b50e521cbc83b877709b63c2c746852310d63c0c75793c5038e397c2a4854b833a3afa2a4c567225511be28e839d1e0a034c78480b1018e033c7228ebf09b63c2c746856708de1cec2a3c7770c69147628e80cf1d7e136c2a2cf0b02ae3a3228ece0d09b60c3a1cec39d013e02741f584db1e160fb4706830f1e1e034c78480a701460294706851d1d7e31cc6dd8e451e0200a432a935a8a3b38340698f090873159c21c850da2b638321cecf0b073a000c1f68e0d0a1a0584187815f1d7e0d2c3368e5e8a1b0e74706850d0a3a3afc29185bf0e5e456a291c51d1d7e131c8348b548a3b131c05380a3014a31cc7228bcd0e5241dc28e8e8d10d64374757451d80060d2c5b8439d814e0294781839d1c8a147475f80cf1b763c041678523038e143229fc15f033a397a291ce0d005201bc058918a8a3b3c0c2798e0d01a20e34780450d89b63a32279c1bd073a39140698f0900523c2c2b384d99aca10e6397877722550e7606580c91e020e3475f400381a63c24001847f1c8a032c0648f011d7e13cc782850d08720e74269c38d1e0510e668b8d19088a11047888f0709a613642159048873b143423f8e4509e63c140248f0b087238340648ebf02c2034c784856701963c0400180b11a2e346428e8d651ac21ccc32686530caa1ef47888f0f08ce2ed420d839d0b791476002850d098e11fc72280c91d7e10e47068f0b000602c426d8e8d03760bfa286c4f31e0a3c2c21c8e0d08fe39140648ebf02c2034c78480cb1e02000c1cc8bf50b6a0fac787865500c61cc43d8838d0bca3c0c0348b7089e73c2c21c8e0d08fe39140648ebf02c2034c784856701963c0400183ab064a1ccc3de8a6b09863c4478383a1071a3c0c5b890fb17ea170c1fd447f887238347858003014611fc0a6830f02be397c26d8e3888ff11fc21c8fd31c19129e2208f0688ff000c0698f090836107c2118f0726d23c12237c0d317463c2221cc0c71c8a034c78483ed1e0a108c78580cf1d7e159c0688f0101622e8c39f87bd08de19541f98f0e87cb3abc9bb8f068007034c7848f0d00060cf62b08f0a80ab01541f28f0680ab033c706802901a63c24221907501a63c24053841b0846480c782400381a63c2478684430006015478383a108fe391406380cb1c1a3c04168833d1e221f244198d09085610e223fcf0d01a63c24221847f0e721cfc68487bd067a3c0406a80d1094d) (ReplayFast.packedGroup 6 0x122c68c8d170ccd01160208f05000a01542268003091601140f183f11f923c2c706851f16b63c3482b81b081e7058c1ea40458c9a001402a844d00823c1468b8d19008a06ac21886fd0cd219847808f1105a2174c0fd408f80da0ce202acf0b00823c1402c8055055a3834017808f00b201541568e0d0e5e1ddc07981dd039e3c3499e8ebe81e7001402c8055055a010422780f31c8a383478281a51d7e2d6c78684db0ab503ce02c8055055a01047068f051e0e00544ba40cb859202ba02ac00507de3c2c746800500aa131c2648f0d07e2383478380411e0a016400a89751c8a06ac0d281a1030a0ce4405922f0dc9015600283f11d1a3c1c02a8e0c811f383400a806080ab0104782802f002a25d472281a503423afc75789651ac901061f4800580b23c2478580411e0a013406585671d7e0014074816900a900167468f0900823c140658f0b0ace3afc07980051e1a116c04784c7254d03ce00a846307da38347e982168197001478680411e0a3c2402c8d171a3203cc0da8e8d02520fac1f680cb053106d602680e902d219b482c811d0d9a0c4c5fe84d5036904a60028f0d01e604a4263820f88b64a9a094c0f3011f001478681d300823c14784801500060fb422d8e0d017e02bc1648edd011d03ce0028f0d00b23afc07982ad05523a32079ce0d1e123afc0028f0d00823c1409480f31c8904a6061801500522f34395872f17061ddc03c8d87113a106c1f240f39c1a02467858f0903423abc0dc8b6c800b3c2c7848059000a3a341568e0d01e6024475f40f3800600147468169187902460df8b6c800b3c247858015039213241128e0d01e641dc10781291d7e00140484225808203b2079c01501e5083e00a907719ce023a079c0bf108501067858f0900b20104786820f1d7e03cc74682ad16b63832079c0c3088615840798eaf01c61fa2079c1a101e63912107c08f00823c347858f09041e3a3426484430ac200540e28ce70ec21f2c2a084fd09fe2b5c783420f80b20ab410740418006010475f81d3044a05d40fe422580823afc784820f844a3832020c3ab1e163c2402c80151a2e34642b382931d1a07741568e0d07f64ed42e384db0e521cbc27e87bb177a1ddc26280411e0e3abc1d0936b0a1222741078e45008a4b1a156c0e9007e05ac02a429385263834154c06d03763c2c7848059002a01ec9b780eb0cd6140475742939e123c2c2b380c3002a4ed42a3872e8083116c1a281d91e0e01042aa4225802a06945f28e44811f067475740599e160164784808f044a0a4c7828d0d002a0fcc70693b50e661ef415084c31e0e4dac7e485c308363c4422288168543159c2b08ebf1e1a116c7ea429387d6023a112c08f07d647fa047c1111e1e3c2c02c8f09002a000c14982a1079a0aa41f68225011e0ab42b385611d7e4f8c78642ad91e223e42ef80431f59023e7878f0b002a1f64153808f01563c3471c84c91d1908963c38225054e114a154d35500b20a4c15083cd1e1e3c2c784801507c60aa48d78f07083e39140d28ebf0ace23c447985db11f10aa646288cb0bb6231a150cf0b1e1200547828d0d1f923c1c20e88c30ace158475f8f0d03a6116c8ff855485272f04688822484af095c9dc890284af176c1e9405982220fa402c8f0704ae343411242579e0a0e542558015180a06ac722803508420edc3dc8733179a07ea112c0150aa62374786405980b211341f48d0d0822008c00e91a8842f069472240819dba3a3202cc11100b23afc1e38d171a323c142938d0d092e03bc20b81471d1a02040fdc3f11c19023e47189e511d10206785841b095600bc6b287290e5641dc3cc83b70026201426485531e1901665e090591d1a00547858d1108023c34264807b1119005602c8ebf03f63834785815f1cbe067410b8f0100b23afc0fd8e0d061e073c00a8f0904ae11d400182251ada3bfc16585731e1a157c785815f1cbe4164263866d010239140598053029a345c68c8eaf25fa023c783899d0559089600a8f0900b23afc12b85731e1a11ec2af82171e0207ec706830f1e16057c72f9059098e19b40408e450166014c78192b7059e089212bc003029a016475f81fb1c1a30f4187421780b23afc0fd8e0d061e073c00a8f090006085c23d8475238e36f400a8f0900b23afc2b98f0d0abe07ec706830f1e16057c72f9059098e19b40408e450166014c78192b705aa0896237835d1f923abc0478f06842f016475f81fb1c1a0c3c0a6912283f700540fac3f11e11062e15c82968103020402c8ebf033e069472f81a9029a3c2c0a992071d19020602c8ebf034a397c0d4819f002a3c2468b8d190af214f42b88f0b057a057c706803d07f20aec1494015802a016475f814d1a2e3464040803d07da0fcc7828f0b1e1e069472f815309623a340e7819f0352482c75780e102de1b9c0c58149028a105c034802115ee07d422d85750dfa0a84216851683eb3c341ae8afd0a762c920c5c6e70abe3abc78784610006345c68c84c707c613741ef84d709b634843ae8f0d0af6110c3f6870b09fe3c1c7e4865f07520ebc10c81fb1e21020600a80591d7e02040d28e5e82870c346de408181023832076c3ed1e09031e1158346802b005478283ed018d032605c9106818f391405c8e0d005219bc9a040159c8a00547068265018e1caa00ac3f31e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1472f80030016383401580bb1aca022c395872f059e0b545c187771e02446c04e80a103b239142b38eaf056a3c2428388411e09002e02a8f1100263c0c7858f0d001a3c1c0028e5f000602d4005805b059e0b54780911b04fe07647768eaf01c201cc14683f51e1e3c142cf83950b9e0eec3dc875480e7001472f8f0d00aa3c4400180131e0602d4005805b05aa446c0ec8eaf01c206f47858f090a6e03b2005cf0b001a3c1c0028e5f00160fc478483ed1e0a12c420e8072816b3c3422f8f0b03c6001472f80151a2e346406180b501823c247228f01007a03e4332828d10ca0774787827f03020fd40ca8eed0b663c147c6859f055612c4468405b80263c0c78581bd001a3c1c03a912717061fd43b8809d1c8a41bc3da8015071a19ac7808f09051a0fd4787805b1e090276002885d1cbd022e029808a80ab004c78182dd037a3c2c0068f0700ea001472f80551c1a014c01580bb0117409c6b2405581da004c78182dd037a3c2c0068f0700ea001472f84b10082383402a800b00e610740fa4073801a3c1c1ca80051cbe00e400a83b70f6e022c0804055801a3c1c03a8f0b00263c0c0de82dd0082383402a80c303e9016e0068f07072a001472f84b100720eec1db859f08360ae47764055801a3c1c03a81bd05ba01047068395000a397c2588039002a41bc89387510f6a219c1db841b0842391401e838d159e3c040088dc3077a3bfa020c0530176409c02040139e163c340068f070006077c00984511ada3bfc02a8f05072a016c7068053017601043948d090f762ea47888073081e06e40dd84fd1d5e1054746406f81c23aba02dc3f1002501560098091000a397c0158f0d00263c2c6b287292156077c00184511ada3bfc0068ba917f6406c16482a280273c2c786800d1e0e001472f801500063c2400980c30ace39145d48f1100b63834015809d1aca358478287290e66194c02490ab0f7a3c0402a8dc305723bfc77682030779016e78480c31e1a000c5d48f1103be0034783845b015e35b41718eff1e02194c0e180ec80b3000c32a864f1e023f6c78840458c86154a006c05901da0e8422a800d1d5e01bc78681c5000a397c07080451c8a3c2c00a83ab09622b3c905874d0eaa41dc07287c10e92064c74684fd082210a478485610a6e13d475f84c70a76016c584405980de3c340228e4507fa01640da818b1e1101be0228e451e16001472f80d300de12c406540d3808a39140028e5f0072032e0b58f0480df001472f800d1d5e038400a90cd15ae13f40028e5f001a3abc0708190801b034c0d58f09008a391478580051cbe00542b0819f1d7e06fc1d080c303da1dd484387491d1a07540068f05085646b2006c0c30ac200540df81ed0eea1d443b883fd000a397c00185cf0016003403780cb001106d670680bf00b106ae02293e91c89011602283f10025062e21483ef07e2383405e818b1e0101667858f07000a397c706802b002a016478485610886017439987bd282e119a0d3ce0d1e163c240028e5f002a00ac02e872920ee1d2474681750e661ef42b08443021a109a0bac0051cbe073c0ea85491d7d016670691af000a397c0158015083610a402c8e4481730b4432880b68027004c022406f88aa3c1a009c3ed1e123c1400a80051cbe3c2c5d187390ea202e42588acf002601ba0b5c42b26d105160028c8d1cbd04a617282f109a63c02086c00308da1d9c3278f0106ca3c42050c01503ba074c74686351d7d02769da91710985016e0e78f0b000a397c258801503ee05140a480dd078a2b3c46c808b00d21cbc78793b507e63832020c02f1ac9001600280411c8a028400a805b1e0a027478481a51d7e068475781b90abe030c0f687790f7a04a40868fc908ce10747834129802a016c782809d1e12010472281a51d7e068475781b9000a157c06181ed0eea34249da8e0d0ee6418c27e8d0d26f60ab4746410d888246bc78340a1802a016c04e8f09008239140d28ebf03423abc0dc80050abe030c0f6877320c6217c83384fd15ad027602d8f05008239140d28ebf03423abc0dc80050abe00541f88e0d005e02ec5b4405b87d2016a048c3f51c19016e24a80411c8a06940488ebe80ab106c21584a708cd010602080459c1a00545e8404181da010405c80b303f63c22020cf0b075600142928d171a320104746804500aa3834156816b17d220c420b84bc80ab3abc01a80050abe005402c8975179a106c783872f0eee227475f905925fa3f22022c19d1d7e010474680e9006a00142af80151a2e3464022841b00f21cec3bb81ed037e06f47868f0309b6116ca0580a113b60d3c08692491842142c02d4045833a3afc01a80050abe0054001804500f21cd439d87bb0eee07b404e81bf037a3c34781845b20ae21445d48f07203650f2022c42308423c240228f06808300d4002855f002a01042648f0d00aa067475f86350ee62e0c03c841b0842415c78340559d5e00d402a81e700f1015600a84231e120fc42914041806a0054020873b174601e4784841b08423c1c7e484fd008a3abc0e08210808b415c0ce8f0d1d7e2d6c0fd4041800a157c00a85bf0eee21ac31a854b1d5d001600a800500823c1402a8045083610a4722803503f601665e680b317b901160028055089a01640228ebf034e04a40ba807b233a104a094c44d0006) (ReplayFast.packedGroup 6 0x7ba0c9c12d231506460968a86831704b43fa416b82d6360a0c3c45f02550606186812a82eb14e435588bc82d704e461b41678656034a099c53906422cc2023c047026505960ad8bd082c719340a2c5b501f303ec2f240c781f2031c42680a50bb2085209fc13f1e4e19547ac413f8c9e1944791413b95aa2d0a099c42919e104b603d8854825301ec491412180f6264a089cc451866194c62941118486128207fc3e300f603fc4d18109001d03fe03d91ff079a3fcc07f8109092e1aac36382310c0a35d437986f519760fac1f483ed0116007c1138fc7058a06941bf888702222f544d2808112f60dd476a411186fe010c1d98b9d140a17644d040ff9782042437486ef180a47cc07f41098212089c045410d84fa0b0a084d1ff0782125c20c90d10212009412d849723fe04349fb83eb07be0fb418f410da3fe043436684db06b6077c1f583df07da2e940be410d8632022a021c2f309ce010a085d20b1962420425d40f5986e30e437e40c383a63f62060c563079501ce76d88810afd01be22d8bf50bea2032024d30b0361010e6ff81611d11005e02180c1002e01bc09f80c1009208dc061404980860304007835f23de0eac4cf86b50092266a037c0430182003c1af806f0d62267c03989cd24d60122039c0430182003c1af899f002e03ec039810d13a101be060804300de2752060c0c109c601ec4e0807b002e0304271804301f6271c08693df1385030603d8017008603ec4cf80c10e1627440868a368183267c06089cd002e010c0fb85250afe14b44ea93df22a22742060c017008616a403980fb133e28dc08689a0802f005c03d8162802f010c088807b1236005c15582b30181005e03d8043029a482c1d5801700a9030654089e080df044c81a800e808701bc331812d0086198c21b899b023203d4041406f80f64832021c1ad0182198c037804301f604cc07a89d509d6221a07ac1190215030607a8043127213ac43b929b110501be36882f90086162407a80fb11d61ac4870862b22a236a441b883d11ba204c391806f1bce0cca021c66301f6010c47590e1106e2004060920c8087010c03d89a08087198c090804900861d02090c3ab02cd03d607a86d106720c6c09481210706146407d90e1106e20d44008fab02660d04039870b090a2b542bd92190a5a20e48ec862712160c8c18289368267438441a8fab0d621f941c48d1c81eb34341e680f5269e2bfc4e640f59a1a0f04676812102ca03ac1d5804d09321aac09486e901f6003c81e92c701ea1f7c41e929e82532bcc9a7899e82430484688831b0d621b4407d90e1106e2004409812915aa087c7f841298da21eac7f841219a222bca086c18721c1041e03d803881f3095c48488fd0bbe0852027c04f043103b64cf80fb1fe9038603d89be81a701ec1b740cb80d21b52061cc310265030626787d31c46046418e8198816b402409040a5a80a041a050c7210d062a6a04ec02d1c56076a048ca4106ea2e02045c4970849020603d899880eb01ec44340738c3201cc354836680e701d43858073090a40da03ac0730c321c2c2fe8e3b0652121409d845f05ca192c2f4900904d209fc13e83e300ea077c0ee8471001e4abc3c18115117501d693d91b51fb901ce2fe86190e1601cc2b9872c80e7186441491dd073e1864354870b0ae201cc04c93130ce501ce354861906ce1c2c24084790aee092a037c62b0a56188c104405b80f6260202cc7ab056501564cf804981f636a2020c491045d0076011801d048d00e64e982d6802b01ec4dd401386723752006caef11c213bc599400b8346369c7cc4005814a0b943934003800600540028e5f001a3c1c0058ebf0026383401580391e0a0fa41cc83eb1e1202fc02e872b0702010420d841f1c8a429c0d48049033e3abc070810109560f5c02c93091e1a0afc02a405980723c141f48f09001a3c1c020841f1c8a002c75f819f1d5e004c70680bf09fe069a02ac00b1d7e010420d80391e0a0fa4784800d1e0e107c7228d190732012400a80131c1a001472f802b017e01743958381033e3abc070810109560f5c21987330f7a0fac78784411e16000c0e9845b0aea02bc08685c7059213840404041802a004c70680051cbe00ac01c8f0507d23c2405f805d0e661ef40068f0708820fac7878f0b00163afc23384690ac23c340e980588073001472f80131c1a00ac00a829b000a397c78584b1002a004c706800d1e0e0e54015800b1d7e1e641c083b7084239140cf806f159d004e1f68f0b07e23c240068f07000a397c00a8f0500720e5420e84b1076e1efc3db84fd0f520fcc78780fb09f613dc2af84c70541002e00580411e121594061800d1e0e111c0028e5f00263c1401c8395083a119c3e487b526723c2a009c04100163c242b281bf000a397c1f68f0b00263832020cf0b001a3c1c03a80551e0a002c22381bf00b601040fd405b83f60b24005805b000a397c001844f1e161d2474680af001a3c1c0ea934b02e9016e2df872f02890156785800b037e001472f85630122004e01584d880170034783800b08823c2400983e91e09004e786800d1e0e002c2248f111e16001472f80131c1a00ac6b2872b0f3210fc00184b1072a0edc1ff85cd1d5e076409480ae80270034783800b088207d2005c0551e22004c78181bd1e163c340068f0700ea)) (q (ReplayFast.packedGroup 6 0x1be437886f70d5a02fc07a80650332221a05fccc50d5a027e0ad8886800b04dc04f8005051201d400c80bf177e035497b80d081ab001414480bf013e2efc09b807500322d2403280d1976e055c5f340bf826e027c03a8019017e03440328c5902b23362068c6f9184a06bc0a892f718b102fe09b809f00ea006437c815502b602fc0d792f7183d02fe09b809f00ea05840aa801918fa019637c86ab0d5a4bdc1bb4005813e04dc002806500ea2f4c66286f90de21aac37b86ad0332056c0ea837701e9019600c86f90de21a9c35583f10482360a002c6a7026e362404f801900ca035405f80d104e6000c0738215034e0012073c0fb1b11035609b807480cb027c09b801900ca02fc03a406580ca0f844b040bf998a1be437886f717a606640ad8e3901e9027e06a809f1b12039c07d800507c2035404f81370d4e039c6c480fb000a10fc0568215034e000c134827319e62f4c0a088cf03fa35fc2af9423017e45c40e041d98d5a00e20d3c5b708ba3632002c68b0d0e303c05791bb000a0712073c0190df21a1c347868d03a2074c0e781cd06aa361428981f10371027e09b86a704e2034c04f80d50d0e1a3c3889305034e07441ad409f83e2027c03283e1193d027e35381ef042a04dc13881f10abe034c195828904fa039c0fa81fb03ee027c5e385b703b22fcc6078fca83ef33a42db81f71a15027e05f94230e521ccc83087bd013d07ee69185b71b9a07de1728d5c83eb12140a0409f838210fc04f8445181e3f2c85f8d3083831a9c35486ad08da193401c40e783822fbc073802d0c9a303c18088cf087e372c05f834c83df00640f640138d4e1aac00941db80121ca209bc01900da04dc0ed8b3508b61be4353868d07c2115422e851103da0cd43c48dde83db005c0f3c0fb1ba9076e05580a7015a11d426582a71b6d04de343868f026e23bc66593a103b60e2c61191bb1b26003a0edd3a1026e01b437c86f1174a07cc9f381dd0452061209bc137174a1ab448d41bd995630ea09bc0190df21a1c34786a70d1a02a40de8361026e36241aa806903be08e419a8d84837b003c9d041b98d4e003c19a4199837231b2032c68b0d0e02b4002401987c6066403286a700320a2c32081bc838b1a1c34786a705c60b941a992af0f1236920ccc01900ca09d414581b520961a3c00790050332360a0dac6870d1e0b8c0da41998d561aa435387fd06f608ac1a48199001d070e355896681cf1a9c32080e6837b1e246c641b997a605546624065803201940a0c6ad0d521a9c01c406580ca006435383df1f96039e3c48de280cb006435680fb0c82378c0a080e700c9006e00d862f0c522e5a032c0fb0c82378c3548065036306f45c5406581f60b7c14e86ab0c82378c1d182f50df21bdc00780cb106e20044098065207a486464583ab03620ff421d82b51c81050600c80fb0c82378c17a86ad1a9a05044cf86a9037206f61b98b8c83731aac1d180fb001e032c41b8801243206c407d860d001e032c41b88010b46087481e83ab102622c44b941b195c2127456e41418d5a039e032862f0c5227ea032c6ad133d006e2178b908033006c032801901a20c040734065851a006200dc019051a006400d82890282003c00d80190512050405586a7042a0c1432686a70006362402b85b71b1a01946bf8933049a06c4636832f1aee2af46de8d85032a33120d8c4c70d560ab40b541418d0e1a3c975401980361a1c34786a7036207140de821500ea006410e81b912da070c5f781db01560504642835b02aa36f467041db8602079a0e1c1b100361a9c0e281bd042a01d400c821d037225b418081c3178e076c0f3cc0f18f611746e741db8d0e1a3c055814106b631846de81551971070e0d8801b0d4e07140de821500ea006410e81b912da0c2418081c30282039e63d80e683b311745f941c38d4e06f410a85b7003606c418481c500ea006410e81b912da0cac182864d098e1a1c347835b03862fcc5db8065175211745f18beb181e36f40eb8bbf17762044a2090648387006c347868703621a9c0e281bd042a01d400c821d037225b41ad8309060a19340e18c8900ca2ea422e8c79190236f4a118c590e661ef440841c380361a3c34381b10d4e07140de821500ea006410e81b912da0d6c18086f10dee05540e1867119ca074463d41c380361a3c34381b10d4e07140de821500ea006410e81b912da0d6c184868d1752137a00cc3050d0e1a3c0e0801912da09f45e18ce90b6e342c22e8c0f028231741ad815503a232d200cc4c70d521aac3568297003236040b541bd803607140de81c2838b0a0414581b8838703ec0e0cd0704fa36220dec01b03620c24180868f0d1a08740dc896d05160cac0348d2d17de06f40738dcf09a24fda0decdd50cca254c6f18ce105b602ec0b08bfe8373182414b41b586a6003a0d8c1b1060a1a9c356800f125106c600d868f2451006e13982e104e20c2400d81b504cd006e263801b03620f7c607401b803e006c35586ad023a05aa0dac68f0d1a0f7c05793f70282077c66941b1a76e4c320d5c07b132106a63019398832f065c15741a7a5521d720d1c07b139d06662ec85871d0e032e03d819900d243848a780ca83330f8c034807b2429013e355820d009e0f24260412d825a12a2004c12d001100de096803681b704b406d4195825a) (q (ReplayFast.packedGroup 6 0x24a04cc0250bae001c0028295000e0fa400e80bd004a017c39887b100ee16d42e881450ca2342c6da859f012703ec2f1407782820092021cbc30b3e2f6a012c44f004a0fbc6ea4025812601dc0128007000a0fbc1f48d6f1a0e007405e805f0e521cac83b90611706356469680431a9a20b406c80991bc6183c6df404385da341c0028d6f008603341288c1a80872fec5f6903110a2376c642804319ce32ba04cc00507de35bc8d793e90836448460d4093800e0fa400e807707de00146b780bd00be1ca485585b5004a341c0028d6f02fa0a547d080931a9901de1f78bee80cb2fbc031c27917a5012e002805f1aca01840258cc102be06946194025804a001c1f780051ade368414a838d04c217446708c6b00c500960128641000e0fbc031c00517de35bc6838da11bb6378c05e802d059e072c22581928097001405e80b3180d00962288007000a0fa400e83ef1b662fbc6b78d07017a009406b85730916106c02f872b17061e648908c1b0f2236fc1ca83b70df21bc437b8dd50962011e0d28306804b0fbc67080051ade0e346d0401d80ca2f6c01d8bc2800f0fa400e80fb00ee02fc1b080070d4e4aba003c0bf04d6001c03b814d003a175c05f802502e2012c03189fd06c2026406184c707b6136c09a813917ee374466c8d27037e00146b380bd0056015c0308729059a05946f28c17008e36e2061c8690042511a04cc0d51b21018e37c83e306c2277a025c6f917ae2f9c19f8139098e277a012c00700ee007401280fd0bae347c68d804b13fa12c4693404b8d161a1c04c4025800e03f403b801d0bae1a2c343804b18e202640128c708097001c03b814d003a175c002804b1aae2f5c6c880630e5241dc83080c313fa03562588d98818703f434586870b6a17548568d3b1b3205fc175874901ae030c6ce404b800e03f403b801d0bae1a2c343804b01332cbc2ea404b800e01dc00e802593fa03f4353817f089e035c04d80fb042a16dc6eb84b11b69001e353801d0d52076403b814d003a175c05f80050df21aa434586870de21a9c35583dd07c609ac2ea800702da05dc0128bcf1ace31a46608d13017632ac6ab804b0afe03546b5402580ee02fc00e83dd04d6001c0bb816d0d161a1c2eb85d507c61be435486f10d4e1aac0128be7176e2efc04c804b0afe2fac06acd4f0032158c26485df167502665df800527f5012e37c86f105e2077c18a8186804b01dc05f801d07ba09ac003817702da012c34586870bae17541f185b5029a018c394872f20c21ddc04c80d501ce082c082802481cf02f400286f7058635146878c65197a033469f8cab0376004469d82ff175213246a440d5a15a0e3c65c4099817a05dc0b6804b029a1aa435386ab0d5a091c0ff8d3f1a4e318465c86350abe03ca003c68b0d0e175c2ea85b5029a00145d98c33187e30ac63387290e5641845c190ad185e32540028c33056e001c7e98c5f083620cc62040778132007405f80050d4e1aac5f38d671b5a02f40178c670e562e0c06a8c4904d614e469380e918fa01dc60b80d3034a0cac4018cd881ab00bc35486a7020e16d41f180d518fa054403a40d5800a359c37c826b0c8a349c19580d08133007405f86a70d56113c03a809917b603545d984b1027213ac53e40d5800a1be435486870d1e1a9c35586f704d614e409980e901d62edc1968157177e0694161903106b6034a04cc075000a1aac0ac80d504d614e40748c6918c20b3404c40d580ea05840af81590df21aa435386ab0d1a30fc60f8c25005e073c073810306720d0497b8edb0ae6144c06a8c4b0bb2093a081c6a90d4e1ab41f1803881cf01a493c83e30291026604c879d1a12018c633815918e9026605e86870d1e1a9c17d865101a60d6c03a815902c2322404c8c58803b02fc00286f90de21aac37b83ef06622fbc6b78dd5005e00741838c630e521cac5c180e70a7203a4642815900e9039e83b906101ce00146b7816d190a09ac696817719c2200c19580bd029a32ac6d081bb059a014c081886b195e06842ff8c1a8207131c264936b1bb636fc55e8c771bc5039e0028d6f02da32141358d2d02ee3384401832b017a05346558da1059a1a2c34385b50baa1714008880509922af46ed401d87de2fbc0028d6f017a0cc40178dd5017e1aa435684b102be04e402e84c70e521cac830838101ce007413588691a5a16d416685c50022040a073c3ef17de0cc401780051ade02f46ea815f00ba1cbc3d4872b0f322e0c09c84c70962113c073886926d60e4c6df83b718be106c60d80cd0916157c0f684fa81cf00141f78dd506622fbc6b780bd07ba1d3c06e8bf681ab0014619832b0686034461540bf817e0fa46bd40d1859a4b4c63140bf817e00146a98bd31b1a0b4401783ef1b1219449ad40bf800a0fbc0c4829880cb00bc0168cfa80331d6417e4005800a0a2c30485f904ea00640da81c480330014032806d051602fc00c80d10d56006435386ad01e6360a068c6f90de215fc08a83d1062902fe032814d000a0064343868f0d4e1aac145860900da17e413a828117a6000c6798201005a01843949061017e35dc6c9818d18da41646c1816b0bba138c95740bf82860cac85f864105b63632032c065000a0064146828b17a6360c03a86f90de21bdc0ac815f18da416407a4065800a0a2c1468bd30032) (ReplayFast.packedGroup 6 0x44c466a40179972377465a401380120094003800100720074009801700521a9c0138cb9008e32d2014c6ad050a00a432a809f19c100a666a802782b601d200bc0130012009400280070002226401c801d0d561ab400b8285004e33546228d8101d231e40aa8074804f1be435486f10d561bdc35686550ca633841838d2d1bc6360409991e901d20adc03f8c851a9a431c0aa80311b422ea46ed4017802600240128005000e000444c8039003a1aac35682950bf2005c0148ce91856017c394872b01ca2e0c1288c01248606840748c911ae2318200bc2cd002e194c02b8cb51a16009c1c68cf6804f32d402986f9054a2ed462e8d0303b6457a00bc6a7004e348a009c0170072001c00e80131a46002400086a90d4e041c6e58285004f011c67f4017800e00740098d230012000401c85b5002e00ac6224017800a22640d280171825004e0048025000200e400e80050df21a2c34386f10dee195401685b507c617e42ea83e100260a54696802b060e07e404d802680571a9c015816701a100b601c80250ca619540048005000e000444c801d0d4e00b43208d31008e342a02bc6a7008f059c04e402d8df21bc437b82851a5a378c0168729102a017c60d802b008d00b6166828500a600b46ed844301b601c40c58da1195e072483e8c84805b4184142845f12da0cac3cb910b1a99009e343868f0d4e1aac3568d8101d24c7c0694009804a00140038001113200e400e86870d1e0a4414c85d70bf200b46bf80030ca60b346c680270e521cac83b8b83001201946c28bb506a6015c0d28a951815015e37c86f10dee03d403b80571db50196221806480ef000c343868f18da0d5c06f8151189a35dc0e8882e8013009c003801d007200040128005053217e40298008804f001c00e80390002009400282910532175c2fc802d11321be437886ab0dee1ab440a805f2296302c013802b01ea04740d282d280cb014c038818b193607240ce8c6d25ee015e263816a805b001444c814d22961ca483090ab029a087402986a90d4e1ab417b80091afe000c3298d8d00ae00b410a82551a7e1adc1038fbd13d5015e47781f31b6e446c69b8205222d00b632986a90d561ab401690cf137a27841c484ed202a27c2016c6a70d5a24a44f38bd108ca302c04389b280130bdc3948d7f198a194c004838d1b1a36145da8d7680531aa435586ad004e00ac0178029005a30ac68f8c0119d204740d081331e420efa00bc029104100060008017176601940038be30de21a9c1da8bd302ee0d845f38bbf0ace003c5c24001802e2ecc032800117b600e400e8bc7059a015c0038be3018a1aac356919d00ee2fac03e8bf3088a01e420d841d08462f7c5d79351022e490c0d284fd17760374074939319f101f60038be3003a2f1c02b8039059a00045ed8065002e2ecc355807717d62f4c343868f0d4e2f9c1fd83410bf2136c5da804280f3019401c801d178e0b34003934517c501de2218195177e06945d78423006a032200bc06500022f6c35386ab17ce12c409c8b21098e005a032c00717c600e432a8bef0bf2194c3208bf280870d6c4b64001800e2f8c01c80010caa01945f740018072010c03b8baf003a2f1c166800717c6031435486ab05f61e6c5c1807d044e000420d841f077e394c5ef4001800a1bdc03b800717c600e40628043175e00745e382cd05f61e6c5c187a10f7a01f4161934500f244a4220800117e62f7c2da910e80fb1ab435486ab0eb6106c03e407780862a440038be30b1a2f7c2208043007200745e382cd0d521aac32a934508360e649f74065872e010e00e800507d60a5201cc007000a358c5e7889900721cbc3bb804300ca354c03a800502da05dc6b38c691b1e3302032c0051866001c6b18bcf1132019403b8007000a358c5e7889900861bc41da86a70d5a279c0028d53005600e43958381013231a406f81011ace138409c4099800a05c46b38567198101de007800506c2354a032c04300e9018e2718138808700e43958b83000a010c619815f1acd010e0a680050d521aac356919d0086301c0148ba300f2356c20d86d68087053435586ad000a490c0d280e9198205546344039800a1aa435586ad04ca356c50c881500be452c6778c07005605346198d530266467404386d6803b007400386a90d4e1ab402180630072372a031c2791afd010e03b827900c60014021801d0d521a9c35680651f4205f41a18039000a001c44c80531ade341c6d08c85005a0b3c0e381911bc6443c6df84410325019603b8279000a007437b806305820264032804281331aa435380fb12e101960028d6f1a0e01943208de280ef018c0028043003a354c67980650c823632031c00504d6354c135826f1b1203ec025c6552179010e00e806302822fba00ec043003a001c02585c90ba2372c6f180651a0e09ac6c44065805a194c168935a809700740324043803a00142fc8d6e803b0074002804304d6354a00ec04b000a010c5e780071ac616d467794230e62098c3d8801c8097001402180071ac6193c2e88d728087001c01286510caa17446e640258d5a268200ec00f0bc9001e00286a90d4e1aac00380250bae0fa400e8bcf17ce010c14a80770ba20f8c5f986510b5e2e5200ec02507d2001c00e80050d521a9c35680991ace33bc6ad859f00961cc43d880390b6a)))) (q (q (ReplayFast.packedGroup 6 0x190200bc001007a1be434386f10d4e1aac356919d034a4dbc156801f002e08cc2bf8338804f000437c86f10d561bdc18381a5055a33840ab8c84803300043558c3f034a0ab4666815718e9001e0048007003100960128000800f009c01480090002001c141817b000a1a9c35586f70672070c9db82c7058211741758c72805300041f88db6804f189c296802701f620e2013c0050dee002400080070506033c0e9911b058205ec3558027110613c44ab402780120066000800702f61ab414785051ba9001e00480010df2001c00c80fd004e00440d7801725ee0a3c26381391ba9009e004800100d201b44b64025851e375200cc009000200640b9817922710066003800100121be437886ab0dee005c4b6828f00d20ab4183401780120004343868f0c722e9c4b640078012005c00386ab00021be434386a70d5a1a34008819b004a0684156828f0a26137c0478dd51ba201a40dc400781fa005c0038019004e37148998080804f1aac25886850029009600086f90de21bdc356850507e60c1a00cc6ab00321a1400a801d00c630fa00ec3ed000100660008dad07ee079a00bc6f90de215fa004c009000201b46c180131b12000400286a90d4e1aac19c83e307e2046c063401387e60002008c06d00010026000800907e63622004c0051aa6001c6bf86551b8e1a9c07d8aba800f0fc4000c0010c1200140038bcf0012116c00086870d1e1bc435386ab0dee19ec33988610912005c0158be7176e2f5c0138bc706b60cbc1b4814d05320e345df81d3270e05dc0098bca800f002422d8001000a1bc437b8019000e12241f483ef0ce6007401580111b22356c63a80bd02b232ac68f82ef0fe60e3466640118032001c1f7801d000a009463481590012116c00084890dee1bc4339802b1aae00bc030872920ee41840148d13189a00440c640298052001a013c00500021bdc3788026804b002422d8001000e122400286f70de20fbc339802500570bc44b74025800e0094014c001000a1bdc37883ef004f063c33940258002193401280271a35009601780010c9a11ca00ec001000a1bdc3788673091200246b38c7d017a2ea46cc838d19b231ac52e82ef029a32ac69340198002001460a80178012136c0ee8001000a1bc437b84850749004e6068bb28013004c0038001000a1bc437b83e907de19cc004801705e2006463a8daf1ab636b40e484c9017a233c17f81d701c6328200cc0050dee1bc41f7867305e21a1c34684df08ee11f424284890df2026c46781b703ae144c7e480191ad631a46b38cc1192e357c26485630621006623e86f90d1a144c7e4802f0d0e137c00286f70de20fbc3398c670e5241dc00c8c7d1ba233646dc8ca902aa111c1ac812d0656140c69340198d56121435386ad01e5005e343868d0012137c00383e9000211f4242801d0d521a9c3558025005231c46c88d990992006400b819707620d840078af680531a1c346800909be000400286f70de2001c1f7867307d20074009802918ea356c6d680bd02b2005c65583610a06347a014c001000e004c1f78009004a072c343868d09be11f42428053000a1aa435386ab005e00a46ea8c851ade13240ac8019032e02f416783b100ba2be400a87290a6a062a014c001000e002401286870d1a137c23e8485000a1aa435386ab005231a46b384c90032065c1d880fb15ed00a600980010c9a009e16785d2804b1a1c34684df0d56121435386ad01e63742004c001000a1bdc378800707de19cc2428489003a1c4c0048d6b1b3a0e340138cdc801300040038013003a122424280050dee1bc41f78673004a00240138cc8801300043268007002600742448485000a1bdc37883ef0ce60094014802f0012359c167935a8013000400383ef090a122400e8009004e3382004c01300020014003847d090a122400e8009004e3302004c02f0396047c32680bd059e319c0c98731088e1ec40b1802b02e200246688139098e4daa015c6a90d4e1aac1a4884d0a6a07942f3402987d23334013c171187900961f48005004a356c389838d1b2100960028b5b1ace1c4c1c68d98803b001c00080050de21bdc00e8d53004a331424483ef0ce61c4c1c68d76804b0004003801d1b06073c06b86f90de21a9c35586f7090a11f40fe816901ea05ac26383e907de35ec6c484b101f646bc9f68b24803b1a1c34684df1b0a31b400980070002360c0ac8017030a060c0d28c0b179a1ca483b8ce7033a326a009c0070d0e1a345f58013176e2f9c26f84c902722ecc00080170d4e12145e98177177e158c1148b3a8027001c0098be7000a000435386ab0dee1ab400b84c702722ecc07492431b020b1c2428954802f1a9c35584850671004e5e98beb000e1be437886ab02e205b45f38bbf0afe2ecc2b1801509620fa45ed4009801205dc0b68c58801330940b88c1e800f00040028c148003001434386a70d561ab43468007007200040298899004a0024009814d22961ca400b817105ee00a400e84df01e6371463e8dd1088607240c5401d800e007400080130012005c0bb8171004a00a41b0814d001e009c10786a7098e0f8c09c86410f12375a014c013000e1bc41da4027800a22646158113183e2af40de4017800a00740138007002600e40008899029a452c395877d071e005a013c009000e009401c8285071e) (q (ReplayFast.packedGroup 6 0x2b411d4039801e000c145828900721c249ab878b011900e60078003051639ec1388e6104fa3974100828906c60db404587290e5e41dc83087a9216a39f404784c708ba00e4728818d1cd636f4088886b080e395201cc4c71be2448c26d8e591cee39e401b85630071023e0078003051237c41b1836d0112003c00182711cc209f472e808b0e524184100828906da39440c68e6b011e123c088408f801e000c1b1808b0e5241dc72882711cc209f472e820120c206347358e77061a04ac9408e7903ae339c72a408b8116000c1448df104fa286472e408b801e000c1388e6104fa397410082891be20db405880bb1cb2448c9549305186a450c7288e6b1caa10140ac8e7680cf019c001403d9cf637c405e859b1cee0fec1e180891ca205648a587310f62024c01e85b50ca2512473e40899cee000c76d88811d02396401b8e790afa39ac2b184ae81070db4007403782c2057c72c402180f60204007870900060d8c04180890f1635d41ba800f0c16000c1b6888706c6262402d84e51f26019c78c85b71f2a512422e8021072646743ec81471cee0a0c75280371ded02261ba897e8107003c3848d75001e000c1b6888706c61c243c585250af601cc1bf8f711d3a054c735919d17e901fe00783ad081a003c8fb925900da182c34983fb0fb24dac1cc80ad014e23341858bab024a0efc36b814a806b01b43af4003806a000c03a407da122003a02cc00f0c1610348fb86e51f9e0a9c34a936b0dea00c201ac00f0c16103492c806d23ee42447e786950fb20a9c9b586f5015600c488a8059033a4092001c00f0006384c0a6840d006a01f474a81591ea501f600790911db500d60018e1300fa3b2a001c00f00f6000c765814d1ea6055c0ae8e951cce03a49b7801721224d82001c00f0006053403d86e100664db40b781d303a23d541a8826309724aec4d24033847a003a001c00f047a05bc74a8003034a399c0a98f528007391c001803507da3d12001ce47029a4db40e88f3900fe000c13d826d04e63d5c7778f2300660b3c05b8f590c9a174425c407f801e05349b681d11e72074c7aa816f1d2a0cbc1d68f5323ee132425c92bb081a28e203ec1611ea501e6300800e80ef16dc83f93c701f101c67c084ff1d6901ae4e889fb00ae2632034ce9b1ec613247af406589623992031c4e909ca0052030c0051f4e0fea021c5f7001d00b6305800e8027004c021802d1df613fc756405d81523ff2029c1d5039a0612027c1a30a762cf201fc0532456001a00bc07b002e03fc01f4017802e32ec37a8d74802f1b1c92c925d01fe01ec11686c700ba125c6ba82310dd61bd40278c0507d60fb40458017052a0e2c940871120864bec1d9807480bb01ec8488109007d003e03d800e80b33d347aa84ff1d65015e274853306ea0282025c023009612fa003c513000d015628a800680a7145c00340518a3e001a025c51b000d011e24f8006808b1ba4003404383c60302019c033017100165598004801f003c4d1403f801e24a201ec00f0bcd00e600784f88037006c0d840238932001a007c07b001e266c03d80591235003e00780cb106e2004034803d06fa00fc10e8023008a1a8c021803c8047003c0658837102600f40228499000e1a8c34f869b0d2a00e41be85891fae0a740288022807f00fc2d340239f46096c0114045801e00f46588069019620dc40083ab00f640f44cf4043843a32744cf403f875608fc076403d807a003a01cc039035500f601c81210356032c41b880100d20e9c33e83b100f6015201cc00f019620dc400807b01da0874409899f06fa16240348245207900c62888006805f0224537402d9b923e2a015c1191c46133c69580830ed6049a014cf471e8613fc758401f800e1ba400f4027a012068a000c0010b31009600080f68047000410d401f80023efa00ec001255500660009248802f000410940139d763aac27f8eb88023116c0224009801234440034009878e01ec27e891b021e014401181e0800f01ec4cb400587f61f641ec83d6800300041f8800100da002437c86f10d4e1aac009800507c60f840088241193e0ce2002c0010026001c00286f10dee19dc036801d00121aa435380171ae636d46e68de31b1a195493c8283172a167c685401780121aac000801300da001c00286f10dee19dc3538789074649e42788d6f122a372a004c0070002001437886f716ee002400380010d521a2c34386a71baa360c13b85d5020d0046003868b0d0e4cc2004c001051e360a003c00100120a0c008800700021a9c35586ad002e00641f983ed277636ca00cc017004a002200bc011000e00041f883ed002e007c2eb80050de21bdc33d86a70d5612c400c8b2119de195467f401f8bae001437886f70cf6001c6ad804b1b55006635486a70d5612c42cf8b0e802f175c00286f10dee19ec35486a71ace005c6804011800e000400286a90de21a9c37b80110026359c6808dd507e20fb433d80179b8a36b432a859f172900460048001051e001435386ab0dee004400b82c700323fc400086ad0d5601ac004827726de03a400f919d007e1a1c34782331752010a00cc6f7000a005c1638011000e1be435486f10d4e1aac18389551fe221841f18970802f1a9c003801100ea001435486ab0dee007400c8027002e30a42cf8b0f014a1394430813b07c6) (ReplayFast.packedGroup 6 0x12637a804f097a017c0048037066e025491f844f015e0334024405d83d60e4465340598c4e02b448c40558656221c035808100be2744091837509ca1494039837f1d3d014631781ac809b13bc040401180220f0400b800507ce0fac05b92a880230f0400b800500220f9c1f48bf501624aa2001c1750005010e9b18002807b09dc001403980c2000a019c03d000500961448002803b09f4001401b8506000a008c177000500160218003010600e4033805f25524c1401986f5011a001431d8011097e3b1c24d8085221209749ba40118072019c02f8005034a4aa431d930500661bac379808d0c8e0f740084005800600cc03d803900ce017c98286f3000a069492782b1021a4442008c003007200742ea8bf704e20b1a002c03900ce00cc02f805d004a4aa41ee84130072019c02f9305255200cc03e802900ba0094026825922861bd40fe81d300aa03c40d9808507ba0f5c03d808d07c600140088052800b0014037805100360202028cf911ee612c42ee404d800603c414182351565009602f93050dea1bac01c80870cbe04941cd804d091a06cc3d9901f039a143c2cb8024809b01ec375804d00b20144721405d8072019c02f92a9260a00cc37a86eb011a48fc06b8009010e450c0d9807b249e467402c82b11c850146375803900a2047202cc003007209f45fb901f00a3165c00e403380a200cc08c891a806700e403380510dea0024019405380be0202028c07b123a01f41f1807b00a2078c49589190f5e247a017c05f0dea00ba028c03900ce017c094404f8106000a019c0bd246e067c76340278dea0ddc952401b8a62269200ac91f00a20292008c01108ca222423289a9136a015c4be401180d6221a001c07d06fe004400d8ecd000601f40198f3b025e07ac04b40118006005401980bb00f601d4255806309de272a001c07d0176006c03691150022000c05c8033066e028c054807d005a006c050806d00a62334790830a802b00b4013869501121bd401980bb0022000c03c80a1017201ec02e8f5d00d2013c00a80e100ca14cc02c405d805a009c34a80890dea02ec008800300f60174034c035136d0176016807d006602ec008801b00f2028405c807b009e005402e80e100ca3d840c085dd1e7d019602c89c3104a26f202ec5630a663b4458c805996461764173404f805a009c34a80890dea0044001803587d212f2018c05f0afd004605d8033010201f423080110062006c1bf8ed4806301f42308035110202e4050803300ba0604008802d00363cec76487171e7e3a447a081570c9e23da008c07d0066006c0508011099a00c4048804f1eb6159c767403180660044266802d00fa118400d8079006204bc5ce85d9001500c6008807d08c200d401980b9099a2a2c04b812f0a5e13a47ad4011802211841f68058802300b4013869501121bd401980a126d60194008803080cb02e4016807d08c200d404486f30dea02849b58435004e190434a84bd07f60dc4019801b00f21334032808b00d23d247b28f5100162dfc143408b86e201ec4fd8f371192018c1ba8a3480d31334230813f0c9e09fc7788f4b1da63d8c2cf856719ad019603d92e51eba3d7c32789fa80bb0174682401b805a006a017c66d1d8500a65b88c348037028405c807b0112022c05f86f506fa026498292a90036035c91f91430012021c0d9919d07cd006e050808b017e022437a80270d2a026495492a701864c140538edb017212e41be837f00f201ec3ec80cf22864dac092807107da0f9c014919d00d2006c1d183b1005e019479d40699e8201a422c40c3a5524c140188007039a4d249b687d881330264013407980f2009c34981a906f901fe5ec89a4806b00d403f40c188b601c6294801707ce2a5c24d84bc80df01c47c1400f80de003a05fd355001d02f6251800e8177103400740b9875a003a05bce2d001d02d6703800e816735d400740b1908a003a056c5c1001d029e919800e814b1fec00740a1a3ee003a04fd34d001d02769ab800e81374974007409986d6003a049c409001d023e3c5800e811b17bc007408b8dce003a044cfcf001d019e36f800e80c31b74007405f8e12003a01ec6db001d00ee363800e80731b1400740378e0e003a013c6e5001d00360079357004d00160078003001a0a0c72e82771cc208040168e7b000a49741f683e31ce200ec2cf82230ef6418485a803c801b003400780051cee00b41ef80391cc637c405e935700060db48a5805f02b200dc16c8e51039e4c14639400d801e00e47318003001a09ac73082cd000a00b41f1925d1be202f473d87310e3e0bec328803d8c8239f2006c005005a0f8c01c8e7b00ce0a52002c00f000a182c73d4005801e0014001836d00f6175c01e828307da39742518e711bda167c73b800d00c6224a01ec00f0bae001401c8e6300060d8c1b6803d0fb24aa41868e59071a39aa01ec00f07c216d401c8e631be202f4001836306da39dc04485ef1ca205648a587310f6203e43288e7d0a063984655937f1cd50016002800304ee39841418e5d04020a3c73d83ed1ce2167c01d803d0f0a1df4111403d801e0014804800304ee39841418e5d04020a3c73d803906c60db485a8e7d289211744318e51031a39ac17892c512750016007860b001e00e4731800306c60db471680b5201200f43ec8061000a))) (q (ReplayFast.packedGroup 5 0x24c01484b9005e12b41f88025003600f40058f7902623dec77980771e25002e005808080130534003832b000203f4004809d01261bd4009815d02a63b0c1bf8e8280270024049809d0102001c195800101fa4a941f1801313f607ac7728ed7001e101c7734013829a03f419586f51d864a94009814f04923a7c02884071d51004e1bf8ed68013001c00480130101005e001804d00c626da009c99500ae2692004c0070656000407e814d00be149400480730969002602f85250ea5001e000800900fa000c04080fd029a263c4bf81eb09de34e448c8981000e34d42b5843d0cfe1fdc4c487d1000a03c425984b70442261a003c0810a5a14c400340098012027400b801300fa260200bc07d131d004e001801300fa25fa009c99f0d76004c68e807d1319004e272884b0fa2004c03e898d12fa1abc8d88045016a261a009c84b00be1f8c3e88041003d0006001807d00f6267c000809d00fe005c92b8013131a25fc4c0922d1a39004e001807b132601ec03e807f0026000404e807b1329005e4c789d50006271c009c4e51fbe1f3c3d187d703d10006000807b002301f403f4001800201f41bf400f8ca2193c02e40018006053403d800f233a0df40008011000a4aa41f34011800601f4007837d00f60004021808100d605348ce924f0766009400d936f0f6603bc0758011011e19041f8801880231bd49b3803f056202540114001800601ec03e814d01261bcc37580110002396c0134001800600ec03d814d07664dbc1f1800107da04f2008c00300f6493c98281a522220ac400e82c2801f000c03d8081133e0534736806309de07ac4e189c7136e395c31583e3097239ba005c00309de264a004c07d1231001e02380b30dea00ec1c38006800701f4005855f0006013c954800500e1000e0048003011e0302004c00b06fe003c00880090016005c22c853300562692008c00b06fe003c008837f0016005c007845909d207ac771400f801e3b52008c04f012d003e1f785290006019c34a80348017002c0408521002200c4001801707d20a7c0074011800a113c038400b801602040028521000603042bd400b8102121c001c07d0026013c0058011002e01ec001802380be1334029837f00fe3b52001c00900160f041e7804f00f61bd437580330de6008c025803f01d6068488480031fa20b1448d401983d6124a009c3e900171bd401c804907f600f425e801b0216005c351869f0dd600cc01b800b0156097c00c400b80fa013c37a803900920fec25e805f003601d41bf80090046094c00b84cd15124db4985800b1daa0202005c4cd08b204bc5ce84e90016004c297859f1f09) (q (ReplayFast.packedGroup 3 0x26dc1ba84ef1a6a14c40228014800f000c0278887010201f402b897f00b2115a002c02d00020e1448d4001809e01ec443807b002200040a6800700120014005800f002e004c320801902a6027c348814d06563b6c00d84e509620034201891f016a273200dc003000a26fc028837f1d45006600189c709ca2752009c00706560dfc0094017800627ec02a89c28027000c007809f0d22157c0a68009000e0cac0058edb000203f42568f791d3e00940918f2913aa274400686550bb2008448f8e251399003e0a68009000e0cac00580050102005c01484b900d63de40078f7a80170024002814d000e0cac00080fd013a) (ReplayFast.packedGroup 0 0x3d802d0002026c00289a50006013c443808103d601f492b800700b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39408 : (runProg 6 (evenMask 217) (s39408,get4 s39408 0) p39408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have good : Claims4 f s39408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R (R Z5421 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z6050,Z1876,Z1876⟩,⟨(R u84 Z2707 84),(R Z6783 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4782 u22 22),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1009 84),(R (R Z5551 u29 29) u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2070,Z6222,Z2070,Z2070⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4891,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1215 84),Z5769,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6386 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7578 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z595 u108 108),(R Z5318 u26 26),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5846 u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2504,(R Z6552 u28 28),Z2504,Z2504⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5466,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1931,Z6104,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z6879 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1046 u22 22),(R (R (R Z5571 u29 29) u93 93) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2123 121),Z6262,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z7263,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z499,(R (R Z5200 u22 22) u26 26),Z499,Z499⟩,⟨Z1328,Z5786,Z1328,Z1328⟩,⟨(R u126 Z2386 126),Z6428,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3333,Z7658,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5337 u26 26) u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5866,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6594,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z5489,Z908,Z908⟩,⟨(R u7 Z1981 7),Z6146,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6899,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4850,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),Z5708,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2186 u108 108),Z6306,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3033 57),Z7418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,(R (R (R Z5230 u22 22) u29 29) u93 93),Z538,Z538⟩,⟨Z1374,Z5804,Z1374,Z1374⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,⟨Z3382,(R Z7740 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5378 u26 26) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),Z5972,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2644,Z6668,Z2644,Z2644⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4389 u29 29) u93 93),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R (R Z5533 u29 29) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨Z2912,Z7102,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z392 1),Z4870,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5746 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,Z6342,Z2243,Z2243⟩,⟨Z3119,Z7482,Z3119,Z3119⟩⟩,⟨⟨Z564,(R (R Z5288 u22 22) u117 117),Z564,Z564⟩,⟨(R u84 Z1428 84),Z5821,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2459,Z6512,Z2459,Z2459⟩,⟨Z3430,(R Z7766 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z754,(R Z5397 u26 26),Z754,Z754⟩,⟨(R u100 (R u99 Z1797 99) 100),Z6008,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6708,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5425 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6791,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4788 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1013 84),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z2075 100),Z6230,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2950 121),Z7200,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4895,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1227 84),(R Z5773 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2332,Z6396,Z2332,Z2332⟩,⟨(R u126 Z3302 126),(R Z7592 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R Z5322 u26 26),Z599,Z599⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5852 u127 127),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u57 Z2512 57),(R Z6562 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7814 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5470,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1954,Z6114,Z1954,Z1954⟩,⟨Z2826,Z6886,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R Z4809 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5575 u29 29) u93 93),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2131,(R Z6278 u108 108),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7289 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z515,(R (R Z5206 u22 22) u26 26),Z515,Z515⟩,⟨(R Z1340 u94 94),Z5790,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6436 u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3351,(R Z7701 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z693 78),(R Z5364 u26 26),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1704 65),(R (R Z5870 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6608,Z2596,Z2596⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5495 u117 117),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z6154 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),(R Z7005 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4856,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z5720,Z1129,Z1129⟩,⟨Z2196,Z6314,Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R Z7444 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z544 u67 67),(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1378,Z5809,Z1378,Z1378⟩,⟨Z2428,Z6482,Z2428,Z2428⟩,⟨Z3388,(R Z7746 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R Z5382 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),Z5980,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u99 Z2649 99),Z6680,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3691⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4645 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z997 84),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2053 u36 36),Z6190,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2920,(R (R Z7133 u28 28) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z415 65),Z4874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5751 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7486,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z573,(R Z5298 u22 22),Z573,Z573⟩,⟨(R u84 Z1435 84),Z5829,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6520 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,Z7773,Z3445,Z3445⟩⟩,⟨⟨(R u32 Z775 32),(R (R Z5402 u26 26) u127 127),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u100 (R u99 Z1845 99) 100),(R Z6016 u108 108),(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨Z2693,Z6731,Z2693,Z2693⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5429 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u69 69),Z6080,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),(R Z4792 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),(R (R Z5561 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),Z6242,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),(R Z7248 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4900 u117 117) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1251 57),(R Z5778 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R (R Z5329 u26 26) u29 29) u93 93),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5857 u117 117),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u121 Z2541 121),Z6570,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,(R Z7843 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,Z5476,Z899,Z899⟩,⟨Z1966,Z6124,Z1966,Z1966⟩,⟨Z2837,Z6890,Z2837,Z2837⟩⟩,⟨⟨Z334,(R (R Z4817 u29 29) u93 93),Z334,Z334⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z5579 u29 29) u93 93),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2151,Z6288,Z2151,Z2151⟩,⟨(R u57 Z3019 57),(R Z7354 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z520,(R (R Z5218 u22 22) u117 117),Z520,Z520⟩,⟨Z1361,(R Z5795 u127 127),Z1361,Z1361⟩,⟨Z2404,Z6446,Z2404,Z2404⟩,⟨Z3357,(R Z7727 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5370 u26 26),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1729,Z5956,Z1729,Z1729⟩,⟨Z2611,Z6620,Z2611,Z2611⟩,Z3629⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R Z940 u20 20),Z5500,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2012 71),Z6164,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,Z7048,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),Z4862,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5736,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2214 u35 35),Z6326,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3071,(R Z7451 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z548,(R (R Z5273 u22 22) u117 117),Z548,Z548⟩,⟨Z1388,(R (R Z5813 u117 117) u127 127),Z1388,Z1388⟩,⟨Z2440,Z6492,Z2440,Z2440⟩,⟨Z3415,(R Z7757 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),(R Z5387 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z5988,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u99 Z2658 99),(R Z6690 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4770 u22 22) u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5542 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z2057 100),Z6198,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2925,Z7147,Z2925,Z2925⟩⟩,⟨⟨(R u65 Z424 65),Z4883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5756,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z6360,Z2258,Z2258⟩,⟨(R u126 Z3200 126),(R Z7530 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z578,(R Z5305 u22 22),Z578,Z578⟩,⟨Z1553,(R (R Z5834 u117 117) u127 127),Z1553,Z1553⟩,⟨Z2488,Z6528,Z2488,Z2488⟩,⟨Z3469,(R Z7787 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z5407 u26 26) u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 (R u99 Z1851 99) 100),Z6024,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨(R u100 Z2698 100),Z6743,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5459,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6092,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z2809 126),Z6853,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4797 u26 26),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1021 84),(R (R Z5566 u29 29) u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),(R Z7255 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z5193 u22 22) u26 26),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1276 121),(R Z5782 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z6412 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,(R Z7623 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5333 u26 26) u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5862 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2556 u117 117),(R Z6586 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3545,(R Z7849 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z5480 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1974,(R Z6132 u28 28),Z1974,Z1974⟩,⟨Z2848,Z6895,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4823 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z6298,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7405,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z526,(R (R (R Z5226 u22 22) u29 29) u93 93),Z526,Z526⟩,⟨Z1369,Z5799,Z1369,Z1369⟩,⟨Z2412,(R Z6456 u28 28),Z2412,Z2412⟩,⟨Z3375,(R Z7736 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R Z5374 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u36 36),Z5964,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2634 u35 35),(R Z6658 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R Z4277 u26 26),Z141,Z141⟩,⟨(R u84 Z944 84),(R (R Z5505 u117 117) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2019 71),Z6174,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7077,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5742 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2232 99),(R Z6334 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7458,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z5278 u22 22),Z555,Z555⟩,⟨Z1392,Z5817,Z1392,Z1392⟩,⟨(R Z2451 u127 127),Z6500,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,(R Z7762 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z5391 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5996,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨Z2667,(R Z6700 u108 108),Z2667,Z2667⟩,Z3718⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4777 u22 22),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1005 84),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2064,Z6214,Z2064,Z2064⟩,⟨Z2929,Z7164,Z2929,Z2929⟩⟩,⟨⟨(R u65 Z431 65),Z4887,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1202 32),(R Z5760 u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2267 u36 36),Z6368,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3205 126),Z7558,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z586,(R (R Z5312 u22 22) u127 127),Z586,Z586⟩,⟨(R u32 Z1563 32),Z5838,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2500,(R Z6536 u28 28),Z2500,Z2500⟩,⟨Z3475,(R Z7792 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z799 78),(R Z5415 u26 26),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1863 100),Z6032,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6755,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z5422 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6052,Z1879,Z1879⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6784,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z289,(R (R Z4783 u22 22) u127 127),Z289,Z289⟩,⟨(R u84 Z1010 84),(R (R Z5552 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2072,Z6224,Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4892,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u84 Z1220 84),(R Z5770 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6390,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7588 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z5319 u26 26),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5847 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2505 u108 108),(R (R Z6554 u28 28) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3498,Z7809,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z5467,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1937,Z6108,Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z6880 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4804,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5572 u29 29) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2125 121),Z6264,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z7264,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,(R (R Z5201 u22 22) u26 26),Z503,Z503⟩,⟨(R Z1336 u94 94),(R Z5787 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2388 126),Z6430,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,(R Z7692 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5338 u26 26) u29 29) u93 93),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5867 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6596,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z5490 u117 117),Z909,Z909⟩,⟨(R u7 Z1986 7),Z6148,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6900,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4852,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z5710,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z6308,Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z7439,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1375,Z5805,Z1375,Z1375⟩,⟨Z2425,Z6476,Z2425,Z2425⟩,⟨Z3384,(R Z7742 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z5379 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),Z5974,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u99 Z2645 99),Z6672,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4403 u29 29) u93 93),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R (R Z5534 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2032,Z6184,Z2032,Z2032⟩,⟨Z2913,Z7123,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z398 1),Z4871,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5747 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,Z6344,Z2245,Z2245⟩,⟨(R Z3120 u108 108),(R Z7483 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z569 u28 28),(R Z5290 u22 22),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1429 84),Z5826,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2461,Z6514,Z2461,Z2461⟩,⟨Z3437,(R Z7767 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z5398 u26 26),Z758,Z758⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6010,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6710,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R Z5426 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6804,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4789 u26 26),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1014 84),(R (R Z5556 u29 29) u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2080,Z6232,Z2080,Z2080⟩,⟨(R u121 Z2951 121),Z7213,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,Z4896,Z476,Z476⟩,⟨(R Z1232 u96 96),Z5774,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2334,Z6398,Z2334,Z2334⟩,⟨(R u126 Z3304 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5323 u26 26) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5853 u117 117),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u57 Z2518 57),(R Z6564 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z7833 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5471,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨Z2827,Z6887,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),Z4811,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5576 u29 29) u93 93) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2136,(R Z6280 u108 108),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7293,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z517,(R (R (R Z5207 u22 22) u26 26) u127 127),Z517,Z517⟩,⟨Z1341,Z5791,Z1341,Z1341⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6440,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3352,Z7702,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z696 78),(R Z5366 u26 26),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1712,(R (R Z5871 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2607,Z6610,Z2607,Z2607⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5496,Z932,Z932⟩,⟨(R u7 Z1997 7),Z6158,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7038,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4857,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5722,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u35 35),Z6316,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u121 Z3059 121),(R Z7448 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u67 67),(R Z5268 u22 22),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1379,(R Z5810 u127 127),Z1379,Z1379⟩,⟨Z2431,Z6484,Z2431,Z2431⟩,⟨Z3390,(R Z7747 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z5383 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z5982,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u99 Z2651 99),Z6682,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3694⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4667,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z998 84),(R (R Z5539 u29 29) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2054,Z6192,Z2054,Z2054⟩,⟨Z2921,Z7140,Z2921,Z2921⟩⟩,⟨⟨(R u65 Z418 65),(R Z4875 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5753,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2252,Z6352,Z2252,Z2252⟩,⟨(R u126 Z3195 126),Z7488,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z574,(R Z5301 u22 22),Z574,Z574⟩,⟨Z1436,(R Z5831 u127 127),Z1436,Z1436⟩,⟨(R (R Z2477 u46 46) u64 64),Z6522,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,Z7775,Z3446,Z3446⟩⟩,⟨⟨(R u32 Z777 32),(R Z5403 u26 26),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 (R u99 Z1847 99) 100),Z6018,(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨(R u100 Z2695 100),Z6733,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6082,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4793 u26 26),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1018 84),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2093 57),Z6244,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),(R Z7251 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,Z4901,Z482,Z482⟩,⟨(R u121 Z1265 121),(R Z5779 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2344,Z6406,Z2344,Z2344⟩,⟨Z3320,(R Z7601 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5330 u26 26) u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1659,(R (R Z5859 u117 117) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6572,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R Z7844 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z5477 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨Z2838,(R Z6891 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4820 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),Z6292,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7357 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,(R Z5220 u22 22),Z522,Z522⟩,⟨(R Z1364 u28 28),Z5796,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,Z6448,Z2407,Z2407⟩,⟨Z3359,(R Z7728 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5371 u26 26),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1731,Z5958,Z1731,Z1731⟩,⟨Z2612,Z6622,Z2612,Z2612⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z5502 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2013 71),Z6166,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,(R Z7049 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),Z4863,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z5738,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2226 99),Z6328,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7452 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z550,(R Z5274 u22 22),Z550,Z550⟩,⟨Z1389,Z5814,Z1389,Z1389⟩,⟨(R Z2448 u127 127),(R Z6494 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3417,(R (R Z7759 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R Z5388 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5990 u28 28),Z1755,Z1755⟩,⟨(R u99 Z2659 99),(R Z6692 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4774 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5544 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2059,Z6200,Z2059,Z2059⟩,⟨Z2926,Z7150,Z2926,Z2926⟩⟩,⟨⟨(R u65 Z427 65),Z4884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R Z5757 u117 117),Z1177,Z1177⟩,⟨Z2261,(R Z6362 u28 28),Z2261,Z2261⟩,⟨(R u126 Z3201 126),(R Z7535 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z580,(R (R Z5306 u22 22) u127 127),Z580,Z580⟩,⟨(R u32 Z1558 32),Z5835,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2489,Z6530,Z2489,Z2489⟩,⟨Z3470,Z7788,Z3470,Z3470⟩⟩,⟨⟨Z791,(R Z5409 u26 26),Z791,Z791⟩,⟨(R u100 (R u99 Z1854 99) 100),Z6026,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨(R u84 Z2699 84),(R Z6744 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5460 u117 117),Z859,Z859⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6854,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4798 u26 26) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1022 84),(R (R Z5567 u29 29) u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2117 121),(R Z6254 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z7256 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z486,(R (R (R (R Z5194 u22 22) u26 26) u29 29) u93 93),Z486,Z486⟩,⟨(R u121 Z1277 121),(R Z5783 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z6414,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3324,(R Z7628 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R (R Z5334 u26 26) u29 29) u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5863 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6588 u108 108),Z2560,Z2560⟩,⟨Z3546,(R Z7850 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z5483,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1975,Z6134,Z1975,Z1975⟩,⟨Z2850,Z6896,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4824 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R (R Z5584 u29 29) u93 93),Z1118,Z1118⟩,⟨Z2171,Z6300,Z2171,Z2171⟩,⟨(R u57 Z3030 57),Z7408,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z529,(R (R (R Z5227 u22 22) u29 29) u93 93),Z529,Z529⟩,⟨Z1370,Z5800,Z1370,Z1370⟩,⟨Z2413,Z6458,Z2413,Z2413⟩,⟨Z3376,(R (R Z7737 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R Z5375 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),Z5966,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2635,(R Z6660 u108 108),Z2635,Z2635⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4279 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z5506,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6176,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7078 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z386,(R Z4867 u127 127),Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5743 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2233 99),(R Z6336 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3104,(R Z7475 u108 108),Z3104,Z3104⟩⟩,⟨⟨Z557,(R Z5279 u22 22),Z557,Z557⟩,⟨Z1393,Z5818,Z1393,Z1393⟩,⟨(R Z2452 u127 127),Z6502,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R (R Z7763 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R Z5392 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 (R u99 Z1793 99) 100),Z5998,(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨Z2668,Z6702,Z2668,Z2668⟩,Z3719⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4779 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1006 84),(R (R Z5548 u29 29) u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z2067 100),Z6216,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2930,Z7165,Z2930,Z2930⟩⟩,⟨⟨Z436,(R Z4888 u127 127),Z436,Z436⟩,⟨(R (R Z1205 u20 20) u22 22),Z5761,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2268 u36 36),Z6370,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3207 126),(R Z7561 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z589,(R (R (R Z5313 u26 26) u29 29) u93 93),Z589,Z589⟩,⟨(R Z1579 u29 29),Z5841,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2501 u108 108),(R Z6538 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3488,(R Z7793 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z802,(R (R Z5416 u26 26) u127 127),Z802,Z802⟩,⟨(R (R u100 Z1870 100) u108 108),Z6036,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u100 Z2704 100),Z6759,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5423 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1883,Z6056,Z1883,Z1883⟩,⟨(R u100 Z2709 100),Z6788,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4784 u26 26),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1011 84),(R (R Z5553 u29 29) u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z2073 100),Z6226,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7197,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4893 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1221 84),Z5771,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6392,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7589 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z5320 u26 26),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5850,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2506 u108 108),(R Z6558 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3500,(R Z7812 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3826,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z888 u20 20) u26 26),Z5468,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6110,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2821 u117 117),Z6884,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1049 u29 29),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),(R Z7283 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z505,(R (R Z5203 u22 22) u26 26),Z505,Z505⟩,⟨(R Z1337 u94 94),(R Z5788 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6432,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3337,(R (R Z7693 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R (R Z5339 u26 26) u29 29) u93 93) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5868 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6598,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,Z5492,Z910,Z910⟩,⟨(R u7 Z1987 7),Z6150,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u117 117),(R Z6961 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4853,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z5715,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2188 u108 108),(R Z6310 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3046 121),Z7442,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R Z5232 u22 22) u29 29) u93 93),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1376,(R Z5806 u127 127),Z1376,Z1376⟩,⟨Z2426,(R Z6478 u108 108),Z2426,Z2426⟩,⟨Z3385,(R Z7743 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z5380 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5976,Z1746,Z1746⟩,⟨Z2646,(R Z6674 u108 108),Z2646,Z2646⟩,Z3689⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z961,(R (R Z5535 u29 29) u93 93),Z961,Z961⟩,⟨Z2044,Z6186,Z2044,Z2044⟩,⟨Z2914,(R Z7128 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z404 1),(R Z4872 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1165 71),(R (R Z5749 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,Z6346,Z2246,Z2246⟩,⟨(R Z3121 u108 108),(R Z7484 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z5291 u22 22) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1430,(R Z5827 u127 127),Z1430,Z1430⟩,⟨Z2463,Z6516,Z2463,Z2463⟩,⟨Z3441,(R Z7768 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u32 Z764 32),(R Z5400 u26 26),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u99 Z1808 99),Z6012,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6712,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z6064 u28 28),Z1894,Z1894⟩,⟨Z2732,(R Z6808 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z304 7),(R Z4790 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z7217 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4898 u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1235,Z5776,Z1235,Z1235⟩,⟨Z2336,Z6400,Z2336,Z2336⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7594 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R Z621 u14 14),(R Z5324 u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1614 32),Z5854,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2521 57),(R Z6566 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,(R Z7837 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z5474,Z895,Z895⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨Z2830,Z6888,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),(R Z4812 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z5577 u29 29) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2138,Z6284,Z2138,Z2138⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7316 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z518,(R (R (R Z5208 u22 22) u29 29) u93 93),Z518,Z518⟩,⟨Z1355,Z5793,Z1355,Z1355⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨Z3353,Z7704,Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5367 u26 26),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1718,(R Z5872 u127 127),Z1718,Z1718⟩,⟨Z2608,(R Z6614 u108 108),Z2608,Z2608⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z5497,Z935,Z935⟩,⟨(R u71 Z2007 71),Z6160,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z7043 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),Z4859,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5723,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,Z6318,Z2212,Z2212⟩,⟨(R u121 Z3060 121),(R (R Z7449 u28 28) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,(R Z5270 u22 22),Z546,Z546⟩,⟨Z1384,(R Z5811 u117 117),Z1384,Z1384⟩,⟨Z2432,Z6486,Z2432,Z2432⟩,⟨Z3412,(R Z7754 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R Z5384 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z5984,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u99 Z2655 99),Z6686,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3696⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4768 u22 22) u26 26),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z999 84),(R (R Z5540 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2055 u36 36),(R Z6194 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2923,(R Z7141 u108 108),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z421 65),Z4876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z6356,Z2254,Z2254⟩,⟨(R u126 Z3197 126),(R Z7491 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z575,(R (R Z5303 u22 22) u117 117),Z575,Z575⟩,⟨(R u84 Z1440 84),(R Z5832 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6524,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3447,(R Z7783 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z780 u14 14),(R Z5405 u26 26),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6020,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u84 Z2696 84),(R Z6738 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6084,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6844 u28 28) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4794 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1019 84),(R (R Z5563 u29 29) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z7252 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4902 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1270 121),Z5780,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3321,Z7602,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5331 u26 26) u29 29) u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,(R Z7845 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5478,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1971,Z6128,Z1971,Z1971⟩,⟨Z2839,Z6892,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4821 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z6294,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7372,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z523,(R (R (R Z5224 u22 22) u29 29) u93 93),Z523,Z523⟩,⟨(R Z1365 u28 28),Z5797,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,Z6452,Z2409,Z2409⟩,⟨Z3372,(R Z7729 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5372 u26 26) u127 127),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1732,Z5960,Z1732,Z1732⟩,⟨Z2613,Z6626,Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4259 u26 26) u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5503 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6168,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2897,Z7063,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),(R Z4864 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5740,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2228,Z6330,Z2228,Z2228⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7456,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z5275 u22 22),Z551,Z551⟩,⟨Z1390,(R Z5815 u127 127),Z1390,Z1390⟩,⟨Z2449,(R Z6496 u28 28),Z2449,Z2449⟩,⟨Z3420,(R Z7760 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5389 u26 26) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5992 u28 28),Z1758,Z1758⟩,⟨Z2661,(R Z6694 u108 108),Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4775 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5545 u29 29) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z2061 100),Z6202,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2927,Z7158,Z2927,Z2927⟩⟩,⟨⟨(R u65 Z428 65),(R Z4885 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5758,Z1182,Z1182⟩,⟨(R Z2264 u36 36),(R Z6364 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3202 126),Z7538,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z583,(R (R (R Z5309 u22 22) u117 117) u127 127),Z583,Z583⟩,⟨(R u32 Z1560 32),(R Z5836 u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2490,Z6532,Z2490,Z2490⟩,⟨Z3471,Z7790,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z795 78),(R Z5410 u26 26),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1857 100),Z6028,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2700 100),Z6749,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5462,Z864,Z864⟩,⟨Z1925,Z6100,Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6855,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4799 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z7260,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z490,(R (R Z5198 u22 22) u26 26),Z490,Z490⟩,⟨Z1316,(R Z5784 u117 117),Z1316,Z1316⟩,⟨(R u126 Z2382 126),Z6416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3325,(R Z7650 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5335 u26 26) u29 29) u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1694 65),(R Z5864 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,Z6590,Z2563,Z2563⟩,⟨Z3547,(R Z7851 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z5487 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1976,Z6136,Z1976,Z1976⟩,⟨Z2857,(R Z6897 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1121,Z1121⟩,⟨(R Z2183 u108 108),Z6302,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3031 57),Z7409,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z531,(R (R (R Z5228 u22 22) u29 29) u93 93),Z531,Z531⟩,⟨Z1372,(R Z5801 u127 127),Z1372,Z1372⟩,⟨Z2415,Z6460,Z2415,Z2415⟩,⟨Z3378,(R Z7738 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R Z5376 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u36 36),Z5968,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2640,Z6664,Z2640,Z2640⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4313 u29 29) u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z947 84),(R Z5507 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6178,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2908,Z7090,Z2908,Z2908⟩⟩,⟨⟨Z387,Z4868,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5744,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2235 99),Z6338,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3115,Z7476,Z3115,Z3115⟩⟩,⟨⟨Z559,(R (R Z5281 u22 22) u117 117),Z559,Z559⟩,⟨(R u84 Z1422 84),(R Z5819 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2453 u127 127),Z6504,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R (R Z7764 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z5394 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 (R u99 Z1794 99) 100),Z6000,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨Z2671,Z6704,Z2671,Z2671⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4780 u22 22) u117 117),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z1007 84),(R (R Z5549 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z2068 100),(R Z6218 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2939 57),Z7166,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4889,Z440,Z440⟩,⟨(R u84 Z1209 84),Z5766,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7562 u108 108),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z593,(R Z5316 u26 26),Z593,Z593⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5842 u127 127),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2502 u108 108),(R Z6548 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3489,Z7794,Z3489,Z3489⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5417 u26 26) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R u84 Z2705 84),(R Z6760 u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R Z5424 u29 29) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨(R u84 Z2710 84),(R Z6789 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4785 u26 26) u29 29) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1012 84),(R (R Z5554 u29 29) u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z2074 100),Z6228,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2949 121),(R Z7198 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4894 u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1224,Z5772,Z1224,Z1224⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨(R u126 Z3301 126),(R Z7591 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z5321 u26 26),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5851 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7813 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R u84 Z891 84),(R Z5469 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1951,Z6112,Z1951,Z1951⟩,⟨Z2825,Z6885,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4807,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1050,(R (R Z5574 u29 29) u93 93),Z1050,Z1050⟩,⟨(R u121 Z2128 121),Z6276,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7288 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z514,(R (R Z5205 u22 22) u26 26),Z514,Z514⟩,⟨(R Z1339 u94 94),Z5789,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6434 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,(R Z7696 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z691 78),(R Z5363 u26 26),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1703 65),(R Z5869 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6600,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z5494,Z915,Z915⟩,⟨(R u7 Z1992 7),Z6152,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6996 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),Z5718,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z6312 u28 28),Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z7443,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R Z5233 u22 22) u29 29) u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1377,(R Z5807 u117 117),Z1377,Z1377⟩,⟨Z2427,(R Z6480 u108 108),Z2427,Z2427⟩,⟨Z3386,(R Z7745 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5381 u26 26) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),Z5978,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u99 Z2647 99),Z6678,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3690⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4633 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z969 u67 67),(R (R Z5536 u29 29) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2052 u36 36),Z6188,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2916,(R Z7132 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z405 1),Z4873,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1167 71),Z5750,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,Z6348,Z2248,Z2248⟩,⟨(R Z3123 u108 108),(R Z7485 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z572 u28 28),(R Z5296 u22 22),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1434 84),(R Z5828 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2472,(R Z6518 u108 108),Z2472,Z2472⟩,⟨Z3443,(R Z7772 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z765,(R Z5401 u26 26),Z765,Z765⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6014 u108 108),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6713,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5428 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨Z2735,Z6837,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4791 u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1016 84),(R (R Z5559 u29 29) u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2086 57),Z6240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z7246,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4899 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1250 57),Z5777,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2339,Z6402,Z2339,Z2339⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5326 u26 26) u127 127),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5856 u127 127),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7839 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5475,Z897,Z897⟩,⟨Z1963,Z6122,Z1963,Z1963⟩,⟨Z2836,Z6889,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4816 u29 29) u93 93),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5578 u29 29) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2140,Z6286,Z2140,Z2140⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z5212 u22 22),Z519,Z519⟩,⟨Z1358,Z5794,Z1358,Z1358⟩,⟨Z2402,Z6444,Z2402,Z2402⟩,⟨Z3355,(R Z7723 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5368 u26 26),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1720,Z5954,Z1720,Z1720⟩,⟨Z2610,Z6618,Z2610,Z2610⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z5499 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6162,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2884,Z7044,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z365 71),Z4861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5734 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u35 35),Z6320,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z3069 u127 127),(R Z7450 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z547,(R Z5272 u22 22),Z547,Z547⟩,⟨Z1386,(R Z5812 u117 117),Z1386,Z1386⟩,⟨Z2434,Z6488,Z2434,Z2434⟩,⟨Z3413,(R (R Z7755 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R Z5385 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z5986,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u99 Z2656 99),Z6688,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4769 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2056 u36 36),(R Z6196 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2924,Z7144,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z422 65),(R Z4882 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5755,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,Z6358,Z2255,Z2255⟩,⟨(R u126 Z3198 126),(R Z7526 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z577,(R Z5304 u22 22),Z577,Z577⟩,⟨(R Z1443 u96 96),(R Z5833 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2482,Z6526,Z2482,Z2482⟩,⟨Z3449,Z7785,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z785 78),(R Z5406 u26 26),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 (R u99 Z1850 99) 100),Z6022,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,⟨Z2697,Z6739,Z2697,Z2697⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5456,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6086 u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6852 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4796 u26 26),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1020 84),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2112 121),Z6250,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4903 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1271 121),Z5781,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2346,(R Z6410 u28 28),Z2346,Z2346⟩,⟨Z3322,Z7604,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5332 u26 26) u29 29) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1680 u35 35),(R Z5861 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u121 Z2548 121),Z6584,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7846,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z5479,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1972,(R Z6130 u28 28),Z1972,Z1972⟩,⟨Z2847,Z6893,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z6296,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z7393 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z525,(R (R (R Z5225 u22 22) u29 29) u93 93),Z525,Z525⟩,⟨Z1368,(R Z5798 u117 117),Z1368,Z1368⟩,⟨Z2411,(R Z6454 u28 28),Z2411,Z2411⟩,⟨Z3373,(R Z7733 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z705,(R Z5373 u26 26),Z705,Z705⟩,⟨(R Z1734 u36 36),Z5962,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2620,Z6656,Z2620,Z2620⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4269 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z5504 u117 117),Z943,Z943⟩,⟨(R u71 Z2018 71),Z6172,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7073,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4865,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5741,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2230 99),Z6332,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7457 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z553,(R (R Z5276 u22 22) u127 127),Z553,Z553⟩,⟨Z1391,(R Z5816 u127 127),Z1391,Z1391⟩,⟨(R Z2450 u127 127),Z6498,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,(R Z7761 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z5390 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5994,Z1763,Z1763⟩,⟨Z2666,(R Z6698 u108 108),Z2666,Z2666⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4776 u22 22),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1004 84),(R (R Z5546 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z2062 100),Z6212,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2928,(R Z7163 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u65 Z430 65),Z4886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1191 32),Z5759,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2266 u36 36),Z6366,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 Z3204 126),(R Z7557 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z584,(R Z5310 u22 22),Z584,Z584⟩,⟨(R u32 Z1562 32),(R Z5837 u127 127),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2495,(R Z6534 u28 28),Z2495,Z2495⟩,⟨Z3472,(R Z7791 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5411 u26 26) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1860 100),Z6030,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2701 84),(R Z6754 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5464,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z6878 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4802,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5569 u29 29) u93 93),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),(R Z7261 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z5199 u22 22) u26 26),Z493,Z493⟩,⟨Z1322,(R (R Z5785 u117 117) u127 127),Z1322,Z1322⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6418,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3326,(R Z7656 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z5336 u26 26) u29 29) u93 93) u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1695 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6592,Z2576,Z2576⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z5488,Z907,Z907⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨Z2858,Z6898,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),Z4849,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5586 u29 29) u93 93) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2185 u108 108),Z6304,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3032 57),(R Z7413 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R (R (R Z5229 u22 22) u29 29) u93 93),Z535,Z535⟩,⟨Z1373,Z5802,Z1373,Z1373⟩,⟨Z2418,Z6462,Z2418,Z2418⟩,⟨Z3380,(R Z7739 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R Z5377 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),Z5970,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u99 Z2642 99),Z6666,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4377 u29 29) u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R Z5508 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2910,(R Z7097 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z389 1),Z4869,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5745,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),Z6340,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),Z7481,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z561,(R Z5283 u22 22),Z561,Z561⟩,⟨Z1423,Z5820,Z1423,Z1423⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3428,(R (R Z7765 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5396 u26 26) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6006,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2677,Z6706,Z2677,Z2677⟩,Z3729⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4781 u22 22),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1008 84),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z2069 100),(R Z6220 u108 108),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2940 57),(R Z7168 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4890 u117 117),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1212,Z5768,Z1212,Z1212⟩,⟨Z2310,Z6382,Z2310,Z2310⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z594 u108 108),(R Z5317 u26 26),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5844,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2503 u108 108),(R Z6550 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3491,Z7796,Z3491,Z3491⟩⟩,⟨⟨Z811,(R (R Z5420 u29 29) u93 93),Z811,Z811⟩,⟨Z1873,Z6044,Z1873,Z1873⟩,⟨(R u100 Z2706 100),Z6762,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39408 ok39408)
