import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s13870 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080992560946430024) (lf 286725) (lf 286725)) (lf 1450033) (lf 14966939803) (lf 819754097556504628)) (node (node (lf 1695889) (lf 5903624711100845686792) (lf 1695889) (lf 1695889)) (lf 34638576050203) (lf 13355992209000575549482) (lf 864793387331960860)) (node (node (lf 837756402512576650) (lf 6272613645666841002010) (lf 837756402512576650) (lf 837756402512576650)) (lf 15235342531) (lf 17114783927) (lf 7084387488397454164012)) (node (lf 100617059377319) (lf 14966989007) (lf 3490125) (lf 1144014369366933558))) (node (node (node (lf 1335443) (lf 8053882964) (lf 1335443) (lf 1335443)) (lf 8855301943827497287824) (lf 6913040483) (lf 100064618807350)) (node (node (lf 10805715081) (lf 891787498916200456) (lf 10805715081) (lf 10805715081)) (lf 4362575917) (lf 132507192090855) (lf 128649974775836)) (node (lf 10805829783) (lf 98531217821735768226848774) (lf 3318163) (lf 7084369478396991160372)) (node (lf 92919941079177) (lf 14027440272) (lf 3178857) (lf 105559827742784))) (node (node (node (lf 319495) (lf 139646433427556) (lf 319495) (lf 319495)) (lf 99517749035156) (lf 135805726941383) (lf 131948912148487)) (node (node (lf 12013756563) (lf 8191020978444014092300) (lf 12013756563) (lf 12013756563)) (lf 140200686117051) (lf 7583965233) (lf 819747497869492264)) (node (lf 105563922088080) (lf 44535120437257) (lf 3195173) (lf 98964100153396)) (node (lf 8633859947400709554314) (lf 52232775721031) (lf 3449251) (lf 117653516157000))) (node (node (node (lf 1155211) (lf 891800695404544032) (lf 1155211) (lf 1155211)) (lf 8120623157) (lf 8121016361) (lf 1080992562758418538)) (node (node (lf 963870386419851398) (lf 6272613642368306118676) (lf 963870386419851398) (lf 963870386419851398)) (lf 4362592305) (lf 1728691) (lf 92365688242216)) (node (lf 88255274414891845003001860) (lf 44535388921869) (lf 3522875) (lf 100062001168438)) (node (lf 4228259887) (lf 66526963769431) (lf 774711504212951080) (lf 1035945568885194824)))) (node (node (node (node (lf 548899) (lf 131948912214092) (lf 548899) (lf 548899)) (lf 132503030849709) (lf 53332690001951) (lf 98965375451188)) (node (node (lf 1302663) (lf 675614716802023432) (lf 1302663) (lf 1302663)) (lf 105015911276715) (lf 131407411765419) (lf 105561169854492)) (node (node (lf 18143888187405) (lf 882793493800976416) (lf 18143888187405) (lf 18143888187405)) (lf 55531042054213) (lf 991321) (lf 864785694508711980)) (node (lf 8486285992611741450374) (lf 16040714443) (lf 3342673) (lf 102261292859450))) (node (node (node (lf 4630585349) (lf 117655798022230) (lf 4630585349) (lf 4630585349)) (lf 12148170915) (lf 15504007331) (lf 102263910498362)) (node (node (lf 14027071633) (lf 5682263784414951669772) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 132507192058031) (lf 131949449314332)) (node (lf 12819095707) (lf 1035945575395639430) (lf 3293449) (lf 819754096281436212)) (node (lf 792726454291169416) (lf 5839167571) (lf 3359083) (lf 105561169952832))) (node (node (node (lf 1368199) (lf 1144042956669255786) (lf 1368199) (lf 1368199)) (lf 4228309015) (lf 1108016365720846502) (lf 9329115232)) (node (node (lf 5704687637) (lf 7231799293808627335180) (lf 5704687637) (lf 5704687637)) (lf 140200686117023) (lf 132507124760752) (lf 864783492264230952)) (node (lf 2617548835) (lf 5973352521) (lf 3309863) (lf 1035926878395613236)) (node (lf 26941055131685) (lf 118211661586583) (lf 3391869) (lf 128649974612040))) (node (node (node (lf 42334217805837) (lf 104461859749950) (lf 42334217805837) (lf 42334217805837)) (lf 450601) (lf 7584129065) (lf 864783491727163420)) (node (node (lf 188425) (lf 882786896731209748) (lf 188425) (lf 188425)) (lf 106115691323553) (lf 958549) (lf 963862687287787560)) (node (lf 99517145063557) (lf 1495239061920055308) (lf 3522881) (lf 100063611781174)) (node (lf 4228243495) (lf 53332287332425) (lf 92368037019688) (lf 126450683084872)))) (node (node (node (node (lf 1335429) (lf 8053882956) (lf 1335429) (lf 1335429)) (lf 132503030833321) (lf 17114587343) (lf 98965375615028)) (node (node (lf 1695919) (lf 6494001586253917896712) (lf 1695919) (lf 1695919)) (lf 104466155454618) (lf 129207784521898) (lf 6443040796)) (node (node (lf 1302559) (lf 7674728333653995716650) (lf 1302559) (lf 1302559)) (lf 13222035588) (lf 208915397509180) (lf 1053936877918814252)) (node (lf 3288670247) (lf 1712209) (lf 3490133) (lf 102262635036730))) (node (node (node (lf 11074084997) (lf 1144031961552978006) (lf 11074084997) (lf 11074084997)) (lf 12282388627) (lf 13134604253569890156580) (lf 105562445217856)) (node (node (lf 1812127763) (lf 6272559594774731063308) (lf 1812127763) (lf 1812127763)) (lf 69823350956063) (lf 131407411994831) (lf 6715425583125804515368)) (node (lf 1318945) (lf 4899528773) (lf 3293455) (lf 864790091213045812)) (node (lf 1400875) (lf 1728707) (lf 3285391) (lf 1053947873035288640))) (node (node (node (lf 756683911430455428) (lf 720652914447876108) (lf 756683911430455428) (lf 756683911430455428)) (lf 135802505322663) (lf 9076870067985174806694) (lf 131950455947364)) (node (node (lf 12080816274) (lf 6272586616372495335436) (lf 12080816274) (lf 12080816274)) (lf 140200551833759) (lf 811091) (lf 92364077596712)) (node (lf 11476967587) (lf 1663051) (lf 3457325) (lf 864791188845625398)) (node (lf 97318390292645) (lf 1108007568553951382) (lf 3539325) (lf 6443139144))) (node (node (node (lf 94567463469188) (lf 114357464399952) (lf 94567463469188) (lf 94567463469188)) (lf 8120705077) (lf 8121098313) (lf 837764092583575580)) (node (node (lf 729109) (lf 747680007421476886) (lf 729109) (lf 729109)) (lf 1597507) (lf 8121147447) (lf 92367030616104)) (node (lf 810740302977712260) (lf 6376005711) (lf 3211591) (lf 100063611977782)) (node (lf 12819243183) (lf 5973385289) (lf 1080956278874701864) (lf 126450683117640)))) (node (node (node (node (lf 1597575) (lf 117654187327572) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 53332690018385) (lf 100064887046198)) (node (node (lf 5436219409) (lf 7453367386077380771848) (lf 5436219409) (lf 5436219409)) (lf 4094124085) (lf 69826572574823) (lf 8053653532)) (node (node (lf 6375596059) (lf 891820484265033796) (lf 6375596059) (lf 6375596059)) (lf 56630687899719) (lf 140204243271902) (lf 94566053871660)) (node (lf 401449) (lf 62128917192777) (lf 3490145) (lf 105558217130048))) (node (node (node (lf 11074183301) (lf 126451891093604) (lf 11074183301) (lf 11074183301)) (lf 93091568025196665124454420) (lf 6912794663) (lf 9328951368)) (node (node (lf 14161191059) (lf 7305577262904345001996) (lf 14161191059) (lf 14161191059)) (lf 96114251522628260181950494) (lf 1974385) (lf 810740299956912168)) (node (lf 53330676293661) (lf 5973286983) (lf 3195163) (lf 963869282075738164)) (node (lf 129204361732267) (lf 12544308436063486623764) (lf 3359091) (lf 105561170149440))) (node (node (node (lf 92368641532038) (lf 82471224541206) (lf 92368641532038) (lf 92368641532038)) (lf 1107986125593821334) (lf 6913040425) (lf 1053968765970890854)) (node (node (lf 118209782145171) (lf 882782498684698636) (lf 118209782145171) (lf 118209782145171)) (lf 9371810785588751483038) (lf 2023635) (lf 1035920280117641256)) (node (lf 12013887651) (lf 15772278987) (lf 3309873) (lf 864791192066850870)) (node (lf 95119165653132) (lf 53332287348821) (lf 98965375057948) (lf 8053751880))) (node (node (node (lf 1187979) (lf 7231754255613330292744) (lf 1187979) (lf 1187979)) (lf 8120705065) (lf 13282160192310947151912) (lf 98960878764060)) (node (node (lf 1269787) (lf 7453367393773962166294) (lf 1269787) (lf 1269787)) (lf 13356277955) (lf 7986798679) (lf 810742498980167724)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 3342663) (lf 1144014369366769718)) (node (lf 16040452267) (lf 8120901705) (lf 819749699509993516) (lf 139646433263688))))) (node (node (node (node (node (lf 548869) (lf 128650914381896) (lf 548869) (lf 548869)) (lf 91882494649641645491191848) (lf 122059885199514) (lf 837768496066019380)) (node (node (lf 1302667) (lf 666607517547266056) (lf 1302667) (lf 1302667)) (lf 94905178124558541550665770) (lf 13355992207350703931434) (lf 105557948629020)) (node (node (lf 18143888236565) (lf 747685504979615776) (lf 18143888236565) (lf 18143888236565)) (lf 15235375299) (lf 16577781975) (lf 837764096744439852)) (node (lf 127005338443943) (lf 16040730831) (lf 3178833) (lf 864793387868880954))) (node (node (node (lf 1597587) (lf 126451891093588) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 7181475939) (lf 100064887242806)) (node (node (lf 11879456905) (lf 7674755336560062316552) (lf 11879456905) (lf 11879456905)) (lf 4362575901) (lf 140203907735787) (lf 8053850140)) (node (lf 12819112095) (lf 127008023044291) (lf 3416479) (lf 819754093060210740)) (node (lf 97318121824393) (lf 131955422773392) (lf 3228009) (lf 1035933474257174592))) (node (node (node (lf 581639) (lf 1080990362460094566) (lf 581639) (lf 581639)) (lf 12148048020) (lf 131407143297191) (lf 9329115212)) (node (node (lf 1220629) (lf 8781316788803793485836) (lf 1220629) (lf 1220629)) (lf 106115691372703) (lf 132507191877809) (lf 819747499211669544)) (node (lf 105563922088080) (lf 5973286981) (lf 3162407) (lf 98964100251700)) (node (lf 8633913990596238000266) (lf 52232775720983) (lf 3187075) (lf 6443073608))) (node (node (node (lf 1269899) (lf 87969185333280) (lf 1269899) (lf 1269899)) (lf 4362526761) (lf 6912811049) (lf 131950456012912)) (node (node (lf 7896026205551422750854) (lf 720657310145576980) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362592289) (lf 135255098540210) (lf 92365688307752)) (node (lf 99517145063587) (lf 42336231399437) (lf 3244351) (lf 100062269603894)) (node (lf 7449485359) (lf 6510288983) (lf 819747500218302504) (lf 1053959967663112264)))) (node (node (node (node (lf 1106053) (lf 8053751884) (lf 1106053) (lf 1106053)) (lf 132504104607919) (lf 69825498701855) (lf 1035926879670681652)) (node (node (lf 1695879) (lf 6493974564656153624584) (lf 1695879) (lf 1695879)) (lf 105015911276699) (lf 130857656139978) (lf 5100863516)) (node (node (lf 10478020867438799962132) (lf 7674728330355460833316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 55531042086981) (lf 1040507) (lf 963864884029227052)) (node (lf 8486322024707295297670) (lf 14966972615) (lf 3375445) (lf 1035930175722291258))) (node (node (node (lf 4630814725) (lf 117655798054998) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 15772442819) (lf 105562176553024)) (node (node (lf 14027202705) (lf 5903624713299868942348) (lf 14027202705) (lf 14027202705)) (lf 35738356244535) (lf 140203907735759) (lf 139646433427484)) (node (lf 12819095703) (lf 1035945575865442438) (lf 3326217) (lf 9371765743541136310324)) (node (lf 92919873962120) (lf 1761491) (lf 3457387) (lf 105559827841088))) (node (node (node (lf 1630343) (lf 666609718516678668) (lf 1630343) (lf 1630343)) (lf 3691307031) (lf 1071983720075411622) (lf 126452897726564)) (node (node (lf 46732801187861) (lf 7453160222693544607756) (lf 46732801187861) (lf 46732801187861)) (lf 140200551866551) (lf 132507124760752) (lf 864783493874843688)) (node (lf 2885984291) (lf 48933703852041) (lf 3326247) (lf 1080962874669400116)) (node (lf 26941055131661) (lf 122609976533143) (lf 3441021) (lf 131948912148552))) (node (node (node (lf 774698310208405636) (lf 107760394633284) (lf 774698310208405636) (lf 774698310208405636)) (lf 8120623145) (lf 8121000009) (lf 92363808899100)) (node (node (lf 729111) (lf 7674755343157132083220) (lf 729111) (lf 729111)) (lf 12953567408) (lf 958517) (lf 92367030583336)) (node (lf 99517413499013) (lf 1695823) (lf 3547567) (lf 1144014369366540342)) (node (lf 7449468967) (lf 66526963769429) (lf 92368305684520) (lf 131948912312392)))) (node (node (node (node (lf 1597573) (lf 126451891093580) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 17114587295) (lf 837769595577647158)) (node (node (lf 7600842271574581133446) (lf 765686709349597192) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 104466155389082) (lf 1071985919098699946) (lf 6711476252)) (node (node (lf 2214846491) (lf 855780692129726512) (lf 2214846491) (lf 2214846491)) (lf 13222035588) (lf 2089087) (lf 1080958476085690412)) (node (lf 3288670247) (lf 53331750395977) (lf 3277151) (lf 1144016568389795898))) (node (node (node (lf 13221568645) (lf 131949449314400) (lf 13221568645) (lf 13221568645)) (lf 12550824099) (lf 1892455) (lf 1035933476740448320)) (node (node (lf 10134659219) (lf 6493920523659648335884) (lf 10134659219) (lf 10134659219)) (lf 69823216705591) (lf 140203773485263) (lf 7084360464600666636328)) (node (lf 53330676293663) (lf 40136939708425) (lf 3326223) (lf 864790092555223092)) (node (lf 58827831877675) (lf 1728659) (lf 3309935) (lf 105561170116672))) (node (node (node (lf 79174032212100) (lf 76974069055500) (lf 79174032212100) (lf 79174032212100)) (lf 855784546461073558) (lf 7584145509) (lf 131950724382820)) (node (node (lf 12080816260) (lf 6272613637970259607564) (lf 12080816260) (lf 12080816260)) (lf 7084410014100092207262) (lf 679987) (lf 92364614467624)) (node (lf 11476983971) (lf 99740291179273090748661770) (lf 3178801) (lf 864791190724673590)) (node (lf 792728653582860428) (lf 1108003719927611542) (lf 3359103) (lf 6711574600))) (node (node (node (lf 385041) (lf 122054045843544) (lf 385041) (lf 385041)) (lf 434217) (lf 8121098281) (lf 864785690750451740)) (node (node (lf 270345) (lf 765694405930991638) (lf 270345) (lf 270345)) (lf 4765294659) (lf 8523800679) (lf 1035920281325846568)) (node (lf 810742502000967812) (lf 7449747535) (lf 3227975) (lf 1035927976699265078)) (node (lf 16040468655) (lf 8120901717) (lf 92368037412904) (lf 128649974808648)))) (node (node (node (node (lf 1204363) (lf 117655797940308) (lf 1204363) (lf 1204363)) (lf 132504104607889) (lf 1585320401457315920) (lf 100064887078966)) (node (node (lf 9731940489) (lf 7674728314962298044424) (lf 9731940489) (lf 9731940489)) (lf 4094124077) (lf 110621361578709332567834670) (lf 8053686300)) (node (node (lf 6375596055) (lf 936856480538820676) (lf 6375596055) (lf 6375596055)) (lf 98530627489893313900199942) (lf 140204243271870) (lf 1035922480349102124)) (node (lf 3288670217) (lf 101553901283135817486237712) (lf 3514795) (lf 105558754000960))) (node (node (node (lf 13221666949) (lf 1080992560946430052) (lf 13221666949) (lf 13221666949)) (lf 99517816152213) (lf 61029808136231) (lf 131950724382792)) (node (node (lf 10403111059) (lf 7453151215494289850380) (lf 10403111059) (lf 10403111059)) (lf 106115691405495) (lf 7584211025) (lf 7084369471799921393704)) (node (lf 6510092321) (lf 4899528713) (lf 3326235) (lf 98962757976116)) (node (lf 129205167038635) (lf 12544308434414017740820) (lf 3424627) (lf 1035933475465379904))) (node (node (node (lf 221195) (lf 82471627194390) (lf 221195) (lf 221195)) (lf 1107989974220062870) (lf 8121098343) (lf 1080990363466727526)) (node (node (lf 819742003734659206) (lf 5903633724897170210836) (lf 819742003734659206) (lf 819742003734659206)) (lf 9371810785588483047582) (lf 2023603) (lf 1080956277062434856)) (node (lf 15235113123) (lf 15772246211) (lf 3326257) (lf 100060658991158)) (node (lf 96768634421388) (lf 48934106603593) (lf 100064886702108) (lf 139646433132616))) (node (node (node (lf 1187975) (lf 7453115184498247565320) (lf 1187975) (lf 1187975)) (lf 991297) (lf 13282196221107966115880) (lf 98964099989532)) (node (node (lf 10404224882845061103626) (lf 7674728322658879438870) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 13624713411) (lf 7986667575) (lf 7084369473998944649260)) (node (lf 88859811120682653817520134) (lf 7449731143) (lf 3195211) (lf 1035927977907241014)) (node (lf 12819226791) (lf 1827019) (lf 864785695783780396) (lf 1053968763756265544))))) (node (node (node (node (node (lf 286731) (lf 131949449314376) (lf 286731) (lf 286731)) (lf 91882494582086001678942224) (lf 1826911) (lf 864790093561856052)) (node (node (lf 1433739) (lf 5903633718300100444168) (lf 1433739) (lf 1433739)) (lf 94905178124558541550665754) (lf 131407411962059) (lf 963875879145439260)) (node (node (lf 18143888236557) (lf 792721501253402656) (lf 18143888236557) (lf 18143888236557)) (lf 46734412161093) (lf 16577781943) (lf 864785691287486508)) (node (lf 127005875314855) (lf 13893198023) (lf 3211601) (lf 864793389747929146))) (node (node (node (lf 1597603) (lf 131949449314388) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 15772475619) (lf 864793392365174842)) (node (node (lf 14026940553) (lf 936823495189987336) (lf 14026940553) (lf 14026940553)) (lf 4094074925) (lf 132507192090799) (lf 8053882908)) (node (lf 14966595743) (lf 963883583311200390) (lf 3383707) (lf 819754094670823476)) (node (lf 97318121808009) (lf 16107839632) (lf 3309929) (lf 1080969471201968192))) (node (node (node (lf 1122439) (lf 1144040757646000230) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 135805189808295) (lf 9329115220)) (node (node (lf 3557007381) (lf 5903633720499123699724) (lf 3557007381) (lf 3557007381)) (lf 140200686117047) (lf 16175186128) (lf 9371765736944066543656)) (node (lf 12886220944) (lf 48933166948361) (lf 3227943) (lf 1080962874132430900)) (node (lf 8633913991695749628042) (lf 48934106488855) (lf 3219847) (lf 6711509064))) (node (node (node (lf 1400971) (lf 1071944680499691552) (lf 1400971) (lf 1400971)) (lf 532535) (lf 8121098341) (lf 131950724448368)) (node (node (lf 188437) (lf 765693306419363860) (lf 188437) (lf 188437)) (lf 4362477601) (lf 991349) (lf 92367030485032)) (node (lf 99517413499043) (lf 44535388872717) (lf 3309887) (lf 1035927976699035702)) (node (lf 3154468903) (lf 5973401673) (lf 819747500486737960) (lf 117655797940296)))) (node (node (node (node (lf 1138821) (lf 117655797940300) (lf 1138821) (lf 1138821)) (lf 106114751766697) (lf 105785658228184424395685918) (lf 1053941278180196404)) (node (node (lf 1433759) (lf 720650713075810312) (lf 1433759) (lf 1433759)) (lf 105015911211163) (lf 130857656139946) (lf 5637734428)) (node (node (lf 10478020867438799962124) (lf 855775194571587622) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 97926681079912863791333380) (lf 1007723) (lf 94564711465004)) (node (lf 1384489) (lf 16040714439) (lf 3424597) (lf 1053944574500208698))) (node (node (node (lf 9463472261) (lf 1035945570093285462) (lf 9463472261) (lf 9463472261)) (lf 12550856883) (lf 1053968771877191842) (lf 105562444988480)) (node (node (lf 1543675923) (lf 6051198665889813790732) (lf 1543675923) (lf 1543675923)) (lf 69823350956091) (lf 140203907735727) (lf 774711499716657192)) (node (lf 14966579351) (lf 44535120453701) (lf 3162383) (lf 837768491569725492)) (node (lf 96768366002312) (lf 14430134467) (lf 3162479) (lf 105561170018368))) (node (node (node (lf 4899282953) (lf 666609718919331852) (lf 4899282953) (lf 4899282953)) (lf 34638307581975) (lf 1108012517094375590) (lf 126453166162020)) (node (node (lf 98966046916740) (lf 7674521151578461880332) (lf 98966046916740) (lf 98966046916740)) (lf 140200551866543) (lf 16174940336) (lf 864783494143279144)) (node (lf 2886000675) (lf 5436416009) (lf 3195179) (lf 837769591081353270)) (node (lf 24741897609229) (lf 1108007568553951430) (lf 3473789) (lf 8053686344))) (node (node (node (lf 79174300680324) (lf 108859906261062) (lf 79174300680324) (lf 79174300680324)) (lf 991287) (lf 8120999977) (lf 92365419511836)) (node (node (lf 270357) (lf 6272613643467817746454) (lf 270357) (lf 270357)) (lf 12953567392) (lf 8523817079) (lf 1035920280117870632)) (node (lf 810742502202319010) (lf 5436465227) (lf 3195205) (lf 100063611813942)) (node (lf 11879702699) (lf 6510288981) (lf 1035920282600914984) (lf 8053850184)))) (node (node (node (node (lf 1204359) (lf 131949449314380) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 140202699579599) (lf 100064886849590)) (node (node (lf 3288473609) (lf 855758701897170952) (lf 3288473609) (lf 3288473609)) (lf 102816283967642) (lf 1957999) (lf 126450682888220)) (node (node (lf 2080595991) (lf 7674728336952530599984) (lf 2080595991) (lf 2080595991)) (lf 1613956) (lf 14093884496544902529086) (lf 94566053642284)) (node (lf 335911) (lf 62127843418185) (lf 3318163) (lf 102262635266106))) (node (node (node (lf 10000375941) (lf 139646433427552) (lf 10000375941) (lf 10000375941)) (lf 12550824083) (lf 7449927751) (lf 1053947875249963072)) (node (node (lf 10403094675) (lf 7010429357724455305228) (lf 10403094675) (lf 10403094675)) (lf 96111964126363120197550110) (lf 9372026984762097385646) (lf 810740296735686696)) (node (lf 4362346525) (lf 5436416071) (lf 3277079) (lf 98961147363380)) (node (lf 90067113590792198824411146) (lf 46734814781461) (lf 3342703) (lf 1035933474257403968))) (node (node (node (lf 756683911430455428) (lf 81372115566612) (lf 756683911430455428) (lf 756683911430455428)) (lf 1107989974220161190) (lf 8121016421) (lf 9060679780)) (node (node (lf 5838921751) (lf 720652912099065868) (lf 5838921751) (lf 5838921751)) (lf 9371810785588751548590) (lf 111830139851395718072385586) (lf 963862685005971496)) (node (lf 12013854883) (lf 12175328511995280900106) (lf 3211569) (lf 8486367065097252634678)) (node (lf 96768634470564) (lf 1108007568553853078) (lf 3383707) (lf 126450682986568))) (node (node (node (lf 385055) (lf 130850138996824) (lf 385055) (lf 385055)) (lf 991285) (lf 7583899689) (lf 94562832187420)) (node (node (lf 729121) (lf 792716003695263766) (lf 729121) (lf 729121)) (lf 5033730115) (lf 8523800663) (lf 1080956277599633448)) (node (lf 810742502202318980) (lf 5302214727) (lf 3260743) (lf 1080963973644058678)) (node (lf 11745452199) (lf 6510288969) (lf 92368305848360) (lf 131948912345160)))) (node (node (node (node (lf 1335435) (lf 8053850196) (lf 1335435) (lf 1335435)) (lf 7084346957107568115856) (lf 1585320401457315872) (lf 1035927979182309430)) (node (node (lf 11879456909) (lf 882780299661443080) (lf 11879456909) (lf 11879456909)) (lf 4094124061) (lf 110620845065368920025317422) (lf 8053751836)) (node (node (lf 6375858207) (lf 936857580050448454) (lf 6375858207) (lf 6375858207)) (lf 98531217785703672605851654) (lf 140204243140798) (lf 1080958476622889004)) (node (lf 335881) (lf 101553901350691461298454544) (lf 3424613) (lf 963875879145504832))) (node (node (node (lf 73735) (lf 128650914381924) (lf 73735) (lf 73735)) (lf 12148162724) (lf 131407143526599) (lf 9060679752)) (node (node (lf 12013723795) (lf 7674512144379207122956) (lf 12013723795) (lf 12013723795)) (lf 106115691405487) (lf 7584210993) (lf 819747495990444072)) (node (lf 10805821584) (lf 48933703852101) (lf 3440925) (lf 1035926877187407924)) (node (lf 129205167022243) (lf 12544308436063486509076) (lf 3506547) (lf 1080969471739166784))) (node (node (node (lf 352267) (lf 84670650449946) (lf 352267) (lf 352267)) (lf 4362526773) (lf 7584145481) (lf 1080990363735162982)) (node (node (lf 963857191810515078) (lf 675621313871790100) (lf 963857191810515078) (lf 963857191810515078)) (lf 9371806279240076607646) (lf 1859795) (lf 92367030386728)) (node (lf 1351717) (lf 1053955576127045770) (lf 3522869) (lf 100061195862070)) (node (lf 1433647) (lf 66526426882133) (lf 105562444922908) (lf 117654187327560))) (node (node (node (lf 1302673) (lf 7674476113383164837896) (lf 1302673) (lf 1302673)) (lf 991273) (lf 13282196226605658472488) (lf 100060390408220)) (node (node (lf 12550660251) (lf 891795195497594902) (lf 12550660251) (lf 12550660251)) (lf 13624729795) (lf 17114783975) (lf 819749695013699628)) (node (lf 88859811120685952419553286) (lf 7449862223) (lf 3342667) (lf 1053942376416755766)) (node (lf 16040452263) (lf 1826971) (lf 94567328940076) (lf 1080990361923141704))))) (node (node (node (node (node (lf 548875) (lf 139646433427528) (lf 548875) (lf 548875)) (lf 91882494649641645491159056) (lf 69825498701911) (lf 864790093830291508)) (node (node (lf 1695883) (lf 6493929528659879837704) (lf 1695883) (lf 1695883)) (lf 94905178115550791936065562) (lf 131407411962027) (lf 1053947873035026460)) (node (node (lf 15944730714125) (lf 855771896036704288) (lf 15944730714125) (lf 15944730714125)) (lf 55530505183301) (lf 16577650871) (lf 864785693166534700)) (node (lf 6715398561535624495238) (lf 14966972619) (lf 3244369) (lf 864793391090106426))) (node (node (node (lf 7158066364012550996100) (lf 139646433427540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550840499) (lf 15504007363) (lf 102263910105146)) (node (node (lf 11879587985) (lf 5534689831825006821388) (lf 11879587985) (lf 11879587985)) (lf 4094009373) (lf 140203907735783) (lf 126451891093532)) (node (lf 10671579287) (lf 1035941177349128326) (lf 3227913) (lf 819754094939258932)) (node (lf 96768366002340) (lf 1728595) (lf 3342697) (lf 105561169920064))) (node (node (node (lf 1237127) (lf 1080992561483350122) (lf 1237127) (lf 1237127)) (lf 4228309031) (lf 1108016365720846534) (lf 117656804851798)) (node (node (lf 5704491029) (lf 6272568601973985820684) (lf 5704491029) (lf 5704491029)) (lf 140200686117039) (lf 16175186096) (lf 837761894499958824)) (node (lf 1335331) (lf 4899512329) (lf 3260711) (lf 98964100382772)) (node (lf 1417261) (lf 52232641372183) (lf 3375485) (lf 126450682921032))) (node (node (node (lf 1663115) (lf 91267720216614) (lf 1663115) (lf 1663115)) (lf 8120705079) (lf 7584129097) (lf 1144046256076603504)) (node (node (lf 270359) (lf 792714904183635988) (lf 270359) (lf 270359)) (lf 11806208975238779502624) (lf 958565) (lf 963862685677174824)) (node (lf 99517413531813) (lf 1495237412451287052) (lf 3350935) (lf 1080963973643829302)) (node (lf 4228243499) (lf 8120901719) (lf 864783496760524840) (lf 6711672904)))) (node (node (node (node (lf 1204357) (lf 8053850188) (lf 1204357) (lf 1204357)) (lf 97318390276241) (lf 17114587351) (lf 98965107179572)) (node (node (lf 1695903) (lf 6125057697579801018376) (lf 1695903) (lf 1695903)) (lf 104466155454634) (lf 130857655943338) (lf 117653516124188)) (node (node (lf 10478020867438799912972) (lf 7674728331454972461094) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 1614018) (lf 1007675) (lf 1035922479140896812)) (node (lf 2751782949) (lf 16040845519) (lf 3473749) (lf 1080966172667084858))) (node (node (node (lf 10000343173) (lf 1053959968602800214) (lf 10000343173) (lf 10000343173)) (lf 12282388643) (lf 6778560549) (lf 105562176782400)) (node (node (lf 1812111379) (lf 6124985642184786214924) (lf 1812111379) (lf 1812111379)) (lf 69823350956087) (lf 140203773485287) (lf 774711502937882664)) (node (lf 14966841503) (lf 48933166964805) (lf 3244303) (lf 864790089333997620)) (node (lf 96768365985928) (lf 14430134419) (lf 3244399) (lf 963875881427320896))) (node (node (node (lf 79791760605864921497911300) (lf 720652914045222924) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 105015642742935) (lf 1108016365720617126) (lf 128652189450340)) (node (node (lf 10000416900) (lf 675616915825278988) (lf 10000416900) (lf 10000416900)) (lf 140200551866527) (lf 974931) (lf 864783495485456424)) (node (lf 11208532131) (lf 5973286921) (lf 3244331) (lf 837769594302578742)) (node (lf 11068316684945203691532) (lf 999917328870719638) (lf 3506557) (lf 139646433067080))) (node (node (node (lf 94567664820362) (lf 111058929516618) (lf 94567664820362) (lf 94567664820362)) (lf 532533) (lf 6778593321) (lf 92367030124572)) (node (node (lf 172041) (lf 720658409657204758) (lf 172041) (lf 172041)) (lf 12953452704) (lf 8121147479) (lf 1080956277062664232)) (node (lf 774711505958748292) (lf 5436465223) (lf 3162439) (lf 100063611879478)) (node (lf 11879702695) (lf 66526426865737) (lf 1053934681110429736) (lf 139646433230920)))) (node (node (node (node (lf 1335431) (lf 139646433427532) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 140202699579551) (lf 100064886947894)) (node (node (lf 5435957257) (lf 7305793433487435923464) (lf 5435957257) (lf 5435957257)) (lf 4362575931) (lf 69826572574827) (lf 128649974579228)) (node (node (lf 4228112411) (lf 7674737355146901635140) (lf 4228112411) (lf 4228112411)) (lf 1630279) (lf 14093884496544902398014) (lf 94566053740588)) (node (lf 335909) (lf 62128917192781) (lf 3408225) (lf 1144016568390189114))) (node (node (node (lf 11074117765) (lf 1080990361923141732) (lf 11074117765) (lf 11074117765)) (lf 3557072917) (lf 7449927719) (lf 105562176946240)) (node (node (lf 12013707411) (lf 7231790286609372577804) (lf 12013707411) (lf 12013707411)) (lf 96114251527134608588390430) (lf 9372022478413690945710) (lf 810740298614734888)) (node (lf 6509830173) (lf 44535120453641) (lf 3293463) (lf 98961684234292)) (node (lf 90068884532267569981440010) (lf 12544308436063486623812) (lf 3482023) (lf 1053947873035321408))) (node (node (node (lf 92368171745412) (lf 720658412006014998) (lf 92368171745412) (lf 92368171745412)) (lf 1107989974220161174) (lf 6913040457) (lf 9329115236)) (node (node (lf 84023517546408279781031942) (lf 7674728317161321299980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9371810785588751548574) (lf 2023651) (lf 92365688209448)) (node (lf 15235080355) (lf 12175328513094792527882) (lf 3244337) (lf 8855301946572114755638)) (node (lf 96768634470540) (lf 9076798001593970114710) (lf 3408255) (lf 131948912214088))) (node (node (node (lf 81605370723245044590002182) (lf 5460866824533992112136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 532521) (lf 8120770601) (lf 94566053412892)) (node (node (lf 729097) (lf 855766398478565398) (lf 729097) (lf 729097)) (lf 5033746499) (lf 8523800631) (lf 1144006672785539112)) (node (lf 88858040197222780681601030) (lf 7449731147) (lf 3293511) (lf 100063612010550)) (node (lf 12819226795) (lf 8120967257) (lf 810742500255236140) (lf 8053882952)))) (node (node (node (node (lf 1597579) (lf 139646433230932) (lf 1597579) (lf 1597579)) (lf 8855301943827497320592) (lf 1585320401054597152) (lf 1080963975456096310)) (node (node (lf 14026940557) (lf 7674737322161552801800) (lf 14026940557) (lf 14026940557)) (lf 4362575925) (lf 110621361578709332299202606) (lf 117655797940252)) (node (lf 10805829787) (lf 98531217821732469624815622) (lf 140203706269886) (lf 1144008871808794668)) (node (lf 97318121824421) (lf 16107839694) (lf 3457381) (lf 105559559307328))) (node (node (node (lf 188423) (lf 131949449314404) (lf 188423) (lf 188423)) (lf 12148162708) (lf 127008828350631) (lf 9329115208)) (node (node (lf 14161207443) (lf 666609716570521612) (lf 14161207443) (lf 14161207443)) (lf 106115691405471) (lf 62129856716849) (lf 819747497601056808)) (node (lf 12886220958) (lf 5436416069) (lf 3522845) (lf 1080962874132201524)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3252619) (lf 1144019866925072448))) (node (node (node (lf 614411) (lf 747685507328426016) (lf 614411) (lf 614411)) (lf 450613) (lf 8121016393) (lf 126452897874022)) (node (node (lf 963870385950048390) (lf 6272586620770541846548) (lf 963870385950048390) (lf 963870385950048390)) (lf 1581121) (lf 1859763) (lf 92364614500392)) (node (lf 55528894341157) (lf 44535388921925) (lf 3359035) (lf 963870381587365942)) (node (lf 3288719399) (lf 5973401685) (lf 9329115164) (lf 117654455763016))) (node (node (node (lf 1433745) (lf 5534689829625983565832) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 1925227) (lf 100063611633692)) (node (node (lf 12550627475) (lf 7674755344256643710998) (lf 12550627475) (lf 12550627475)) (lf 14161600707) (lf 17114783959) (lf 819749698234925100)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 3457357) (lf 1080963974181027894)) (node (lf 16040583343) (lf 1663131) (lf 94567329103916) (lf 126451891093576))))))
set_option maxRecDepth 524288 in
private def p13870 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24a056c0ad016222a24d7c4270a0a138a4d6c37b086a0c724d5c4bf040d038e09380bb01c526a61c5832a862b0e1418a49a7851a25024d2c1f105b923c612488f093470ea41ec83b881a702d408040d181a6003c06849a183ee0b6a18ac2fd064d0c3e18780130629267e2c885cc933b0574121499b844e0a524ccc227047d265e28382568aa3086426341cf8aa2073a4cac2250481264e2c683b893230864177498f8a7e14422c2c56d0b0908560b3897a8413082410a498d895a024a4c5c21305dd2626113828e8903084c264419b82a2070202ec05f00ba066a086c1390219066e2118480812b04940548972805300a404a819b068e00f24c3c4250915261605d8554930712ec21a849c888313fc28d42818692142423e41b783ca0534140824d036d10f621e844109c52606280851885ff0c0417f84e284b7028c24141b784b606da4bfc4ab0a3125f61c683268a9315240bd497b844a08f24bcc12d01b5123e251848e92eb0634028496d808e25d249dc12f05a50afe15f8092815707c409780aa8b8b04bc2e2492b819e034c05b823c9243109424845d58166038a2e8c5250505173e0ef8437097a12722e2c1ff125515262a4817e8b870e2c19245c186fe0e822dfc1df086e12f449d81788ad30f1c01f452d8a5a25b22a7c56905a5096e12d854e8b770b5416984ff0ad307fc28c41738ad2144205ec021017a08fc0b945b9806201422dbc0a9027916d605483a08b6700c42b7425b92be25c2129c25309b6096a2d6c0d70a920c720bac04102e9145e2858516890700bc2b742b980820ae20dac05d03690a162858920809f143c142403d807a013a240c50d090510c6286848086a7139c2184177808205da07dc05b01f50c7e021831e863b010c18e432180be0d4a18dc043063505fe021832082f701040bd417d808205fa0bcc04102f1035e020817c807f00fc06b435580be0d5211cc4eb04710ef627483bc877713a41dd43b989d20ee20dbc05d036d0d5e02f83568507143c14142878a1e0a1a1dbc4e9076d145628585148b4717042dd459d8b8216722cdc5bf0b4514b62e1852c8ad7170c2d645698ad615a22b0c56b0ac115762b5855c8a7f15ac29f45998b3616622c8c59b0b2116062cd85808b5716dc2d5457f8b6e15fa2cfc5b70b3d16c62ea85b88b5317542d445678ace16d22d3c5670b4d16262b385888b2b16542d945a58b2a16922c9c5b10b2515b62e2856c8a8317142a045118ba214422e6c5cf0a2116f62e6851089ab16f426a45b98b7213524b8c04112e1250e0328942874b01941d2494180ca2502491c04b124501c60308070830f01240c3435d80ce0d720c5c049031506260248188838b01940e241bf80ca06fa0e0c0650381247e032891e838701940e1432780960c9a06dc04701b5038602380e081c7011c0714059808a0162036c06100d901be030806e81bf011c06f40dd808e0372080c06302010ca602583288657012c195432580960c92497c2fd125d25a60198926873301241cc4547808e151a2aac0470242036a2a6c5550a99255601889268acb128c28f45638b2a15922a2c1e90082045c4b4854512a90ae60f481170502255415c85458a8a16fc2b1457d8ace15f202ac03100a925de0d180a7009201624bac121012524960a7816e811300c4492405380fa022402940ab815625ce1c080928a7314e42b8497183ca25522bdc5710b8a15ea10ac215012525be02481ef012525b62c1839a8a67027c0ed40778a6601da296c52d00ed25ae172820682eb05d40bc496985020ad22bcc5670af1157e0f984c4843b01f410e41b5850206d216bc04905ad14c60f882d885af07bc16b409b8a6201da016c02d013615ba142c22305660a12292c5250abd259e018805692cb0e0c0494963805e015a035c09b00d5258616f820692bf16fc2a245278b7e149a4aec5d50abd254e4a982048a2f174c28b492189ca25242e9c5111242174a2e5c5cb0a21256e020895a80d70184016806a8a5f14bc03b45738b7e15ca2a4c5490b2a15da4adc14d02f1156601789268aab17142aa45218a4215622a1c5c30a85014602280508a73171429c45478166036a29ac5350b62151a4acc5210a91255e0fd825882eb152403b85210a6105b60b6801102e925560a6817692a701dc2a985c30a59254603f82dc85af053c0c34057808a015a16ac2d7011a0b520abc4a70a3505560aa815709c5253e10c894e929313b44a44141815205024a7c13105dd149629285c78b8e14424a6c225047d252e20e85c98b2e148e29185c90a211c1e13387069293142c28b45bb8b76135229ec53d0b1b17042c64947885a138a4a2c21b0416024a216c021004610b24a1c15b03f207024a0c1f7037d0e960fa81c0873f0e7c04083a4927f0a4414a806502a207dc0e0493d85820a4219cc339114a0cd4450433986920ce444f493b840a24e62a185c30aa524de040808f027924d602583270a060c92499c5b10a6924c6113823c925f012c1c28324925b0114054805292570e3c049492989ae13741e84927814215be0228052828b02cc067413f828a01f409f4055808a028c0d2805487ab15bc2e18582879f0f5426c83ce924b0114052805292470dfc19249218baa171a48fc153037d154628885510b6e1732407c5d50ba50e660a981f503150e561ca8399101d) (q (ReplayFast.packedGroup 6 0x194119423580c601941494233846608d401349e184de278246bc8d713bd278e16082ec93c309d412f875893bf0b0428e49dd889a1124462c38d06490a3e116828e907708b416582909003200423284710fe5200641d846b10011cc606a88c4851f1cc414747ef84ea1fba4edc295052207dc0e0410d80d204324ecc50309c526de13a89b6918f11ac46349b784f626da390c26d0e41275e18589c493ab0f1c4604615814618524e9c5a50aed274610c82ea8abf157c26649c78a0a09624e2c4e9138d234e4a282ee8e630e94469458184ce1cc201bc03700e10e461008390857708b415d8290839f01a40e7436780d217342c0836680db00dc03647ab8f5611ac3cd49b9813e13324dbc73108d61cba4d5c1af005a076a1c8c3910999267e16585010a390ef64cf83bc931f0c2c3144983880e252a4c0c2fd070a0d7246dc8db0a39256e10984cc928713fc27146ed88ee117c376493d88ca11ac39f472b84da1caa48fc46508ce200a396c91f0e5a0a5c397492184c21dd248fc29f05321e0a48ac2670ec50ede1d68026846f0ef41db823707691fbe13d873087d70fac1f787ee8fd70fac1f787ea922302a41d1410f931e043a1d7c3af09c5243e05982588a5b04e44a542e7813214b20b9c17305cd242e24c89c4920304e42e448fb87d20fac3fb48ed87d20f643ce48e184260baa0a9c15303ea071246fc1390f791ff61f483eb07b21f9232bc72304ce1d0205ec0b3017912261c484888c270784309440d813226aa1b8c371081918fe1bd89828b7f064c2df4483814a120a30ac1ef0c290cee19d863e8bdb0cec32b41f184f617b20f3c4550ff9029e0f880a6836b079c0da4487890e250a46ec1f5123d106e1cb841a91b7136c14748d789b624f2469c22d04a917be16285ee91a3137c22648cd89c20962464c22705210b5e0cf82d6863f0bcc18f418f813e01ba0bbc149031e05da442c4ff0756103c1e64883861626da43fc6191112039444144f989f213bc27a884481e303c443f464388ce221222ec46708ba11c441c43398c860ce20e8c29503a224fa463c27b04ea1cba451c73b0fa6032c34946438676190a1e5c50707960962239c8850fee11cc36b488588ea11c437846d186160c24368488190460c2c409487d88a6119c23287fe901f1fdc4dc87f08ccf05240f481768ccb00bc0a244298852009a244c48906b90e960a983a480b3028402c430d80560cfc217830c85a70b644c082d28cc304ac16d465d910603a446e43df87be0f8c32cc3e7103917262e4841e8c7f0cd431f4657868e0d3c48c464f83ca256a326c8a306c621f2321c34d069e247231fc3311135113e26e84d707a5112e22784d70895185e27e86168033006400583128c530ea41db461f81d6221230ec0e710fd186e44280e51101186607980ef01d2236a30bc04b0092129c2274541842605ba0bdc049008e089412c4161829215c42bb854112b216940b0817b04c211ea30ac1a300a200440c3461385c2064410345ff83be05d2197c2f3065e0c6a2f8c14903d605e2223c4b1084a111a2f7c5010a3500fe08a80b1007d17b613b826f0d7117ae13d87568bcb0e24242830306b9176e02380dd0036024a143c069054e0a1a2d5c4a70b3313f428c457f8a0e138a29ec501058a1472292c12313610ed626883b506a50da62de857f06d10c4628383cc850f043c29e83ba83a7019c0328920839b007408381cd0cca187c13585f0839b073423284730bd507362fa84690cad055e0308065041a04160b381d2803b0074314826d0c25021e27e8156803f13a411182b302b5007608285ff050e272432186450c92021c042807900c2007c0068065003a18fc18883a107260c14292891111ae061c0e581cd122a067c485452587260c14487824b11f51456154815a89e313c4466835f119113c61b0836311f5133e09e82ec850f188c082c10504da1862082c10504da176a082c10504da185a082c5ab07d623442c88105099e13c41db861b06121852082c3eb11a216640428083020a186c236846508aa179430f85ed0c3904164e484e5010601e4033806100ca09ac28a85eb020a193c143865308b6248432641058536143c29281048a2b09ac1f588d10b320a6c272850f13920214041807900c2019428885c70ac2203c082846508aa14542f786610cb217b610c82eb05de0b7409884a7083e0e44265451580ce019428a8287092210942f6451580ce019432e842509261254257866705661452143c0850106086417589cd05b90416111829b0366056c1438249118e041409e88ec91a30a6c272850f0b9917e620284028b5709b42fc410780c2019410981d6820701942d58103020a041c47041038b56018403288b10206234a2d5c06100ca018c46889010212237a218c5ab0861174e2e9851482b7143c14d815a939f019c03183ab081e100a4e6c06700ca123a0ecc16703b1272e02a82ee9393006c04180da9327264c2e549c7933e0eda371c19f12491b7e0f7814f033e06222e8c6e30dbe0c1c369415b836617420acc15902b6138a206c419081927162798514814f029c4e1c123012527060538125012526fe1c6832a937b07b40e889bb82a206fa3fec46b08ca1ff24dcc45b08be11543fa49b788460d4a0d4c399035126d64d8809300c60a524d9c36106be22da4d8c06503ee) (ReplayFast.packedGroup 6 0x22c41d2847f0c7e159c2b580770b060e74099840907c2252a1c3c1a112490bc621a833503c612fc04c836f0aae154c2ad85730ad616244d6817f0c7e127c1ce82f105ee101c23f88bb070e2302147c5010596146c251828e86670ccc44e833712350cce196833311490fae1f583f907e9181e11e894d0c0700e40674431836610c2300c211148917f6156888d01d223ba156c0f70c3d022e156808a8bf708bc4cb4443888626fa2fbc5f711d60d8c45e45f786ca0d7c45d45e7910220e21cdc35f07350bee17d831281fb03f446445e1854624022efc4a1142d17760cb819d111d027e04f83808bb3138c144849085770aec09d81370cd10aee36581350cd90306060810083b3142c2878792839b0a84151867481db1864076861a82af08640d74103872e107a031c0630bbe040c23584650c75040e2ef80630ca611c431c4063839a0aec2ef8065149e055c2ec810304f6181c08385f700c6180c0d9860d1416182422a860a82af177c0e68a4f04f6055c2ee81d90205055e4a6815683b3266c31280650bce07642f08a0b036618d22f3c5df020e01842f3846d0c6117862ef85fd0bf611b44c885e083b3177c31884550c650186030806503b10aee13a85de80c7177c03182bb04ea18020b9c29702e5055e4cd8156839b020c03c813c82af055c0e645df810601e4324813d0c8a0fb45278a4d026e177a527c01b001a033a526c8e3018e177a0abc99b02ae0072525c1850359290e52185d691a3136c4684a49915a10bc45b406780ce0194248499b80ca018c4cd4a478756100a149c02701fe0a4a522c16703a9290e153852294830e344b64a3f820e0072065c0cb0d3128f61388738882b10544bf467b8d3a032433d44a98952212251dc4f70a160acc14e85d2837b109424641bb837606f40b74a39824a047c46b4a3785a2037251ac2c105d528ce01a807085cb0b940134a31858a14f42f782ed05d61cce1c78732882f13fc20b851c945f13f4257844885070acc1118282941710945054a2d8942261a515c24703d2035a2d6c43903d216b2514c1f90389289e0c281a6944b13a42914a2388de20fa444c0e701e603d4444480d82b206fa30ec159128103b607681310c321872110c80d01aa1db20dbc8b5114e22a445781b71161049e05181ef044102ee05d812682db05b44928a21844a00e411f4a1f886e17c42a585a708f1058621c816106391a1609d81370d09287605980de87370db41cd4a1b89fe103c28c4a1989c2136c1e84a17884a11224b9c399034d10c62738430861b0d7c186456986de0f1419740a5814a0114097897283eb01940fa809286eb0dd417b831a8237046c2b44a158946131a307c4a309191816302860e84df09d413786368c0b09d43024a138092011c26f84d704b1284610984c682f714140bd4171929a05c2206c1e3081905860cb81608ccf091c3334a0f89ce148a501c50f09d20a5c1de49e18422059c0d7498d818e264a4b2c1670479244e115823e909302a44b244ab8956263240ec16712611cce0f989c08e430b241638092883b04e420e4451891a237422845ed8bda207444e42e5845e280a171c2e312260b9448344f38e422782226c4ed09e50e8609782d885571414226408b85561efa03dc07b01160e82359c507109107c639981f10d65283613e86bb84da1aea4d7c225135d282e250848c875f140c1d7497991ba25e232cc4d90cb125e62258979125d07b60f681be93bb01f44ee4127824e037232ec26d0ea10876046821c84d309a4139872881df197407780e51111282609380bb01b513e612c825502560372279c4f909e51ace13a827d0d65281e1c5832685571e5c15587808aff08942bf481d866222821f7c4cd103a131a156c2ad07dd02fe12c80bf09c5281603f807d05b1280e28383ae894b124425281be8f0f08a41158026845f08bc3c34905811e0c9a40ec38307411e1e118802687030e041d0474f83fa06221fac3f307ee1f421f7c78705661d621f5c3ef07ea20721efc74f07d60f7a3a7c807104e0fa441a42e385c20b8c48247338e6607c413986ce855f0abc13282770d850abe3ac82690d9d0ab615782ad0e9d22460ce8199032a2242500c0b70172138a15fc393060a0fa448d42bd857a0afa4bcc50308910f361e9897907991c8613a8720905b119438944f389e620b2399c1f10e6527d603f807d05b51d2e4fa874a93ff06b42d981a69087115c42146db88d611b423286da93fb0b2c04349fb8aba08f24fcc30b06121f32166c2cd095a146a4fbc26d04ea1c9a302c27b0c0927d6233874093cb140c2718429884e10a235fc26d0d7d1c8613d872093c327844f249f3880a252a2aec16302d2009a11cc5110aba032411c49f1875a26ba4f7c4a70b56131c05584c493db026425f81e312a527ae18583090f9527a618583090f85168e27d85a287b30f644c745c9872e17224f3c2a10a2d10c62de842308610fd61fa87d893bb023c1d049a1875a250a424c3ad09c50ee62c683b890530b8c28b43b98772030c11f481f8b4a11ea40cc29513420a423fec50b0a1a21221c3c38706b919661d589dc87e313fc4ef43ef87da0fc43f643df87ee207a1edc3db0ffa0fdc1ef881a87b719641f783da8cb3196440c43ef87ba0fbc3ee43db8fda0f6c41449e58e520994399460184da1802149c2910526))) (q (ReplayFast.packedGroup 6 0x80c2a681b4806307f45204007801a229a000c8bf000201640c688af00c602840228969116e0d0c00388bd070600c445c82f3006622c429281f9116a02544b688c1114e0de412685ac806722bc01888b90872000400388bd12d222dc1a18059031a018c0508045006602340ff88b5007a193c453854b0af20c7c1df80e101760914454814305be151201ec24d12e2152c2bc83c5063d00ce457814d03ca06c41c18849012a25b401e4007800201640c688af00c60284022800711720e3401f88b103ca0534019809312da049401ec123023e229c46088b5115206dc1e1824d007a0ae423f84330a2612da019c00100b2063445781ff03e622d445980990982091c309893912e100c6000838d00b2018c05080eb114e25b42d981f3034d00064b488af118610dc0f58059031a22dc01988bf068600c40d288b30a1211f42d085430ad628ac0bc8043116a000423f809a806722dc457843700b2063425e88b3034a22b452485f10a96169c45f83430a1211ea018c8ad1492287a006c0eb117d000e050800d00a200340fd8123014201140c681a1115a018c02b80931172000c1c188bd000b001403b4003800624b445e400d83f6048c022800d006200cc45688b700b606340d188b300ae22e41798005117a010642488c3097a010202dc033116e00c445680571492065c45c83310dad015e02280a10246018c0fd809306fe22f41c688c309760e1445d8057099625a445b89b3067e1f2a02bc0450142048c03181fb01260e341bf82e903461314093403f871a028402280650a4a07e445a809312da07a4088811f114e22a4126803f0a6e158c290895902ee22b40a880551166064417080d7056e0ad4219851304fe12d40df84b9038e080a01fc03f077e249c00988c48087064404c88bd00e605e40a48089115900f60be8535007d00ae25f82e6805303dc45f4009825a0372002c2f3014a0dbc0318003001210bc45980990982001421c88af03fa00a418d802b071222ec1cd8585061900ae050804512da024c453812513a900a6217802b05e615c42b6830d117615e429585770b4a029401e8877000600241c488b3098200a423c403d812e00f2014c435118610e445781fd009215e4295857300c60dbc02180990052016c43b80a101260444091852f03c222d2002c005063900260018969116e0bcc05080a506de01544568a490056065c0b088af03461854028899500221d3c219831d0d6e15dc13a881e800725a445b82f31186000c25d88b300aa015c45640078142011400388b705e6044c05388b3006222b400488c30976015e0cb80408013292445688b705e60c5c03180a506de07cc39988c107820c6c2b8856d061a22ec1c4896d079e1f7a003c063014200cc053800700120bdc45d805d00ea0e2402b8439115e07f44b680eb114d015e05080a5008a0dbc0bf83bf078a0f0445388c10242015c05d85db0e6617140c688a903fa22cc45a8117115e02642ff405d8066029c17b88bb014a0dbc4618435015a05fc1e0805c815b12ec21a80a10aee16944ba8280814f029405388c3000610d44d684bb116615dc2d28281031a06540cb88af115a0b5c0a78170814f0284052836f00ea0c7418d8439077e0f141e088af114e23040fe8121071e176a03ac06301420294022836f0aea15dc2b9893312b2161c03a80a7116604cc0a340a7814201140f98733014e024c4b688c1116a047c45380ad0492046a03ac5730b0e15dc4ac85750b260284052836f01220e3c46083c10832051c45980eb00aa014445388ad031a068c45784390cce05242a48179116a091403a82e90cc2144c1b84147813213041ce41138006230c26080a50132044c1c78389118222ec1e0839b07aa0dd2089c0031186130403180a1014a011404c836f022615dc2b989590b0e0e74099c4191182049404981dd03f207f445888af029a10e40c9817882270bcc05080a506de15a4197831d114e0efc21c81210bb607f445740a5866e0cb443b807792d222da02dc05b1152017c1ff88ba808310d445b8a49066226b4002c9d308f1000625e84370326018c0ef8041028e00140048001029a22c40fb81c1038a071c14682051152155c2b98527135a00f445c8877014a23041be811900ed029602581f7071604bc05289b1117a02841b989ed022622aa04dc2a9097a10dc0c9806303be173c24d837b06e60df428988b9117a2304025812f026600040a688b103ee025405288ab10ee026c01e80d70a520914290896105b504ce25e84370326077c42585bf02f2152c4af85a70aae11f410384ed13cd026e4af855712d501de0ef804102ea026c4a98147029a16540e388b1093a269c4a0847f0512276a02ec3fb1181000e178800303321032001c19905e210d419a81e3097e02641b780431096213410282a100060c742bb85730b4a16542c3847908fa18fc24f839d141e171c2eb85a900ba14bc158840b1291000e25f81e301320bc410282a1086a0cd41b78043000e000c0bf85770ae616942ca85870a5e11f424f839d0562102c1424003800e12fc0f1809905e208141508435066a0dbc021884b0006161c2d7852f073a127c20484f50562145a001c2f3116e00240018007097e078c04c82f1040a0a840e38435066a0dbc021884b109a149c4af859b007a05e423e8877115e00cc1c388ad0392) (q (ReplayFast.packedGroup 6 0x32c3ec4019801627ea00bc04b0596026400b801881c7002c0b1855d0856078a00bc04b0596005a066c359023502ee200848a8133002c025809909fa03da04cc00b0132104c208804b058208d40a480288133012c160899f07e2147c04c89bf11ae038c46d839907b621cc434886710da216c1e3824d0ebd012e28781d90a1a1e34025878301761e4404d81fb0a1e02ec0258783129e033205dc50f0f1e02ec3c840cd8a1e03343c8414381aa215a066c00b03b2143c02587830a1a1e3431380cd02fa026c251814309ae13f4307848b0f160e641ac892f029e1594390821b099216d443088650876217a0a7c00b0a1e14343c681d9019a128c0a184d709160d6402587830c4e104c0a741438016143c286878d03b2012c3c180cd0c4e01940a182c9029f251450a40cd8a1e01ee03d878e8177143c03dc4650f11012e287827b0f21012620783d0808f12bc2cc4045802e006632e87a6802f09ec1328768802b02ec43c400b808e002c00a8017019a063200bc019029e005c10c804b0092011411f88d102f6006400b80450092012c11f88d100f505ee331817b0ca9011600a800b019d005e00b85f3040e00640a78049008e0114101c20504a501ee0a78219043a01ec101821d88aa119432d407b829e0864328401980f60062103c26d0bc5006600b8049008a00640d685e88033012c0228018831b011401f40198032016a00bc18d002e09f431e84750cc50816174805680eb033c1204017829e0124022800b002e22442a080748407116c325417b88a6197a0a7c205040601240238207029e284c2bf817b04f6012c02380450c7a191c32f83e50632228407488fc840f080c13d82650c4108161378604840718ac31b846b0c5d03de160823501ed08061008203107211bc3ff420388c611643fb42018dba1bc422b86f283ff0a6c14e867483fb1fcc0ad870c83f3122c24881f9101907ee363826b0e9903c60788721088107de23282610ecd07d639d82610ec507ce400883d123e211a0f5c1eb0db611cc3fa84770ddd07ae0f5880514461bd20f5c64308e611a436e41a18342259a041c08313360b620f4c50707a6113c27081e483cf139c274882083cb1acc17241e389c607861d983b1004d077e0ef87770d8209e43a941df83be1bc413187b883bf09ac13386cc814b13c405288cb06ca23fa0eec4050835073e285850f0f2d07260b38242818304a414580c08223093c08841c789ae12320e2c00111ca072c47341c19332253416a41bf8e321c74229871a836f1bfc12f86f8836b0b541198818824304ac09082ed0439069628082588347136c26f8448832f11b423b87a0832b1b3423586c883270214117850712ae17ea062c67b018e03143a14191927a1d2a084ca250b2e13a4182839307d2035c20f810906d1040606089470201062613d87b48297052c3d881350d41060641988df0d5105fe341813b0d2105f62518a1a82b324843a2415389be136c270815902a628a422440a9947a1e7201ec0a90079058626e816082ab0554043400386be000a0bcc425145d05de10981d482eb144c226417189fe105205fc231017d0436150810c82c30ec432c41558c2e27ba05ec00f0179054623586ec80a7004c011805301b5053e26c88cc80b70cec02d814f068a0cf444f414f922e0d2c44b405b80b624620a6c5ab015a021a0a5c13702761a1a0a4c2c1128a0baa0a3c4070566145a0a1c41112fd04ce2748992825b13a44c6403d870600f2093c30f11d1049615385ca823b0c2c1d480c7050d016e02d891c8237024c20884b30065045e2808255146e0962089c4e709d21f4a006c25704b207ec006411183f6062a087c2c500b903be077851c81ef0b0407789de819313ac1f680c901ee13ac11c40f789a6264a07ac9eb0fae0c1c40440f18e42105c25540ef85da0bac399851a81d703ac33982970ce103ae150829b0d010386153829d0e05035e27483bc8177226c1b08898814b13c447c40a181420294370402185fe0c92008c0110042033a056c1fb1275029e39d873506161cda052c5d101420c1436b40a18da2174204dc4a30bdd026627e851c812f153c28e408981720eda03ac1950bb900a6014845d00ea11ac22f883680eb117403a883e80ef1e9c3b4825d0e8101d622e884280e70084007816e80cb128c28d405f944225ea02ec22512f62534175825500721b8a02dc3330682228202cc84f10a2043a02bc8890bf90146153836680870a9c0e7404187ba263a01fc0ef01d603dc078403d83fe270a014c80f03ce21f44024001800200a2006c15503110006000800d115500a601488768067146426b848a806310ec18e402b82b20712006c0f5117d001e047807d0745001635b82750de1000e1b682f5064100060008003116a001c45c802b00b206844568005117a00344b488b714920cc4496800f0aaa1d8c12488a6801b25a400080590302001c45c802b034222b400288bd034622cc0318045116e0bcc00688a702420102003c0070057063405081970b7222b2003c001000e25dc45940078142018c00080070062230c4b48003116a12f4015805905c200ca015c8c3097a078410088b706d60e2c1bf8385118222f426588bb0bee047419f805f0c8200aa019c001034222b400188b503c2048403180a1008a024c0fa8181116226140e4814b1152) (ReplayFast.packedGroup 6 0x2a4202806f083a19f44fe869480df1d844fe87e880670fac04d8021002e044c001806f014e00cc28885230a7e165c05587150fda1f34065869900a204344eb841d06a203e41d385f881571154133840f015316ac4cf8764814f002c4cd822709fe0b340b8840f0756286c28e8943059e26d42f2820908060a344dc81d680df005c08980030fee1f9c34982a3027227cc037409d84e2195a04dc115061e0f6c09f809b0fba1a143e0830b1211026e1d4809b04f61f3204dc13f00060c2c4e28909054605fa037c99f12290086037802081030a7c151867880df044c040818d00dd0206055827b07d601b2037c0030fea1e843f386930f8a04e415185c880db0e7c18788050f9a032c11787ec80830ea41ee83b88067073434182a70e0900ae1a88402802f03bc1188113002e1f4c3ec80210d1a0a74015840f03f500ae3ec87d107b60814236813113221b4a010c79b04f61f6200bc0ef002e00ac01083ab09fe103c28e85ab05920404201898111090086015801701de08c408983db006607fc0208021058a043c043806d019607f438a406d8006172c2c68455038d01060ff83db0226000c3e286930fbe1fcc38683a90366264c02180c3133a228a019c213020e00cc020806d0f9a200c0a7858f0b3e220c4ad83ef02ba14ca036c10700d90106001829d0d321a2c347869701620ea402084ef084619f42c582230b6100ce00187f70d261f7c14e83a9029100ae00b830f01de08c408984a3139a05f404083db005600cc0ff806f00da1f3406587150d3201a446c406f831e01bc04e84c880db000c2e584550b1a05540e3403380162734251848113ba16d4469402b82fa026c00187f70d261f7c3b1829d075200ac13089930e76030c10e823e8057128c5084021800600843f28803029e1da41d484230b22088c27d84d48043000c2e5858d03ba115411981b9038e088c28a8086802f03bc118811302e6005c0198021075613fc2078a1b0a3a16ac24a84ad0056029c054821103aa075c036807d0b7604041888981080502a62d58003047202a42188802815316ac0bd845504ce0762053c2010123115423686d88043000c01985230b2e172c2c683db0466053c22a81c70b56021c20282a90152029c01089c50c520244269815b0e15029e18580a713d102a611b87988123099c0dc821501221f0c053c41d0d150246020846d0da900ce14b829d0d05005e089823101de05cc4e6817d07b6020400b872d014e008600185cb138a16341d480a9029d005e0be84a3000600cc00b80210b95020600580910102023c06640218b1a053c01080f4829f1f343f283d90fd900862c6826708aa06e42808021029e071e3e387e907b21f820dcc75b0ec20f643af4033894600cc2b28519038e06e416989dd098900ce1fd803282e7000c3fb87a10fce1a4c0c68139048a1f7c27f840f0a3a0aa40b983910bc109161d482710e760a5c00185cb0772099c112876284731c5422a870e846f01043ce42338f92200c02087e283fb000c2e589c501ae16741d483b502be1ce2053c0cb0616029c138879883bb000c388870b0dfa108c1d482230b4503d63cc879f11da263c3ce40ef81ea1f643eb846501dd03d6187839f01ea1f3440280cb0fda0e5c1f5891a81eb077407782310226000c23280f50fd607f42e580d7138a16742c680c3076a08dc0ae82430e7d07f614d82990e2602bc39f41dd81de07743eb84650fb1077607782310226000c055829703ba201407a87eb140627142e580c309a21674133835304e21d9c0ae899503210776089800308ca1f343f683970d320fac2f04103852e02aa077c7f70fea1f4c118811300061f1408187a101de1cec14c85230b2e1f9c0c6841b04c2101429e876281df002c08982310fa6040c3d087c50fea18e400180b10ec6088c3f3818d03d600a404f84fd0e1a03bc14d82a90a4607f42cb81dd008d040e3e287f500060a5c29185970fce063409d810284631e2403d87910c4e11540aa878a80430894010407b80f61e42117c3971235087626d84df045201944a0860e840f09d41368722840b000c4a5840503f711542d587d483b3000c2d581d90e1e1fec24a843083b316ac28c85010ec9063647d87e682f711543d1414f884a11420a4c3f30259046612f8768821f1404087411584f61fda07dc76708ca1da2055c7a508ca1e9a019c00b0946131450a89cd0066122c05584d700c902c60058a30815f07ac04fc167041a090c0d7855905dd012e1368762806304ac04b401785360a5c38240038006142c1ef80030a161fe43ed87cf061e0c2c43540038a1a000c018804b0ff6005c043404b8a1a000c40184550fe500c6001850d03e5000e025850d0a1e00c4057840f08260f6c1fe83fb061e20ec42e886f10d6175417a885b0162045407d853b0afa000c1aa887106c6027c42940cb8fb227e43fb40af808e00a425180ca8063012c286830f015e103c1fe83fb07b620ec437886b05ea053c2518a2d091e21d44d4839906ee21b443383570af600c2057c04b008e02bc1ed83ab09fe221450d851d062a25f418085d8815f012c4cf8047061e143c0a484a30a3200cc26b831507fe2154435887310ea183c436885d06fa0e6417980af0232219c018853901f5053e01484fd095e005c28d4149808e00a208dc2710e75032e00b851e8133)))) (q (q (ReplayFast.packedGroup 6 0x2140414141844a14140c2825901b227c404c413189fa095416880dc824b00b40d440d3943a015a03ac12b0a3900960128023002605bc03a40c1818204a4069823e82370484176812f07ad03de270822b0799027e097812b079d01ce11e823f00e6180a03bc22901ed006626382eb0032133200fc09f003e09b403b40d78c02059c1088972800301a4000409f88be11ac00f800504da1dca03bc0050ec611543b2406d84da17aa02ec27b0d75010613682750d6100060638000803f007c00b804108e211ac00281488083007c0318154803f001400f807b08d6053a00fc01f008203bc002805d02b2051a02ec005013e1d4c13881410e4d010600f804101ae231a020c0ef003f007c0a88041000a046c4e889910432048c0b0804f05b9012e15389828083012c00fc005003e11ac23680770262013c0028077044e000c27286ad0da6017433580410249007e00f801708e211ac0028149003e129c50d404b800a27da00fc005003e012c00f800508e201b40a4401f800a11ac00f8045000a03bc03d406d803e01b406b800501de05660ef814182ce207430081530479035e002846b00f601dc077881d01ad01b600f806d02821fba0a3c2610b01050600280ef00f611c40ac406d803e0014235807b01de01b204fc0050d8211dc3b1401f800a007c04f826d0ef1027e002846b013d007e0a0811b028e007c05dc06301750546002826d02b5007e0028151003e27444c8821902460b740b0c07f030627fa00fc005003e056e13d875282a3001403b814f88e205261368774828f0014031846b017601da00fc7070292001403b846b003e051a0a4c2670f55007e002807708d6007a0a3c2670f6d007e133801f0f09050600289f7026311ac0028206823709f413680050d7a11ac36041139402033a07dc9dd028103be4c580eb80c628444ad803d11c102462168a00800b09ec002845f01d602443d0400581d60014048818881d7001422a846b012209ec3d140e984fa03ea054c0eb02620a741538700812303a403180ef0152024410c8991007a1332077c0e90aa20242054c0e905d60864048c00501030544048815101021b5a02ec6d508da1f7a00cc03d05dd001605489dd003203a4089895b01520b0c282805d000902a607481130032046c05480ef01d2141408980190236051c054c063142202a44c5411b81d2044c00c895b029203be002850500c608944bd805f00e605b4077825908920aac08d843c8293006407481130a0a256c0a3c005044a25ec0b680dc8273282c25085df14222372002c00508d611b413a86b4800b09f400240dd84b2089406e80b3047d04c615180ea8227006413d8112825b137421f83d68227065c0ca401981d2061400c8219034e292c4aa82ee803303a408989b7030a089400c84a70b560f2c225411b89ba0f24155411381d2044c08d89b7003306142828018823708645138a4b022b25544c84113830a141425385ab021f112422584270b8503f6151852c8033089400c825504b22814095853113fd03a601481eb04ea061428280fd00c603a40c8400b8c0e004406c800a81fb00a407e850500c607ac0c2827501d21d1207ec0fd0051040e1d4812c81fb07ac282847100c6061413a873b01d303a40b089ae81f709ec3664019926205a410a822d00c614140c28259017a006407782ff055503a6112894d121e03a205fc0bf09f103a604c897a81af035c3a8826b0d91035e13382790d7902ee4cc8227047a058c0b4881d0176109402740bb81122762057c02b127d01461d680d6809f089c11e8169127e2664015c0b5019d008603b869900421da402287ed002e201c3c887f70fb20acc14e84e709ee000c0578715028e171c28b87e512ba10141d5804f13f21f3407c802b00a102be2738a3b092a284203bc0450042005c03b40a58942154203bc07713a2264409189510279027e136876a8043008404f81190e81027e010811503e900860898017004201ec40388050ed21e4404f8561050606c434c8a3b092a126424b87ff037a200a04fc0030a2101ee13680a4804300843c8829705361e9c0578714804307ac03d80210536027c416870c814b03ec3b1402180f6040c010409d8962111c1c2898680b301a402c4065894601942b284db09ae02ec148408188c21fc203bc26d04fa1af2036c06d00ed005605280e9002a19341af836510f501b604e875104c21cba010c789052e1e8200bc017004201b451c89e280db005c010806d058208d451a89e3126e020207bc011048103360b880cc80db005c010806d02360f6a036c06d0042005c08780fd022a140407b40fd802e00840f582c1146a278c07e82170279046e27f80f6822b07dc0c8410f802e008416082350162012c3fb403380d22352010c033002e00843e9879b0fb2099c22a875d13fa1f52019c0330f4e1e84010862d08aa05543d1403387d600ca005c00b03d1043600581e2820f002c0f040f7801603da080c00b03c903d6005819281e3002c0da403d801600f2044c00b011103be005842881af002c4f240cd801603c2055c00b052502a600584a8814f002c15e409b80161e1a04cc00b0ab9025600589c08127002c04a408180162512037c00b0125009e0058026806700cc0378741053e000c065809901ad01be0198021002e044c08d80810006148c2cb826708aa) (q (ReplayFast.packedGroup 6 0x5401083eb02c6000c09f80530136009c11f805b016a027c02a8044813f03c4482809e812b120c02b405580ae01540d082e303161d4c22b875480a7008c21580cf047e266426d80a105fa03da010c145017a138426d84df044e026c06f80f705fa07e200ac003008a000c09f801302d2058c187839f00a600a40108015000600fc02a81a113ea0252053c1c100cf08fc26d84e1133203b401f8055034201fc171818b101a019c37d40218042026c02d4021875a00840144053828a026c022805300790286252848a812b0f6c171818b0eb21d5c03bc4650ea5004e001813f048608f449880b709c2136c114892b005e01dc069892b005e0f3400981af03da282a03bc243125600bc001823d016e01dc03e80db011b000c09f805680ef04fc02b80db011a087c0d74073881e286c0838a4706b6121404d894280df20c440b8841104e04743554067838a039446788f5039623ca02fc06702010146028850b00de242c229805e80df204c02186a680bf290c35240518d5604cc40b82a700b1012e0968050807f16cc2b7802f0485000e025800300aa00fc177404b8006090c2ac82ef0006096c12140218046140c0ac401580ee00f2005c1d300b5000e00180150a0e089402f894d00160bfc0108a07022605144944021800600544a6805f0016141c1128113028a0582005c01500be253400180cf0036002a009c92b0026281c193804b07a100560108015005100860378015073e000c05d830f004101be00a81ea804300f40104015814208641098015004b0894039400b844a002a00ac0a10436009404784cf004a023c050821b0006084c00a80cd043226941138072804b028410980150436082c10c800300de0484012823f014e0bb404a8a18814f04bc50c402581420864109820b043600540378121000600941768095143201ca012c0250142082c10d8213002a01bc00180a7025e04a452383ab05fa040c49a861c804b0284105821b0426005403780e1000603ac0978129004a291a075c2190426082c10d806f02420bb404a83ce804b000c10c82130416005410d806f075603ac26d823d0072029c17d802482072604505831481d7048408d809507ad0386050821b13ba04f4050821b13ba000c1098015019a0bb44d2899913ba151c2e08381079d028617789370b6a133203bc10d062500f601e834f06860d2444d405b884a01461d78051004d012e0478546807f2554025403d831a0cfc1a388a4803b20143e683970fd900564cd801c8007000c0b98149000700f403b80031322274409185b70999000e0148077007a06bc01e83db002a10940bf8167061e00fc001807b0d321f943ec8715054e040a01fc0a1007a05a400a842500ee038402d81ad088a044c01f40a180ee056c1774077807a005410680a112f601dc0a6823d1262090c26f81ed1256004c07583db0bda0082075c92f118a124a050c03d014205a410b821901c2053c174813d073e24dc08f88c900420ce41928023019e00fa050c03d033e0384101403d830600f2026c395102a209415f8832807b07ac01e83db002a25ec0a6823d1262090c26d8021125604e42f68013065100f60a781eb007a13340c882ea807b053c02681eb01d6038400a82e9137a282c05086df137e130c129803c8143123426f8072809b005411389990072033c05a81bb052900f619c8020804b016c0104015802a0454012803d1322012e2ac8242807b060c012c115002a055c08a8931002a0134266811512f600840268015022a25ec03b814f0142012c51f83db029a0bac01e8024809b005408a897b00ee053c050804d0097012c0c340a182ee28a4508404d822a25ec00a807703860f6c010804d02de0c3c050818d92360d3444e416f89860c3c012c5ed06fe0cac0d18024809b11bc00f8795107a1c640d9804d1125053e0708056822b00540a7811512cd00960128922829f06340c7801502de274410c8169009e06b40c884cb08860ce4010894d029e292c128842d0225064609185b682df06440c6818f002a157c26684c503360ba44c48073045208940b780210026231419c4191831a27742db418f831a03ac00a418d831a0384076418d802a264411d898b00e5062e0c5824b048e23da0c5c8f1121900560f9801f002905ce11e824309b6137c0178112821b0be419c41058046004c067404b80fe023409e403b9336089c08640158a1a012c4bd89310486030c49583db01c2004c01d802f006a00842f681eb005224bc49181050029012e025814992aa272a025c0e10a1a015c444803f0072033c011831303d6059c0a883db0316012a070c149044a051200ac015101620540b980e0831724dc0ad8189864a016a06ec2250a0a0372025c7e50d32005c38a880700961fb2070c80b01c21a6a0c1c96312ce090a0bfc94d029e141450040d581aa1dda0bdc81b01aa1dba099c835026e1aaa070c0e1026505ce1d48467105505b61c98814828b08f411f80390289058621f825882b724dc488414d829a090a024c3ab09fe01220acc3230799024604880ce82a707bc0c5412d89ae04b2040c0810401054627281e6829f089430340ab846a02aa0a6c03b1255052650e891301bd041640e820d12ca059c0824147828225ea082c1af02a600b40824093894e16ac16380930995043e253814d021d021621389a08107) (ReplayFast.packedGroup 6 0x1c00e897b129a00cc1128021034204fc0a28056800f00cc00e800d005a001401a86e9000e1b3c375802f09ce00a436782a30cdd00960168025003900d622c82770f75008628280208067000c00ec02d000a00742fa82730c2100be37b8459108900760168005003a1ae42378740803b007401681f1000a03bc13986eb0d5e1b940af82a5016200bc37b403182be0a94064402f8a160322011c00500450076002801c805b0014000802381a203141f5802c803b0fac011830f003a0e7c48d402d8046049a014c4f5080e142c4148982803b0074419816d100900864e380b309f1007e001846b08aa11b40368275003e008435a400f8052003c00d4017802e2642014c005005200044fb402988d6115413a801f000a01ec0008021814a1cf200dc27d0081005e0498086802b09d4395400f8006003a008c27d04da1b12006c015002214041128001002e008401c80cf028a006c05c8155001900864bd8010802f00040f54015929a0042003c0070dd20f8c3754013855e09ec506401180060004157800f84fa000402e400984fa1afa003c3f707ce1b9a000c0010012266c11380070a0a06144e3894d12f602cc0a084f8800f00040048227000e003c042840f00220a54523848914350046003800f0012089c1d58943081e2824494400f805e000c01e8021005228741ed80130022030c0048227005a005c4ed80f90a22173429f8591001e0054085402d800600f40108001000e13f401483db027e004450e8009044e109401d84e3006a0e9c02d802d10c623bc0bd807913ae0882017c81d001100a64cc8009800200242818003005208940c28255005e273c041402f828e0002014c0070012000c0244009800200bc0048225000206140984009800213f40018029001100be0038505044a061412a89c702560372014c10f0b55005e09f850d105e1df40a58142802713a40bd8858801f1a7434f89a30d4500060008227126226644b28169015e00041138017000e24c40b4899b02c6003c08085071332030c4b2803702ba00f4001805f01c610ac0cf80ff01560a54154813f0362121c2638151037e0144009400f802e000c000893102a200f4113896500422664061803702d205740a2802b07b6014c09f803f052a0a442858175005a015c0d882a9001e06842e985e7086e240a00bc001126205a44cc801709fe024427f816902c6089c4cd80e301fe01ca00bc001044e25944988169133202bc000822712ca0024147806480270084354881500b21c72007c151001e204435280430e3100060008007042a00f40e7800301520c3c01180170025008e01180ca8003000427f8003005205c40be840f075614740608a4713020d7418183d70afe00c200bc13f07d600b448440138d121ea43d987ad02121e9a007c5cd0b7a16442cf835309a210841dd8822801300f4187801707b60e7c02640018026019c00082250a020044001813f00de0244007802f0012044402b4013929a0006000803d00060f6c00980d70065004e01e8003009e004a019c13f018628cc01f805500ee011401680328003000c0e4803d027e0f6c000806b00e2003c02340098a02095c004851c80cf01a4033822b019e00bc11280df011901a603381c9043a00a2033c9650052128c11e807500ce05140d2405b827e1c2434487590f521ebc02d80690e61015613286fe800300040228077005a2354471806900a9000638486890f5200043d6403f827e008401f40598302016203cc0d5105501de132867e809f013c22980618f7609943bd404781be0f6c43f403f8e121a243d4805b00b100f60238167042a007c003803d09fa12bc0308179013a26ac107896f08261662013c027011202cc1e8403d808e08540b38077041e08f4114803f007901de023821502ce076c0928a4480df140408b842d017d011e002804680bf05a40b182250006141c02f825904aa10ac06c80830131019e0cf84c6808f007c033801f008e01bc03ac163000e128c03a860f091e135c1fd851880eb128c26289bb128201fc1c0856480df011c003801f1262087411e4047800a000c00f8067000e00a427e84af084a112425784fd008e02b428d4049881e13fc0248075012d019e0338065800e019416789990006128c26280fb02fa175404a406784f6000c033406d88d601ea033c06d04da01da016c13b026a1a8a010c0210e120084016405b802a1a2202ac0c70e2d014e355871f0f7e04d4037404d809a008c48d404f8eee09943dc404584ca1db2016c2a30ced008e011802d104100f60d78153035500b618283091021008e1838309101500761ca801c80430a9c1508688802b04dc09a87b280271dfc13287bc800f000c09f800700f200fc52789c901d9001e0018007003e00844b28167044e00540094021800e013c0018007027e0b540118243047e08ac010803f005a01f406d83eb00cd008e00182d5003e04fc010803f005e1994051892b03420fac171818b0eb10086001801f00270fac16a813f011622540798906800f000c09f801302ce072400a89e1029a015c2a38007007a011200ac03f005a028c0ed4013802605a40388163061e000c1f580150042014c011809b004e08fc05a804507d604fc02a881900fa023c4ee85b30311015616a80551416109451684a112f1008e09f8023019e029a029c01302d2))) (q (ReplayFast.packedGroup 3 0x7200dc005001a001c00a877700271dfc2338012802b001400f89f68023001400a8780801b0004002800d00221e02009c01d0e81002e002801b04d2001400d8012800f002c003402180420014030402180061d24002825f0ef5002e000800a803b09d4002811880271b0c12f86b880170014009400789e6001601180070002001407486f104ee1ee2003c003004500160318005003a00341128007004a25ec0b581650042002c3fe894d006600b409f8145005604144e3899701ea0684014819d0332009c0e8888b01ce221a013c5070742009a014c13f09ce0aec37586cf0cde0ab407e8405009500860168080800f) (q (ReplayFast.packedGroup 2 0x9b400380010006002a000c0010e8e0024000874a8013001c10c80010c220062002c005001a1dc4002827500120004392400d800a001c0078007000600143bb8013000a1ca43bb8007001a142c07781b700621dba006c005001a002c0038011002a188c00d8219002e00140068007002a1ddc394802108ae) (ReplayFast.packedGroup 0 0x504be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13870 : (runProg 6 (evenMask 217) (s13870,get4 s13870 0) p13870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h76 h94 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have u108 := (R (R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112) u124 124)
  have good : Claims4 f s13870 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5702 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,(R u109 Z2336 109),Z4256⟩,⟨⟨(R u71 Z322 71),Z6733,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1461,(R Z2741 u54 54),(R Z4966 u78 78)⟩,⟨⟨(R Z646 u78 78),Z7295,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u65 Z1701 65),(R u121 Z3057 121),Z5222⟩,⟨Z948,(R u71 Z2012 71),Z3677,(R Z5508 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1233,(R u57 Z2509 57),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z365 71),(R Z6865 u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u62 Z1515 62),Z2852,(R (R Z5038 u78 78) u112 112)⟩,⟨(R u71 Z736 71),Z1790,Z3326,Z5314⟩,⟨Z999,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3793,(R (R Z5592 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5862 u114 114) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1339 u94 94) u122 122),Z2656,(R Z4541 u102 102)⟩,⟨⟨(R u65 Z430 65),Z6898,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1583,(R u52 Z2897 52),(R Z5096 u114 114)⟩,⟨(R (R Z808 u78 78) u112 112),Z1831,Z3489,(R (R Z5361 u100 100) u124 124)⟩,⟨Z1072,Z2194,Z3861,(R (R Z5654 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6323,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u28 Z1398 28),(R u52 Z2675 52),Z4712⟩,⟨⟨(R Z544 u76 76),Z7070,(R Z544 u76 76),(R Z544 u76 76)⟩,(R u28 Z1611 28),(R u121 Z2963 121),(R (R Z5142 u102 102) u114 114)⟩,⟨Z888,Z1928,Z3596,(R (R Z5447 u100 100) u112 112)⟩,⟨(R u7 Z1137 7),Z2248,Z4124,(R Z5675 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5714 u102 102) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1212,Z2408,(R Z4292 u114 114)⟩,⟨⟨(R u71 Z327 71),(R Z6760 u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1484,Z2761,(R (R Z4989 u78 78) u124 124)⟩,⟨⟨Z663,(R Z7464 u108 108),Z663,Z663⟩,Z1726,(R u52 (R u28 Z3091 28) 52),(R Z5245 u124 124)⟩,⟨Z966,(R u71 Z2019 71),Z3696,(R (R Z5526 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5800 u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1270 121),(R u121 Z2548 121),(R Z4416 u124 124)⟩,⟨⟨(R u71 Z369 71),Z6885,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1553,Z2858,(R (R Z5054 u78 78) u124 124)⟩,⟨(R u71 Z745 71),(R Z1815 u100 100),Z3357,(R Z5325 u124 124)⟩,⟨(R Z1019 u116 116),(R u57 Z2086 57),Z3801,(R (R Z5606 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5871 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1347 28),(R Z2661 u116 116),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u12 Z456 12),Z6909,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1589,(R (R Z2928 u118 118) u128 128),(R Z5115 u100 100)⟩,⟨(R u1 Z814 1),(R u52 Z1835 52),Z3505,(R Z5410 u124 124)⟩,⟨Z1077,Z2230,Z3874,(R (R Z5659 u100 100) u102 102)⟩⟩,⟨⟨⟨Z267,(R Z6587 u108 108),Z267,Z267⟩,(R u28 (R u12 Z1402 12) 28),(R u52 Z2679 52),(R Z4908 u78 78)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z7148 u108 108),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,Z1640,(R u62 (R u57 Z2971 57) 62),(R Z5163 u124 124)⟩,⟨Z904,(R (R Z1950 u46 46) u54 54),Z3619,(R (R Z5452 u100 100) u124 124)⟩,⟨(R u7 Z1146 7),Z2253,(R Z4142 u100 100),(R (R Z5688 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5741 u102 102) u114 114) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1221,(R u109 Z2441 109),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z332 71),Z6807,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1496 u94 94) u125 125),(R (R Z2770 u118 118) u125 125),(R (R (R Z4995 u78 78) u100 100) u112 112)⟩,⟨⟨Z705,Z7662,Z705,Z705⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5254 u100 100)⟩,⟨(R u28 Z975 28),Z2030,Z3713,(R (R Z5530 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5816 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1277 121),(R Z2585 u54 54),(R Z4448 u114 114)⟩,⟨⟨(R u1 Z398 1),Z6889,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1563,Z2863,Z5073⟩,⟨Z758,(R u52 Z1821 52),Z3388,(R Z5346 u114 114)⟩,⟨Z1023,(R u121 (R u109 Z2126 109) 121),Z3823,(R Z5634 u112 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6043,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1385,Z2665,(R Z4682 u114 114)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z6920,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,Z1598,(R u57 Z2945 57),(R (R Z5127 u100 100) u102 102)⟩,⟨(R u65 Z843 65),Z1871,Z3531,(R Z5431 u100 100)⟩,⟨Z1103,(R Z2238 u108 108),Z3879,(R (R (R Z5665 u100 100) u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z6675 u108 108),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u28 Z1407 28),(R u52 Z2683 52),(R Z4923 u78 78)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z7223 u108 108),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,Z1659,(R u57 Z3022 57),(R (R Z5181 u114 114) u124 124)⟩,⟨(R Z914 u114 114),(R u7 Z1986 7),Z3644,(R (R Z5492 u112 112) u124 124)⟩,⟨(R u71 Z1163 71),(R u12 Z2257 12),Z4180,(R (R Z5693 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5754 u106 106) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,Z2459,(R Z4344 u112 112)⟩,⟨⟨(R u7 Z344 7),Z6857,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u62 Z1507 62),Z2830,(R (R (R Z5000 u78 78) u100 100) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z7799 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1773,(R (R Z3258 u125 125) u128 128),(R (R Z5301 u114 114) u124 124)⟩,⟨(R u52 (R u28 Z988 28) 52),Z2047,Z3762,(R (R Z5587 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5855 u114 114) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1313,(R u52 Z2623 52),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u65 Z422 65),Z6894,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1579,Z2878,(R Z5086 u124 124)⟩,⟨Z774,(R u52 Z1826 52),Z3443,(R Z5354 u100 100)⟩,⟨Z1053,(R Z2159 u46 46),Z3833,(R (R Z5641 u114 114) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6217 u108 108),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R Z1391 u92 92),(R u52 Z2670 52),Z4696⟩,⟨⟨Z535,(R Z7012 u108 108),Z535,Z535⟩,Z1603,(R u121 Z2956 121),(R Z5133 u100 100)⟩,⟨(R u65 Z854 65),(R u109 Z1911 109),Z3550,(R Z5441 u124 124)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2243,(R Z4060 u78 78),(R (R (R Z5670 u100 100) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6723,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u28 Z1412 28),(R u52 Z2689 52),(R (R Z4940 u78 78) u100 100)⟩,⟨⟨Z599,Z7266,Z599,Z599⟩,(R u65 Z1689 65),(R u57 Z3032 57),(R Z5206 u124 124)⟩,⟨Z940,(R u7 Z1995 7),Z3651,(R Z5498 u114 114)⟩,⟨(R u71 Z1171 71),(R u12 Z2262 12),Z4196,(R (R Z5697 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5703 u100 100) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1204,(R (R u109 Z2347 109) u125 125),Z4260⟩,⟨⟨(R u71 Z324 71),(R Z6744 u108 108),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1469,(R Z2744 u54 54),(R (R Z4979 u78 78) u100 100)⟩,⟨⟨Z653,(R Z7419 u108 108),Z653,Z653⟩,(R u65 Z1704 65),(R u121 Z3058 121),(R Z5233 u124 124)⟩,⟨Z950,(R u71 Z2013 71),Z3689,(R Z5509 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5781 u106 106) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),(R u57 Z2512 57),(R Z4364 u124 124)⟩,⟨⟨(R u71 Z366 71),Z6869,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u62 Z1516 62),Z2853,(R (R (R Z5040 u78 78) u112 112) u124 124)⟩,⟨(R u71 Z739 71),Z1805,Z3331,(R Z5315 u100 100)⟩,⟨Z1002,(R (R Z2081 u100 100) u112 112),Z3795,(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5866 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2658,(R (R Z4548 u102 102) u124 124)⟩,⟨⟨Z440,Z6900,Z440,Z440⟩,Z1585,Z2914,(R Z5100 u124 124)⟩,⟨(R (R Z809 u76 76) u112 112),(R u52 Z1832 52),Z3498,(R (R Z5380 u106 106) u124 124)⟩,⟨Z1074,Z2196,Z3866,(R (R (R Z5656 u100 100) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6335 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u28 Z1399 28),(R u52 Z2676 52),(R Z4722 u124 124)⟩,⟨⟨Z545,(R Z7078 u108 108),Z545,Z545⟩,(R u28 Z1612 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5151 u106 106) u114 114)⟩,⟨Z892,Z1931,Z3609,(R (R Z5448 u100 100) u114 114)⟩,⟨(R u7 Z1139 7),(R u12 Z2249 12),Z4130,(R Z5676 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5715 u102 102) u106 106) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1217,Z2411,Z4296⟩,⟨⟨(R u71 Z329 71),Z6782,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1485,(R (R Z2766 u118 118) u125 125),(R (R (R Z4991 u78 78) u100 100) u102 102)⟩,⟨⟨(R Z675 u46 46),Z7541,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1729,(R u62 (R u57 Z3125 57) 62),(R Z5249 u100 100)⟩,⟨Z969,(R u71 Z2021 71),Z3707,(R Z5527 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5805 u114 114) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1271 121),(R u121 Z2550 121),(R Z4422 u100 100)⟩,⟨⟨(R u71 Z370 71),Z6886,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1554,Z2859,(R (R Z5056 u78 78) u124 124)⟩,⟨(R u71 Z748 71),(R Z1816 u100 100),Z3359,Z5326⟩,⟨(R (R Z1020 u92 92) u116 116),(R u121 (R u109 Z2121 109) 121),Z3806,(R (R Z5611 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1349 28),(R Z2662 u116 116),(R Z4674 u114 114)⟩,⟨⟨Z459,Z6911,Z459,Z459⟩,Z1592,(R (R Z2929 u116 116) u128 128),(R Z5120 u112 112)⟩,⟨(R u1 Z817 1),Z1836,Z3506,(R Z5415 u124 124)⟩,⟨Z1079,Z2233,Z3876,(R (R Z5660 u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z6615 u108 108),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u28 Z1403 28),(R u52 Z2680 52),(R (R Z4909 u78 78) u100 100)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z7158,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u62 (R u57 Z2972 57) 62),(R (R Z5176 u112 112) u124 124)⟩,⟨Z907,Z1977,Z3620,(R Z5453 u100 100)⟩,⟨(R u7 Z1148 7),Z2254,(R Z4168 u114 114),(R (R Z5690 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5745 u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1223,(R u109 Z2443 109),Z4316⟩,⟨⟨(R u71 Z333 71),(R Z6825 u108 108),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1497 u94 94) u125 125),(R Z2771 u125 125),(R (R (R Z4996 u78 78) u100 100) u114 114)⟩,⟨⟨(R u7 Z707 7),(R Z7701 u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3211,(R Z5255 u100 100)⟩,⟨(R u52 Z977 52),Z2041,Z3754,(R Z5531 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5850 u112 112) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1279 121),Z2613,Z4452⟩,⟨⟨(R u65 Z415 65),Z6890,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1566,Z2865,Z5075⟩,⟨Z768,Z1822,Z3390,(R Z5350 u124 124)⟩,⟨Z1032,(R u121 (R u109 Z2128 109) 121),Z3824,(R (R Z5636 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6087 u108 108),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1388 u92 92),(R u52 Z2667 52),(R Z4684 u114 114)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z6934,(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,Z1600,(R u57 Z2947 57),(R (R Z5128 u100 100) u106 106)⟩,⟨(R u65 Z849 65),Z1894,Z3545,(R Z5437 u114 114)⟩,⟨(R Z1123 u94 94),(R Z2239 u108 108),Z3880,(R (R (R Z5666 u100 100) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6691 u108 108),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 (R u12 Z1408 12) 28),(R u52 Z2684 52),(R Z4924 u78 78)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z7234 u108 108),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,(R u1 Z1663 1),(R u57 Z3029 57),(R Z5185 u124 124)⟩,⟨(R Z915 u114 114),(R u7 Z1987 7),Z3645,(R Z5494 u114 114)⟩,⟨(R u71 Z1165 71),(R u12 Z2258 12),(R Z4182 u124 124),(R (R Z5694 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5759 u106 106) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1228,(R (R Z2475 u46 46) u64 64),(R Z4348 u114 114)⟩,⟨⟨(R u71 Z361 71),Z6858,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 Z1509 62),Z2847,(R (R (R Z5010 u78 78) u102 102) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z7808 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1787,(R (R Z3259 u125 125) u128 128),(R Z5305 u124 124)⟩,⟨(R u52 Z989 52),Z2053,Z3763,(R (R Z5588 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5857 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1322,Z2632,(R Z4504 u100 100)⟩,⟨⟨(R u65 Z424 65),Z6895,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1580,(R u52 Z2884 52),Z5089⟩,⟨(R u12 Z777 12),(R u52 Z1828 52),Z3449,(R (R Z5357 u100 100) u114 114)⟩,⟨Z1058,(R Z2161 u46 46),Z3837,(R Z5645 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6219 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1392 u92 92),(R u52 Z2671 52),Z4698⟩,⟨⟨(R Z540 u76 76),Z7038,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1604,(R u121 Z2957 121),(R Z5135 u100 100)⟩,⟨(R u65 Z856 65),(R u109 Z1914 109),Z3551,(R (R Z5443 u100 100) u102 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2244,(R Z4064 u78 78),(R (R Z5671 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z6725,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 (R u12 Z1413 12) 28),(R u52 Z2690 52),(R (R Z4950 u78 78) u124 124)⟩,⟨⟨(R Z625 u45 45),Z7267,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u65 Z1692 65),(R u57 Z3034 57),Z5209⟩,⟨Z941,(R u7 Z1996 7),Z3663,(R Z5501 u124 124)⟩,⟨(R u71 Z1172 71),(R u110 (R u109 Z2323 109) 110),Z4204,(R Z5698 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5705 u100 100) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1205,Z2401,Z4262⟩,⟨⟨(R u71 Z325 71),Z6749,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1470,Z2757,(R Z4982 u78 78)⟩,⟨⟨Z654,(R Z7440 u108 108),Z654,Z654⟩,Z1723,(R u121 Z3059 121),(R Z5235 u100 100)⟩,⟨Z952,(R u71 Z2016 71),Z3690,(R Z5515 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5786 u106 106) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1265 121),(R u121 Z2544 121),Z4372⟩,⟨⟨(R u71 Z367 71),(R Z6874 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u62 Z1518 62),Z2855,(R (R (R Z5045 u78 78) u114 114) u124 124)⟩,⟨(R u71 Z740 71),(R Z1813 u100 100),Z3341,(R Z5320 u112 112)⟩,⟨Z1008,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3799,(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5868 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1341,Z2659,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u12 Z452 12),Z6902,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1586,(R (R (R Z2925 u116 116) u118 118) u128 128),Z5101⟩,⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z1833,Z3501,(R Z5405 u114 114)⟩,⟨Z1075,Z2198,Z3868,(R (R (R Z5657 u100 100) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6347,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u28 (R u12 Z1400 12) 28),(R u52 Z2677 52),(R Z4724 u124 124)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z7114 u108 108),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R u28 Z1623 28),(R u62 (R u57 Z2966 57) 62),(R (R Z5155 u106 106) u124 124)⟩,⟨Z895,Z1937,Z3611,(R Z5449 u100 100)⟩,⟨(R u7 Z1141 7),(R u12 Z2251 12),Z4132,(R (R Z5678 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5723 u102 102) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1219,Z2426,Z4300⟩,⟨⟨(R u71 Z330 71),(R Z6789 u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1487,(R (R Z2767 u118 118) u125 125),(R (R (R Z4992 u78 78) u100 100) u106 106)⟩,⟨⟨(R Z676 u46 46),(R Z7601 u108 108),(R Z676 u46 46),(R Z676 u46 46)⟩,Z1735,(R u62 (R u57 Z3129 57) 62),(R (R Z5252 u100 100) u114 114)⟩,⟨Z970,(R u71 Z2022 71),Z3710,(R Z5528 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5809 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1274 121),(R Z2556 u114 114),(R Z4424 u100 100)⟩,⟨⟨(R u1 Z389 1),Z6887,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1557,Z2860,(R Z5061 u100 100)⟩,⟨(R u71 Z749 71),Z1819,Z3382,(R Z5328 u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),(R u121 Z2123 121),Z3818,(R (R Z5615 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6031,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1358,(R Z2663 u116 116),(R Z4676 u114 114)⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z6912,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,Z1594,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5121 u114 114)⟩,⟨(R u1 Z823 1),(R u52 Z1837 52),Z3519,(R Z5419 u100 100)⟩,⟨Z1082,(R Z2236 u108 108),Z3877,(R (R (R Z5661 u100 100) u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z6639 u108 108),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u28 (R u12 Z1404 12) 28),(R u52 Z2681 52),(R (R Z4914 u78 78) u112 112)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z7190,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z3019 57),(R Z5178 u114 114)⟩,⟨(R Z912 u114 114),(R u7 Z1981 7),Z3633,(R (R Z5462 u102 102) u124 124)⟩,⟨(R u71 Z1158 71),(R u12 Z2255 12),Z4172,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5750 u102 102) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2444,(R Z4324 u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z6852 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1498 u94 94) u125 125),Z2825,(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R u7 Z716 7),Z7707,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R Z3233 u64 64),(R (R Z5256 u100 100) u124 124)⟩,⟨(R u52 (R u28 Z979 28) 52),Z2042,Z3756,(R (R Z5575 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5852 u112 112) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1280 121),(R u52 Z2619 52),Z4456⟩,⟨⟨(R u65 Z418 65),Z6892,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1574,Z2876,(R Z5076 u100 100)⟩,⟨(R u12 Z770 12),(R u52 Z1824 52),Z3427,(R (R Z5352 u100 100) u102 102)⟩,⟨Z1044,Z2145,Z3825,(R Z5638 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6155 u108 108),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1389 u92 92),(R u52 Z2668 52),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u12 Z503 12),(R Z6942 u108 108),(R u12 Z503 12),(R u12 Z503 12)⟩,Z1601,(R u57 Z2948 57),(R Z5129 u100 100)⟩,⟨(R u65 Z851 65),(R Z1896 u45 45),Z3546,Z5438⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z2240 u108 108),Z3881,(R (R Z5667 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6699 u108 108),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u28 (R u12 Z1410 12) 28),(R u52 Z2685 52),(R (R Z4925 u78 78) u100 100)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z7244 u108 108),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R u1 Z1666 1),(R u57 Z3030 57),(R Z5190 u124 124)⟩,⟨(R Z916 u114 114),(R u7 Z1990 7),Z3647,(R Z5496 u114 114)⟩,⟨(R u71 Z1167 71),(R u12 Z2260 12),(R Z4184 u124 124),(R (R Z5695 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1229,(R (R Z2477 u46 46) u64 64),Z4352⟩,⟨⟨(R u71 Z363 71),(R Z6859 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1510 62),Z2848,(R (R (R Z5019 u78 78) u106 106) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7823 u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1788,(R (R Z3260 u125 125) u128 128),(R Z5310 u124 124)⟩,⟨(R u52 (R u28 Z990 28) 52),Z2055,Z3778,(R Z5589 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5858 u114 114) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2651,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z427 65),Z6896,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1581,(R u52 Z2885 52),(R Z5090 u100 100)⟩,⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z1829,Z3454,(R Z5358 u100 100)⟩,⟨Z1067,(R Z2162 u46 46),Z3840,(R Z5650 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6279 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u28 Z1395 28),(R u52 Z2672 52),Z4700⟩,⟨⟨(R Z541 u76 76),(R Z7049 u108 108),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1605,(R u121 Z2961 121),(R (R Z5136 u100 100) u124 124)⟩,⟨Z864,(R Z1920 u102 102),Z3570,(R (R Z5444 u100 100) u106 106)⟩,⟨Z1129,Z2245,(R Z4072 u78 78),(R (R Z5673 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6726,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 (R u12 Z1414 12) 28),(R u52 Z2691 52),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R u109 Z641 109),(R Z7274 u108 108),(R u109 Z641 109),(R u109 Z641 109)⟩,(R u65 Z1698 65),(R u121 Z3055 121),(R Z5210 u100 100)⟩,⟨Z942,(R u7 Z1997 7),Z3670,(R Z5504 u124 124)⟩,⟨(R u71 Z1174 71),(R u110 (R u109 Z2325 109) 110),(R Z4232 u114 114),(R Z5699 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5707 u100 100) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1207,Z2407,Z4264⟩,⟨⟨(R u71 Z326 71),Z6753,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1472,Z2758,(R Z4987 u78 78)⟩,⟨⟨Z657,(R Z7457 u108 108),Z657,Z657⟩,Z1724,(R u121 Z3060 121),(R Z5241 u114 114)⟩,⟨Z964,(R u71 Z2018 71),Z3691,(R Z5519 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5788 u106 106) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1268 121),(R u121 Z2547 121),(R Z4376 u100 100)⟩,⟨⟨(R u71 Z368 71),Z6884,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u62 Z1520 62),Z2856,(R (R Z5049 u78 78) u124 124)⟩,⟨(R u71 Z742 71),(R Z1814 u100 100),Z3353,(R Z5321 u114 114)⟩,⟨(R (R Z1018 u92 92) u116 116),Z2083,Z3800,(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5869 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1346 28),(R Z2660 u116 116),(R Z4614 u124 124)⟩,⟨⟨(R u12 Z453 12),Z6905,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1588,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5103 u100 100)⟩,⟨Z811,(R u52 Z1834 52),Z3503,(R (R Z5406 u114 114) u124 124)⟩,⟨Z1076,Z2207,Z3873,(R (R Z5658 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6435 u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u28 Z1401 28),(R u52 Z2678 52),Z4728⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z7124 u108 108),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R Z1630 u64 64),(R u62 (R u57 Z2970 57) 62),(R Z5158 u112 112)⟩,⟨Z901,(R (R Z1949 u46 46) u54 54),Z3613,(R Z5451 u100 100)⟩,⟨(R u7 Z1143 7),(R u12 Z2252 12),Z4140,(R (R (R Z5687 u100 100) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1220,(R u109 Z2439 109),(R Z4306 u124 124)⟩,⟨⟨(R u71 Z331 71),Z6793,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2769 u118 118) u125 125),(R (R Z4993 u78 78) u100 100)⟩,⟨⟨(R Z678 u46 46),Z7607,(R Z678 u46 46),(R Z678 u46 46)⟩,(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R u62 (R u57 Z3131 57) 62),(R Z5253 u100 100)⟩,⟨(R u28 Z972 28),(R u71 Z2023 71),Z3712,(R Z5529 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5812 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1276 121),(R u52 Z2576 52),(R Z4446 u114 114)⟩,⟨⟨(R u1 Z392 1),Z6888,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1560,Z2862,(R Z5071 u124 124)⟩,⟨(R u71 Z751 71),Z1820,Z3385,(R Z5340 u100 100)⟩,⟨(R (R Z1022 u92 92) u116 116),(R u121 Z2125 121),Z3821,(R Z5623 u124 124)⟩⟩,⟨⟨⟨Z164,Z6041,Z164,Z164⟩,Z1384,(R Z2664 u116 116),(R Z4680 u114 114)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z6913 u108 108),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,Z1595,(R u57 Z2940 57),(R Z5125 u124 124)⟩,⟨(R u65 Z840 65),(R u52 Z1838 52),Z3521,(R Z5429 u124 124)⟩,⟨(R Z1101 u54 54),(R Z2237 u108 108),Z3878,(R (R Z5662 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),(R Z6659 u108 108),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,(R u28 (R u12 Z1406 12) 28),(R u52 Z2682 52),(R (R Z4919 u78 78) u124 124)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z7198 u108 108),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z3021 57),(R Z5180 u114 114)⟩,⟨(R Z913 u114 114),(R u7 Z1984 7),Z3642,(R (R Z5471 u106 106) u124 124)⟩,⟨(R u71 Z1161 71),Z2256,Z4176,(R (R Z5692 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5752 u102 102) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,Z2446,(R Z4332 u106 106)⟩,⟨⟨(R u7 Z341 7),Z6856,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u62 Z1504 62),Z2827,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨(R u7 Z719 7),Z7798,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1765,(R Z3234 u64 64),(R (R Z5275 u106 106) u124 124)⟩,⟨(R u52 (R u28 Z985 28) 52),Z2044,Z3759,(R Z5586 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5854 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z1302 28),(R u52 Z2620 52),(R Z4462 u124 124)⟩,⟨⟨(R u65 Z421 65),Z6893,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1578,Z2877,(R Z5082 u114 114)⟩,⟨(R u12 Z771 12),Z1825,Z3428,(R (R Z5353 u100 100) u106 106)⟩,⟨Z1049,(R Z2157 u46 46),Z3830,(R Z5639 u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6175,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1390 u92 92),(R u52 Z2669 52),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z519,Z7011,Z519,Z519⟩,Z1602,(R u121 Z2955 121),(R (R Z5132 u100 100) u114 114)⟩,⟨(R u65 Z853 65),(R Z1897 u45 45),Z3547,Z5440⟩,⟨(R (R Z1126 u94 94) u118 118),Z2241,Z3882,(R (R Z5669 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6713,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u28 (R u12 Z1411 12) 28),(R u52 Z2686 52),(R (R Z4935 u78 78) u124 124)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z7261 u108 108),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,(R u1 Z1672 1),(R u57 Z3031 57),(R Z5192 u124 124)⟩,⟨Z938,(R u7 Z1993 7),Z3649,(R (R Z5497 u114 114) u124 124)⟩,⟨(R u71 Z1169 71),(R u12 Z2261 12),Z4192,(R (R (R Z5696 u100 100) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5773 u106 106) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1232,(R (R Z2480 u46 46) u64 64),Z4360⟩,⟨⟨(R u71 Z364 71),Z6864,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u62 Z1513 62),Z2850,(R (R Z5027 u78 78) u124 124)⟩,⟨(R u71 Z733 71),Z1789,(R (R Z3261 u125 125) u128 128),(R Z5312 u124 124)⟩,⟨Z997,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3780,(R (R Z5591 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5860 u114 114) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2655,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u65 Z428 65),(R Z6897 u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1582,Z2888,(R Z5095 u112 112)⟩,⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R u52 Z1830 52),Z3458,(R Z5360 u100 100)⟩,⟨Z1070,Z2189,Z3854,(R Z5652 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6299,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u28 (R u12 Z1397 12) 28),(R u52 Z2674 52),(R Z4702 u124 124)⟩,⟨⟨(R Z543 u76 76),Z7056,(R Z543 u76 76),(R Z543 u76 76)⟩,Z1606,(R u121 Z2962 121),(R (R Z5138 u102 102) u106 106)⟩,⟨Z882,Z1925,Z3589,(R Z5445 u100 100)⟩,⟨(R u7 Z1135 7),(R u12 Z2246 12),(R (R Z4116 u78 78) u124 124),(R (R Z5674 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6731,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,Z2719,(R (R Z4964 u78 78) u124 124)⟩,⟨⟨(R u109 Z644 109),Z7278,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u65 Z1700 65),(R u121 Z3056 121),(R Z5220 u124 124)⟩,⟨Z943,(R u71 Z2010 71),Z3675,(R Z5506 u124 124)⟩,⟨(R u71 Z1175 71),(R u110 (R u109 Z2330 109) 110),(R Z4248 u124 124),(R (R Z5700 u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13870 ok13870)
