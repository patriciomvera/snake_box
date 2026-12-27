import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s23062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150638988642703196188) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 918839885556187200) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 138003205521440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975227967)) (node (node (lf 3288473613) (lf 9150548925446248644652) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161190) (lf 131956428636256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212566) (lf 630578716770140168) (lf 15034212566) (lf 15034212566)) (lf 3375445)) (node (node (lf 1677910037) (lf 8855392017465150701620) (lf 1677910037) (lf 1677910037)) (node (lf 4362592289) (lf 1080980467258097748) (lf 4362592289) (lf 4362592289)) (node (lf 16712081641) (lf 8191327237512327004198) (lf 16712081641) (lf 16712081641)) (lf 837769590141796359)) (node (node (lf 53330676293657) (lf 1116992771199811638) (lf 53330676293657) (lf 53330676293657)) (node (lf 12249124497688531386436) (lf 1130494775062216712) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1085498367650955440) (lf 8855491081263790243864))) (node (node (node (lf 4630585349) (lf 819749696221659180) (lf 4630585349) (lf 4630585349)) (node (lf 1958059) (lf 1053947873035239488) (lf 1958059) (lf 1958059)) (node (lf 66526963769431) (lf 1130531060959739942) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 14161191059) (lf 8855491092258906521644) (lf 14161191059) (lf 14161191059)) (node (lf 8120705077) (lf 8634031101774372962380) (lf 8120705077) (lf 8120705077)) (node (lf 123709823844560) (lf 8191102041038283653128) (lf 123709823844560) (lf 123709823844560)) (lf 3318163)) (node (node (lf 119307280507017) (lf 8855473082258443518004) (lf 119307280507017) (lf 119307280507017)) (node (lf 13356277955) (lf 1080981566769725526) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023324234498218) (lf 8191327260602071187536) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 98966247473176)) (node (node (lf 11611185315) (lf 8486367067296275890234) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 1130494775330652172) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 7822230220953321111580))) (node (node (node (lf 319495) (lf 8633941012189639344172) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1116998269160849472) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 1130522265537675312) (lf 136904298930329) (lf 136904298930329)) (lf 3178785)) (node (node (lf 86321931657349) (lf 102266661453876) (lf 86321931657349) (lf 86321931657349)) (node (lf 94905178124558541550665770) (lf 1008918475173527628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906709669) (lf 6051225691885624573972) (lf 15906709669) (lf 15906709669)) (lf 3457393)) (node (node (lf 102814874558611) (lf 864791190053584950) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295801989) (lf 8634112177562782056544) (lf 14295801989) (lf 14295801989)) (lf 1941709) (lf 7896071238244798824472)) (node (node (lf 3288653833) (lf 954865384040333370) (lf 3288653833) (lf 3288653833)) (node (lf 15034097868) (lf 1130534358286712852) (lf 15034097868) (lf 15034097868)) (lf 7986798647) (lf 8855274910680699322396))) (node (node (node (lf 80999653353768227677749252) (lf 918828888023990316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557072917) (lf 14228111444) (lf 3557072917) (lf 3557072917)) (node (lf 15101305037) (lf 1130522267014070342) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 84023517438318590189256710) (lf 123157382692916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074909) (lf 1053958868151517268) (lf 4094074909) (lf 4094074909)) (node (lf 131407277777063) (lf 738675003700281370) (lf 131407277777063) (lf 131407277777063)) (lf 3375485)) (node (node (lf 86321998758028) (lf 12214845494) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979623499) (lf 1117024657439916144) (lf 58829979623499) (lf 58829979623499)) (lf 1974385) (lf 10201579544)) (node (node (lf 10994736873683535806474) (lf 1116994970625966138) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12544308434414017740820) (lf 1130500273828397082) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712007896) (lf 8855355975473992138780)))) (node (node (node (node (lf 548899) (lf 7084360466799689891884) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 8486457142587358347328) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 1130496975964553252) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544902529086)) (node (node (lf 3288604689) (lf 1053936877918961708) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 131956831289446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 675614713043927048) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 1677910025) (lf 8265105214304626065460) (lf 1677910025) (lf 1677910025)) (node (lf 12953567408) (lf 1080981565830021206) (lf 12953567408) (lf 12953567408)) (node (lf 59930564976683) (lf 8781650071668893925418) (lf 59930564976683) (lf 59930564976683)) (lf 1080976068271767559)) (node (node (lf 87046201075363972919787536) (lf 8634112154473037873206) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912724082829) (lf 1130511267736879112) (lf 114912724082829) (lf 114912724082829)) (lf 974947) (lf 1116976278928293912))) (node (node (node (lf 10000343173) (lf 7084387488397454164012) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731369638) (lf 8634085138372831739968) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53332287332377) (lf 1130511270018580522) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 14161240211) (lf 1080958477025542188) (lf 14161240211) (lf 14161240211)) (node (lf 532505) (lf 8265105227498765598796) (lf 532505) (lf 532505)) (node (lf 1925347) (lf 8560289124092278980616) (lf 1925347) (lf 1925347)) (lf 3408231)) (node (node (lf 118757524684948) (lf 1080962875072053300) (lf 118757524684948) (lf 118757524684948)) (node (lf 13624729795) (lf 1080987063388209242) (lf 13624729795) (lf 13624729795)) (lf 7315742797) (lf 8486313005409049673752)) (node (node (lf 12148056197) (lf 112162668904506) (lf 12148056197) (lf 12148056197)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (lf 991349) (lf 9150395794262824747036))) (node (node (node (lf 10201669764) (lf 112161729380396) (lf 10201669764) (lf 10201669764)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570648) (lf 1130534360165761072) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260711)) (node (node (lf 117108257235077) (lf 7822284277342989189172) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078634) (lf 8855491109851092566092) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 129757943185572) (lf 747678904554356756) (lf 129757943185572) (lf 129757943185572)) (lf 3391859)) (node (node (lf 102265051635858) (lf 8855301946572114755638) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027664488512300269574) (lf 9150639026026098540640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129856929895) (lf 8855301930079440338968)) (node (node (lf 7046750217) (lf 1053944574500356154) (lf 7046750217) (lf 7046750217)) (node (lf 5839167571) (lf 1130496975025029142) (lf 5839167571) (lf 5839167571)) (lf 16712130743) (lf 864776896402423836))) (node (node (node (lf 95118293049477) (lf 8855355984270085161004) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148162708) (lf 128657222615126) (lf 12148162708) (lf 12148162708)) (node (lf 14832738461) (lf 1130522267282505802) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 100615582834835) (lf 136351522422836) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956091) (lf 8634085149367948017748) (lf 69823350956091) (lf 69823350956091)) (node (lf 8781695141208057757862) (lf 8781650062872800903194) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473789)) (node (node (lf 120956816359564) (lf 8633995060882726027318) (lf 120956816359564) (lf 120956816359564)) (node (lf 99740291179273090748661770) (lf 138000118751274) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129722499121) (lf 963853889181499416)) (node (node (lf 12550774955) (lf 12885639232) (lf 12550774955) (lf 12550774955)) (node (lf 119311307415701) (lf 1130514567479771162) (lf 119311307415701) (lf 119311307415701)) (lf 1007707) (lf 9150539909450900865052)))) (node (node (node (node (lf 1597573) (lf 8633886968994110799916) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 963875879414054976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 1130496976098770982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 1543675923) (lf 8486511174787770613804) (lf 1543675923) (lf 1543675923)) (node (lf 8120623157) (lf 136355146301546) (lf 8120623157) (lf 8120623157)) (node (lf 1585320401457250336) (lf 747672307484590088) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 2214797333) (lf 1008905279020679220) (lf 2214797333) (lf 2214797333)) (node (lf 1581232) (lf 8634085150467459645526) (lf 1581232) (lf 1581232)) (node (lf 58830516477995) (lf 8560262124484747264048) (lf 58830516477995) (lf 58830516477995)) (lf 85772107743256)) (node (node (lf 6644129827) (lf 9150639002936354357302) (lf 6644129827) (lf 6644129827)) (node (lf 8707854109071898132676) (lf 1130522262853320712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111830139851395718072385586) (lf 7084324429206577840156))) (node (node (node (lf 11074117765) (lf 9150422824656682041388) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 8855473088855513284672) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043093) (lf 1130522265135022122) (lf 136903762043093) (lf 136903762043093)) (lf 3162391)) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1053954470105006156) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363)) (lf 3391851)) (node (node (lf 1269787) (lf 7527109351664846848054) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1080990361923141722) (lf 15235375299) (lf 15235375299)) (lf 7315497005) (lf 100065759117336)) (node (node (lf 10847144912192639614982) (lf 126456320278586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 1130534357749841932) (lf 1712209) (lf 1712209)) (lf 8523817079) (lf 7527091322972686172188))) (node (node (node (lf 1245321) (lf 123156845821996) (lf 1245321) (lf 1245321)) (node (lf 12550856883) (lf 136353133035596) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 1130522266477199422) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 117110136348821) (lf 8633941016587685855284) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575931) (lf 1080976069211586636) (lf 4362575931) (lf 4362575931)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 18143888236557) (lf 116560447045686) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 1117015861346893920) (lf 127008023044291) (lf 127008023044291)) (lf 69826438324303) (lf 116558433779736)) (node (node (lf 860197) (lf 1008908579568877626) (lf 860197) (lf 860197)) (node (lf 14295916739) (lf 1130517865746268182) (lf 14295916739) (lf 14295916739)) (lf 1117028512710705334) (lf 117658213859356))) (node (node (node (lf 94568470126724) (lf 8265096202707324796972) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228309031) (lf 15033172058) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701915) (lf 1130534362313244752) (lf 69825498701915) (lf 69825498701915)) (lf 3342663)) (node (node (lf 100065759912082) (lf 8265060178308352278580) (lf 100065759912082) (lf 100065759912082)) (node (lf 11732696719620923932702) (lf 8634112170965712289876) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1908841) (lf 999917870841004064) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 2080595991) (lf 8265096208204882935862) (lf 2080595991) (lf 2080595991)) (node (lf 128656552321218) (lf 138003608412254) (lf 128656552321218) (lf 128656552321218)) (lf 13577312604388730732592) (lf 963853891597418520)) (node (node (lf 1053944578930204834) (lf 131954281152576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 990909030104334484) (lf 1130534358689366042) (lf 990909030104334484) (lf 990909030104334484)) (lf 1007677) (lf 8634040082585348653084)))) (node (node (node (node (lf 106663500726404) (lf 7084369473998944649260) (lf 106663500726404) (lf 106663500726404)) (node (lf 1564849) (lf 9150548936441364922432) (lf 1564849) (lf 1564849)) (node (lf 1777753) (lf 1130514568285077542) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 5570256915) (lf 1008900882987483180) (lf 5570256915) (lf 5570256915)) (node (lf 991287) (lf 16644030584) (lf 991287) (lf 991287)) (node (lf 123709890961617) (lf 7674584199774221926408) (lf 123709890961617) (lf 123709890961617)) (lf 3490139)) (node (node (lf 5972959257) (lf 8634085131775761973300) (lf 5972959257) (lf 5972959257)) (node (lf 5570617411) (lf 1035945570495938646) (lf 5570617411) (lf 5570617411)) (node (lf 109412288167125515646877738) (lf 8781650082664010203198) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 7084324427007554584600)) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 1130485979237498892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023603) (lf 9150359765465805717532))) (node (node (node (lf 13221798021) (lf 7822284272944942678060) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 9150639008433912496192) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043033) (lf 1130511270421233712) (lf 136903762043033) (lf 136903762043033)) (lf 3195163)) (node (node (lf 117108257235091) (lf 8633895980591412068404) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 8486511192379956658252) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638225061) (lf 747674506507845644) (lf 15638225061) (lf 15638225061)) (lf 3309935)) (node (node (lf 85231410240267290920763402) (lf 8633913996089433210934) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931139) (lf 128651317035098) (lf 13758931139) (lf 13758931139)) (lf 15906726061) (lf 102264782405656)) (node (node (lf 3288653861) (lf 918836584605384762) (lf 3288653861) (lf 3288653861)) (node (lf 101553901350691461298487312) (lf 1130494775867523092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523800679) (lf 102265050841116))) (node (node (node (lf 614411) (lf 136350985551916) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 1130525565414785092) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359035)) (node (node (lf 7822230220957683957892) (lf 112162266251316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575925) (lf 8486466160781729382484) (lf 4362575925) (lf 4362575925)) (node (lf 61029808136231) (lf 8191327227616722354196) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 86322065875085) (lf 126456051843126) (lf 86322065875085) (lf 86322065875085)) (node (lf 15436792007) (lf 1117019159881777254) (lf 15436792007) (lf 15436792007)) (lf 16175194347) (lf 126454038577176)) (node (node (lf 860169) (lf 8855491099955487916090) (lf 860169) (lf 860169)) (node (lf 963886882651390098) (lf 137999044313114) (lf 963886882651390098) (lf 963886882651390098)) (lf 136905708339416) (lf 131951865233436))) (node (node (node (lf 918828892453707908) (lf 9150539918246993887276) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642841255) (lf 16643981402) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 1130534363252768862) (lf 69825364451415) (lf 69825364451415)) (lf 3178833)) (node (node (lf 117659959222418) (lf 918833288486420532) (lf 117659959222418) (lf 117659959222418)) (node (lf 105565935583414) (lf 8855491114249139077204) (lf 105565935583414) (lf 105565935583414)) (node (lf 8121098345) (lf 7969930278730879074340) (lf 8121098345) (lf 8121098345)) (lf 3506559)) (node (node (lf 6375858207) (lf 8634040096878999814198) (lf 6375858207) (lf 6375858207)) (node (lf 128656552321218) (lf 1130485978969063432) (lf 128656552321218) (lf 128656552321218)) (lf 132506789224625) (lf 8634085116382599184408)) (node (node (lf 26941055082509) (lf 8265060184905422045248) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 138001460477984) (lf 52232775721031) (lf 52232775721031)) (lf 2056413) (lf 1008892086894460956))))) (node (node (node (node (node (lf 548869) (lf 1053928083168247836) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 7896161332227578953792) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 138003608223776) (lf 119311441748167) (lf 119311441748167)) (lf 69826975096895)) (node (node (lf 2214731785) (lf 963864886713696300) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161174) (lf 136354475212896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1835231) (lf 5682263782215928414216) (lf 1835231) (lf 1835231)) (lf 3391829)) (node (node (lf 18143619768329) (lf 9150539922645040398388) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 1117009264277127252) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355549880550) (lf 8560289140584953397286) (lf 136355549880550) (lf 136355549880550)) (lf 864793387331960839)) (node (node (lf 87045020344130017658339344) (lf 100064014581814) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12249124497688531386380) (lf 1130496974085505032) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1085497268139327664) (lf 9150638986443679940632))) (node (node (node (lf 4630618117) (lf 8264961094718503436332) (lf 4630618117) (lf 4630618117)) (node (lf 1564839) (lf 1116998268757950528) (lf 1564839) (lf 1564839)) (node (lf 53332287348761) (lf 1130534359494672422) (lf 53332287348761) (lf 53332287348761)) (lf 3162383)) (node (node (lf 10403111059) (lf 9150638997438796218412) (lf 10403111059) (lf 10403111059)) (node (lf 434201) (lf 9150539935839179931724) (lf 434201) (lf 434201)) (node (lf 1859683) (lf 8560036922513145774088) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 119307280490633) (lf 9150639001836842729524) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 1117010363788755030) (lf 13624713411) (lf 13624713411)) (node (lf 9224435015574619766954) (lf 8560262142076933308496) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 7822230218754297856024)) (node (node (lf 12148056227) (lf 8633941019886220738618) (lf 12148056227) (lf 12148056227)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 7896017197248293535772))) (node (node (node (lf 581639) (lf 8855301941074556616748) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570708) (lf 1130525564072607792) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244321)) (node (node (lf 99516339658901) (lf 837768495193604148) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550665754) (lf 8634112166567665778764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15637979301) (lf 6125012668180596998164) (lf 15637979301) (lf 15637979301)) (lf 3482023)) (node (node (lf 102265051635858) (lf 8265006136212335362102) (lf 102265051635858) (lf 102265051635858)) (node (lf 954875284410613892) (lf 8855473106447699329120) (lf 954875284410613892) (lf 954875284410613892)) (lf 1941677) (lf 864774697379168280)) (node (node (lf 7046832167) (lf 963872583295090746) (lf 7046832167) (lf 7046832167)) (node (lf 131956429430988) (lf 1130488178931875862) (lf 131956429430988) (lf 131956429430988)) (lf 7986667575) (lf 837755301054070812))) (node (node (node (lf 81000833945388945089052676) (lf 8265060173910305767468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025196665124454420) (lf 14362034262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101304989) (lf 1130525565549002822) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 84023517546404981246148614) (lf 126455917625396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 1117009263874228308) (lf 4094009373) (lf 4094009373)) (node (lf 128108608413863) (lf 747682203089240090) (lf 128108608413863) (lf 128108608413863)) (lf 3391869)) (node (node (lf 120956816408724) (lf 7822338321638029361206) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979639883) (lf 137998105485324) (lf 58829979639883) (lf 58829979639883)) (lf 62129856946257) (lf 8265060162915189489688)) (node (node (lf 10994736881380184383498) (lf 112163071557696) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12544308436063486509076) (lf 1130507970409906202) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2056315) (lf 7896161312436369653788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98967589650476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 8634031095177303195712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415303) (lf 1130512369127571492) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902398014)) (node (node (lf 5436088337) (lf 1080958476085837868) (lf 5436088337) (lf 5436088337)) (node (lf 4362526773) (lf 136354877866086) (lf 4362526773) (lf 4362526773)) (node (lf 53332689952801) (lf 7969669054559328321544) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 48929945346057) (lf 8634040095779488186420) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953567408) (lf 1117010363385856086) (lf 12953567408) (lf 12953567408)) (node (lf 61030076801099) (lf 8191210149419573297200) (lf 61030076801099) (lf 61030076801099)) (lf 1035945568885194763)) (node (node (lf 2885984291) (lf 9150620988537844842550) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (lf 974931) (lf 6641602571436743295004))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 1130512369530224682) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 1116987274044571692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 991297) (lf 963882478899740748) (lf 991297) (lf 991297)) (node (lf 1859779) (lf 6051198665889813790732) (lf 1859779) (lf 1859779)) (lf 3424615)) (node (node (lf 972861642219094152) (lf 1116991672091082804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161600707) (lf 1117015860944044122) (lf 14161600707) (lf 14161600707)) (lf 7315742765) (lf 8633886957998994522136)) (node (node (lf 810742502000967812) (lf 116560715481146) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (lf 958549) (lf 810733703289798684))) (node (node (node (lf 10201669764) (lf 116559775957036) (lf 10201669764) (lf 10201669764)) (node (lf 12550840499) (lf 126457528238156) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554264) (lf 1130512370872401982) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309863)) (node (node (lf 117110136316053) (lf 7896071253637961613364) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 9150639015030982262860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 127558517031076) (lf 855765297221861396) (lf 127558517031076) (lf 127558517031076)) (lf 3424627)) (node (node (lf 12483518610) (lf 9150449851752004452406) (lf 12483518610) (lf 12483518610)) (node (lf 12027736546106338197510) (lf 1053965466563592288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826572574827) (lf 9150449835259330035736)) (node (node (lf 401445) (lf 1080966172667232314) (lf 401445) (lf 401445)) (node (lf 6107603027) (lf 1130500273559961622) (lf 6107603027) (lf 6107603027)) (lf 16577781975) (lf 8633941003393546321948))) (node (node (node (lf 112710479093893) (lf 9150503889449974857772) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517749035156) (lf 131955757547606) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008927826794610844) (lf 1130525565817438282) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3178821)) (node (node (lf 118207768879251) (lf 12080627764) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823350956087) (lf 8855446078252865290324) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076843046387410583718) (lf 747687700647411744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506557)) (node (node (lf 2214846491) (lf 9150503894947532996662) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385855918090) (lf 138000521404464) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13577312605488510992464) (lf 8265105198911463276568)) (node (node (lf 15772000427) (lf 123158187999296) (lf 15772000427) (lf 15772000427)) (node (lf 990910679573217476) (lf 1130522264061280282) (lf 990910679573217476) (lf 990910679573217476)) (lf 1007675) (lf 963856088204754972)))) (node (node (node (node (lf 1335443) (lf 8855247897879028072492) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 8486466149786613104704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571222) (lf 1130500274633703462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3252619)) (node (node (lf 1812111379) (lf 8634085127377715462188) (lf 1812111379) (lf 1812111379)) (node (lf 532535) (lf 15704506474) (lf 532535) (lf 532535)) (node (lf 1585320401054597152) (lf 972852292208558088) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835)) (node (node (lf 1677893641) (lf 1053941275965472820) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 8855446079352376918102) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 8781650074967428808752) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9150287705672744402968)) (node (node (lf 11208532131) (lf 1053942376819408950) (lf 11208532131) (lf 11208532131)) (node (lf 8117504253868195217548) (lf 1130525561388253192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056439) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 837764097147093036) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672337) (lf 9150620994035402981440) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441764505) (lf 1130525563669954602) (lf 119311441764505) (lf 119311441764505)) (lf 3227927)) (node (node (lf 83417800140907063963435012) (lf 7527091336166825705524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399019) (lf 1080976068271882316) (lf 34638710399019) (lf 34638710399019)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (lf 3441003)) (node (node (lf 50029725442067) (lf 7822257256844736544822) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 126452293746778) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177963) (lf 8633895965198249279512)) (node (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 1130485979774369812) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495) (lf 8633895967397272535068))) (node (node (node (lf 106507) (lf 126455380754476) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 13691240524) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1130525565012131902) (lf 50033349713947) (lf 50033349713947)) (lf 3391789)) (node (node (lf 117110136283269) (lf 8855301945472603127860) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124085) (lf 1117004866230616140) (lf 4094124085) (lf 4094124085)) (node (lf 61029942616163) (lf 7969930269934786052116) (lf 61029942616163) (lf 61029942616163)) (lf 3408249)) (node (node (lf 15944730714125) (lf 117659958689846) (lf 15944730714125) (lf 15944730714125)) (node (lf 14362927298) (lf 9150639029324633423974) (lf 14362927298) (lf 14362927298)) (lf 13503584177088541573198) (lf 117657945423896)) (node (node (lf 401417) (lf 8634112156672061128762) (lf 401417) (lf 401417)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 10469720092))) (node (node (node (lf 112160656171140) (lf 8486457131592242069548) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228309015) (lf 15435874394) (lf 4228309015) (lf 4228309015)) (node (lf 69825498701911) (lf 1130525566756962392) (lf 69825498701911) (lf 69825498701911)) (lf 3195211)) (node (node (lf 117657945956498) (lf 8633995059783214399540) (lf 117657945956498) (lf 117657945956498)) (node (lf 11732696719070832541726) (lf 8855473099850629562452) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 66528037642343) (lf 6494001601647080685604) (lf 66528037642343) (lf 66528037642343)) (lf 3408255)) (node (node (lf 4228112411) (lf 8486457137089800208438) (lf 4228112411) (lf 4228112411)) (node (lf 13691871426) (lf 138004682154094) (lf 13691871426) (lf 13691871426)) (lf 132507192074449) (lf 1008889885857890328)) (node (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 990910679573102740) (lf 137999849668640) (lf 990910679573102740) (lf 990910679573102740)) (lf 892989) (lf 1008892084881145884)))) (node (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (node (lf 1958065) (lf 963875881829974080) (lf 1958065) (lf 1958065)) (node (lf 53332287348821) (lf 1130517866820010022) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 10134659219) (lf 8634112148975479734316) (lf 10134659219) (lf 10134659219)) (node (lf 8120623129) (lf 954875277229064268) (lf 8120623129) (lf 8120623129)) (node (lf 123709958095064) (lf 8191093033839028895752) (lf 123709958095064) (lf 123709958095064)) (lf 3539291)) (node (node (lf 5972893705) (lf 8855446060660679245876) (lf 5972893705) (lf 5972893705)) (node (lf 6644359235) (lf 8855491115348650704982) (lf 6644359235) (lf 6644359235)) (node (lf 109412288176132714901618730) (lf 7969930299621600002122) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 94568200896536)) (node (node (lf 8338730055520019054755) (lf 7822284280641524072506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 1130488178260787212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056419) (lf 6862999529118679597084))) (node (node (node (lf 7231862348606289805445) (lf 864785692495446060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174817457) (lf 1053947874377547840) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930389) (lf 1130512369932877872) (lf 136904298930389) (lf 136904298930389)) (lf 3244315)) (node (node (lf 99516339626131) (lf 8855256909476329340980) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115739) (lf 8634085144969901506636) (lf 34638576115739) (lf 34638576115739)) (node (lf 15906660549) (lf 855760899175350284) (lf 15906660549) (lf 15906660549)) (lf 3375473)) (node (node (lf 85232590831888008332066826) (lf 9150422830154240180278) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 1117024657037197402) (lf 14295802051) (lf 14295802051)) (lf 1974509) (lf 105563317338136)) (node (node (lf 319525) (lf 8633995063081749282874) (lf 319525) (lf 319525)) (node (lf 12396716473473078771728) (lf 1130496974890811412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8523800663) (lf 7527109337371195686940))) (node (node (node (lf 1155085) (lf 11543756844) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 128657088397396) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 1130534361507938372) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391803)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 9150548947436481200212) (lf 4362575917) (lf 4362575917)) (node (lf 108203214782563847118798918) (lf 8781650059574266019860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506553)) (node (node (lf 121506572230805) (lf 128655075131446) (lf 121506572230805) (lf 121506572230805)) (node (lf 126458200121538) (lf 9150666053121420951658) (lf 126458200121538) (lf 126458200121538)) (lf 16175194343) (lf 128653061865496)) (node (node (lf 1400875) (lf 9150639005135377612858) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (lf 16712122600) (lf 136349911810076))) (node (node (node (lf 9961593097067841011718) (lf 954857687458938924) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 105015642841239) (lf 1032282) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1130534363923857512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211601)) (node (node (lf 1253401) (lf 954862083089530932) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9150639019429028773972) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 8191327236412815376420) (lf 16175145191) (lf 16175145191)) (lf 3539327)) (node (node (lf 35736342732825) (lf 1008906378532306998) (lf 35736342732825) (lf 35736342732825)) (node (lf 15705137346) (lf 1130488177992351752) (lf 15705137346) (lf 15705137346)) (lf 1085498367919587536) (lf 9150593950447406153752)) (node (node (lf 90673421238059478307651620) (lf 8486421113790339317824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 138001997414432) (lf 48934106488855) (lf 48934106488855)) (lf 1941725) (lf 8634112140179386712092))))) (node (node (node (node (node (lf 286739) (lf 1080949680932519964) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 954868680159297600) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 138004682096672) (lf 122610110881991) (lf 122610110881991)) (lf 69826438225983)) (node (node (lf 3288473609) (lf 1008900880974168108) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 15033417824) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827030) (lf 666607513789169672) (lf 1827030) (lf 1827030)) (lf 3424597)) (node (node (lf 2214797335) (lf 954862085505450036) (lf 2214797335) (lf 2214797335)) (node (lf 4362575905) (lf 1035945568885227606) (lf 4362575905) (lf 4362575905)) (node (lf 61030211084363) (lf 8781650069469870669862) (lf 61030211084363) (lf 61030211084363)) (lf 737287)) (node (node (lf 87046200935750735069642768) (lf 8634085132875273601078) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12249124497688531337228) (lf 1130500272620437512) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 958563) (lf 1053925884144992280))) (node (node (node (lf 4630683653) (lf 8633895976193365557292) (lf 4630683653) (lf 4630683653)) (node (lf 1958055) (lf 105561572720704) (lf 1958055) (lf 1958055)) (node (lf 66526426882073) (lf 1130500274902138922) (lf 66526426882073) (lf 66526426882073)) (lf 3211535)) (node (node (lf 12013723795) (lf 1053936879261270060) (lf 12013723795) (lf 12013723795)) (node (lf 991285) (lf 954875279644983372) (lf 991285) (lf 991285)) (node (lf 7181492323) (lf 8560081958509419560968) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 84122707067016) (lf 1053941277307781172) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161584323) (lf 1035951066443415642) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 8781650092559614853200) (lf 1941613) (lf 1941613)) (lf 7896017195049270280216)) (node (node (lf 12148121765) (lf 9150449853951027707962) (lf 12148121765) (lf 12148121765)) (node (lf 5302214727) (lf 792710508083281932) (lf 5302214727) (lf 5302214727)) (lf 1728691) (lf 810733700873879580))) (node (node (node (lf 1122313) (lf 9150449846254446313516) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 117661435084876) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905638552) (lf 1044931878425788464) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277089)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (node (lf 94905178115550791936065562) (lf 8855473095452583051340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15906414757) (lf 7010456383720266088468) (lf 15906414757) (lf 15906414757)) (lf 3506545)) (node (node (lf 10470252690) (lf 8486367065097252634678) (lf 10470252690) (lf 10470252690)) (node (lf 1630279) (lf 1035951068054077536) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 8486367048604578218008)) (node (node (lf 319497) (lf 1008908577555562554) (lf 319497) (lf 319497)) (node (lf 16107962577) (lf 137998775877654) (lf 16107962577) (lf 16107962577)) (lf 16712130791) (lf 105563585773596))) (node (node (node (lf 81000834017446539126980612) (lf 8486421102795223040044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (lf 3309887)) (node (node (lf 84023517546408279848181766) (lf 128654940913716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 116556688998484) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 855768595756744730) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479)) (node (node (lf 120956816408716) (lf 8265060179407863906358) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829979607107) (lf 16845283360) (lf 58829979607107) (lf 58829979607107)) (lf 62129856946225) (lf 918817895323631640)) (node (node (lf 10994736881380117200906) (lf 116561118134336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311307530437) (lf 1130511268944838682) (lf 119311307530437) (lf 119311307530437)) (lf 1040507) (lf 954848888949997596)))) (node (node (node (node (lf 1204357) (lf 7527082324569524437036) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 9150539929242110165056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118211661586583) (lf 1130525563267301412) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544365527102)) (node (node (lf 5436219409) (lf 1116987273641672748) (lf 5436219409) (lf 5436219409)) (node (lf 450613) (lf 15436071014) (lf 450613) (lf 450613)) (node (lf 1585320401457315920) (lf 693629111553441800) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424599)) (node (node (lf 5972893719) (lf 8855401024664405458996) (lf 5972893719) (lf 5972893719)) (node (lf 1581246) (lf 117656200626262) (lf 1581246) (lf 1581246)) (node (lf 61030076801067) (lf 8191291214212866113584) (lf 61030076801067) (lf 61030076801067)) (lf 126452293746699)) (node (node (lf 2886000675) (lf 1035927978309894198) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (lf 811091) (lf 6715389547731715719196))) (node (node (node (lf 13221568645) (lf 837764094731173932) (lf 13221568645) (lf 13221568645)) (node (lf 4362477613) (lf 1008911878103760960) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769369) (lf 1130514568553513002) (lf 66526963769369) (lf 66526963769369)) (lf 3326223)) (node (node (lf 1220629) (lf 6863008549512073887796) (lf 1220629) (lf 1220629)) (node (lf 8120705049) (lf 1008918473160212556) (lf 8120705049) (lf 8120705049)) (node (lf 1859747) (lf 6124985642184786214924) (lf 1859747) (lf 1859747)) (lf 3457383)) (node (node (lf 118757524684936) (lf 7084387493895012302902) (lf 118757524684936) (lf 118757524684936)) (node (lf 15235342531) (lf 123153758814298) (lf 15235342531) (lf 15235342531)) (lf 7584194637) (lf 8855247886883911794712)) (node (node (lf 6912532515) (lf 12482986042) (lf 6912532515) (lf 6912532515)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (lf 958517) (lf 6863008536317934354460))) (node (node (node (lf 1122436) (lf 117659287601196) (lf 1122436) (lf 1122436)) (node (lf 12148170915) (lf 128656551526476) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905995) (lf 1130514569895690302) (lf 52232909905995) (lf 52232909905995)) (lf 3195179)) (node (node (lf 99516339626117) (lf 864790090541957172) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 1053954471447314508) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 129757540286628) (lf 7674638249566820237332) (lf 129757540286628) (lf 129757540286628)) (lf 3473779)) (node (node (lf 1286173) (lf 864791192469504054) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511622) (lf 9150666047623862812768) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 69826572574823) (lf 864774699795087384)) (node (node (lf 3288637449) (lf 102263037837370) (lf 3288637449) (lf 3288637449)) (node (lf 6107619411) (lf 1130507970141470742) (lf 6107619411) (lf 6107619411)) (lf 16577781943) (lf 9150449837458353291292))) (node (node (node (lf 112711552835717) (lf 918828890439909420) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148048020) (lf 136353804124246) (lf 12148048020) (lf 12148048020)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 118209782161559) (lf 7822338320538517733428) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216705591) (lf 9150593983432754987092) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266164902) (lf 999895880608120864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539325)) (node (node (lf 2214846487) (lf 918834387998048310) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 138001460928574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577312605488510992432) (lf 8486466127796380549144)) (node (node (lf 129205167038635) (lf 126456722931776) (lf 129205167038635) (lf 129205167038635)) (node (lf 990910679573217428) (lf 1130525562596212762) (lf 990910679573217428) (lf 990910679573217428)) (lf 2056427) (lf 8265105201110486532124)))) (node (node (node (node (lf 1597587) (lf 9150395803058917769260) (lf 1597587) (lf 1597587)) (node (lf 1450155) (lf 8634040102376557953088) (lf 1450155) (lf 1450155)) (node (lf 9076770979996205891734) (lf 1130507971215212582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 1812127763) (lf 8855446056262632734764) (lf 1812127763) (lf 1812127763)) (node (lf 8120705079) (lf 136355548954736) (lf 8120705079) (lf 8120705079)) (node (lf 123710025212113) (lf 6125057697579801018376) (lf 123710025212113) (lf 123710025212113)) (lf 3440987)) (node (node (lf 2214797321) (lf 1116991671688183860) (lf 2214797321) (lf 2214797321)) (node (lf 4765294659) (lf 9150593984532266614870) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609002) (lf 8781695110963702595632) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 702645113209454616)) (node (node (lf 11476967587) (lf 1080963974583681078) (lf 11476967587) (lf 11476967587)) (node (lf 8707800064226900869260) (lf 1130534357481406472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023651) (lf 7822194192156302082076))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 1035933475868033088) (lf 7583834161) (lf 7583834161)) (node (lf 136904298930391) (lf 1130534359763107882) (lf 136904298930391) (lf 136904298930391)) (lf 3277079)) (node (node (lf 86321931657363) (lf 819754094268170292) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638710399003) (lf 1117004865827717196) (lf 34638710399003) (lf 34638710399003)) (node (lf 15772442819) (lf 7010456379322219577356) (lf 15772442819) (lf 15772442819)) (lf 3457387)) (node (node (lf 50031738724379) (lf 837769592289312822) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1080992560946430042) (lf 1613893) (lf 1613893)) (lf 1941739) (lf 9150404799263056248856)) (node (node (lf 15503646887) (lf 136351925076026) (lf 15503646887) (lf 15503646887)) (node (lf 12396644407632502292496) (lf 1130488178797658132) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147479) (lf 9150404801462079504412))) (node (node (node (lf 221195) (lf 128654404042796) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002698) (lf 1130534361105285182) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457325)) (node (node (lf 7822122132367603810436) (lf 9150449850652492824628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124077) (lf 963886874530332756) (lf 4094124077) (lf 4094124077)) (node (lf 61029942616135) (lf 8191291198819703324692) (lf 61029942616135) (lf 61029942616135)) (lf 3424633)) (node (node (lf 18143888187405) (lf 12214550582) (lf 18143888187405) (lf 18143888187405)) (node (lf 15436669122) (lf 1053968765098475622) (lf 15436669122) (lf 15436669122)) (lf 13503584177088541540430) (lf 10201284632)) (node (node (lf 860209) (lf 8855473085556978401338) (lf 860209) (lf 860209)) (node (lf 14430134467) (lf 1130525562327777302) (lf 14430134467) (lf 14430134467)) (lf 8121032793) (lf 123155772080156))) (node (node (node (lf 112161729912964) (lf 8634031084182186917932) (lf 112161729912964) (lf 112161729912964)) (node (lf 3691307031) (lf 15704342618) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701903) (lf 1130534362850115672) (lf 69825498701903) (lf 69825498701903)) (lf 3457357)) (node (node (lf 963870386017198226) (lf 8855355988668131672116) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115691405495) (lf 9150621005030519259220) (lf 106115691405495) (lf 106115691405495)) (node (lf 7584161895) (lf 7674593222366639472676) (lf 7584161895) (lf 7584161895)) (lf 3441023)) (node (node (lf 6375596059) (lf 8634031089679745056822) (lf 6375596059) (lf 6375596059)) (node (lf 128656552321218) (lf 1130480481410842632) (lf 128656552321218) (lf 128656552321218)) (lf 132507192074417) (lf 1080947480969560088)) (node (node (lf 26941055131685) (lf 12885934144) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 138000118136864) (lf 1761367) (lf 1761367)) (lf 1711434936395595836) (lf 1053928081825939484)))) (node (node (node (node (lf 872488965) (lf 7527091331768779194412) (lf 872488965) (lf 872488965)) (node (lf 1400999) (lf 1008911876090445888) (lf 1400999) (lf 1400999)) (node (lf 66526426882133) (lf 1130522264866586662) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 10403094675) (lf 8855473077860397006892) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 8265096220299510841420) (lf 532533) (lf 532533)) (node (lf 123709958095056) (lf 6494001586253917896712) (lf 123709958095056) (lf 123709958095056)) (lf 3277151)) (node (node (lf 84122774184073) (lf 9150593965840568942644) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570650179) (lf 9150639020528540401750) (lf 5570650179) (lf 5570650179)) (node (lf 131407411962059) (lf 8191291228506517274698) (lf 131407411962059) (lf 131407411962059)) (lf 7527046284777389129752)) (node (node (lf 1351717) (lf 864793389076840506) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 137998104789004) (lf 5436465227) (lf 5436465227)) (lf 2056403) (lf 7084360458003596869660))) (node (node (node (lf 73735) (lf 8265006130714777223212) (lf 73735) (lf 73735)) (node (lf 132504104607917) (lf 9150666030031676768320) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493337) (lf 1130514568956166192) (lf 123709622493337) (lf 123709622493337)) (lf 3293467)) (node (node (lf 117108525670547) (lf 9150404814656219037748) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 8855446073854818779212) (lf 34638576050203) (lf 34638576050203)) (node (lf 15235326117) (lf 8191327223218675843084) (lf 15235326117) (lf 15235326117)) (lf 3408241)) (node (node (lf 85232590957989897477251082) (lf 837769594705231926) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295867589) (lf 131949851967578) (lf 14295867589) (lf 14295867589)) (lf 16175177933) (lf 7527136356769936703512)) (node (node (lf 2617548809) (lf 8486457139288823463994) (lf 2617548809) (lf 2617548809)) (node (lf 132506252353741) (lf 1130500273425743892) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631) (lf 837755298638151708))) (node (node (node (lf 24740152582149) (lf 7822338316140471222316) (lf 24740152582149) (lf 24740152582149)) (node (lf 3557187605) (lf 131955623329876) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825607806998102042) (lf 1130514570432561222) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522875)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 1008922871206723668) (lf 4362575901) (lf 4362575901)) (node (lf 108203214782563847118798886) (lf 972859988789952534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 121506572230797) (lf 131953610063926) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 1080992561886003306) (lf 1663051) (lf 1663051)) (lf 16040943847) (lf 131951596797976)) (node (node (lf 58827831877675) (lf 1053944575842664506) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486623812) (lf 1130494776270176282) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712122584) (lf 10470015004))) (node (node (node (lf 1140957193) (lf 963864884297777196) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 5460866824533992112136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244369)) (node (node (lf 18143619768341) (lf 8265096207105371308084) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592317) (lf 1053958869493825620) (lf 4362592317) (lf 4362592317)) (node (lf 16712016103) (lf 8560289139485441769508) (lf 16712016103) (lf 16712016103)) (lf 1053925882802143239)) (node (node (lf 53328528777241) (lf 1035927976699183158) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 137997836353544) (lf 1679437) (lf 1679437)) (lf 1085498367919587504) (lf 1008889887871205400)) (node (node (lf 90673421238057828838834188) (lf 8633995066380284166208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65427317907527) (lf 138002265882656) (lf 65427317907527) (lf 65427317907527)) (lf 16779149532) (lf 1035913684658733084))))) (node (node (node (node (node (lf 548883) (lf 6715425585324827770924) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 8265096213702441074752) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 1130494776941264932) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544902529118)) (node (node (lf 5435957257) (lf 1035922479141044268) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 128658296356966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 7969660047360073564168) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 48930482233367) (lf 963869282344288308) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362477601) (lf 1053959967663145046) (lf 4362477601) (lf 4362477601)) (node (lf 61030211084331) (lf 8191327239711350259754) (lf 61030211084331) (lf 61030211084331)) (lf 15435874315)) (node (node (lf 87046201075363972919820304) (lf 1008906380545622070) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912724082885) (lf 1130507969201946632) (lf 114912724082885) (lf 114912724082885)) (lf 958547) (lf 1080947481909264408))) (node (node (node (lf 9463472261) (lf 819749698637578284) (lf 9463472261) (lf 9463472261)) (node (lf 1958079) (lf 8486511185782886891584) (lf 1958079) (lf 1958079)) (node (lf 66526963769429) (lf 1130507971483648042) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 14161207443) (lf 9150666019036560490540) (lf 14161207443) (lf 14161207443)) (node (lf 8120606745) (lf 963882476483821644) (lf 8120606745) (lf 8120606745)) (node (lf 1892579) (lf 7969930263337716285448) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 972861642219094152) (lf 9150666023434607001652) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 1053965465221333082) (lf 15235326147) (lf 15235326147)) (lf 7584194667) (lf 810731501850624024)) (node (node (lf 11611185285) (lf 864793391492759610) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (lf 1126035161941164210) (lf 8264952078723155656732))) (node (node (node (lf 9739988966106397196292) (lf 864785694911365164) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 13690945612) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962530456) (lf 1130531061630828592) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3227943)) (node (node (lf 99516071190661) (lf 7527136372163099492404) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 1035940072937799756) (lf 105015911211163) (lf 105015911211163)) (node (lf 129757943185604) (lf 738671705165398036) (lf 129757943185604) (lf 129757943185604)) (lf 3359091)) (node (node (lf 12483526811) (lf 8633941017687197483062) (lf 12483526811) (lf 12483526811)) (node (lf 56630687883331) (lf 8855491120846208843872) (lf 56630687883331) (lf 56630687883331)) (lf 1957999) (lf 8633941001194523066392)) (node (node (lf 860199) (lf 1035930175722438714) (lf 860199) (lf 860199)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 7822284264148849655836))) (node (node (node (lf 81000834017453136398098442) (lf 8633995055385167888428) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12148162724) (lf 126458199326806) (lf 12148162724) (lf 12148162724)) (node (lf 14832803997) (lf 1130517869235929162) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 8486511196778003169364) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394278) (lf 8191327230915257237530) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441021)) (node (node (lf 990878240020267148) (lf 8486421108292781178934) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 137999716098084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849) (lf 9150539907251877609496)) (node (node (lf 11611234467) (lf 117660629778496) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237829) (lf 1130512368456482842) (lf 121510599237829) (lf 121510599237829)) (lf 1007723) (lf 8486457122796149047324)))) (node (node (node (node (lf 1335429) (lf 810742496966901804) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 954868682575216704) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 1130534359360454692) (lf 122609976533143) (lf 122609976533143)) (lf 3187075)) (node (node (lf 1204243) (lf 94566456442924) (lf 1204243) (lf 1204243)) (node (lf 3691421721) (lf 131957099724906) (lf 3691421721) (lf 3691421721)) (node (lf 1585320401457315872) (lf 738665108095631368) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490135)) (node (node (lf 18143619751945) (lf 963869284760207412) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953567408) (lf 8486511197877514797142) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 8191327243009885143088) (lf 61030076604459) (lf 61030076604459)) (lf 7084252369413516525592)) (node (node (lf 3422904355) (lf 8855491097756464660534) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301325) (lf 1130517864806744072) (lf 121510062301325) (lf 121510062301325)) (lf 679987) (lf 6862963500321660567580))) (node (node (node (lf 10000375941) (lf 8633913990591875072044) (lf 10000375941) (lf 10000375941)) (node (lf 7583703085) (lf 8634112159970596012096) (lf 7583703085) (lf 7583703085)) (node (lf 123709622509781) (lf 1130517867088445482) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 46732801155093) (lf 7084369478396991160372) (lf 46732801155093) (lf 46732801155093)) (node (lf 991257) (lf 1035940071327088716) (lf 991257) (lf 991257)) (node (lf 15772475619) (lf 7010429357724455305228) (lf 15772475619) (lf 15772475619)) (lf 3359083)) (node (node (lf 118757524668552) (lf 102266795671606) (lf 118757524668552) (lf 118757524668552)) (node (lf 14161633475) (lf 1053968763756265562) (lf 14161633475) (lf 14161633475)) (lf 7584194605) (lf 810731504266543128)) (node (node (lf 6912663591) (lf 123157785346106) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 1130525561656688652) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 100066027552796))) (node (node (node (lf 10201669764) (lf 11543461932) (lf 10201669764) (lf 10201669764)) (node (lf 12148170899) (lf 131955086458956) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 1130517868430622782) (lf 52232909905947) (lf 52232909905947)) (lf 3260715)) (node (node (lf 117108525670533) (lf 8486367063997741006900) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 9150666036628746534988) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 129757942939812) (lf 8781442893991406600212) (lf 129757942939812) (lf 129757942939812)) (lf 3252619)) (node (node (lf 18143888236565) (lf 112162400469046) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 1080987064327864416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438324327) (lf 112160387203096)) (node (node (lf 303113) (lf 9150593969139103825978) (lf 303113) (lf 303113)) (node (lf 14430150867) (lf 1130514567211335702) (lf 14430150867) (lf 14430150867)) (lf 16577650871) (lf 864776898818342940))) (node (node (node (lf 112711552966797) (lf 954857685043019820) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 14362329174) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130525566220091472) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 118209782145171) (lf 7896125296833490157620) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893935570974) (lf 1008922873220038740) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9076870067985174806694) (lf 999903577189629984) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103)) (node (node (lf 4228128799) (lf 954863182601158710) (lf 4228128799) (lf 4228128799)) (node (lf 129206375243971) (lf 138002266234954) (lf 129206375243971) (lf 129206375243971)) (lf 13577312605488510795824) (lf 9150548914451132366872)) (node (node (lf 15772115115) (lf 128655746220096) (lf 15772115115) (lf 15772115115)) (node (lf 972894631594852500) (lf 1130531060154433562) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056379) (lf 8486466129995403804700)))) (node (node (node (node (lf 1597603) (lf 6863008545114027376684) (lf 1597603) (lf 1597603)) (node (lf 1450151) (lf 8855401031261475225664) (lf 1450151) (lf 1450151)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 3422773267) (lf 9150593961442522431532) (lf 3422773267) (lf 3422773267)) (node (lf 450585) (lf 16107159664) (lf 450585) (lf 450585)) (node (lf 123710025179345) (lf 6493992579054663139336) (lf 123710025179345) (lf 123710025179345)) (lf 3473755)) (node (node (lf 48930482233353) (lf 98964502954036) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033746499) (lf 9150621006130030886998) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261412394) (lf 8191327250706466537534) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 6641602569237720039448)) (node (node (lf 12013838499) (lf 1116992771602710582) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023635) (lf 8633850931400998748188))) (node (node (node (lf 13221666949) (lf 7527136367765052981292) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 8855491103254022799424) (lf 12953460909) (lf 12953460909)) (node (lf 123709622509721) (lf 1130507971886301232) (lf 123709622509721) (lf 123709622509721)) (lf 3293463)) (node (node (lf 99516071190675) (lf 8264961099116549947444) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064422427) (lf 112158642487372) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772442787) (lf 738667307118886924) (lf 15772442787) (lf 15772442787)) (lf 3285391)) (node (node (lf 50031738740763) (lf 8486340043499488362550) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459208065340948484) (lf 1117021358502264922) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 15906726093) (lf 819738703521300504)) (node (node (lf 126456052375714) (lf 12483280954) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396716465226540220432) (lf 137998641659924) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147447) (lf 7084387479601361141788))) (node (node (node (lf 352267) (lf 131952938975276) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 14227816532) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 1130512371275055172) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522869)) (node (node (lf 7822230218758660702340) (lf 864790092957876276) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124061) (lf 8265105231896812109908) (lf 4094124061) (lf 4094124061)) (node (lf 56631493189671) (lf 8781587009179482718228) (lf 56631493189671) (lf 56631493189671)) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 123157516910646) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 126458200121538) (lf 9150666050922397696102) (lf 126458200121538) (lf 126458200121538)) (lf 132507192090855) (lf 123155503644696)) (node (node (lf 7046832137) (lf 1035930177333149754) (lf 7046832137) (lf 7046832137)) (node (lf 14430134419) (lf 1130534358420930582) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466164312) (lf 126454307012636))) (node (node (node (lf 112161730035853) (lf 8855392013067104190508) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638307581975) (lf 16107044954) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 1130531064717836382) (lf 69825498701855) (lf 69825498701855)) (lf 3490125)) (node (node (lf 117659959230615) (lf 9150503893848021368884) (lf 117659959230615) (lf 117659959230615)) (node (lf 12953575607) (lf 1035944470984310868) (lf 12953575607) (lf 12953575607)) (node (lf 8121032807) (lf 8191102056431446442020) (lf 8121032807) (lf 8121032807)) (lf 3473791)) (node (node (lf 4228112407) (lf 954863185017077814) (lf 4228112407) (lf 4228112407)) (node (lf 15705145547) (lf 1130484879457419272) (lf 15705145547) (lf 15705145547)) (lf 132507057856721) (lf 83571340165144)) (node (node (lf 26941055131661) (lf 7822338327135587500096) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721043) (lf 138000520839200) (lf 52232775721043) (lf 52232775721043)) (lf 2056429) (lf 8634085118581622439964)))) (node (node (node (node (lf 1409359877) (lf 7822239236948668891180) (lf 1409359877) (lf 1409359877)) (node (lf 1564843) (lf 1035933474257322048) (lf 1564843) (lf 1564843)) (node (lf 48934106603545) (lf 1130525563401519142) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 12013707411) (lf 1035922480751755308) (lf 12013707411) (lf 12013707411)) (node (lf 4362510361) (lf 8486457149184428113996) (lf 4362510361) (lf 4362510361)) (node (lf 123709958062288) (lf 7674593206973476683784) (lf 123709958062288) (lf 123709958062288)) (lf 3293535)) (node (node (lf 119307280507029) (lf 1008905281033994292) (lf 119307280507029) (lf 119307280507029)) (node (lf 6644392003) (lf 1053959969005453398) (lf 6644392003) (lf 6644392003)) (node (lf 9224444023324234498250) (lf 8191327257303536304202) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 774702707247513624)) (node (node (lf 3557138469) (lf 8265006138411358617658) (lf 3557138469) (lf 3557138469)) (node (lf 5436465223) (lf 1130493675819008012) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 98966515908636))) (node (node (node (lf 188423) (lf 8486367059599694495788) (lf 188423) (lf 188423)) (node (lf 131954281685164) (lf 1080969472141819968) (lf 131954281685164) (lf 131954281685164)) (node (lf 136903762026649) (lf 1130517867491098672) (lf 136903762026649) (lf 136903762026649)) (lf 3490077)) (node (node (lf 117110136283283) (lf 7084387492795500675124) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 9150593979034708475980) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709701) (lf 675621310113693716) (lf 15906709701) (lf 15906709701)) (lf 3441009)) (node (node (lf 85232590957989897410068490) (lf 105565330604086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758931077) (lf 136347898544218) (lf 13758931077) (lf 13758931077)) (lf 16175177901) (lf 7822284261949826400280)) (node (node (lf 401447) (lf 9150539925943575281722) (lf 401447) (lf 401447)) (node (lf 131956429430988) (lf 1130514567077117972) (lf 131956429430988) (lf 131956429430988)) (lf 7986798679) (lf 8633913981795782049820))) (node (node (node (lf 42334217805837) (lf 7896125292435443646508) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074901) (lf 136353669906516) (lf 4094074901) (lf 4094074901)) (node (lf 15101305045) (lf 1130517868967493702) (lf 15101305045) (lf 15101305045)) (lf 3162431)) (node (node (lf 84022336846697872777953286) (lf 12080332852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074925) (lf 1035944469373599828) (lf 4094074925) (lf 4094074925)) (node (lf 131407277777095) (lf 8191291199919214952470) (lf 131407277777095) (lf 131407277777095)) (lf 3219847)) (node (node (lf 121506572181645) (lf 136351656640566) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 1117021358905032810) (lf 50033081294923) (lf 50033081294923)) (lf 131957436268774) (lf 136349643374616)) (node (node (lf 10994520700901422022666) (lf 1080966173606936634) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12544308436063486623764) (lf 1130496975293464602) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 136905708339416) (lf 8633995046589074866204))) (node (node (node (lf 2214731789) (lf 8265105209906579554348) (lf 2214731789) (lf 2214731789)) (node (lf 855784546461073558) (lf 128657893703776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 105785658223678075989245982) (lf 5682227753418909384712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342673)) (node (node (lf 13745439023113) (lf 8634031088580233429044) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592305) (lf 9150666041026793046100) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803303) (lf 8560081975002093977638) (lf 136905372803303) (lf 136905372803303)) (lf 864776894657298439)) (node (node (lf 53330676293661) (lf 1053942375477100598) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921869) (lf 1130493675550572552) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919390896) (lf 8634112137980363456536)) (node (node (lf 90673421238059478307602444) (lf 9150503900445091135552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 138002668584992) (lf 52232641372183) (lf 52232641372183)) (lf 69826975227999) (lf 8855491083462813499420))))))
set_option maxRecDepth 524288 in
private def p23062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30040b18261062228e43e5843f0162282a130c5f9015a04445e982a51802058c1308bdb0bda368c21c844109022fb46a78b9710061fd423887f69b4717e40b185ed10022e5c6a7c2071bdd300605685f90b2617b42ce83ed0bba2bec058816310012f4e056859f04d217b44724111815a2f4c088826117b63834395cb7b038a074c5ee821717c104462f6872b02222f625e9c59f04d126462fa86d30dca1b8a4bcc07b1b46011a0a4c00d004e05a40a449139b6e061a45cc6b70c51041e0838bc5022e2de2083c10b020e2df2399cbd31802040c5c842fb85f6387c71186fb85ca0c3217dc5ed0bde0bec6a789391226167c1348e0f1b5e2f8a17dc2fb0bda38a42cf86fb117209a470782231c2608645f046fb8bda38a42f182d3048a0b0c32e86690df60a944c8897905461cca4bcc5ed1326164c2f185dd087211044bc860b13090bee71482fb1c322f8a714c2fb0bde38a471882f917c617b42cf85ef052e244c3a38e2d04d138c66d7830c9c5f384c5f04e2d816e030c0a449138b26178c2f68299052e0a3439589131246177421c8441121624641e684790c16115c715c6f30d271b943494e298bda38a414c8b5e9c5317b459c859f0b2617bc14b828d0bba1e144928439088209a458f8481169602dc061846f02922fb217dc5ef05f60be42c985ed05560a4c1548991132625fc39985dd087211044bc848108f2314a36ac6d70da9389e315807a8d1f1a3c35386f88d071b943414e25818609a270fc2fb0bda17bc7108e1f1a9d388e2f685ef134638862f68e2105ce0bb451d4e218bda264c17489469c3f0bac49c460b8b7611cc3054e1d989a0ea462a4e1b8bda17bc0f880131b2938666d3859f0b2617b4141830d128d385e2f7809d02b205225dbc10301fe2eda370c6e10be91bbe37886ef1b2138565ef850f17d1301e11181bf0396074c6038dc91701384e0df8bdc9a8f351c5bd4e11839a301a707c09d1b292e5e7078e11172e053c5cd4e1182aa05445da4e0f976e2f640a98b9c9b7b07840fcc07b1b7a19320fac1f903ea2e8a706c02b009d382e1d683a907460e246d88bac9c1317b46168d651855018e2f6837707120df400e8062981303fc06f41f983f207dc6044e078bda2e346b28b8a9c0b17b41d483ad1832359460b4e03807e01ec6e380e69c030fd41ff8485183d19663788658871317b46b2837717560e2462f4b9f811202145be41f583ea2e7a6ffcc1909b231726fecc1b1b5a2e826fdc5ed17ba2fa426c8d6517cd34ee2c885f51a761b1a6fcc60b1bef17d469d86ee9beb317c6e88c6e9be72eac6e88bae8dcf1b9c2fa4df18a9a152459c4def806201c26dacdb51bc937b62a58b329bd705ac0a88de980f6018c6f3c6230dba18826f2c02700e1378e2f785ed13ae152c4e94db58bf236d40b3c5f9004e00a40b3467187520eb462e46178ce201ec30b862c8c27184c313807a9bc301ec1a586271bbf1b3c3374ddd8082010c60b4ddb9876376626c8317069d36b62f68dac9baf03ec0254dd58bde167c2c9828506220be26e9c4d90695374620784849b9f17b41d483ad1b9b30f46b28c3a9b9735946314dc980560132518c5ed147e28dc2a78a309b8f18cc36786269b8b074c5bd4dc380aa015c5ef4dc197c205c45e54dbf8a961cba6d1cda30c3d353610f820e98b70df42f68d6507160e246328c5b18e2010c1cf83150c1e31e42418485090e0fd46a6460f873e010c0ba807b0c46189c30786130cf219bc1da846f069136f636f86249b7700a40244db9830636de03d8da30c8136d60b18db3823a012a6d8c0270099051e2f781469b5f17bc17c8219062118be36f862e9b5b0e241bb4dab84460a126d4c6f30d631b943584da78bde3696051814a9b471b743114da18bda0eac1d38d9f98ca35946364d9d9b3a366c5ca4d9d838a088c61146c18ada186e30d86c09b3701342fb859b005600b42664d998b621824697cd2f0bad365e008801703551876016804c8c331bbc37a861d0c321aec355856d037e13726cac5ef0295364e076828482af04d40ab4d918b6235ea6c7c0c31b03092413444918bea12446c086e29b1b17242ee4d839b06123a0ccc1990031362e2e384390bb936262de860a9b0f030c6c2c24b04d1360e3418d818dca1a8a6bfc0c502c535f61e7843308ce03141f64d7b8bca182a6bcc24b1aef032c13446cb8d961642342c6d70d0935d62e285da8d231bc43484d738d221bc436845d989fe17626b8c5910d2a1b5c365468b8de21a2a06ec5c3084603742004d6f88ca150419e83909adb1794303856b0dde1bc435d4d6b801a00541a14d69832e06541674d678596087c1674d6586520dea167c5ef059d197e36e865e9ac7092c1334199832e06642d34d618bda0dea6afc5c7090135762bd821b0b05356e05083d89ab311841cb4d578b8a177a1dcc39d0771355600a8325064e036413285a69aa7026c06a4d5188c20e6a6a7c5ed0bde27726a6c349076a352e33686dd0cf1352624a85fc9a8f2e342288b929a8b06a40d180189a8711a42fe4d418bd20d842948d3f88aa34f62fa86911a771bc43704d398bd214a41b085169a6f07ec69ac5f50caa1b0c3744d3388c217f2698c5e906c2116a697c6d11a5b1bc43774d2b81520512694c3d107a60062693c5e908de0f3422a43818a5a0e022ebc5a90bad) (ReplayFast.packedGroup 6 0x394c6e98c14845317b41bd831306ee0df42c98d650b3613bc0ed83af02ea015401e85ef05ca0af411484d500f601f404383891cca18144eb84d91bf913562c9859b09de05d42f685ef0c521adc33189c30c0a0bcc4eb89dd0a92277c74181af182e306c26a85791841270e31486b70cc6189c367866f075e00f46118c651d2211e41a4480583a6304a19bc03d0bda11e42388349076a0c4c1be837880cf019c19b821d0446309a19bc067066e087c10a8803982a1ff60e08c368ff717b42a5854d1bc604d43fd466b9b3a315219bc1c51821019e73687f7075e05d402a803d0bda0ddc1bd837d06260c8c033821d042e30a46128021010a01ec311831b8dba19ac19b40679cda17b41bd80170bde0c6c10a81f100ce0ff6042808701e33a2c6d68c3e80cf07cc3fb85930bda39b46b2859b09de0dec191801506ee0ebc0ba8055026200f42fc85ef0b3a01ec31486b70cc6183c30283fd1b5a019c4ee82f313ae09bc2a489df077a274423789c3082e1044078811f02ca2e5c3e1406780aa00f403d86230dba18842f6837706fa04d40338ba103822e9a1fec5f90bee17b42f7839b0afe01bc1fe813513ba275c2a489de87fb17b41fe460f9846113e0e08c48863739b42f6837b06260ddc1be87f71ca230d4307831b00fa398a00ec01d00c90ff640288030a921ff218dc6050fee0ebc02a8175007a01ec31586a10d72189c367866f0b2617b47368d650b3613bc22785e30bde39445b48c1109b22d544eb855505760ad4293803d135e0d3418d83fc9cdb114474684511cda30b43fb8c6d075e05d402a803d057a18147498217187a021403d86290d6e198c74ac2ff05e13a4e3fb845118da18147368c2d057a306413882e50b3e164c2f7828112793a4613882f29cdb11447364e8f81062ff2746cc4d0446086473b4e7d84e230623fbc7f70436089462181c1183d37a61ce803d062e0d2a4d7c03d06951fde73e8225043611440ba8de900aa17b47428d6506ee36b41bd83131d161fdc1de89ae8fef17b42af84d11cf6184e01e83ab0c261fda745c08500fa2e9a3fbc03d0fed3a266128e8783823042742c225043639da73ec225043611442f68e771aca0ddc1bd837d062639f2741c17500aa00f404383a11d0301ec31186dd0cf20eda73ece7d1cff306c0e08c3e9cfb183c73dcc171cf3070461d4e779cea30f24d7c5ef136e11c44d74e7583823062739cbad041e39c60fb8e3a9cdf0d240238deb87ea03ec0794de99bd237ac1138c529bd70af41108c329bd337ac6f482271ca537a66f58451026a04dc02a803d0bda0eac73783b1044e38f4626807d003a0ddc1be8de89cdf11446f585f90bee17b4737837706f60df418983230736016c113860f1c7939be1138c4c9cdb08740e28c189bd70af46f582211ca137ae15e83ab08a2015401e85ed1cda0ec41108c2d17ea398c1bb8083003a0df46f54e6d88a217e42fb85ed1cd60ddc1bd837d06260c8c1cd805b0c1e0884731460f80aa021c3074e6b844230b2734cc7907fe2f5a733cbaf1b5a31ba732cbb11b5a31c271ecc53189e2ea42288e3c9cc730cc5d18c2f08a236b46164e6198ca2fec33883a302a20e2272fce411c89397631486b70d3a189436f8673184e38245fa8c33186a0d9c302837d08fa121c24583c1185d38ce3028e329cb7309c5fa8c33186a181423e817f061a2892724c2bd0bc617b42f7850f08a2114c72089dd03c607941b48b710c020b8c7244e5997aa11445e74e5797ae0ea45e74e559c120ea461a4d9f8bda367a729c5ed1896314c6b284511899394670484511865393e1be83769c9b0df41da4e4b81fe0382081c03d020603821fec3fd1a7539260c8818f0a6234ea723c1111c2a2fc2722c50f06d91ee60a887b89c870b8c69d4e41857a001c004813f06ca079271fcd6518d519c63388c65074a31b271ecdad189938ee18182bd1051311e62384df1875372e15e89c497b73594625436b9b9631aa18ecbdd03822f8215fcbd3037a2f6a15bcc2f06b20f142bc84e683c3143c4e481e116720dac1b682b7057e17fc18e431f8a1e272218ec531063a0c7c69d4e298bda0ea41d68e289c731b94364c6c90b2138b62f78e2d05ce0bac4e64e378bde250451282ed133938d615e82ee981f30d45e98c0e9c67143c6354e17803a007c5d08e17177138c61398c4c9b43122c1dd43af875e3682716c5ef13060ba449a4e2997fa35945fd4e198d6e198a709c3a700f5379e61b82771795194635086509b6f36dc5f84bd3832a2f4a6e2c40901e536de15e8c348c7b05cc02a863c9b5f0854608463d85de04e433286a10c79368e6f3807a980300c41028bef832a06aa5f5cc25057a30da5e9c5ed0bde08040f84733820e1cca5dbc035032606aa5dac3cd08de115a5d9c05703bd22e645c807a96f7365404e8168942b369c70781248cb71b9432d410f9b2a02746d38bb71766043c5e243fb89fa176a088c1111b4e0bec2cf859304c336ac141411187f62f846e28261022236ec5da426187f62f840888bb505f617b45ec8bd317d62dec091811d1c260c445e181d5060e2fbc1308a1497d70fec0e98be097a703b45f0859f0b26384c11182828fef19bc1a547f58b3e164c14043fb84320bec2cf8593042e0a02130cbeb07ea0fec5f384e306b1044608880ad0bf217b45e9829d054a)) (q (ReplayFast.packedGroup 6 0x316c7328c0502ca1ee2031c01d0012120c243848507ea17b41bd832306260ddc1be8d6507fa05cc02a803d00f6188c31386dd0d9e188433c866f0c66184c62b802100c61fdc10b8c3b076a0e240fb806480c700242f6801d06f60c8c6b2848306ee0df4189848507ea0ff402a8173007a01ec31186dd0cf2189c367866f0c26315c01086250dbe18443108487031a002c09983b500c500261fe82bd02e6007402a803d0012121424183f5090e062c0f18c5d1ba210145e78c69012a042c07086310c6a1b7435b86410c9e141c5fe81890606085c61e4507979e0b942cf85930bde3064144818d04ee079449e8551038231b410d8c3c83c700741fe80090316120c2438485057a05cc02a80450bda17bc1d4839d06be0d8c4dd8507044a19c42278c711ba210143188635077a1b7435b8c050e662764320864f042e06240f182311891141e2f685ef05ca167c2c98507043619c40c88c231ba209dc14489388a0f0b942cf85930bda17bc1dc8dd10512387c18789a287730b942f685ef18762fec18783031345062e1a283a51d0a19c2004c3fd02e6007402a803d00f6189431386df0d9e18e432686730c6600241dc818b18ba37445e78485012a0fd420280e1021631a21dcc00900aa05cc01e807b0c4e1b3c319801d090a0fd422782250fee0ee40338c5d1ba22f3a227c48507ea00f46328191080a0254070810b18e90ee600e8483090e12141fa83fd00aa05cc01e807b0c4e1b3c31986250dbe193431186dd0cf20af423685ed0bde1fdc0c681e506c2019c0c8821b0632157c2b083b906d20ef44d443699bea2f4218cc1c103930724623419198ca37445eb406782e60154033400987fa01540b9803d00f6189c367866f0c4a1b7c339864d0c720af400e846d0bc6113c0c58b6f090a0fd41a4864d0c7201540038009063204e40f281df05c6141c69f418b857a05cc02a85e30bda17bc2298e410a1e0da40f281e313ba0df42988005031606440c781f30c0204e40a682e300be34ec5b18b670c1f00c403c444f8c1e113c1128c6c8c1f183c2278e768c8f121c1dd460f889e086c636444f87fa01540b9803d00f6189c367866f0c4a1b7c3268639003a39042a943fd82e6007402a85ed07fa35942278617043a088410a8e7b075a183a30bc35d05ca04c42fc8e09075a0e7c61a8c2f1b5a2e8c0b2821b17ea0c3c0a88c2506061f12227c48507ea17b41bd83131aca00f4227821d042a01ec31386cf0cde39ec309c03d0691113e2f6837b06260d7401e8e090c2e154a1fec229089e0ff41d683a91caa087470281c1042a30f21fec173003a015401e807b0c4e1b3c337863307fa08746168613185637445e48485012a0fd420280e1021630c2309c3170aa700f42a943fd889e00741fe82150c2600740b98055007a01ec31386cf0c66191c3fbc03d182e37445e38485012a0fd420280e102163072323c03d00f6189c367863305ca12141fa8e791ba210140e080e5807a379c6208bcb02160392309c1731cee015401e807b0c4e1b3c33783170aa712141fa834887fb01540b9803d00f6189c367866f185a30442a98c2b1ba20ff45e44553807a0c5c26c834f07ea1212227c229186a087461182f3089d0ff6242809504ee0fd470142f3986a087461181bd181d08a6112821b04423a220e6c1cd044230aa0e6c3a51cd503c620284a080cf025413b8e02803b1fdc033822901e20bcc0e6805502e60af400e41cd80fa021c733401d98f217b46b28c63075a00f403d86230dba18841fe8c43039a13546378dad003a2eba26ac5f70bda17bc1d885670afe277c2a789d8839b00f403d86270d9e19bc1a581d7039a0c5463b8c0d098631621fec5ed1aca31e463183ad007a01ec31186dd0c3e189c367866f0c8e085c63c8c63075a00f460f818d09b206c41a5834d04de09dc00183f517aa011c07d80f681e3019c619821d01e108a603382290106300a19bc4d913a508a60338c6b04520bce62981c50446307a114c7f700ce31e41d48055007a05cc03d86250dbe18e4326867304520874619850f057a39240f28005027108a63fb806718f20ea402a8173007a01ec31286df0c9a307c1148c330a1e0af40c681e48453019c078cc1f042a070462140678fee39b403380f104520bcc03e8087044638f2179c0670fee39b407882290cd60ebc0ba8055007a17b403d86230c4e18ac36e86cf0d42188433c866f0d720ff41118c371ca60bcc00e8e3c85e70cdc2b382f30aa50ff610b80f085e700f42f683fd0a920bca1fec03d0bda1352179c3bb076e11bc1be834906260de2178c549152508a60ba8055057a085c1fe85ed06f60c4c00b821703b635941d7803d0bee17bc03d82290c46189c314862b0c0a1b7436786b70d4219e433786630d72184c17982f1100a36b41078833138615544d782311875270e13784d1036d201617f8c3e8c2717b42f789dd1aca0ebc01e85f7076215fc4ef85490ace30ec26ac9af069a0c4c2378e4d06f108a61d7803d00f618a435b86630c4e1b3c33786230dba19e431085ed1aca31946248229066e3a52114c5ed1cca00760fb8e4f003903c60338e6d0fee08a426a808500fa021c71e821901e113563fb8e6d00ce08a433585ed06f60c4c6b283af02ea015401e807b0c4e1b3c33784d5043239ec30984d9100913563fb866b007a) (q (ReplayFast.packedGroup 6 0xeb41d48e3f071100760b98055007a0adc10d807b0c4e1b3c3378633003a154c3fb82b7000605cc02a803d0012086c03d86270d9e19bc319801d0aa6188c36e86410906121c24283f508da01142cf859300ce0da424b81171ba20a245e287331c5a062208bcbfb18c2045c0c281bd029a05446058d4f1755007624283f5007a007422742b7801217bc10d82b7183e308c30289cd057a36ba15bc17300aa00f4001821b00f618a435b869d001217b42f78371068a359417982b7057a272471989cc856f0ed40b9821b0012166c2c98605069a11f41fa8487042a0ada179c17300aa00f403d86250dbe19cc326863900120bcc6cf82bd031a39041b3813d03be0df402f814d03e601dc5d843718012166c2c985ef09de0e241b884d9138e2ccc15e847f8c0a0ed610a8c3286e3189436f864d0c7205cc00480550bc617b42f78c7916e60bcc15e818d1392273409e813f03be271c3018099012e0b8c29584d71a750d1e3028a7a81e306344e489cd027a04fc0ef85090a22180c04c80971c85000e1a380f1182a000c0048055007a1214241821b07ea121c335862d0b36164c2f6834506da1364277866d16662cbc36e854b0cf20eea078c0f1068f0e7c1d1839d0436367a078c003076217e4242848301e212141fa821b00aa05cc01e807b0c4e1b3c337836d0c4a1b7c339864d0c72188c36e86790906121c2f68c1718ca0ed41be834706ee31721a3c00900aa0d1c722837086db00f400e400380060e841b681c518290e862f683a1073a0daa1b6c1730012015401e821b00f618a435b869d038a0db21c4c5ef18c6319430289cd057a0dc610a8c2a86db307c611860508fa122c5f9434d8c0a11fa1a3c17300aa390461581bd17a6302a001c00900aa00f42cd85930bda0d141cf821b09de000c6298c150cd605d426c807b16662cbc31186270a961b7436786790cde0eec239801c80070e7c02a803d02e6000c03d41e5857a26b2001c03d073e0d1410d86270d9e19bc00e86250dbe19cc31c86230dba19e430f81730b26166c27780090bda0794001837706f60df418983b71be226ba001c3b10bf212741cf83450012015400189af1bfe13641b68c1f17e615246d041e5876217e424e80090bde31e460282f30916372a001c00900aa00f40018007062e0d1c023813b17fa05f4592401d868a0d241a68313062e35846ff8c6c8013002400e8083010a2fe410c8bf6803b0074111801d06e200242f68c4b1aca089470e8646803b0dc400e81e5071239ec6e88dd4877319040c44103812a040a1c4c21903cb07942a38371001217b462586471aca38720f2c0090cd60794113866a83cb0074004848509060e241b8848707ea015402285ed182a312c1dc8bf91aca3744110810702d631345e68c270c8e0d8c04a818d020618c431a86dd0d6e19043278185026a07921c4c0090712089433583a30446191a1c4c371003a12141fa8009071219ac1d18647043239ec6e886670cfa05c40e08bc68cfb0e8c02a803d00f6189c367863303821fda333c0550262304c6e08bcb012a09d4701464786e2007424283f50012015401e862d989637442028bcd18a202540b8810b0c2701ec6e380e08713086c113800910050dc600e848507ea120c0048055007a0dc41c482250cd6088c1d683b917f205ac08b807b0c46189c36e86cf0c3e19bc023800306910e263238009003a015401e83890cd60eb42a9866f0d9e189c03d816b17ee07045f943898c8e0dc41c483a5001204c42fc85f7044e08846278c37189a309c6d68ba9041e05945fc815103ee1e4a1dccc4f092e31421c4c647003a12141fa8055007a0e2403d86270d9e19bc1a48313062e358473b4389801205ac1138bf886e3191c00e8483090e12141fa800900aa00f41cf8371044a19ac1118c370ace0eec33e867f0d9e199c337862d069a01ec09b84d486e30e7c323801d0906121c24283f50012015401e87b90cd60e2409b807b07720dc21c4c593068a166c27783890c251ee611388028c8f085c32343fd89a20ff2323c009003a015401e821b0cd60eb42a9866f0d9e189c03d816b04322fe22a9c3ad068a12141fa803d0aa60c4c18b8d611bfe0d322a9c3ad0aa5184e1d68de307fb0d346a583ba86e30eb41a285ed0c46189c36e86cf0cf219bc1da8349069a0df418983711bfd0ee631386cf0cde188c36e8679007a0c5c6f4834909b20fd460984810ace191a1c4c4d909aa304a0f1c5ef1bc62752004c01d0b3e164c2f685ef05ca0024041808500fa021c5fb8133057a078c10b838917fa2fec5f98dd104360a245e28c0504ee143c49c41e38012020c03e8087173a02145fb8133057a085c0f18dad17fd078e1a2859b0b2617b42f7821b09de2ff46028bf30a1e0cda099c21517e9018e10a8c2e801317dc2f685ef07fa076c15e800906ba3594031813303c6085c61d8507071208941dc805b03ee367c2a8820f1065141e1d182251b3d078e2f6801d1aca120c60b81e3043639e20f1c5ed06ee35941ae81310bf2166c2c985ef1b3e13bc1d1838918be016c1de8e6102ca1f043fd87c28267018c00e800907fa0af41d6839f026608940c5c5ed09060ddc15e81db05ca17dc2f7821b1cfe36b41de820f061e062c4d9882b046226620c5c5f9026205942f78ba70f722fda099c5ed06ee015409885f90bde) (ReplayFast.packedGroup 6 0xffc72540058106021c5ff400382ee05e45ea8da717d900062f68009000202140438003000a3a2c61f8dad1d1e089c6ce821f01323092002c2190007011c09980030cd60024000808500fa021c0028ba91b5a313428785ed14e905d660a866b0b36164c2f684ef189613645974047808e04ce000808501062fdc00080830265018e2cd8593068a1364277847f166500162cd85930bda17bc61f8c4f18e2018c15e89c9139a143c2a78c67138e359410b84ee8007086c0008085001230dc0f082250fe900060018001000a0da46ce822302060704702413f987a0e9c62140058002000c00485ed0bde05d409f8103000a0af44e489cd0aa20c3c602830313390016000813f000a17b470e866b1aca0eb415b413f844a061409f8009000607963fa81e18616062a0c2c225000630dc0ba80010012167c2c981851876025c1d38c431ba20c3c144818b9c5a38da0c2c001000a000c1d283ab187a062c62141758002001400180090b3e164c2f68229075e040c08383ad0752395410e810b056e0c3c7148d651ba20a2462683031c6d042e2f6836a820f167c2c9866b186a08741878c0506060a0471b41039b9e3122078c1d7184100060e9800081cb05cc0b58bf88003000c000822302e900060028003187e002402a803d186e05cc0788c4900f6189431386290c561b7c36786b70d4218e432686730c661a7435c80011876025c072821d1cbe3092072cc37189205cc0048c1301ca310c1a6860507ea11f424383c50ac2155426883588003000c61b817300aa00f4078807b0c4e1b3c33780090206087400041039892154c1b840f1844a000c61b817316d6002402a803d0bc617b42f78c1300f6189431386df0d9e18e43268633020630ec04b822101ca30945f580f11885040e0018c3702e60884000c00118490016004859f0b2617b42f78005073e0e8c1ce83a11b3e141c11381071aca37446268c19020608a2083c3a3073e0e746cf80090bde312c62e822103ca185a081c289179e0af413b8934812f17b46e6400583a6040c0018097000a088c6ce8e7b020e087c61241078bda359461e80090133143c53a40058762000c2fb80970afe040c0048055007a17bc0f08099043a0d9c0b9807b0c4e1b3c31980050ace0d1c4e58107057a042c2424005812e026410e8055007a002408183b1000617dc2bf81e106ce05cc03d86250dbe193431c8131000902660f083b1000617dc04b857f0206002418f818502e605c404c801c830b078409f809700aa00f403d86270d9e18cc0f083b1000617dc2bf8103001206141a381c10fee307a0c2c097030a07821b3c5ed0cd6312c61385671aca0d9a002cc351b6e00121a3c5670c0a2cf218fc59b0b263194277838883c30ec400185f7012e15fc081800900aa00f461b8c3b18920c7c0b9821d00f6304c31386cf0c6603940f08c4281cb121420783f5080a03920f0c009068d025e1138225012d02666e88bcc812f040c1d88097013204fe0e08c1481330264023c2bd008d02661d88103012e088474340978a8e000c0048055007a178c2fb85ed0bde30dc61d8b6b02e635941108c3d044a30945f58c131392273418c807b0a22157c4e386250b0616e436f84f109b618e4354813f0dca026404b86c882070ec400180090b36164c2fb85ed068a0da42bf810304463674277838903c2304c26c8ded165d040e1d880030bee0da42bf8009007a0db410e831f020605cc00e866b090a120c2b3838907ea121c1fe410386d20db410e800900060ec42fb857f063e015401e85ed00f6188c31286dd0dbe19e433983b50cd6309c2b38103076e393c62643b586d20db410e8055007a01ec31286df0c9a18e431186dd0cf2002400183b10bee15fc18f83b5057a00121dacc350ace2cf41dd8605090e120c619436d8762000c2fb83690afe0d140048055007a166c2c984ef06da01ec0b9866b071230da1b6c3450b26166c27783b10bee15fc31386cf0cde0db41fa848506e206141c4c56703c10dc61a285930b3613bc61b8c131892310c30284d916650da6001822503a605d2023c0090bde26b2000c055007a000c03d86270d9e19bc31286df0c72188c36e861f03b600245f5813f011e001c00080950692011c6f58bca86cf31342878b34800b002402a85ef027e272c002822f03bd0c7e2f685ef17d631244e489cd0a96272a179cc4307fe2f2a0f0c5ed167a2cd42a78b30830b07046114175838a304a001c2170005045e28585051a75042e1fa803d1856103c2028bc91862025408580e0820f17b42f78c63186631e46b282bd063e31aa081c3171c8900760b9817518a5000e10c80090bda000c081821b1c3a00745ed41038006002402a803d020e314c5fc816b0436121400e83f500f6312c3138dd10d9e2f343198102820f000c5b68c150012015401e85e30bda17bc0ba821b0cd601ec31286df0c9a19cc00e8c4b1aca313410a8c27031a078200ec66b182a166c2c985ed0bde0d1426c84ef165e271c599854b042a2cc4613823903ba221a001c0030012167c2c985ed02e6007408b84850906086c2438185056e35946e884050512395c71681071c0a09dc4c1855112fd041e022844f18ea18c40838c050dba0ee215bc009026217e43388c5f1b5a059473087d2830b002409885ef075a08546db89ac822f17b410d83af18f2)))) (q (q (ReplayFast.packedGroup 6 0x2e2a003c00116fa022c5c74003985a086c61a83a9182201040008b8317be370c5fa800300f6001603f8db11745000e61a83a91822010431386cf0cde000c6e8848518560fd418b8087069d000e31486b70d3a189436f8639186a0ea46088c271866114472d813b00c6001c72e40018006088c00085ed0bde011400240018006088c00081110012000c10f822701e23674744850f1ce9001600280098432000e00085ed0bde00245f1814b002a038c00080090222000c60a821d184e143c112866a8007000c3fe800980060004004801f043a0894010816f057e369c5ec40218bda359400085ef00fa17b42f78021008a000401e8be11786370c5f88085075a01ec31386cf0cde3584189834907ea0ffc2428bec8043000401e8da717c2370c5f88085075a01ec31186270dba1b3c30f866f1ac20054189832317ca0084737401f8006007c0044045829600541bd401f8002358400a8d95063900260008111003e011c10e83471b4e061400f8047043a0d1c2f7814b013a023c00a80030106369c000811101e2002401e804500c2367c62e8bcf177e30b407f8057012e01ec1d7855118d612141878e29080a0c0c093874c812f00f431386cf0c66025a030c01f008e08741a385ef0296027404780150006020c6d38001022203c4004803d008a0164099806100f619c41d383a906c62f0463c80ff090a10141878c05024e0c0c3a140618002044410e8133007a189c367863300c2143c6158bbb01fe025e07083f506a5018631386cf0c6600f45e08c6501fe03840eb83f518f6138c1ab4047800600146d382bf000600240238e75012d011e00f8003001200140008111008e076c030810307520d8c08340619c3607cc02c85ef029602740478147029a020c6d3803d00f6188c31386dd0d9e188431980990382385c0308ba1040a384204cc03d17962ef404c8c12808f17bc0a5809d011e00546d3831b01bd002600f800300020444023821d068e369c0418185068e17bc0a5809d1b4e0d14338803d0012042c1148c2c821717bc0a5808f1b4e0004088803d00b204cc03d86270d9e18cc24283f5021e0382004c3470bde052c04e808f1b4e0d143388001022200f4085805900f6189c3678633026600242878e691c962f02004c03d17760024619413382662f5a085c03d185a2f3c5df8c6b00ae03fc1ff861281e330f4612850f1891011e00180051b4e0afc00180050b3e164c6d38289068a16740788485008e120a078c01f000600146d380830bde052c047809d068a19c401e810b00f6189c3678633056e007c00180051b4e17bc0a5808f01060d1433881c101e1042e2ce8593068a105c2cd84ef00b231b45e78c6b1bfe0ffc38540f1987a379c5e582f300b2380a00fc225000600146d382bf000600146d380830bde052c04e8221011e00f4078848507ea007c6088bc71772306402b80ff01c218d435b8629027e01ea00fc003003e00142f7814b002a042c0e083551875042e00f81c10215072613b80e6827f167c2c9828900060004088836303c1042e00181c881e3000c00f80050bde052c00a810b1826305c1aa84df01e1042e001801f000a369c04185ef0296023c00a81c1000630f461d8de7179604fc02c8e0306320fd41ad401f844a042c6d382bf0006020c110801f1ced0afe0bb816f1789020e041808517ed007e18b83a500b217bc0a5809d011e369c01e807b0c4a189c36f86cf0c2218cc744801f056f2f1c5dc8e011c95007e2f7814b013a023c01e818d0016007c0e08bbc82170894001800580020c72001c001022217b42f7821b00062f8c335814b002a001428780e386f63132002c003042a309a001c217000217b42f780050006359403ec37b17ce00540a54003800a086c0008111007a167c2c985ef057e369c0a58289002a023c04e8215000612141fa80df0216143c60c8c5d179e2efc0c6827701fe01f4071410b9b4e30b45e481770635037e01e8bd7186a308c632817704ee063415b807d8c6a1adc32481b109a20d52001c2150bde052c04e808f1b4e0004088803d000601f418d8e09021630645e78bbf031a181413b80ff127a037c0ee8635104e1adc11c8649132a15240d8431b8bde052c04e808f1b4e0004088803d00b20ea42878c1117762f2407f827701be18d435b862900f6020c5fa407d8002000c2f7814b013a023c6d3803d186a31e415b8057075e18d435b862906ce01ea002c21b000200f42f68005090a0fd403e835d06ee0dec1be801506260c8c6ca8be517e237ec01083ad069e0c6c336407d800a121424183450436167c2c9859d057e369c1448047882a10dc08785ef0e621d841768738800b164c10d859b068a13bc000803d0bda000c023835d06f600541898d9517e22fb46fd83ad0c0a0d2c386866f0d9e189c03d807d000a36b45cd40478b26086c2cd834509de0004088859f0b3a19c41a68da70512105c10a804700ae0da42878dff18d62f3c302831e86d317bc0a5808f1b4e00040018bd71cd2308c13b8e0306cf020c602434d842a0d1e0008e46863f0ffc58c40478b26166c1a284ef1866021c02342bf800204445f88bdd057e385215bc03d17ae2f0404c8c2284532f3c5df8057003e03fc4bc418582ee2f5c5e781338a1e2f2204cc2771811021e61a84d91821011e61a8c111792181413b898c8013) (q (ReplayFast.packedGroup 6 0x42f78b83170a2df415e805c8013085c001c003001238ba00dc02d009500260048c15000606fc61b400b88a634ea004c003061e006c0b98055000200245c68c19187a31b45fe8041060602240058c6b003e016c24180450c8a1adc3148e0b00f5007e61e8bfd011201542fc85ed175a05940a887cf0f96120c2a884871225002e0008b8d17fa31b40b980550bde0ebc302807b144a269c31181350dba1f3c32081671bae060a004c003061e006c010803d003e018417f8c0516ca2fcc2cf85930bc617bc0048dd105122f140c58e2304ee114c2858505125a002c4a64009980a2d945f9859b0b26178c2f685ef09de2fec26c8a1f134228d40048a2e80c305cc02a8001060602240308c231702381424180450c8a1adc314807b007e37746e88bc680c30224181817300aa010403083a900f6188c36e864100c60114241406382e601540448041075201ec31386cf0cde000424283f500ce2de46e88dd9171501860208089060605cc02a8001172a120c24283f5008a190c32286cf0d6e18cc314807b074a064404a81c8808b121c0138dd70311007e236817300aa17e40b28483090a121c1fa801f17e630147148b9d0082020403d80670c4e2f143678dd10cde37645fd401f82e601541818089008a2e840a886ff003d01160b980550082007c0a88bb10752019c03d8b990c4e37cc367831709b219bc1a7401f8bda007a01ec003061e006c01e8db100022e545be8d4717260c0c3028a24807b0c3c2fc8165008a00f460140458bc617b42f78303008a00f45b88baf008f05443e487b70f9e00243e5404598f22ec422881510f9100860008b8518262fdc0818c49007a310c6d8804102e601545d3807f00f6189c367866f090a0fd40338bcb1ba2376a00dc2210006167c2c985ef003630f461682bd05020c2c73e82ff125900766168c3d0bee17bc739401b800605cc02a80010bda17bc187801b170230446098bf3057a0c0c0448703134626741b1845100f6307c31184830dba121c32081870312053c0a880fb17722e84017804a8037000c187801b008200742418485090e008402282bd008e36c400085ef16fa01761818998808f000c00d8041003a0c3c02282bd17ee0c042f78998808b120c243830f0bde30945fa8303011207944cc817300aa167c2c98135030e191435b862900f60d8c0e68e211ba20a22010c3f5008205cc02a85f90bee17b42f7820f02ca011415e818d008e008402e8b9d03ee020441781df06c607e202ec05d057a00842fc81650bda17bc18180891c76268c3db81f703ea0d8c5cb802b00ce36cc5cc405d800217bc5be8e7116e9011e15e85ef17ee2e9c0a883010f6d01160b980550bda30945d18bf502a20204181801f830e1f2c3e4864506c622e200ec04100060c3c0b980550bda17bc00e801f057a011c0f2845118060c0c04489a306c601ec31486b70cc60112023c03d1885007e02d83b11cc6079200ec5f90bee17bc1078165003a0af400f802108a2300c7388bae804317bc4ce882d060607dc5ce401f8bde2fdc5d38c4302a211443de401d984a2e8c5fa8c3302a20c0c22887c88037007c60882bd0006304c00e85f90bde0c3c00d8bf3004e0c0c4ce84510042307a022c2711c6900f622881e4803f000c00e85f9061e006c013801f0043120c24284a1086e012a00fc04102e6015400f82bd031a008431286df0c7219340ef81f31bca36d40a6813d0272025472c4021804230fc5ff8c6f0112384a010c39d00f602340458bf6803f17e424e8c2517ea30cc617830308a2122c50e401b80060c3c2fc859f0b2617dc1cb8165003e120c24284a108120a2400d401f8bee083c2fc85ef093a007c15e802108a21ef44dc89c5133a20b402f817f1739007e2fc849d184a2e8c5fa8c33185e0dfc181848b13f100760b9805500022e045c78b83170a0104046839d00f618a435b8663057a05cc00085f916fa00741818483090a38d4250827708122de200dc5f90bee17bc1cb8165007a0af400d804504ee306c5f9801f174101162f78bc517a2007c5cc403d985e2fd46088ba317920dfc0a882770f6100862f78baf180631bc00fc15106fe1eea00ec5f9093a00042f78d4717262e3c5be848b1389006e2f685ef127224d41b0893080070854001400b85760ad43008d3a800b368c03240038b36164c2f685ef0006086c723817302e200746268c15184e19ac5e68dd10a1e13bc625817509b204dc4e940039b86167c2c980030512086c72380050016313460a866b179a143c13a8001170e17b42f7893912fe04d43d981670099002e2cf8593051217b42f782bd001630645e78c6d0082063404a8277127a24e4302854f18d606c4242864b07ea1a8431b80e68017167c2c98289001609c400f400b857a17b42f78701126a24e41b184510266143c1b28095184631e40c6848507ea019c07386350c661adc36786150c9e18ec00581df0272006c02e81f3029a01c45d8401f84e62f1a002c21b1c8e167c2c98003051200045c18c27185a30445e48c3504ee0ea400f8345004212141fa8067000a2fd2010cc331ca218144c1401f986a2da42cd85930bc617b42f78c2b09de021c49b897d131a2624004c2bb056a114c30081168007000c10d8e471b3600042cd85930bda17bc5c08b87171a2e5415e850f1392351c6e884ef066e) (ReplayFast.packedGroup 6 0xb046d482708ceb11c42938609063d19ce2d885d68ce30b8c33845098992131c01c850883d712a40f581068ce314c402f8385826e05241c2466f8b9e104218fc471056d0a2618f82888cdb152425282c08cd71514037820e8cd300cc03c4667887e1772332c68b0801091e2e084a51a7508a62d5824705da08a2331c5c1035e04ca1a2c3b306891976309848e89c710d427146599a5a077a32bc5570af9195622f842f08b9194e66381511955193e1e582728c9b062c344464b8a02177a324c3e30585191e6fb81de845317ac16a82288c7304dc30d856e8c6f18e431b8ccb02a632ea31cc63919c9191623881f68c8708ac2b7463f8c3604da1ffc3ff0dcd18ee28281e08c7333140aa8cb48c6f053c0a88cae8c6b00cc03a46338bca14ac2a781390de618b2114c52b03ba08a2318c0571c4d025619283cf068500fe04a803e82870b1c0a1462d8b72077a315c62b194a071467f462b83aa06fc0e98ca28c531bbc36846278ada189630d86d88c4738ac0fb4613831204ea01fc03f0c25188601c80188c3f12c430bc5cd0b4d185626685410a8601e2308c40506b11836161860b85ca076c0734609830e1be434b81730a960b042c482708413082403a460785ea094407344d588d213522f1c6f3094a38e2182c3050bc5180e69682708c030f2420d82728aef0f242bb45f58792106c2398d8304e5178e20d847302161766247859183121be22bbc41b021609cc34286f48aab117c2fe455388be0faa1efc5c907bd154604e81428a47152c0ef4521813a051228fc6fb0215146e18585db05ca16bc0ef432986520d5228cc5430bf9145e18882190619145629d85828a2704dc30d85708a2300cc1c5850986460d0a283c5a3099914160c2813a89c7171c2ee42bf88f20afa164c5270591135e0d2826a89ab01bc0b444b78b9e105a24bc24908b1122e2e7828283fb34d40fe447f826e05cc162447d8b4213242638039064a0d0a22ec3cf07d9116e19e84cc88b3173c076828288af17bc2fe42c98a960b2222ac4a901f5114e351848c889f173c07684330825103e2568018857711c415d440987961a541ffc68504e50ff61d9852d07050e06256838087c704fc37043e18a7617f211ec23d06210f7e28085da87bb26442eb43b98496039a0fac24503e90ede02c805307660e0a1dac3cb03f10ebe00681aa826713740b38132875700cc03943a186ee0dec1918d5086070c0c713801f05dd0e760518142871315141cc4381895600621a5c535069500f625b803c86ff119c2fe432d865a0cac2d34371864e0d0a1b6c3cf07d50dae124826686d311a402243678a6e03fa1b2c4a9098d0d6e0af85fc86af14f46a1434d80720d0a114c34d04510d3e2bb85fc869b1964370434b895203fa1a4c38d00e90c9e19383250b4d0d1e6fb8270868b04ec19bc18909190c7e0bb813a850f03cc2e7828084ff09fc2cc8286863b193c70c82ee800b014c002431b8bca37e218cc0371aa90c4e11584d485f717bc6b342f38bca3662166c5e51b110b2e2f3851a8593179c28b42c58bce1462161c5e70a290b062f38512857f17a422e42bb8bd2116215bc5e908a90ad6021834885130ecc1c042638b5a098a13bc5ab07c509d62d583e084e716ac1ef42718bca181a114c5eb058107e62f4845a83ef17a422b41f58bd60b120f2c5eb058507862d583dc83bf179430441d78bca18320e6c6d70d95072636b86aa83831b5c34641398dca04e20d8c6e50ca50646334865c831719a432b41898d4e1a920c3c6a70d310616353868682ef1a9c33b41758d4e18fa0b9c6c30d69059e36186ac82931b0c33a41178de2045a09fc6f10d5d04f637685f482771bac2fa41398dc617d209bc6e90be904ce3668590822f1b1c2c8411188ce35fa087c5e91769042e2f2860a820f17b429041038bde0b2a07fc5ed0a4503ee2f6851e81e317bc16640e78bde0b22004c35d001100060008e0681c717142ec40e180022e5206fc001172502660008b90812f00045c7408f80022e32043c001171502160008b88810700045c2407d80022e0a03dc0011701019e0008b7e80cb00045be406380022de2030c00116ed01760008b74809700045c340458a8217f201ec4b50031009e361865480431514106401f8d42199200ec47310f9002610c80038002167c2c985f70bde000c0988da700120c2c14182fb003a2e346268c3d179e38c417f892d0042087461681dd003e36c410740218012007461e81bf1831007e2f78819102e0ba4413401d8006002400f801d0005007e0008b871b4e00045c28b9f16f22df40bb83031c1e2ddc04880fd0002369c5bc803f00b2051c0a681830c86191436786b70c6618a4070807b07ea0e9c2428b928013085c0018da70b3e164c1448009003b013401485f90bde0522004c13105f600045c6821b172a143c10a8b8280070024001821d044a391a004c003043a00042fb85ed001200745c38c4d186e309c112866b0a1e0134014802b004e059c10681f5172e1e5a00ec009061e000c10e8001003e2e345fe8db10039007e0018009061e007c01e80210089011e07480aa808b0c3c10e8c25186a2fd41818db117ea2da42fc85e30bda17bc0b280471745008615e8021009900f61128002804317e42fb85ed0bde00a40138167005a2e5c1cc87bd0f7e0d843dd401f843a))) (q (ReplayFast.packedGroup 6 0xcc619884c697af2d7429788a4978b09442e48bc495e32b845ea8af08d9f17bc00c82570d9d2dde2e68b76808b17bc0224ac997ae2b2429888a097b70bd41864bd9867a0de619183788c071b842dc854d08e6180a5ebc52d0a5e219a5eac471120116161e785848d0f15043434ba3974628825e9c5b307b92f4616c82df1081261606283f28ef32614147877894d310845344bbd8bde2ef25e7c2df107916162188584979b085c2be4bc985be1e625e3c471173d2f165b880e6978711c41664bc185b20b7c42244b38b9a12cc2d34b1588f211c458a4bbf82b20fc25dec2510cf90f762d483dc97770b9407849c98a7a27225dcc53b094e13ec2634bb58a76115a5d8c5cb0b4d1ace35981c909b9194629d8650975f17bc12885c90b4d2eb611d830a92e325dc4b9896f12e211c45d34bab8a562e9a5d4c529174f2d946d48b9e97470a2c4bf479d88c61e72587c3c916151e760a282ce8f172c3c3c582db0f392e2616c82e105be1e42563c96d0ff62b1a5b7c5b1106611c4213882f030e1a4c27886f90d460b2e1388b6f091909061e585e70b5612942a785b916ca0b2c35986f3039a09040ef42cb894a0f2c2f385ab0d261ac471c83b517120b2a5d0c6f9173f153c2dc8270973b23ac4d48a9897370f2c31d4b99852220825cac25d1a7525e62d5883312f234f25c8c5ab106611c40c386f9172204ea5c9c29d14450906172824101cd2e4617e8d90971f0ef41bb4b8983b62e225c6c13101e12e2e2808d5c971304c412082ce8b0f10642c34b8784a2181c17a85c9043a0a025c2c47304e1103e26784c9067e103a5c1c29112e12e062d182fa96ff09445bec5cd05092de621c85c70bbd192e2e3864a8c7716ac31d4b778c0e0bd45b8471985461c625bac23b06212dce1de857a93af275c46b4b71843a1c325b7c3b10a8e15ea5b4c5e710ba21cc2948b6896db0a444b1481f8522207a5b5c5990bb51a26197868896d304dc0b98b6496cf0a4440e4651802e00443284b65894a153c1604b638a5614a44064b0f85c60b744044ad585b20b7c41c4a878486098a4efc25105ea040a0fec05f03f9194619883230ca12766018807293af153c46744b7896e19bc076844a927b129c27d84c889ff13fc49e49d5883a29a2282c50504ed274e239865c917b0a4c45e49d192de0bac57249cb844e15fa4e4c46508ad271e05e8018938b11e415b49c39386230416888c493870b64169899888a71a4c22949bb853a28f24dcc2a705421d324d7c2a114491f06493892b12391cce2de82eb03bd1a1e23484568b0f172c20845858b8e104223fc5e7094a16e43e041f988fe16142c382c50d0e07e223fc6e108fe1a4439949ad8b2617f247ec8fb11fa23fa4bcc3cb084e20cc4bc869493530a844fa467f89e619fa4d1c0a3028926462528d7092f31a1412f827291fb23f4482492b922a19d4495494989fa35d2480c5b90a9a09c247ec9010cea23f249ac93515f124f62e284e4926f28dc2a68a2e926b15345784931853a0a344a445658ad2159466b492d8a96153c54449138a96153c5a1490b8a96153c57948bf88e211cc56a48b98f36297c2108a5490670f2c18f482f87960c7c2138d730ce520b600c8259104f0f5c2d34819853222da402c479161d200e2cc8102811b023474047fd842a0c2a0fac2d303e91fee12182468f831f0416547f78a922bda165c4a50a9e0b2a3fac6730bae16d448746df8dbe2a3a3e9c9250216242a3e5c33f0f93069c26643e38bca0f8a3e0c1cd0d651efe2d485ab12051ef62a6862c86130804184447f8bce11fa3ddc4190bbd1ee62f281390da619ca3d8c42715210f8e164852707c51ce639c88bf05ae1e723cdc427083629b23cbc2d305c20b643db473985ba0b443cd47078bca179c492415785ae055a33ac54b0ce918262938608857f0f3415f43b78a5a0eda189c547062505c6234817083d714e40f5466d8a4e19b2166c2eb0599015602a85ed00b22fa46b28be700ae2f7c10e8bdd04422fc42cd85930e0d115629a84548e6716340fc470789b213bc383470d84a20a02385c57104560c42362c5bb04e105de0bb86c48e070fac2cb85de8e03064c0db46ff895214d426446f18b4a0a12377c24b02051bb601a80d88dd721d42978af88dd30b8417188148d4f1a9c6458101190d1b9622f83ec8dc716fc2da85bb16b10bc636f82f115191b7e2a6854b150d1b7627c84f515151b5e36b88c5054e1cea36bc2a1055a1c82367c5a7064e1b3625980188d9716c469782708d930c841a945378e6e1cbc1488788896b14dc25a836f01f514fe231853e8d8f00cc038461385b2090c69d41e187960782249c613092519460d584cc8c632ecc32886308d870f642d346b98b420fc2312c6250ad514fe29f85fc8013002404746b7894e132235ac5a10b2a1052276c503094e1332274c4ed0b2a13a2357c5b104e105c62a2806f073500fe0b8803e8d5b1ab46428c7d02a2320a356c6ad1902054c64646ad82aa053c63f46ab8a76131a086c10d19111a9e08a8113021232fa19bcd7b066e1be2352c5c90bb51a862a181a50a0f141c133469d8a86133a34cc4a709d51a5e1c5868d86460dca345c16f060236e2344c3310b4d147628e833106e91a1e0b986968cff16cc2eb467d879e19e62e785a68cef118c24e46758a4e11c433a858d0b16) (q (ReplayFast.packedGroup 6 0x19b42898b1909e235d2162cb6114822c8c1d98d7d092606043c442a195a62f9c555425f8bd21b84348846708de349c087865d06c204c45008163030203143b241f996be2d745668be707662c7c237848c80ff2f94549807f067a07e45d483bf05420b7c454888f10da0ecc1b08d1b07d2097c66842a194f616b42f3833d066a26a415083b705130d841448a9683f3108421687611afa29ba03fca93070a2ea4343807f05be22a4447886d07660d840a488831afa0a9c38f414988de114c693407f870a179c2d686e70daa01fc59e867f166626bc5bb82c480ff179c03f82a1076e0d840fc85ad026e05242e9825b08ce0c7c1d9838300b605a406282a70a6d0ede5558d7d054e1d92150c5e70b5a1b84348846f021e0f346a081310522277c4b6407f88ce01fc1f883c7079e0edc1508a1a876f16b423782a11a8228021c2c4670832108421683eb07e60f3c062877086070b6416f884680ff03144dc40458e060112029cac90a5214ac2938868808b011425f85ad054a014c5d4807f06c617943708d2d070a11cc2dd830304e10e16531858514f10d7e1d98a7683af2fa4367407f867a16b403f82df10ae19d41b0884880ff11c42f281370dc20aec0b98d2d0d220d840eb833d149d014e1528045097e2f945d48a75067a0efc19a85e50b5a119c0a684710efe1b8409d869103120edc23a838509223474246805300b601fc1af816502d204c406281f70b160c6c08c86fd0d1511d61d98a8e876f0cf45264233948e08cc1b1c2df109d08ce2f285ad0dc234b411986af0607152c53b423388e6217c239847708ea17942d686e11a5a04dc30d81490b620a4415383630a960ecc1db856f03be213c382849304660c0a1b1c7751afa2c220c1c6250ce5016623885b10bca16b40a682bb0dc204ec18d805906c20d8c69681890f061abc246848f054e152c04587090d1505be0a6875b14ea0a842d885e50b5a11c442a82df02760c6c32e818905220a9c0b7848d01160bbc0c1865f0c81217e21687551afa298a316c4a50a9e18343164783884210b45228d7d0e9d1d6e2168a691afa1d6a022c70300891c7638e8b350a56222a38ec5270a5e2222381c4670a4a115a28dc51b0a5214ac435451b914614c45654045854a12fc23385ef008a146c16c82df111220ec4468b870bfa2f9c1f088210a8221f444585bd10c211cc2a5827107661be46b6818909e2123420c87028a37011415285e5097e16b42338ba90d0e1c743c1854b027a062e23985bb068d04f623385ad0f06152c2f2813d17ce2a9c43e83b3026e1b8430d8d2d0ad615bc278822b0462146c508413d8b5a119c4468ab5161604dc09e83b3079e186c0c5856f07e215ac11880ad019e13c4511887f09962dc40ce8a8713011e0e2f28b3715622f9c370813b07662c1c696818908e624042468b2f08321e0627e8d568e3b17942d68467166a2cec5f386e1161234b42398b9f12922cc2022c2a50bca12fc5f285ad08ce11c45d4858905b20b7c3bf804510ae152c33a836110d620dc5f38b8710be20742dd83cd048609c437986f51c72070425280dd10ca1c742e28666808b119c022477f85be17bc45088a30bfa150443383b31292157c44d854d077e34922c4cba908e217942d681370dc204ec0b98d2d0d2206245fd877f05762e7c1b0878103af152c13881d70b12162c17282c303ee076c5c64781959e2524562477f8bca16b409d81890dc21a4469686e7038211c4233878112022b0c1d98491091a106408c83eb07e6165c06287830efe2c6e27e85de95872b2c4a48ac28f0311c42338b5b17ce2c6c1e6810f021604c41728bc50206263c2d280dd07d610fc3c04bfb88ce15046b783990762123420c83eb07e616940ac82fa97f315346b64beb911214c455849fd908214c44fe4bbf88e628425a7c53b08ce17bc6b78399069e131c2d085a3177e0bea25fc4bf1696226429582df0bce2cb42d684670bde0a945a883e1169e1a1c560813706c205cc3368949168912fe25f8a70938f1bec0ef46438c860c3a44ac28b12f521fe23385a1095a12ac4e383f0897f12fc362c2df10a112fe43f833d14fe0a945d48beb0bca16b423384bf0a9604dc37081731a5a1a445f98abf0d8a16161a0833b08ce17bc1e785850862117405e88950b8e2fd600c82570b4d22562538354897f0cf45f585e50b5a17bc55e8b4d06c217f409b84bf02e62d946ba8b4290ff29fc1528ba908ce1a1c4e282df112a225c4318be706c221fa4e2cbeb0bca16b423389c50a9604dc37081731a5a1a445f98abf17ce1b1655484790d892fce2a583611a722f8c16081db05ca163407881311a612c4e4fc873312c927162f28abd169a0d845f386e116261a444e24bf19702131a0bbc1770ad507e64ef86070262076c0fc4bed8bca0d841f181370dc2076c0b98d2d01ce0b945f14beb8a4e14ac44a4be984b2169a5f3c3cf08620faa279c54d09e615aa5ddc1b3176b0d4c2754ba988ce2ed23c3c4710cea21a45d4889c863f26545b08b21053635f43c342c58522260a15dc5e70dc21a4409b817308e20aec18f81310b1a162c162831b03b62eea5f2c4670bde17f42a0837690ff21fc15bc3cd08f2182415b49c5879a27124c2c43f13092f8e2a582c10b12077a5b8c2f50c0e173c5b84bdf8bca17a459c4b9b8bd22e6a5eec2310add) (ReplayFast.packedGroup 6 0x2b8a25fc609097e0b7c40f8878897f16b430b8afb097e2a8a30bc5ad16da0a444ba831f12ed182630485310a5221d2304caa10a56217229bcb8315d9101602285370d0e162420288e088630d8441944058f7e18245ed843108091826158870704a204ec0c388df051e1822158cb6305622042304c3ed076a23e41b089248b13011446d45378d0e0a945ed80450a6e146c2d6825117822a0c17d81d70276061c0988a790b0b0fb41da8ad306c22d7a29bc51b0b5a2b8c5768afb10f22a8c16f84bf86c20aec58144bb90da223c249c3cb1a61003e0078017068512462f485e7164d11de25386168853179c5ef440797d614a4295886087db0f2c32243e987d214a4295886287d32aec298889284b312b4255825887332e042a084c709920ce46b4825887070ce426642c59782235416d881484bf097c3af42b7884e10ac3ab429f8dd6149c2958876827b0a6415588ae80d711a42a0801100d60cfc09e425f88522a0a0b9caf915e22bf20b7c6d7022323a43af829f13e50406146816e81eb22e452c8a83083a2992067c35309d101160b980cf02220cec1a08045079e171c12f8258808b033c19e85ef08ce04441f083bf06820cec0228481056e239c0a48453058a0e6469083e507d2335412c8013095a097c5d785c501ea157c66f81011a4a36fc47242c588ce031421f83ed0b2e199a088c173008a033c19e8ba9070604446be84670bde17f425d8bbd0589044615b84070221114e1d988d8886323a4475880b11ca231446f85a90a620b6c18f440791d2108446e4405901a0b6c463438590160b6c46240cf819e05ce12580d104d1033e067868702e6119c5f385ef07c2011415b838507331c8421188dc8293052448b846f121d0e1606786870bde119c1f0804517ce0adc088c8e50222239a0a4c47308e2241a088c8d911ba052446f40cf808a119c08883cf1afa0fc40688ba90d0e0e0c06782c591ca238416288eb11b20a8446f42c5858a1cb2067c0cf1779082645e88d4819f119c1e783f1019e21fa088c467022203141c28208858b0a6c45d420982220314233820905890ade488890911e2246448f891b06c20ada1c2c5a505890c7e1b082ba84130824147c13105f5082608883c7008a2ea406880c50d0e0824203831f051e0e143fa84f9055e1cb21c2c2090df6101218fc42d08421c92147c0450d0e04440688ba9078e082438384070b52014c14786d3018a168405e831f0fea132c1cc80f3176e2dfc27c829911750826488890911e2246448f891b04120d8423c8608841324444788d311231044623383f30892119c1f885a50b420f1c1f984190d0e2ea402281110262115c1c28d7702d2238421884cb006208241884431880e13c43fa840505ca1ff407344058da234b436986930fa61014483810b122d10160878d3111dd0e162338ba90d0e0fc4088813107e6106402283851af21014203c9271246245447b83611255101638383c700a616a414786d30fea0ede27c88e6873313e427b8920870b35e447043839246245447b83610f810c7e38384f10b520a3c36986730556235a162c44907d50ac629888f2851f1a4c09c828f05b623444638d3111990a3e408880d1a62203a144c42d08421d4a12cc2330032050417d42578eae1094532423384ae096400c419b895a066a0a4c3b30291075e2f485e7166d05261b0814882df0a744a5413d86f60e6206ec2d9179d01fe2f3897b12ca1b843488d3080b3152c357404597ca011406e805903f204f40b7807f153105be0228059027a12046be877d054e2d4209ec48108ce0a245f3405997ca011406e8481027a0a24147816f1752014c02c8a5114f216b41b082bb0cea0b7c453405986820cec1e785ef056208cc02c82df10920d843c384a70b96075a0b7c2b11752014c0b78a90851f011409e8289054a2a0a144c341067612041e784671abe10c41f680bd0032097e2f78257095a169a09ecbe5008a037424083cf07ea119c1588be707d61014203825f05122ea4029828f0466223459d82df02790a3e029828f0b120b7c43588a705430d8433a428f88ce0fc406780bd0bde016416f884906c21e1c253833317e90a2612f8467008a12045f38be501ba29c45d482a5138a0b7c44b425f808a12042338be717ca03741588a7f1752014c0b78b3711460b7c2c440dd867a35bc5a783c4808b2f9402280dd038207e419e8b4e83f307e4294852b10d907e64528531159907065eb852b0a4e22a206ec045097e01fc06e8a7b0b5a2a4c0fc85e9067a0cd423385ef15320f840e0846f079a350452941f985be216a0e0c289067a161455540dd80fe119c2f7868701ba2adc59f8be707c22c3459e83b302e61ddc2118b390bce16b444782df092606045128b87051e260a0b9c467130903762d6846701ba10641f583f3079e03140b981c105be220c211871e838310641f583cf078e29bc23784231a821d920b9cb1f08461e1206ec4671752037416f88a5115622a44368be707660d840a4888281bb2ea42f485ad08ce04dc09d8173031207e412f80dd05420d840e08be7164219b44a48b1883832d84591866d1afa2d643c48b77051e265a06ec5e90dc21a4437381c108ce11bc69383cd021e0d8409889df02c625b406280dd0ec9097e2f485ad026e05cc233825f05420d841628be71436220c59082310766))))) (q (q (q (ReplayFast.packedGroup 6 0xfb45cf890b12e61ccc504429f83820374078807f0016011412882fb0262191412c833500d615042148045053e0f8c2698ae487c729841f18b9a84b301ac2a08259098d0f8e2e487ba853f150412882fb026201ac21485ad008a0a7c370813f07c6134e12c85c9098e2ebc19a83c70f7618ea1f1c86f08622b7a14fc4710276061c12c81f7078e2eba0e0c0f1001635d42f7800b07c211a406e80f100fe01141ef81c1085216b40fc84070c121894294852b08e20f2c12185bd106e21942f182cc838310a42d6813902761b8427f86f3030e04fc09881c1053e28941458982853f16b4214813b030e0a7c1e58493158d0a7e4bb828b141d07062d681c10b5a0a7c1458b6b0b110a7e410897d16d610c2120c86f15be28144e8863283830aec1f6847106c227dc166896281bb03c403f800b01ba05ce6ba800a81bb142c02284290b5a19fc06e805302721af43798173038228ec4528b5d159a2d5459c899304620ecc2e083cb0ae215bc2698612838309040e0828b1441070623883e281bb01141cc813101ba0a7c0e0871d08e20fb471583e28cff142c02285ad0cfe014c32e813101b919fe128854105f604c403585c9008a037414f81c10e3a0fb434a82590d0a131c19a87bb03c10376214813902761bcc0c380dd02e5197e1f68a928a1701142f783e108d20f7c28589fd05161892285c42909fe04c454985ad0276061c09c86f30a160fb45d1450b95c2282c5e1897481e303c4160c2df05b220d2078c00b0a021a1c02980f10bce13f4278807f0b5a04e435e82c10cbe24c44fa850b10b5197e2f385ad00a604e435e89310a9615ac1d989e30a16212225dcaa515ca2bdc580845186c219b2160c0450d0e03c400584fd0a0213c403f85ad04a20b04098865c8583179c029813b030e04e435e84510582197c33f850b097519fe50084931449197e568849316790b06160887a88a3179c09d81870cbe1144305465f85822da442e836110dd191614f81c10e3a149c29583ed08e222740c38ba08c170fb4427450b84620bc42b644518bce1b8409f813b030e04e435e843107da2cc42c4854b0bfd0b062f381390d7a0b0457b8a0f160215242ff42c18bce1b8409f81390d7a10c44858af30bfe2822078c00b0a021a1c02984fd00fe16b4022842902721bcc0b980f10262197454986f30582090417589ee87c70f8c2de82cd126e09c21f1c98f12022622160c6f3152609042de86df03bd09064bf898f17aa2622078c4290276061c06eca9307da29d203fc00b01ba2e1c03f828d130d01fe00582c101ba13fc34383e9170e0114305864500fe0b7c43188711046090c44285ad06c209046ba889080ff002c16080dd0d0e13fc30586450bca0fa45c385ad027204ec37086f3030e04fc285854b00fe2fcc2f285ad02721bcc4bd85bd03be176c172880280ff011400582c101ba1a1c27f860b0c8a142c2a585e50b5a0fa409c86f3170e2a744b285bd0c82077c17280f1155a076c03f845107c5142e2f285ad00161a1c1f486e1027e0b0427f860b0c8a35d428546458bca0fa42d68893168e0b7c09c86f30bb616642e2810316820b943de460b8d8a002c27e84f10bca0b0427f868707d216b409c86e10d7a04fc53f89130a1615b411788508a170fa428540dd950a1a1c1f480dd058216b400585e514fe04e409d86e10de6061c09f83e90c8a152c32e8b1317e6182a32ec25105f5191627f8a808bff08b42b6450b96522af45a1836116c913fe280849196d60bea1dac54d0ad90e662a08bf1067e0e62160c5ad001601140988491076a2e1c34383e90bfe0b0427f82df10c62264442882306c2090c1208949112113fe09885ad027204ec37981870a1601fc4bd85bd09fe2ca42a589c689ff271c280853b0a8e08ec2be407f8b5a04ec0c386e70d0a0f2c698807f03ee090c23c824715522ae42e38d8b09fa1eec27f42c18b5a21c416f813902761b843798187027e0b022ffc4910b5a2ba4593889316960f2c16f813b030e07dc23c8b111b161de21dac491026216b4005804501ba1a1c1f4813902761b843798187027e29fc160850b076a29c42e482510b5a0f2c698886308620fec55c450b9582124c59643b581ba0ed444a8a1c876b16b409d818702721bcc1e583b51a6207dc03f89f9162617fc28544ff879634c413980af0ec50b0656e8a9d15de34c41b08bf30b1a0f345b28aeb05822b5c573853b0a8e129c27f8bb9127a0d441a6460b943a1ccc4bd450b8a16184a164c6bd0d761ac469682c90c162f8a320c54b0b7a09c230bc46d00b1183636c816709b9162641d8431143d16164308431155d11fe25384ca84830f2c12081db08fd14de29d893c886318cc2a784a50c19101629d84ce8017002c474800b0d0e101421885370b0a0a6445a45858b0a23ac47283610cea239c29d8b6e8b0b0a6445945378016162225fc039035510c645b82991239002e2028687008a12fc29b800b05be216416f842917320b7c218885b05be17cc4bc836110a910c616f8b66801710a430b851b00160a344c0400b8b5a1b84696813b030e16140058a9908622a42005c5ad15962b4c4b582bb0b7a11c4121800b0a1609c230bc6170522189631285310a522092312c9690a56207230bc42905222554148894f12c2256c1b089788a6f2a0c1488956897f14dc25f896f0522) (q (ReplayFast.packedGroup 6 0xf546a24045855e1cf2005c05314ea04c4029806b00162a4c0228a7f01c6296a098c05300d62a42029c06b0016092c029814102620abc7128776826304c45384173845e15b2098c00b008a1a1c52b8427109e14ac12585ef148e04c453b835f0a9613e40c1414180a601ac53c40f187aa169a029c05300d6002c54c824b055e38943b0405380d6014c0788687001605041f4824b0bde2924428836102e604c454041738a9608bc27c82c90ad9050602280e317b604fe14c895081e31a1c035800b01e22a0a098c53b0bfa04c417d40f1849617bc17d80f10a7617f4098c15b04d103c652882a11529014e343805281c711c41e5824b084e02bc34a86f507da364409882e50ddd02be34280ae80a701ac005824b01ba10a402285ef00a60fa40718aed10e22ba45778add140e2a742d482db06c22fb43708aeb0d2204fc21882fb15ce04c40a084fb02e60afc56b40e380a601ac005824b01e2038c53f40f1943a2cac1568e250ee5038e029806b0016092c21485ab07d227ac524885105b61b8417d86910262124a029c04500d6014c0c3407f95ea13ec57f405380a613c4035800b049616ac03f87b101e22cdc2038a211672038c44440f195261ec40f086d30ce62a4203fc06b001601fc07840e385b61ee203fc05300d6002c214807f03f2092c214828f01c50786349828f07d901fe278807f14a2278c42485b1084e14ac16d83dc80ff11c427883610a5201fc4178ba709f62a2a029c04500d6014c0c3c60914c2295c0c38a5a83830c0418d418793ca290c4258a5f06c20b6c2d482ba80a701ac005824b05f604c421480530f6229d41e581c10d021a441f681868383092c057c0af04e5014e035800b00a603c653c89e9052a25541568d8f0ea9014e022806b0016092c06e82fb0282014c09884290bde03c40c3c1f901c503c629d842908e20fb40c386f9173e11f40788a511496278c14a8477129d03c623883610a5203c425381730a121e6c24084431a3d03c65458b9113d9014e12582fb026210a40788a7500a6038c3d8847107da1a4c351848d08ea2932078c24b05f604c421480f114f610a412582fb026203c402985ab038105ce25385cb0b4e0f540b941c1948e213c4f48a7706be0b6c0e040f180a60784071c5ab01e2038c52941e180a616ac1f68187027601fc1b089e305b6212203fc675152a2e444f8406b80d601fc280868703c208c4470423391da23ec47f836111f908c647288df11d6236415088e683c317bc125826704d20bec260815b0bf907062a582310c7105ce1a18d45099503c64fa82db10b5038e0f086e10d22124a06ec0cd035209aa057c0ad04d101fe03580450d0e01fc47088d911be0ac447588e508e20d845d38d7511c501fe6c385db0bc2171c222406b81c60b7c42a80e301ba011412d800b00d601fc16f85f3015e21ec437847106c22e9c6ba8872815f0b7c1b183610796070442d88570a7620cc16f8695030e1a4c34286f90d4602bc426841b02e502be16f85c71b16177c20c8273015e1c6a071c0dd008a096c005806b00fe03c40718a5b085216b453a81e10a6221520f0c6e10d22197a0b9c5bb08e60b2a078c25b001601ac2488429008a096c00580dd0a5201ac352807f026235d4078817306c20a344b84173851a25ba078c5ad0a521b843488d2d092629ec0788b9f14e503c62d685290dc204fc69684730bb616642e3862d16090376022825b001601ac03f8687149a35d434380dd01c704c424840dd88521a942d680f101ba0b7c42e881d10da038c43040f1885216b40fc84070c12189429580e387da0f2c2de82431322219206ec5ad0dc204fc09d818702721bcc06e80e3156e2dac2c240e38b5a04ec0c381390de60f2c1198ac681bb2a941198a9a80d7002c035807f0a021a1c27e84f1170e011406e85f105be038c02984f101e205cc0e0828d104107061b0867510b505ce454888b06c21e1a078c475114a22244508825113611c42de8bf881c716b442e8867103a21a443088650796090c25285490cc50376343850109fa13c40298b870b5a10a409c86bd0de6037407180f1076615c42b5854b0a9208bc44f40f18b5a29dc18f8a9681c716b4214847501c62a3a06eca4d01ba291c529894f08e21902071c1390d7a1c2a06ecad115662f1c562406b80fe002c022806b0be60b7c16c830315aa2f4441d84710d0e20dc1b088330cea2e9c34a8843107e1a140718bb908320cd40f0406b81e205cc0e080dd085201fc2d6804500d6014c09c86e10d7a04fc120829f0976096402983cb048e28d4145898c848f16b4370813f048e090c16642478dc204fc12382cd932a11444b6429f8b5a0904214805302721bcc14f82cd166225f450f854b0e650b362a789e90e66255214fc2bb08e20d845cf89fb059a259a120c04504a21974098824084b32adc59e8b33111e28941d9854917b9090621480530dc204fc09c86bd048229ec2c2858906be096459888870a962f7212cc431109d090621480530276061c09c86f3046629842498a5284670aec23883ed06c22e7c54f406b83820374078807f053e01141cc81310c8a10a41f18a7b008a10a403583990262191412c83e3067216b41208233085216b4370813f0276061c2c4860b051610c44be43e38b5a04e409d86f3030e0f8c53083cb12c21fec54643e388e2) (ReplayFast.packedGroup 6 0xeee01c84c6875f14ec27d8656832f2dd4012819704320d5c061835b1b0202ec10b828683d30fa40f4435b88a60d3e155834e86af2dd42034197843211a4231800b042a0ee40884195832a07c2035c5a3032e01aa061ce250186093c1e1401380260eba12dc5fd16f60592114c323003107a62d487b905aa21420aec46902b314ec25484bd0d1a1332088c4a90a7603fc3288372804b2dd401240fd854a23aa01fcd61000500961ab802508ce00fc06883f101231694134403f86ae14ec048803f020209440f48074816703cc1424091804a05bc062802508ce0d5c1f883d30296058a02dc4a900b5009629d80250bde101c125835b04d1014e14485e300a501d6167815d08ad00fe2f7853b05b2002c25484cd006206ac6b4815d0bf900961ab8bb91b6214ec2b0860b0452118c088825b05b217b42cd859f099a03740d1807503e2025c03e8057004a02ec0ac80c30e56128433b8065000e111c3088dc507ea021c031839f020a00fa012c0850bda0184012809907b626ac52d81dd109500960428061004a025c2318487029a19dc032800702c618446d3808700c60e7c04880fd077602cc317867a822308a43058db1022210640b78463094204bc0608074822308a41ab853b022213342cd82d8822314ec1ab8bb904522e74231860b006206ac6008075095a131c278849d094211b42b88111086e12122b8c6cb0ae2151c0834571855615c2283c5ad0f7d0b3637182cc80eb0ef403a422984520d5c29d84070a0e00c41bf442981da090c111848a883f112c04c4093857a024a209c9e105ce265a1a7c299127d0a1e6c78249050d0a2612486788453005c30580110a760d5c25584cd0356131c5dc8289045201d4260841305560d3c22944139b1e0ca6155825e8453005c00881ab1b6201d421482290c4e0be2114c017002213c403a81ab083e0ca41f1822910890f8e3098574869f38942cf8d428653005c2788469090607c46d88d8f1b02112c0ac8099069e0e441ae8329065e104c33783e30c56345c68382bd19cd18ae1578182883f36c431582ab083e012c6a1462b9b62189e6c7844b0132350a2bac6cb053215d2214c42909e2189451d88471482269c51a852b05aa2f4a312c2ab1531184e14c8612850f0a1c13f42898c16004414480748c47188c4fa89f307c61b2c17982ed0c25188e2488623055618942388a828c4b0a4c4c0462385561112144c4ab002e0dbc1448366882721142098a39175628ca309c94108e2250a305c3570d42101a14fc29f161e2b8a2b8c6cb054a15c2203c40705560a7447446098ab615f21bfcd450a220dfa2f9c5cd0ad6169a2ecc41f0bb10f061e0858285d30ba44974229845228322b7c4f7151911462b784508be3269c0ee8a3a8453252c4d2822914710a2625e81f084af0a2412b442d941a0ba44df437f817609a21abcdb106fe00cc2168075071600241ab45e38b9e209a2c0c4a901fe2fbc264442d86fe10b41c586348a2309341278018885b0dfc29d851108d210b41a4857e8ad7094c2f1442d885a17f2288c37f0c690d260198348897b156422a437f8a760dfc10284bd0ad614445ec805b80b6041a2b5c37f040e130c0378db10a7615ac2c0822503a9178e12a80188ad70b642be842d844e000a15bc2b70ea210b452c437f80de15ac1bc837e8bbf02642fe4581878216022ecc9a505da252a228cb9d06d611422e3c473161512ee45f84ba8b1f0a9415588c484bf097c52f437f8a760dfc11c820c8b1328a42a78a2686ff080c019806f06fe14ec10f800305b216161e0857e8aeb251c2a789448ae3275c468456f89a62e722b5c03300de0dfc34b845486ff14ec110820d0aea13242cd84ab06fe0d0a285c5cf07ae09542d344318862283227fc0ed04fd134e061826c898327cc4f2842713d512fe46282a30e7512ee56b847915b9060e0c1877308f21daa249c77708de1dc20a4c29d02922382248c49105fe0c1c67744919a160c04676445388a611d614982a90e69114e4a582970e9511462228299129a0ab439b444594820a4c4cb4431853a240a20fc2eb05d224ea203c4071189104e51184711455075631581d903aa071c64e409f813e02842d34407854a27ca200c29d05461d321e1c14b02c104f636e8a8909ee2a5202dc4a90a7203fc02d84c706460dcc29c85ed1a85016e29c805b02790e66152829d13e505de2388a7880b70e642a38559043614e4107805b0cd60f0c0d284f1095203fc1ae848308020ff414e89f102ee278a200c8eb118a239c46f88e108a611c411a8d0c87fb0a744f54177876614b40bb83fc87c7267c4ce899b105e269a104c5b3163104f610d820c820304f40808208827b0a9409e43998a7217b416c436394be1d7c20f8a6c86bf0e846ac431f93aa296a18dc5cb09cd0c0e23c8d4085b3118c2fe42cd8b722c5a165c5990bb90b262e684e6857f0f2c1e48a108577152c313867284e316ec1458270856316ec23c83cd0c4609c2150c4410bb90a7e1e583cd15b5024e049863c85370a6c39042958b96169c25886cc851f12cc00c428b8d1e10020fbc58f03ed096606d827e848f199436842438b9e364a120c53d073508c60c6863083f3076c0fd41e18cb21aea0c3c5d91af50076238801c830711c42398768828311c45df4131835e1372071c483082501ae25f84c680a7))) (q (ReplayFast.packedGroup 6 0xd8a259c253096519165318a7b08e629c20ccc0350331190623084a08b2f165c378433788e60cda1f6c13507d90ffe2d583fe848f091c2eb445b894e116a31ec2ff0d8110d621a864a8c730b8c373457588be15d22a4c4fd0d4914162828b570a9e2d6a282c54b0a9a2d4a215cb5916c215245af41ff85c6017c69a81fe81f703fc11080fa884b1414212842b14a914163a8841d0ea50f8e02b8dbc87b3004c37642cb8596099a029c24900a50d4e17a825108b107de29a83d8805703b46cb802b0ad60f8a0f2cd910de6196c34981f703c90b461a9879105a21e3a1a9c2db05aa1eda197c5ab0a090a5e14b873105261cea14bc2a9052e24fa196c32d06a50bb617382ed13e90a3e124832f051d01ce1c081a50bb100be0178072896b03fc34b821083e311d45a84017802e07c411084b489970e0426546358a7a34ca272c51104d505f60be836a896312c41a884e4805700d4015812a8c670924121463186460dea317cb0508e62c92243c251090d18b6152872c82132d9425286b2820b04140844621879e0fe222ec43308b907f6171853103f917662a184cc8acf151c15a440b8b461654140438b87160de2163c2c70295100e0c982b687b312a426640a784fa169c19380a71a520f62046c56701190ade193862084bf0e1c1bc411b856e097a06ac2671b0200d406a410d8816100c2d34109821a324c0848cdc821b046c08644138bb2104a315ca0d0f9a02c446a448b8ad6122a314c0ed08850bae01b80d885d30bac1744627826a0ac2312c2db05ba1e4a311c441087212020abc17f02ad187e1e78bb08a2b0ec428a46198792107413945558a761552309c5990b461392306c6531981054e65b8ce102a6331a2f3c1531971103e2a0840e8b83150426345598a860d043e444f3854a2062249c21709cd0e361c683aa8307060c249877c89bb14e425781068263170409844db844a2f320fdc2d503f512262a18d9688f70934133444f8a86069435b444d8a8613221fcc465067a0faa1fbc55900310e9e41f8a2f03ba26821d2c3cf0b9e03b420a428b8b760a2c6bd431d879216ec085847308360a2a01fc03f0646000a18bc3cf089d0c2e32a845f085e00dc1f542ef82aa053c65941198b5604e208accad198605446644105820a045408c8c8a8587051c39542bb8676006215cc4a709fa1322051c0a301e505f6124803504d105ee0bd8a2d0e9a05f43e7417b85721fe40bd877c857306040bf8714856b14d430942b381da04b20e4c1b3035506b62888019016e09a20c7c4b106a213aa0bcc249085103460688d8082cf0bdc18541339a520faa02cc1670ded007e252854b0b62179c2d482990556186415d852300b205e400f856d0d7a1afc35881c90cda0b0c26d84dd07f206b409981dd05de19846ef82b4826705e409c82b3062d007e2d8854b094a1864291805902f20aec15582990bce16a411781bf09ba1aa40e486b10d7e19b416184f3074e12240c7813307ee113423d869f003e0bbc1598138831f0ae40c78317863a2eca15dc4a50a9616c415d85d7037e1832114c03904510ad61d283170569184e254810683eb041c0ed81f4821f04d40874611816209da305c5430d7213321d0c3770a7a2e3c1d045e397121e2a2e3c5450f95116e2a0845a8983150c26041978bca065a0f4c5e503d10e562e482a087270e542fd83928b1306941094585806e0d0a2c0c43d0dc915d621e849a8ae318a4339456181de0d5420a45598ad6178a269c0e905090d5e255833b098d0c3e26784c909560d0a166c227061d07562d882cc818717342754025804a14ec0618357034a0752260c4ad0342132224ec03701ad121e12a814a88eb2c542e38b2a8827104c520445386ee000a228c3d5066503c62e780f086ff02d402342098dc608220eac239042505de26181d481bb06a41bf40c3804a0d5c061853b05b217b42cf80dd04d2099c712804f0176068c1948003171e0ddc1148d5081870094061835702ee002c0b481650176052a1f4cb9312290f8e0d5819304850f6e1558a10865f092430f4329843207ba18dc55902b615fa0fdc1dd03f50be627b89ec8497279420e89e683df301c04141e98bd6179c4ee41978bd217ac4e641898b96209a0bbc0c302210576060803a819f0c6c067415b842a086c08341118bda0f82061c46308ce2dd4012811106ae056c0ae80c304bd05762338463055613020adc35716ea056c4f982a905261d7c6c7895e82b7065c23484630a76056c27883c082b7065c23484630a7607bc155815d0a76118c234819702ee0f0425c835702222dd42fc89f507c619cc6c786db031207a40ad86ca83d3092429d85470b1215fc1d881e9091907be27d83c082ef0d5c0ae8111032e2dd4231846908ce17e4012853b095212f42848373065e13c42c2817701ea130414482ab018611d20bbc54706ba118c23381ef0496363c241844b0ebe0f6c4f98a8302ee0604678424b86ba118c23382f90906188a0f7c1ef055627d20f7c46308ce17e436582f308da0b9431182491b1e07a6029862a82bb0d5c0cb846308ce2dd429d893d02ba07a426084d3065107a62318469078213c422884d306d6114c15583e282b7056c0f4899e82b711c44f4411188c6002c088824b1b0a056c0f782ce87b718944fa411188c6002c23481ef02210f0e25484c90b02) (q (ReplayFast.packedGroup 6 0x15ac07685cd00321834142404f809e0a3c1c6853b08be0f9c09584f106ae13046948181017216021c6c38d09e215821f3c00d06820c9619283e6874318345da438d809e0ef42e98025076214ec278828f06ae117c095856f0bca0e3419a84c7080a0c942d084ad0026134c1f8438d8b52155a192c4f106ae131c2d0859b0b2a0662147c4f10a763574027828f0ba60094278848f0a760c942be838d13b20884107438d871a133a192c239051f13c41d084ab0d560cd429d8325009e174c012828f0ade17942d48d5d0762155e27b8853149619c43eb43a1864a14ec27882f90b46165426d83a10afa089c14043a1864a13c417c853b09b608642054325809e13c4247428f977214dc01c83a1002a0c941918d97051e3724194c32900050e8629b84a70a7613c417c86910c9619842ab8d4f0741158629d8d5c825713c4253812a89cf27dc298883882a332f4673815119e1121e10e8225020d07ae11281ea825717342ad81b509cd029e05385f2813f03a46e48099013e04aa1a6c5cf0ac10be629d86ab069a13220f2c9d9041d013e02781e505560be222ccdc9025910361b58d81017e35120f2c04f0ade174c0128bad05ca0bd427b8a7d14e61f5c0f289b08807175404c43e789e2133c264834107010f061f385fc870f1324093c5a3024d060615781808487383400d84ce830313dc3ac41278b2a0982086c0e904c1038e01a812e815710cc31040a989561962053c147015502863068242809f174c012853b09e217345dc8537094e00e405080a7008e112412b804f06ae2ed40d98dc901321aba027c0a10ba614ec0128bb90a6e029c023825708921acc01c84f108fa35ac0278099051e05ba023c039094e173427880a906ae2ed42b581b30d5e006469480b9028e011a054c039094e1734278800f0686110c07a83210d32372404c8319090e04aa053c0a10ba61acc5dc85370072129c2e6802509e20cf419c844301ea2ed42b581b31b92006404c8481013e11dc05380a901c61a9c6788cd919ce053c0c040e3977214dc01c83390b9a13c425380a1176a06cc00c85d3067a03d42218dc90132027c053812a8143174c5dc85370072129c29d84f10142038c35a8357079e17cc01f82190781038e2e680ed021a0f3c21980e2821b174c05084f1177214dc01c8343036a063a050cbb90a6e00e419e83390ad60284225811b0d3e1032050cbb90a6e00e419c856b004a1164050853b0ac902865dc8537094e00e419c856b08b203b419e83870c3a1ac423b8053021a0284093410d894e1734278850b021a100c34c46b38a761aca35ac5cd068611f422583510906104234fce0d0131103625384f10b9a11dc2858403081a0a12247c53d077a357216bc2e101620ffa0c3c301091d05fe239817f030d0b46168869f05ae0b8c41440a3814609fa359c4f104761822358c00903dd1abe69485f28d4f356c35381828d530924079809b04d1134e06984d2818717345da80c307a20c842a9469f85ba0b4234bc5fb093215ea348c53d16e510362d0840d018506660cc83f08d1f14c40ff44d3817e00621c2c25509a5098e1e480b104c609ca160c2c10709197e1ea82948c9714f432541e585ae0792320c3bd0c81196e322847108f22992176c95f052627ca173c2e7127e0b9c176899885cf196c17382e912c105a60b4865f118112fe25f829d05521c8233fc299055e1cc21a4c0cb1b0105a616982df105503160628467087a05a425083490cfd1a2e17082e3101502be1e4841d015d189631287c505c620d2334c2a511c10a9e124832c85370a6c15382910e610a6e14d88b08cbf0b54169880a80f317942f48a7a806301e4334803103ed0fd61fa865e8acf076c2b346878a7a3542164c1b305911a161e483fe8c271a4408744eb839e071467b43ef837e325a126c0cb04da09346c08d770866029415dcdc90249093e2d1859909d60894309424d819609b46bb85a507de00e412782bb049a35da308c2e10c2119fe23383f28c1b12b40c984c882a7054c30641558fe61fb423c87f882a7054c0aa814f196119ee21c8d568cf3088c00146118c2202c4131448781da029a0a5c48701ce052a1fbc22d046a229a18acd2907e1010e18a804281e303c41fb404380860eb46f046778b9a09241414675879a2812337c7ff0a521f8208ec11d0cdb026c07940a181421bb2333c4a901f50bae37682eb099919962e486668bd717942f589e08cc7087410f8280874711c42378a6e811b0e8c04644239b4a05821fac3f504ae2a0c211875e8a0b17ec250442b8a0a10aa330c461077a0e5a32fc25714d90e5e1cb86c70721197612a804688bb0f3c22e8433074a02e419083ea8cb70ba44db41e588e207921c6c38d0425159610c89ca8417087410b820a81b3005400880d88ac715946668563199d19661aa86b483cb04d40f2448b8ad6122a32bc8ad0f5a02c4499465391861f0c05889c08ca335ac175448b8b9e36ac24540819376249a002c0810009193632688d305461d22326c29d05521cb2325c3bd0b05060638887c503021f52131c64d04c5029605280f8819311d459f40b98172032400c45ff8a5e17fa299c5bb170907ee29581fa8963172c25843a588660e920c7c5cb031d08262e9820886cb14d41b2430b879e0c2a212c5a90f710c6e299831a841316c41044363884a) (ReplayFast.packedGroup 6 0xcf619e81cf038a33d20b6c16d082d045635681c502290cf664c81bb193d05b608f841080c705ac0b6872b1b4e018a18ac4d7034a0c520a9c1530d5906260c4865f00310cce54a8a5107662a0a17dc52105f506f63ae874f07661d5a0a9c153037a0452181c62714f1002e005830285df0fac2fd84cc85ab0bbc16a432b99520714681431f8376328218bc31f15210b2e0d282ca84c3092413043158b461132185c5a30bb10c0e36e8a9483a7074c0e781c519e50bfe32d864507462a12052c0a502490bbe17882ee85f3168c19942ef925a2a5a170c3a30c89099e1338269006a354a16ac6df15250b261c0856b0cf90afe2d985b514250a9e17f856c8537182c0d3831480e7069415380c7016e01cc19c829a854f06942a2826b054e168c1c142a7834a09ac27285a30b8d04c6252854f0261070e15f81c28513093c6a2828883f3358c1dc819d03f10a6e2888266852b13b426742918a56149c421428f85ba0b6c3ca40a9894e02a200fc527003d0a26127840e84af0ef4343424f8956095a052c27b014909360b58be102da369c5e542158426085410841098a9e042206ac24901a9007e27b801e81bb14d41e1405b8a72016a062c0dd018908ae41c82e30f8d07fe11384ee8123032c048858083cb0ec428941c38cea280a096c12f013604b209fc7970e7104ae05888e4822b045417785e719c503ae31784711009033e30e81ee819b17c442340c584ce09b40668510801713dc005804705322562057c0eb0151013e0f2820c8017013c00584f1089d013e2e980470202002c11e812a8017033c05780470456002c09f80af008e031414d400b8386064c2d48079027e002c0b481370c361b8469681ff015e13c404f804e827f02bc023813f0457093433f413f8b52070c0c98079027e1b84696822b015e07fc02382910536239447388eb0c2e15d2115c07909e202bc0e1809f0b5204fc0c981370c361b8469681ff009f16dc14888e511c2239c47588d90a96148c172804e83ff011c0e184f912b9070e27885a9008e174c01280af013e2ee419a8537033a0a6403c895b10361ebc4a7852b03fe19c41158514813f129c04f40af89f2011c057829912b9064e0c98a8f0a56215a0c9c5270a5e215209fc68b0f260b7c3cf40af815e033e023834e815f011c11e813f0a6e2ee42e980250a7613c4057828f052a156c0e140af89e2011c29d80cf052a2ee42e98025032606642cc829912b6206c29580ae83871b24274419389e214ec29b82951772372401c84a70b96063c1278d4506f60f5c2d3807b0012070c04140cf8a6e129c02384f11b2e0be40678419084e190427940cf89e2129c29b8d97177200e40d58193019e151c0ce83350ba6009402382990511098e1708262852b085c304428f8bde172c01c84a7051e068c127832710590a3e2f784f100262fbc03582951a560b3a144c1e9051e16a4144428f9272239415387b285130a3c2958288851f0b2440b428985120a3c164c8070f1a0a9e1228610851f0b540ee863b0b1a1922144c8ad102e195c16f832e815f01e42d489511036254c3d780af0c71093e278824f06a2144212bc3390b8106ce10e82a68333129c34c83211769029e1e784a70966142c14480a68303168c13040c387ae0d32053c0a706760c5a053c4a709e211fc26384890331027e19e85c0809f0ecc3214047809e095c0278047014e0b2422f84f1094e027c2f6853506ca030c1ab83e707ca17ca04fc04f008e029c164809f030217dc0d9824908ee0f441e98d45071906ce02780a7008e0b2404f81810a86150425385cd0b520e341db8d97098a004c0cc83c709f22a5c42b8a7714d62a3c52782df0605060625385cd09e21adc1ab84c704862ed40d983170302113c147409f8692027a061c4a709e217b429a836506ae030c0d98316813f10f404f8543094e117c278838d018613145db83f2813f13c41ab809e8593117c1e7842f0caa0c2c12b83f90aa6129c19d85f30bda0de400182c91b76100a164c4f108ba089c16440a7809e095c053804f09f20abc3ae41818bde17b40ca807d09f22a3c4d981dd10ad029e2e68181049213c41b581a3035210742fb8477035a0cac053441d89f2013c023818108b213c425384c7066a363c227807914ba215c3ec8a7705c60f2c535841d0c7614ac2988a8f149e17b4699445986d610dc206c0ed08b1011e027804704ad0fc62a18588874319b413042a7842e0832147c4f9055e18b212bc5d30dba13dc54442338c7608ca023c4f1008e013c227812a808f0a3c0c084f10ba6011c1b582570892383404c82a6871b129c2e684f1099211fc2fb834106762eec357428f808e129c2e984f103020924147861f0bee0d5c206428f894e112c08d836b1c1a0264029419989e2131c2fb85fb0331011e27880470bee0a3c1c682a78b9a027c6cb82a7014d0e36023828f0bee129c0298180862f129c1a086ae851f0dac0c0c04f02570a941db40a7836a1a6204fc4a70b9a06d45da404789e21adc25384c7007217342e9809f014e011c6c781ab1b2e0e82053c4f1014e365c2588227092d029e01c834309060c5a04fc4f10d6e129c26380390b9a174c19e8339014e03d45da84430366027c00c40a789e21adc25384c700720ce42b580ed0256004c1eb8d8f016e029a095c4f1094e131c35b80390672)))) (q (q (ReplayFast.packedGroup 6 0xe0c1a98169008e109420c802b06f1009e0c3840700262a0c474842706a626d401382ef004a2a640508a5f0fb602c453c4027830e101c009842706a626d442c88e905be067c2d68079152a14bc11781371a6e186c0ed81dd152217b425482b50a8e05cc278813d014e0372009c013004e19a42da80470842175c3688d2d0a3e03f2013c2a511b9004e0c38a8310b223a453685ad05be009c0548a8b0dc62a64239810f1522041c009410f8a9e14ac0f8410795062a6401287db05be067c2d68a6d00f2041c52885310316159c0fe410795062a6401287db0a7616b453689c9136a043c53c4027830e216447482df033e16b45368a8300f22a54117852f027234dc09b86f303b6009c30389b503f62a4415a85470a662a62055c535094e03b402380ab01ba041c2cb84ff05ca087c17982b480d703b42e781810a4a0db41c3806b098d037629a86ff01ba0d940358508815317345dc84fb0a6e066401c81c8814314ec20c811b005603b429b80a901860bac094406b867e0ac426180a10355004e14e8187004a0324240844301ea004c160862b033e33641ec8cfa8027061c0648481088603d4639853b0026045c2e68bb909f6129c29b8d6b00d6055a08bc013030e0094240844301ea03240e5811707ce33ea009c187004a120422180f5019231cc1fb81170b9a2ee425385370562004c0ab411785ea03d4221848101920a7c21985ad051e072c1318cfb026a0f640ca852b07e6341c12e81dd0ca6075437081f10a1a045a0e5c4810192072a1fbc4a90a76121c68081bf0476343a0e5c1cb0376343c10b8d0087cf365c1b9c373097902c6058840907d9098e43c88810f32098c41842ef87ce14dc17742c1887620520c3c2f7030e0f7c07941878a9201e417b82c107ee0c5c227829d11d6202c471852f09ea061a227c07913ea20d44f6852f09ea153431f8172885712342c8890087ef19941e643ef801a0054077c0ef09150a4614888410a5e28da1e6c2f7097d041e257821d020d073e16a82ff1a2606fc68241c5838a06ec0e78c9085c30b840aa431f85fe0c7a1dac22f07690c7e1f784eb063d0c5e2d585ad11b50b761fb82dd097607c2158c339067e15aa154c76705522832122ca2b14321f3450689a50c021a043098a2283eb2d7c57d8b1d1472106c5a441cd908a225c4558881083621e20c8c55f0321026e2e6809a832310ac68a4135862e276c4008b1d04c62bea087c2450b76179409a83cd0562043c2a386950d3607340c884a303e910ee14e884488671ba45e4442791d20a8c3af432f865e0a8c14e873e883b1074151829d0e85107646682a90e4d09862ee811f04c1106e2bb83010be9070620d81c087fb0ff44704411942e0a74486440f91ba0a744f34305920a0a7450742fd92520a7451f41c183820bf4182432f91920aa439142d385a60cba206c28305521ca2201c7250552232a200c4010e5e0aa446b42838e8a0a8c46740f391ce0a744f840b38166088c079828287f30fe4154829d0e2d0fe638c880887ef16e42dd8ad887df13ac64d41d387ee074a0e2cceb038a323a0e9c1d307de32521fbc1cb0376073c64e43f38902032466c42598d7a1bcc12c43c98b7e0f220f0c1e10bfd0fae48182d3137d042e35186f302150f261e48b950d09061e2dc854d026e18f4323410b88e6061c08542598a9a09620e0c5bb08e617940e089d2854f17943014259854e1ef204dcb7d013602ca123c047021611cc1728259048d0f9e219840c846f092413381b516f9059e11b816687cb0aac50543e18b6216d41558a1a87b7193c30c83da85e7151c26f84830b0e0bca184c30909b907fe2e6816583fe0a0204ec06f08d213540b2809d09390f762308110879f11cc3f54045855601121d2c2ab055e1c3a1c1c2a50e41098e12282628187005406143558a6a199a1a2c52d0689029e2e580a6815f129c05740f78d5203da19bc5bb066d04262dc8108864f0e0c337415d864e0de42c7406980d20572177c43305dd03fe25485350d1a03fa19dc4cd0366102a164c34106760b22177c3cf074a03b41aa80a906760bba1d1cca7039e33e217ac2f507450de617b837887a704bc314812487a303b421b80a88787009428143b987c2140a1dbc41902360acc07a43a38c0e277c10e89a304fd0db6152836d102614c447a438d88d6115a1c1c5270a5a1f7a1bcc327054a0a64458436d8a5a14bc40641ed83da12d200fc2af05561d1c3a2801f0e910c9e1b5832686cf0aac157874c869b1a3422a42478b6a091a15fc3f7147a0fdc15f40c7816e031c00c434793fe28e41b08a22864f145c1a742e38526262a15fc22f10890ab615687e3079a1f920dbc1b70e0211ea156c3cb07921faa12bc43b1b1905d619d84d282af0c9c361407180e2095a051c5a902760f740ba81850b1616cc0ab403d8146040a00bc03d002e0062139c3dd0b6616d415f82ad0ed9055e13987e715be28244de815715cd0a3e2f285e9167d01b6171884505c60a3a01dc06d007504ce20c836d07e9034e069813285bb0b74485893485f3169417c4017802e0d3216ecb010fee2bf20f8c5e5068d03ae07581f0851f0b743cc422b851e08aa171c2e305b61f32083c4e1020d0d361b7836681d703ac599846f163107c60758b44819311d40f880c908de2c8a17bc2f706190d262de81af0211) (q (ReplayFast.packedGroup 6 0x5bc11e8015021e03f4077844b0236131c22680c30452006412783bf00d2348c07d800a801f004c03080150a8600ac0128503094e003c27681a71c1a006c1df806900de025c225811b0a16329c06b8cd3022601aa037c0130056150c00a806102de009400784ed034e006c70680810a06129c233829b017a00641a8845100de06242e7807509de15741bb407581420dda037c3bf012e01a60de82af0665006e1e28170801f01840158013004a140c25380150986006c034815d077e0ccc04b850b0592003c09b40698a8611a422d844b0236177a030c0151b160f32013c3d50906105a00ac13b080e152409d84070d4a00ac1e185c90bba005410c802680b706341f14027802600ac1e685c90126005411183850a86009c6d88123041e0b1c0b040278b920f34009802b04460e140348543014e02e4102805b00ea004c04082230b920a141ef83cd00560e1403481a701ba04ec21f841900de0c5c03c83fd138617e434480f306960184207829d11b2009c46f405b8b3e09ec02d85188173150c6a640a783de0da2034c543099a06041c0812100d1024e00980150a86130c10c821f0419016e0af8124802b00ac1e183cd0276004c01585c9014e020409a81a701ba177400a813507be1724049827f0e1a047c2118623040e081402d855f039d024e1ef8543029a09bc0f5821d044a085c335820f090a052c1bb86790a32057c16a82ff19d234642488cdb01263422053c3cd0026130c30e8d8d0a8606cc311831e80df047c6d2816280d70e0c3af403b8a8a01bc234825a80570bdc01583df080d00ae015801304a606842a181b303ce066a015c02b0b9a0bdc01d8b1b080d00ee17b803b079a10e4203403b8056173401d8b1b014d00ee01d802b0a92110a01dc3cd05ee1994203402b879a0bdc009854300d600ac2e780ed0852060412a82eb080e03b421c812880570bdc20385c90bba00ec00983cd00d600ac2a1838c8157087411180e680770f342e480b9002601ac2a1803b030213340d380dd01b20aea01dc02b00762764009802b017202ac2e48543099a168c20586630432013a055c543043a085c027403b873a0f3408f812105ee004c035802b0a8611ac31180db0f8a02ac01d815481b7150c5cb85fc817300ac00983cd00d6194405a801305ee0f34035802b1ad617242a180b90bde094415b8371036600cc01682850e1a084406d814301d102e600983cd00d600ac32880b90c3a0492074c651034e04543e281c5053a0c043d087ab0f4e0c743d140b9873a0f3409082f7027e1064009806b005635ac32883350b92188c0cb80b9064603a408183ab01d60452081c7c5055a0c9c14e823281d709f41058679056d03a605c8323002607ac22a821b02ee0c7a05cc013079a01ac01585c9021a069c019820b063d00ae6c6802b0d4901864f789e513da279c4628527094a0f2201dc29d0f4611bc3d2402b879a172405c801300d6150c01d85c7099a037406c82bb05ee0f342e4801300d600ec2e380dd01b2150c05c84cd0832036c090802b0bde09445d78689078e34ac08182cf05ca088c102839307620ff40308411066e0bf2030c1150fba045c145842b0fdd00ae09080d90832188c01580610586037c032814f05c100ae1fe839d01b603642a184cd01d209ec13e80eb0056081c07981150fba045c3e882f1055a09c2015c0eb01b20f140cb813f0056041c0e1402b8abe00aa083c149092103ae1ac836f05f103a60cb813f01b2150c2e486890b4e0f1c28c815705020b9410c821f041e089c1aa838f01e604ac07480eb0516299a074c3170a9a16e407481070c8e0c7429387f082af07ac1118225042e0f14015c0f3005604ae18287dd02560b5c475402b82ae041c0758491145e233c0158a08820f0c5c08380e882af1f1408b8490820f041c095c5270256158a083c2a705ae2372074c54d117e0b7421585691a2503762b58106807702e42558181097203a4090811f0076006205cc33905620cfc083406b8a8601ac332850301ba0d5c00c80b90cba03a40a3812702520f0426341378896046c2e780130a86006c6b581370132069c2618371003211f41a8818f04fa1052077c4ab01dd04ee0b38012826f0efc0ae861d06660e8a09ac5430675045e23883ce821f150c0d3829500660852086c56b06860204083c10d003103f62a1850309820d5c06e80ef81de006206ec543034e0d0414a40b58c3a04ba058c61d001102ae06f85fc8143138413c83088103150c25681a1099901ae2d085591a5100ae29382d68027004c28b858e8027028417b801300d6138c14782c502de0b04012843701da00ac6be82bf01020acc1f481290a0e10c42978029079602b405a83810276061413a83350996133427881e50a0901ae009806b01530e54053c2f7080d01ae17b816f08020fe42e485db07be13c427e864d00d6029c0548479083902a620182a3053a1d02053c54d0a5e240437b861b02e5028617b801301420e5420340a18bc605bc20083f90b92176c12b83df0bca13c427e832f0c9a14bc08c86bd076a01ae141829d0819009e2f4846f0689004e0c384070026009c0238669055e0e0c1a980fd00d6009417780a10ce61b4c34982a50f3e236c46083ed11bd01ae0c38407004e0abc1c1801301fa029c0c9836d0156140c03540a7804e061c2038013055e) (ReplayFast.packedGroup 6 0xbc1d5801480b7145c02d8a3280d3044422985fc80b7002c1714049899a17dc2d340178a2e006a007c517001e005c005829d051a24fa00bc8c500160a4c458400f8016016c4b0800b00b601a44ab8297009224fc1a7895f002e206c007852f09e213d44ac87810cf610fc02389510b56070200bc00b12ae01242a186a100e6069430e83bf129e0ae40db806a801f002c02d806912ae24fc0248235052e0d3c4af8079103608fc16d852f002e25643c084fd083210e4622800f008d005e29782db001615342dc801680d3002c02d893f009208d414b834f12be110415089610bc216642d785c509e238944ac82cb0c4a153440d852f002f078412c82e5002e0ba202dc29300160a5c1a789f3009201a44f5805b106a150c3508073034a278c1df82b9036e1874035c3b30679016e005834f13e60a5c0358439008e170c02d894913d9016e02d89f480d7002c1a789f313ea16f43c089ed00b7153427a89f5045e14bc0f9800b052e016c35e86bb036234b40ef82e505ce361c31281f880d3002c1a789f3052e01e4220894913ea17842ee89ed09e216642a68e25059620d4312805b0a5e1af408c809113c9016e297817280af150c25481ed03ed012628b89f100160a4c4ae40478016145c4f3829312a500f6023803d0a020a94020c00b0081011e01e850111d20a6400588b0808b00f4280830d020101064af828d11d100fe3d4828d0f6900f601e853b0af6147434686aa807b14ec01e868d06c900f61ba825f066100ae29d8dc90c3a1332013c0570085007e005835a803b08841a6401b80160d3a00bc1b103f1005626b81a50615004e020805a801f04e4085400b8016003c00985f90b9e09242cd8269002a005c1b581a30036007411b80c506a205940da8014803b05d421780d28037002c00780150026173c124826906d600d400b83fb0092006c08d841e8037002c00780150026173c124826906d600d42f780170346145c1fd801b009217e42fb85ed01a202fc0ba8133064a0b445dc8065047e05ec04182bf060e0a442124017836a18ca00ac00f001605e4005801b001e360400982490b9e198c28b836b006a012400a83df034617e41f7802501aa05d4069842f00ca05ec00b828100f608640df8082802f088c112804b0906038430280de802b08fc2f6855f00fa020c0708015060e019200ac5ed0bde03341d3854d1461004e005800f06d605f40d180ef00a5003e009800f1772005c01f8219019d003e00785170016006c11f80130b9a005400b83fb003a17341248b7d050204740f7401d86d6032c11f8dc90446020c33b82bf023e01bc04c40178016004c2e68249094e0cb40da81fe802b004c0058249001e06d404d4013801609240098d8f1b0202ec05985c9004a005400580130a2e363c1b3801f0492363c6c080bb0166165429a84871b0202ec143821f044e0ad200ac00b0026363c1248d81017602cc2e480250016004c6c782491b0202ec05985c901a20d8c00580131b1e09246c080bb0166172428b801b01a20afc11f84470a06009a009c00b0036005c00780ad0a2e00740098047041201bc00a85d70da61a0c1ed401584560aac2738425141d004e00e800b0a2e006c0098017033a005414789f300d6297a00ec00b0a2e006c00980170c1e003c0d180150492032c0ba83a10b2600ac0228367003a15542818365003d007628b80cb06ce011c706824907ea112400e80ab007a0b9407b8571020a060a00ec4810bca0e94168855104e60544298801d055620f2015c24901960e842c98517003600ac2aa8503047e0afc1b280688057032c706860f07ea112407b85210902032408281510e25005e007800b002606a40d1801500360204015806d016e031c14483390a0601c400580130346003c00d801503520204015806d016e145c1f08047015a092407a85d70da61b443418d2d002e02ac1ed82ab140e283c50181c3048d005e168801703d2028c1ed83e50a560aac41c406d808e145c056824904ce0d8c2238e0d06ce19cc36986830556041439f86190e8100ae0058015001e004c0d181a90102145c056801b049200ac05b80c705120ce428182fb002e0a7c03885eb00da073407a824503ea01fc29583fe8057145c05682490742099c2238e0d0b2601d431a802a8103150412480cb08ca26b41d0407f95ea2c0c5768adb0fd210b42dc817e80eb0aa4082877b0f121dbc20d874a80df0aac125406b8b562944030c7db00c22162034c13d03210186116868e8057140c1b1823f057e009e09e8d10803706941b540158016003c2e4824904c20e82009c36b0015003e6c0800b801602a41e6400b802a002c009800f098210a42d28061005635f42a180ed024e131c2e7844d034e03741908483096d003e03080130a86003c27d801b09da004c01580150016129c04081a701da173c0348351004d01a62b5801901e20f5c1bf8dc91429006e00780150056002c03080130c3a101c261833509f613446be85cf07a60d4c1db80ad018200ec04a834302ba0d44147833302da11b400d8abf139e2d34576891d0a5a0b4a00dc507091a1a8c341827700fe0fac1a28aa2801f00ac03083c28017004c00784c100c205bc11e80150a8600ac121800b094e131c00d83bf00d2025c28582c9026d006e2a184a7098e027c04e400b801e004c2a184c100c2))) (q (ReplayFast.packedGroup 5 0x7e000853b000a10d4013802500ee15fc1108227003e372430e8051009a0574266843707a202bc01485a3094205143ce841304d618dc01f401f804e14ec2bf822503a600040028435004a01dc0ce801e804f000400983770a76009c6a440098a7613ec25385cb0ab600242be4005886a08e401280010a76013c0028221092a15fa00ac015004500de11d801a806314ec2be8001002615fc24a8377004e13ec28083b8804f166c001802b0d610016034821f009d00061de8005004a0ef423080130a7600c42fe89ad0b3a166c2cf8001009218c40134031877a1184009853b0bfa0d7c0008d4f0076160a00fc025006d005628d800b088a0a4c0d78a39068e0422009c3dd002600441b94013803e140400a801f033a010c29d85010bda0b640098517006200de00d807914a221643ed89f300be08b45d28060802b145c0ae89f30526008a009c01f0a02010c0098573002a00f422a4013847a007c00981a5006d004e021853b0afe151c2f6853f0026011c280815d00ae1f6c4da83031531007e02183110016010c29d84a9098e04442c184630932178422f83430dfe0ebc00985ed0ba20c6405a801e808712a429d815a803b0c442034013801612a429d801d098e004c0218573056a115410f8044808712a418d4013886a17b40ac84a900a6145c009401d803a03fa01dc3bd098637bc12040378a02101a013c53d072d008e005895e8043002c28b82968027006c17640098436124a003c2650dd9001629d8b8a8003166c2e38001049e01342f6837b065100062fc85ed00760df40f98007043a002410084c3040a087c110838906ba35946e480011bba0214161808300ba03841d6802301ca0012004c0070b3e166c2c9859d0a86012419c861d00ce004c1098d610011004e10e807b040606e404140078b36171c2f6803b0a86001c108861500420e2c05840078bf2166c2c985ed0076150c2618007041e0e241cd8579043635946e480e1010e085c161807d043201ec277804b09b20af40f1400780c600ec2a181f3002600dc2f685f909860e446b2835d004e010c6ee8db1058601f40258097000e000403d82bd073e08c2021c2251b920382013cd4f0bf2130c1c8835d0086372404282c300fa012c04b800700020af418980268087372404140378bda17e426183911aca353c0a38055044e36741118037187630fc5fb824d1872304c26c808b008500de6ce803700c736c40318064806f17b42fc84c3072235946ee814700aa0df46d8808d012d004e6a78dad1b92000c161807d01060194047822702d6022407082230a1e0ea4009807a805f06941878315006e1a7200ac02507e2) (q (ReplayFast.packedGroup 4 0xc280800509f6016c00984f10002002c548852914f20d841a4895e80030014001850109f6016c278800100262b2c28b89ff0046153c09880590e65001600185010a2e002c22240038042002c29d8003000a164c00386970bf9001e2ad8003000a10dc22085d08007145c29d800d098e0004002843d1ad61424264847d086e110400480110006169c0128007024a101c000853b098e35ac12480f8802314ec00684c70002001421e801906861424264847d086e110400480250652169c18c80a4801b145c00684ad0956006c00284410732001422081ad11d1003600680110a76133c01a8005086e0024092800b01f100462cd853b05b2001422080010072057401984ab087a1614004853b024a268c26d81530fb5001600a80050022126c22f8009000200742028585025d007600a800901c500661dd84c8802b178400b853b002a131c19a80050936117c0008463093e0ec4004801303ae00640178a5f0fb6294442c85ab0ce10066328812e802b002425584ad025a0062004c005000214ec02880091b921324202859b0b461654016857506e100266e4804d005600a42d1826b0a0200242bc801c80130014028849f024609b4280815d00810016242800504760b3401840058002004c0028009086a14ec0138d5d09e2007c01b801500b5) (ReplayFast.packedGroup 2 0x3c002829300020a6428b89f28003008428b8001000a0a4c2808b79000627d40a089ea800b001401182ab0016145c49f40058042002c4b0800f000214044ab8b79008e11cc001c53b0a02178426d8623000a071c0dd800319f9001668181d103b233dc6e48ca0800737241954001802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23062 : (runProg 6 (evenMask 217) (s23062,get4 s23062 0) p23062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s23062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z5607 u127 127),Z1103,Z1103⟩,⟨Z2212,(R Z6336 u80 80),Z2212,Z2212⟩,Z3229⟩,⟨⟨(R u7 Z337 7),Z5283,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1389 u92 92),(R (R Z5690 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6716 u80 80),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3707⟩,⟨⟨(R u28 Z549 28),Z5379,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1612 28),(R Z5787 u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u114 Z2703 114),Z7627,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4313⟩,⟨⟨Z777,(R Z5486 u109 109),Z777,Z777⟩,⟨(R Z1945 u46 46),Z5980,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2929 u128 128),Z4898⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5214 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5628 u109 109),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2248,Z6444,Z2248,Z2248⟩,Z3372⟩,⟨⟨(R u65 Z422 65),Z5307,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1407 28),Z5713,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6815,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3756⟩,⟨⟨Z581,Z5409,Z581,Z581⟩,⟨(R u65 Z1689 65),(R Z5815 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2767,Z7843,Z2767,Z2767⟩,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u114 Z897 114),Z5516,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1986 7),Z6052,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5243,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R Z5652 u127 127),Z1235,Z1235⟩,⟨Z2287,Z6520,Z2287,Z2287⟩,Z3469⟩,⟨⟨Z477,(R (R Z5328 u36 36) u100 100),Z477,Z477⟩,⟨Z1469,(R Z5737 u127 127),Z1469,Z1469⟩,⟨(R u114 Z2599 114),Z7054,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3829⟩,⟨⟨Z631,(R Z5435 u109 109),Z631,Z631⟩,⟨(R u114 Z1758 114),Z5843,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u126 (R u114 Z2815 114) 126),Z4829⟩,⟨⟨(R u20 Z976 20),(R Z5550 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6168,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u57 Z3033 57),Z4976⟩⟩,⟨⟨⟨Z268,(R Z5260 u109 109),Z268,Z268⟩,⟨(R u28 Z1302 28),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2388 126),Z6640,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨Z515,(R (R Z5356 u36 36) u100 100),Z515,Z515⟩,⟨(R u62 Z1519 62),(R Z5764 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2646,(R Z7293 u80 80),Z2646,Z2646⟩,Z3873⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5453 u36 36) u100 100) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1879,(R Z5872 u127 127),Z1879,Z1879⟩,Z2878,(R (R (R Z4848 u36 36) u100 100) u127 127)⟩,⟨⟨(R Z1046 u23 23),(R Z5586 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2161 u46 46),Z6252,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z5009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5195,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,Z5612,Z1118,Z1118⟩,⟨Z2222,Z6356,Z2222,Z2222⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z5288 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,(R (R Z5699 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2459,(R Z6749 u80 80),Z2459,Z2459⟩,Z3715⟩,⟨⟨(R u28 Z554 28),Z5383,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5793 u109 109),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2729,Z7686,Z2729,Z2729⟩,Z4541⟩,⟨⟨Z783,Z5499,Z783,Z783⟩,⟨Z1954,Z6000,Z1954,Z1954⟩,(R u57 Z2939 57),(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5222,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1177 87),Z5634,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2255,Z6464,Z2255,Z2255⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R Z5311 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5718,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6881,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3786⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5416 u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1698 65),(R Z5820 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2780 62),Z4794⟩,⟨⟨(R u114 Z910 114),(R (R Z5521 u36 36) u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4950⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5247 u36 36) u100 100),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1265 121),(R (R Z5656 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2293 u100 100),Z6532,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3503⟩,⟨⟨Z481,Z5342,Z481,Z481⟩,⟨(R Z1495 u94 94),Z5747,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7069 u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3835⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5440,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1787 u36 36),Z5848,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2826,Z4835⟩,⟨⟨(R u20 Z980 20),(R Z5562 u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2086 57),Z6188,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121),(R Z4983 u109 109)⟩⟩,⟨⟨⟨Z290,Z5265,Z290,Z290⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5676 u36 36) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),Z6660,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3620⟩,⟨⟨Z522,(R (R Z5361 u36 36) u100 100),Z522,Z522⟩,⟨Z1557,Z5770,Z1557,Z1557⟩,⟨Z2662,Z7396,Z2662,Z2662⟩,Z3877⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5460,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1894,Z5906,Z1894,Z1894⟩,Z2894,(R Z4868 u109 109)⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,(R u62 (R u57 Z3130 57) 62),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u94 94),(R Z5617 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2236,Z6404,Z2236,Z2236⟩,Z3319⟩,⟨⟨(R u1 Z389 1),Z5293,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1398 28),(R (R Z5703 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6780 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u28 Z558 28),(R Z5390 u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5798,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2738,Z7728,Z2738,Z2738⟩,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R u1 Z830 1),Z5504,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,(R u57 Z2948 57),Z4924⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5233,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,Z5644,Z1197,Z1197⟩,⟨Z2271,Z6480,Z2271,Z2271⟩,Z3422⟩,⟨⟨Z459,(R (R Z5315 u36 36) u100 100),Z459,Z459⟩,⟨Z1447,(R Z5728 u109 109),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩,⟨⟨Z599,Z5420,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5829 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2792 62),(R (R Z4801 u36 36) u100 100)⟩,⟨⟨(R Z943 u23 23),(R (R Z5527 u36 36) u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2030,Z6100,Z2030,Z2030⟩,(R u57 Z3019 57),Z4955⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R Z5251 u36 36) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1274 121),(R (R Z5661 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6588,Z2310,Z2310⟩,Z3524⟩,⟨⟨Z485,Z5348,Z485,Z485⟩,⟨(R u62 Z1504 62),(R Z5751 u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2613,Z7158,Z2613,Z2613⟩,Z3858⟩,⟨⟨Z654,(R (R Z5444 u36 36) u100 100),Z654,Z654⟩,⟨Z1805,(R Z5852 u127 127),Z1805,Z1805⟩,Z2839,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R Z5571 u127 127),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u121 Z2117 121),Z6216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3069 u127 127),(R (R Z4993 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5270,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1346 28),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2404,Z6688,Z2404,Z2404⟩,Z3651⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5366,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1577 u23 23),Z5779,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2666,(R Z7483 u80 80),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u7 Z716 7),Z5466,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1918 u103 103) u109 109),Z5942,(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,(R Z2904 u64 64),(R Z4875 u127 127)⟩,⟨⟨(R Z1074 u69 69),(R (R Z5595 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2187 u122 122),Z6292,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3183 62),Z5025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5209,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5623,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,Z3333⟩,⟨⟨(R u1 Z405 1),(R Z5297 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R (R Z5707 u36 36) u100 100) u127 127),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2491,Z6801,Z2491,Z2491⟩,Z3739⟩,⟨⟨(R u28 Z565 28),Z5399,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1674 1),(R Z5810 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2744,Z7795,Z2744,Z2744⟩,Z4771⟩,⟨⟨(R u65 Z847 65),(R (R Z5509 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,Z6036,Z1975,Z1975⟩,(R u121 Z2957 121),Z4935⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5237,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1212 87),Z5648,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2278,Z6504,Z2278,Z2278⟩,Z3443⟩,⟨⟨Z470,Z5323,Z470,Z470⟩,⟨Z1458,Z5733,Z1458,Z1458⟩,⟨(R u114 Z2590 114),(R Z6933 u80 80),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3824⟩,⟨⟨Z620,Z5427,Z620,Z620⟩,⟨(R u114 Z1744 114),(R (R Z5834 u109 109) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u126 Z2807 126),(R (R Z4814 u36 36) u100 100)⟩,⟨⟨(R u20 Z971 20),(R Z5534 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2054,Z6120,Z2054,Z2054⟩,(R u57 Z3029 57),(R (R Z4967 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5256 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5665 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),Z6620,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3589⟩,⟨⟨Z491,(R (R Z5352 u36 36) u100 100),Z491,Z491⟩,⟨(R u62 Z1513 62),Z5756,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2632,Z7167,Z2632,Z2632⟩,Z3862⟩,⟨⟨Z683,(R (R Z5449 u36 36) u100 100),Z683,Z683⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5868 u127 127),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u87 Z2855 87),(R (R Z4844 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z5581,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z2131 u109 109),(R Z6236 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R Z3118 u122 122) u128 128),(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5275,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1378,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1378,Z1378⟩,⟨Z2413,Z6708,Z2413,Z2413⟩,Z3689⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5372 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5783,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u20 Z2684 20),Z7557,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3885⟩,⟨⟨(R u7 Z725 7),Z5477,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5964,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,Z2923,Z4885⟩,⟨⟨Z1088,Z5601,Z1088,Z1088⟩,⟨Z2194,(R Z6316 u80 80),Z2194,Z2194⟩,(R u126 Z3198 126),(R Z5041 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5053 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z5608,Z1105,Z1105⟩,⟨Z2217,(R Z6340 u80 80),Z2217,Z2217⟩,Z3230⟩,⟨⟨(R u7 Z339 7),(R Z5284 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1390 u92 92),(R (R Z5691 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6732,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3708⟩,⟨⟨Z551,Z5380,Z551,Z551⟩,⟨Z1614,(R Z5788 u127 127),Z1614,Z1614⟩,⟨(R (R Z2717 u84 84) u100 100),Z7630,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4369⟩,⟨⟨Z779,(R (R Z5487 u109 109) u127 127),Z779,Z779⟩,⟨(R Z1948 u46 46),Z5984,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2930 u128 128),Z4899⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5630 u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2249,Z6448,Z2249,Z2249⟩,Z3382⟩,⟨⟨(R u65 Z424 65),Z5308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5715,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2507,Z6816,Z2507,Z2507⟩,Z3759⟩,⟨⟨Z587,Z5413,Z587,Z587⟩,⟨(R u65 Z1692 65),(R Z5816 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2770,Z7844,Z2770,Z2770⟩,Z4789⟩,⟨⟨(R u114 Z899 114),Z5517,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121),Z4943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5244,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5653 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u100 100),Z6524,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3471⟩,⟨⟨Z478,(R Z5339 u127 127),Z478,Z478⟩,⟨Z1470,Z5743,Z1470,Z1470⟩,⟨(R u114 Z2602 114),Z7055,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3830⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5436,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1760 u100 100),Z5844,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u114 Z2816 114) 126),(R Z4830 u109 109)⟩,⟨⟨(R u20 Z977 20),(R Z5558 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6172,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u57 Z3034 57),(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z269,Z5261,Z269,Z269⟩,⟨Z1313,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1313,Z1313⟩,⟨(R u126 Z2390 126),Z6644,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨Z517,(R (R Z5358 u36 36) u100 100),Z517,Z517⟩,⟨(R u62 Z1520 62),(R Z5766 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2649,(R Z7294 u80 80),Z2649,Z2649⟩,Z3874⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5454,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1885,Z5878,Z1885,Z1885⟩,Z2881,Z4852⟩,⟨⟨(R Z1047 u23 23),(R (R Z5587 u36 36) u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z2162 u46 46),Z6260,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3124,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5196 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),Z5613,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2223,Z6376,Z2223,Z2223⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z5289 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1395 28),(R (R Z5700 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2463,Z6760,Z2463,Z2463⟩,Z3716⟩,⟨⟨Z555,Z5386,Z555,Z555⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5794 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2731,Z7702,Z2731,Z2731⟩,Z4603⟩,⟨⟨(R u1 Z817 1),Z5501,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,(R u57 Z2940 57),Z4921⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5223 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨Z2258,Z6468,Z2258,Z2258⟩,Z3388⟩,⟨⟨Z436,(R Z5312 u127 127),Z436,Z436⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5724 u127 127),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6887,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3787⟩,⟨⟨(R Z596 u92 92),(R Z5417 u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1700 65),(R Z5821 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2781 62),Z4795⟩,⟨⟨(R Z911 u84 84),(R (R Z5522 u36 36) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5248 u36 36) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1268 121),(R (R Z5658 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2294 u100 100),Z6576,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3505⟩,⟨⟨Z482,Z5343,Z482,Z482⟩,⟨(R Z1496 u94 94),Z5748,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7073 u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3837⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5441,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1788 u36 36),(R Z5849 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2827,Z4836⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R Z5563 u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u57 Z2089 57),Z6192,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3058 121),Z4987⟩⟩,⟨⟨⟨Z291,Z5266,Z291,Z291⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5677 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2396 u109 109),Z6664,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3632⟩,⟨⟨Z523,(R (R (R Z5362 u36 36) u100 100) u127 127),Z523,Z523⟩,⟨Z1560,Z5771,Z1560,Z1560⟩,⟨Z2663,(R Z7398 u80 80),Z2663,Z2663⟩,Z3878⟩,⟨⟨(R u7 Z707 7),Z5462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1895,Z5910,Z1895,Z1895⟩,(R Z2899 u64 64),Z4869⟩,⟨⟨(R u87 Z1053 87),(R (R Z5591 u36 36) u100 100),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z2183 u122 122),Z6280,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5021 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5205,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),Z5620,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2238,Z6408,Z2238,Z2238⟩,Z3322⟩,⟨⟨(R u1 Z392 1),Z5294,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R (R (R Z5704 u36 36) u100 100) u127 127),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6789 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u28 Z560 28),(R Z5393 u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1659,Z5799,Z1659,Z1659⟩,⟨Z2740,Z7731,Z2740,Z2740⟩,Z4749⟩,⟨⟨(R u65 Z840 65),(R Z5505 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,(R u121 Z2954 121),(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5234 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,Z5645,Z1198,Z1198⟩,⟨Z2272,Z6484,Z2272,Z2272⟩,Z3425⟩,⟨⟨Z461,Z5316,Z461,Z461⟩,⟨Z1449,(R Z5729 u109 109),Z1449,Z1449⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩,⟨⟨Z606,Z5421,Z606,Z606⟩,⟨Z1706,(R (R Z5831 u109 109) u127 127),Z1706,Z1706⟩,(R u126 Z2800 126),Z4809⟩,⟨⟨Z958,(R (R Z5529 u36 36) u100 100),Z958,Z958⟩,⟨Z2044,Z6104,Z2044,Z2044⟩,(R u57 Z3020 57),Z4962⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5253 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6592,Z2313,Z2313⟩,Z3528⟩,⟨⟨Z486,Z5349,Z486,Z486⟩,⟨(R u62 Z1507 62),(R Z5752 u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2614,Z7163,Z2614,Z2614⟩,Z3859⟩,⟨⟨Z657,(R (R Z5445 u36 36) u100 100),Z657,Z657⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5864,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R Z2849 u23 23),(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z5577,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u121 Z2119 121),Z6220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071,(R (R (R Z4994 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5272,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1347 28),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2407,Z6692,Z2407,Z2407⟩,Z3663⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5369,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1579 u23 23),Z5780,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2671,Z7490,Z2671,Z2671⟩,Z3882⟩,⟨⟨(R u7 Z719 7),Z5468,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5950,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,Z2910,(R Z4876 u109 109)⟩,⟨⟨Z1076,(R (R Z5596 u36 36) u100 100),Z1076,Z1076⟩,⟨(R Z2188 u122 122),(R Z6300 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u62 Z3192 62),(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5210 u36 36) u100 100),Z35,Z35⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5624 u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,Z3335⟩,⟨⟨(R u65 Z415 65),Z5303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1404 28),(R Z5709 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6803,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3741⟩,⟨⟨(R u28 Z566 28),Z5400,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1675 1),Z5811,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2745,Z7833,Z2745,Z2745⟩,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z859,Z5511,Z859,Z859⟩,⟨Z1976,Z6040,Z1976,Z1976⟩,(R u121 Z2958 121),Z4938⟩⟩,⟨⟨⟨Z87,(R Z5239 u109 109),Z87,Z87⟩,⟨(R u87 Z1217 87),(R Z5649 u127 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2280,Z6508,Z2280,Z2280⟩,Z3445⟩,⟨⟨Z472,Z5324,Z472,Z472⟩,⟨Z1459,Z5734,Z1459,Z1459⟩,⟨(R u114 Z2592 114),(R Z6937 u80 80),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3826⟩,⟨⟨Z621,Z5429,Z621,Z621⟩,⟨(R u114 Z1746 114),(R Z5835 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u126 (R u114 Z2809 114) 126),(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5538,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z2055 u36 36),Z6124,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3030 57),Z4968⟩⟩,⟨⟨⟨Z247,(R (R (R Z5257 u36 36) u100 100) u127 127),Z247,Z247⟩,⟨Z1288,(R (R Z5668 u36 36) u100 100),Z1288,Z1288⟩,⟨(R Z2320 u46 46),Z6628,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3591⟩,⟨⟨Z493,(R (R Z5353 u36 36) u100 100),Z493,Z493⟩,⟨(R u62 Z1515 62),Z5759,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2634,Z7171,Z2634,Z2634⟩,Z3863⟩,⟨⟨Z685,(R (R Z5450 u36 36) u100 100),Z685,Z685⟩,⟨(R (R Z1817 u67 67) u103 103),Z5869,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u87 Z2858 87),(R (R Z4845 u36 36) u100 100)⟩,⟨⟨Z1023,Z5582,Z1023,Z1023⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5000 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5276 u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1379,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z1379,Z1379⟩,⟨Z2423,Z6712,Z2423,Z2423⟩,Z3690⟩,⟨⟨Z546,(R Z5374 u109 109),Z546,Z546⟩,⟨Z1606,Z5784,Z1606,Z1606⟩,⟨(R u114 Z2693 114),Z7561,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3886⟩,⟨⟨Z770,(R Z5481 u109 109),Z770,Z770⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z5968,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R Z2925 u128 128),Z4887⟩,⟨⟨Z1098,Z5603,Z1098,Z1098⟩,⟨Z2198,(R Z6324 u80 80),Z2198,Z2198⟩,(R u126 Z3207 126),Z5047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5055 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5609 u109 109),Z1108,Z1108⟩,⟨Z2220,(R Z6348 u80 80),Z2220,Z2220⟩,Z3231⟩,⟨⟨(R u7 Z340 7),(R Z5285 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u92 92),(R (R (R Z5692 u36 36) u100 100) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z6733 u80 80),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3710⟩,⟨⟨(R u28 Z552 28),(R Z5381 u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1618 28),(R Z5791 u109 109),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2722,Z7631,Z2722,Z2722⟩,(R (R (R Z4481 u36 36) u100 100) u109 109)⟩,⟨⟨Z780,Z5490,Z780,Z780⟩,⟨(R Z1950 u46 46),Z5988,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2935 57),(R Z4900 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5218,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5631 u109 109) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2252,Z6452,Z2252,Z2252⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R Z5309 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5716 u127 127),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u57 Z2518 57),Z6837,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5414 u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5818 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2772,Z7847,Z2772,Z2772⟩,Z4790⟩,⟨⟨(R u114 Z908 114),Z5519,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u7 Z1990 7),Z6057,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121),(R Z4944 u109 109)⟩⟩,⟨⟨⟨Z141,Z5245,Z141,Z141⟩,⟨(R u57 Z1242 57),(R (R Z5654 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2290 u100 100),Z6525,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3472⟩,⟨⟨Z479,(R (R Z5340 u36 36) u100 100),Z479,Z479⟩,⟨Z1472,Z5744,Z1472,Z1472⟩,⟨(R u114 Z2605 114),Z7059,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3831⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5438,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1765,(R Z5846 u127 127),Z1765,Z1765⟩,(R u126 Z2818 126),Z4833⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R Z5559 u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z6176 u80 80),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u121 Z3046 121),(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨Z270,Z5263,Z270,Z270⟩,⟨Z1322,(R (R Z5673 u36 36) u100 100),Z1322,Z1322⟩,⟨(R u126 Z2391 126),Z6652,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3611⟩,⟨⟨Z518,(R (R Z5359 u36 36) u100 100),Z518,Z518⟩,⟨Z1553,(R (R Z5767 u109 109) u127 127),Z1553,Z1553⟩,⟨Z2660,(R Z7298 u80 80),Z2660,Z2660⟩,Z3875⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5457,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1888,(R Z5894 u80 80),Z1888,Z1888⟩,Z2882,(R Z4858 u127 127)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5588 u36 36) u100 100),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2164,Z6264,Z2164,Z2164⟩,(R u62 (R u57 Z3125 57) 62),(R Z5013 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5197,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),Z5615,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2230,Z6392,Z2230,Z2230⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z5290 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6764 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R u28 Z556 28),Z5387,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5795 u109 109) u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2732,Z7724,Z2732,Z2732⟩,(R Z4707 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5502 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,(R u57 Z2945 57),Z4922⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5227 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1193 20),(R Z5637 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2261,Z6472,Z2261,Z2261⟩,Z3390⟩,⟨⟨Z440,Z5313,Z440,Z440⟩,⟨(R u28 Z1413 28),(R Z5725 u109 109),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6888,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3789⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5418,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1701 65),(R (R Z5822 u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2786 62),Z4796⟩,⟨⟨(R u20 Z921 20),(R (R (R Z5524 u36 36) u100 100) u109 109),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2972 57) 62),Z4952⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R Z5249 u36 36) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1270 121),(R (R Z5659 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2306,Z6580,Z2306,Z2306⟩,Z3519⟩,⟨⟨Z483,(R Z5344 u109 109),Z483,Z483⟩,⟨(R Z1497 u94 94),(R Z5749 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7123,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3839⟩,⟨⟨Z652,(R Z5442 u127 127),Z652,Z652⟩,⟨(R Z1790 u36 36),Z5850,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2830,(R Z4837 u127 127)⟩,⟨⟨(R u20 Z982 20),(R (R Z5565 u109 109) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2095 57),Z6200,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3059 121),Z4989⟩⟩,⟨⟨⟨Z292,(R Z5267 u127 127),Z292,Z292⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5678 u36 36) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,Z3642⟩,⟨⟨Z529,Z5363,Z529,Z529⟩,⟨Z1566,Z5772,Z1566,Z1566⟩,⟨Z2664,(R Z7441 u80 80),Z2664,Z2664⟩,Z3879⟩,⟨⟨(R u7 Z710 7),(R Z5463 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,Z5918,Z1897,Z1897⟩,(R Z2900 u64 64),Z4871⟩,⟨⟨Z1058,(R (R Z5593 u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z2185 u122 122),Z6284,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 (R u121 Z3155 121) 126),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5621,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2239,Z6416,Z2239,Z2239⟩,Z3323⟩,⟨⟨(R u1 Z398 1),Z5295,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1401 28),(R (R Z5705 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2482,Z6793,Z2482,Z2482⟩,Z3737⟩,⟨⟨(R u28 Z563 28),(R Z5395 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1663 1),Z5800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2741,Z7732,Z2741,Z2741⟩,(R Z4750 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5507 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1973,Z6028,Z1973,Z1973⟩,(R u121 Z2955 121),Z4927⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5235 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1200 20),(R Z5646 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2274,Z6492,Z2274,Z2274⟩,Z3427⟩,⟨⟨Z467,(R Z5319 u109 109),Z467,Z467⟩,⟨Z1450,(R Z5730 u109 109),Z1450,Z1450⟩,⟨(R u121 Z2550 121),Z6923,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806⟩,⟨⟨Z609,(R Z5423 u109 109),Z609,Z609⟩,⟨Z1712,(R Z5832 u109 109),Z1712,Z1712⟩,(R u126 (R u114 Z2803 114) 126),Z4811⟩,⟨⟨(R u87 Z961 87),(R (R Z5530 u36 36) u100 100),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2052 u36 36),Z6108,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3021 57),Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5254 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5663 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u46 46),Z6600,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3531⟩,⟨⟨Z488,Z5350,Z488,Z488⟩,⟨(R u62 Z1509 62),(R Z5753 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2619,Z7164,Z2619,Z2619⟩,Z3860⟩,⟨⟨Z663,(R (R (R Z5446 u36 36) u100 100) u109 109),Z663,Z663⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5865 u127 127),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R Z2850 u23 23),(R (R (R Z4841 u36 36) u100 100) u109 109)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z5578,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u121 Z2123 121),Z6224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u28 Z3091 28),(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5273,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1349 28),(R (R (R Z5683 u36 36) u100 100) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2409,Z6700,Z2409,Z2409⟩,Z3675⟩,⟨⟨(R Z543 u67 67),Z5370,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1580,Z5781,Z1580,Z1580⟩,⟨(R u20 Z2673 20),Z7496,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3883⟩,⟨⟨(R u7 Z720 7),Z5469,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5956,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2911,(R Z4880 u109 109)⟩,⟨⟨Z1077,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1077,Z1077⟩,⟨Z2189,(R Z6304 u80 80),Z2189,Z2189⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z5032 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5625 u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2245,Z6436,Z2245,Z2245⟩,Z3341⟩,⟨⟨(R u65 Z418 65),Z5304,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5710,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6807,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3754⟩,⟨⟨Z574,Z5401,Z574,Z574⟩,⟨(R u1 Z1677 1),Z5812,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2757,Z7834,Z2757,Z2757⟩,Z4773⟩,⟨⟨Z864,(R Z5513 u109 109),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z6044 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2959 121),Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5240,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1223,Z5650,Z1223,Z1223⟩,⟨Z2281,Z6512,Z2281,Z2281⟩,Z3447⟩,⟨⟨Z473,Z5325,Z473,Z473⟩,⟨Z1461,Z5735,Z1461,Z1461⟩,⟨(R u114 Z2596 114),Z7031,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3827⟩,⟨⟨Z623,(R Z5430 u127 127),Z623,Z623⟩,⟨(R u114 Z1755 114),(R (R Z5836 u109 109) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u126 Z2812 126),Z4827⟩,⟨⟨(R u20 Z973 20),Z5546,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2070,Z6128,Z2070,Z2070⟩,(R u57 Z3031 57),(R Z4971 u109 109)⟩⟩,⟨⟨⟨Z259,Z5258,Z259,Z259⟩,⟨(R u28 Z1291 28),(R (R Z5669 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2321,Z6632,Z2321,Z2321⟩,Z3596⟩,⟨⟨Z503,(R (R Z5354 u36 36) u100 100),Z503,Z503⟩,⟨(R u62 Z1516 62),(R Z5761 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2635,(R Z7198 u80 80),Z2635,Z2635⟩,Z3866⟩,⟨⟨Z687,(R (R Z5451 u36 36) u100 100),Z687,Z687⟩,⟨Z1871,(R Z5870 u127 127),Z1871,Z1871⟩,(R u87 Z2864 87),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨Z1032,(R Z5583 u127 127),Z1032,Z1032⟩,⟨(R Z2157 u46 46),Z6244,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z5001 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5277 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5688 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2425,Z6713,Z2425,Z2425⟩,Z3691⟩,⟨⟨Z547,Z5375,Z547,Z547⟩,⟨(R u28 Z1607 28),(R Z5785 u127 127),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u114 Z2694 114),Z7564,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4033⟩,⟨⟨Z771,(R Z5483 u109 109),Z771,Z771⟩,⟨Z1924,(R Z5972 u80 80),Z1924,Z1924⟩,(R Z2926 u128 128),(R Z4888 u127 127)⟩,⟨⟨Z1101,Z5604,Z1101,Z1101⟩,⟨Z2206,(R Z6328 u80 80),Z2206,Z2206⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z5050 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5193,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z5610,Z1114,Z1114⟩,⟨Z2221,Z6352,Z2221,Z2221⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z5287 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1392 u92 92),(R (R Z5698 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,Z6744,Z2454,Z2454⟩,Z3713⟩,⟨⟨Z553,(R Z5382 u109 109),Z553,Z553⟩,⟨(R u28 Z1623 28),(R Z5792 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2723,Z7682,Z2723,Z2723⟩,(R (R Z4495 u36 36) u100 100)⟩,⟨⟨Z782,(R Z5493 u127 127),Z782,Z782⟩,⟨Z1951,Z5996,Z1951,Z1951⟩,(R u57 Z2936 57),(R Z4902 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5221 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5633,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2254,Z6460,Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u65 Z428 65),Z5310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1410 28),(R Z5717 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6874,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3763⟩,⟨⟨(R Z594 u80 80),Z5415,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5819 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2774 62),(R Z4791 u109 109)⟩,⟨⟨(R u114 Z909 114),(R Z5520 u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u122 122),Z4945⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5246 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1248 57),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u100 100),Z6528,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3501⟩,⟨⟨Z480,Z5341,Z480,Z480⟩,⟨Z1487,(R Z5746 u127 127),Z1487,Z1487⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7068 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3833⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5439,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1779,Z5847,Z1779,Z1779⟩,Z2825,Z4834⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z5561 u109 109),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,(R u121 Z3047 121),Z4981⟩⟩,⟨⟨⟨Z271,Z5264,Z271,Z271⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5675 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),Z6656,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨Z519,(R (R Z5360 u36 36) u100 100),Z519,Z519⟩,⟨Z1554,Z5769,Z1554,Z1554⟩,⟨Z2661,Z7392,Z2661,Z2661⟩,Z3876⟩,⟨⟨(R Z703 u94 94),Z5459,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1893,Z5898,Z1893,Z1893⟩,Z2888,Z4866⟩,⟨⟨(R u87 Z1050 87),(R (R Z5589 u36 36) u100 100),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2173,Z6268,Z2173,Z2173⟩,(R u62 (R u57 Z3129 57) 62),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5200 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),(R Z5616 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,Z6400,Z2233,Z2233⟩,Z3318⟩,⟨⟨Z387,(R (R Z5291 u109 109) u127 127),Z387,Z387⟩,⟨(R u28 Z1397 28),(R (R Z5702 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6779 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3722⟩,⟨⟨Z557,(R Z5389 u127 127),Z557,Z557⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5797,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2735,Z7727,Z2735,Z2735⟩,Z4738⟩,⟨⟨(R u1 Z828 1),Z5503,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1965,Z6012,Z1965,Z1965⟩,(R u57 Z2947 57),Z4923⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1195 20),Z5643,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2269,Z6476,Z2269,Z2269⟩,Z3413⟩,⟨⟨Z456,Z5314,Z456,Z456⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5727 u109 109),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u121 Z2544 121),Z6892,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5419 u36 36) u100 100),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1703 65),(R Z5828 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2787 62),(R Z4798 u127 127)⟩,⟨⟨(R u20 Z926 20),(R (R Z5525 u36 36) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),Z6092,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z5250 u36 36) u100 100) u109 109),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u121 Z1271 121),(R (R Z5660 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,Z6584,Z2308,Z2308⟩,Z3522⟩,⟨⟨Z484,Z5347,Z484,Z484⟩,⟨(R Z1498 u94 94),Z5750,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7127,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3854⟩,⟨⟨Z653,(R (R Z5443 u36 36) u100 100),Z653,Z653⟩,⟨Z1791,(R Z5851 u127 127),Z1791,Z1791⟩,Z2836,(R (R Z4838 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z5570,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u121 Z2112 121),Z6212,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3060 121),(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5269 u109 109),Z293,Z293⟩,⟨Z1341,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1341,Z1341⟩,⟨Z2402,Z6680,Z2402,Z2402⟩,Z3645⟩,⟨⟨Z535,Z5364,Z535,Z535⟩,⟨(R Z1574 u23 23),(R Z5773 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2665,(R Z7458 u80 80),Z2665,Z2665⟩,Z3880⟩,⟨⟨(R u7 Z713 7),(R Z5465 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1903,Z5930,Z1903,Z1903⟩,(R Z2902 u64 64),Z4874⟩,⟨⟨(R u87 Z1064 87),(R (R Z5594 u36 36) u100 100),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2186 u122 122),Z6288,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 (R u121 Z3157 121) 126),Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5208,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5622,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2241,Z6424,Z2241,Z2241⟩,Z3328⟩,⟨⟨(R u1 Z404 1),Z5296,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2485,Z6795,Z2485,Z2485⟩,Z3738⟩,⟨⟨Z564,(R (R Z5396 u109 109) u127 127),Z564,Z564⟩,⟨(R u1 Z1672 1),Z5809,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2743,Z7791,Z2743,Z2743⟩,Z4768⟩,⟨⟨(R u65 Z845 65),(R Z5508 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,Z6032,Z1974,Z1974⟩,(R u121 Z2956 121),Z4933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1210 87),Z5647,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2275,Z6500,Z2275,Z2275⟩,Z3428⟩,⟨⟨Z469,Z5320,Z469,Z469⟩,⟨Z1455,(R (R Z5731 u109 109) u127 127),Z1455,Z1455⟩,⟨(R u121 Z2551 121),(R Z6932 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩,⟨⟨Z615,Z5426,Z615,Z615⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5833 u109 109),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u126 Z2806 126),(R Z4812 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5531 u36 36) u100 100) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2053 u36 36),(R Z6112 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3022 57),Z4966⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5255 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5664 u36 36) u100 100) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),Z6604,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3570⟩,⟨⟨Z490,(R Z5351 u127 127),Z490,Z490⟩,⟨(R u62 Z1510 62),Z5754,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2629,Z7166,Z2629,Z2629⟩,Z3861⟩,⟨⟨(R Z675 u46 46),(R (R Z5447 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5866,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2852,(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R u20 Z989 20),(R Z5580 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2125 121),Z6232,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3092 u64 64),(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5274,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1358,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1358,Z1358⟩,⟨Z2411,Z6704,Z2411,Z2411⟩,Z3677⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5371,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u87 Z1584 87),(R Z5782 u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u20 Z2675 20),Z7498,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3884⟩,⟨⟨(R u7 Z722 7),(R Z5472 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z5960,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,Z2916,(R (R Z4882 u109 109) u127 127)⟩,⟨⟨Z1079,Z5598,Z1079,Z1079⟩,⟨Z2190,(R Z6308 u80 80),Z2190,Z2190⟩,(R u126 Z3197 126),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5212,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5627 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2246,Z6440,Z2246,Z2246⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R Z5306 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1406 28),Z5712,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6813,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3755⟩,⟨⟨Z576,(R Z5402 u127 127),Z576,Z576⟩,⟨(R u1 Z1678 1),(R Z5813 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2766,Z7837,Z2766,Z2766⟩,(R Z4783 u127 127)⟩,⟨⟨(R u20 Z875 20),Z5514,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1984 7),Z6048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2960 121),(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5242,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5651 u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2284,Z6516,Z2284,Z2284⟩,Z3456⟩,⟨⟨Z476,Z5327,Z476,Z476⟩,⟨Z1464,Z5736,Z1464,Z1464⟩,⟨(R u114 Z2598 114),(R Z7038 u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3828⟩,⟨⟨Z625,(R (R Z5431 u36 36) u100 100),Z625,Z625⟩,⟨(R u114 Z1757 114),(R (R Z5837 u109 109) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 Z2813 126),Z4828⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z5549,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6148,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u57 Z3032 57),Z4975⟩⟩,⟨⟨⟨Z267,Z5259,Z267,Z267⟩,⟨(R u28 Z1300 28),(R (R Z5670 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2386 126),Z6636,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3606⟩,⟨⟨Z514,(R (R (R Z5355 u36 36) u100 100) u109 109),Z514,Z514⟩,⟨(R u62 Z1518 62),(R Z5763 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2645,Z7284,Z2645,Z2645⟩,Z3868⟩,⟨⟨Z696,(R (R Z5452 u36 36) u100 100),Z696,Z696⟩,⟨Z1873,(R Z5871 u127 127),Z1873,Z1873⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R Z1044 u23 23),(R Z5585 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2159 u46 46),Z6248,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R Z3121 u92 92) u122 122),Z5008⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5278,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1388 u92 92),(R (R Z5689 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2427,Z6715,Z2427,Z2427⟩,Z3696⟩,⟨⟨Z548,Z5378,Z548,Z548⟩,⟨(R u28 Z1611 28),Z5786,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2697,Z7586,Z2697,Z2697⟩,Z4069⟩,⟨⟨Z774,(R Z5484 u109 109),Z774,Z774⟩,⟨Z1928,Z5976,Z1928,Z1928⟩,(R Z2928 u128 128),Z4894⟩,⟨⟨Z1102,Z5606,Z1102,Z1102⟩,⟨Z2207,(R Z6332 u80 80),Z2207,Z2207⟩,Z3228,Z5051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23062 ok23062)
