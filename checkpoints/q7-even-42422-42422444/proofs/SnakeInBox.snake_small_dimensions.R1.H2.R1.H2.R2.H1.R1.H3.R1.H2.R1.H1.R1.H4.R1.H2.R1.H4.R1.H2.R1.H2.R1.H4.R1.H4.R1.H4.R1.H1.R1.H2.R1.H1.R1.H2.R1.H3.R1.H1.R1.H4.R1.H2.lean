import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s20689 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265006121918684200988) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 1117010367546851414) (lf 3288670245) (lf 3288670245)) (node (lf 12544182333624451366932) (lf 7305586267904576503816) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277119)) (node (node (lf 1155085) (lf 1026920781873709096) (lf 1155085) (lf 1155085)) (node (lf 1080961228892078224) (lf 1035933475868033088) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825498701915) (lf 7305703369191469744150) (lf 69825498701915) (lf 69825498701915)) (lf 116557292929035)) (node (node (lf 117110136283283) (lf 7896161321232462676012) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953567408) (lf 1035945568885227606) (lf 12953567408) (lf 12953567408)) (node (lf 130857723248842) (lf 8191246185913173721150) (lf 130857723248842) (lf 130857723248842)) (lf 105565330604043)) (node (node (lf 1581213) (lf 98964502954036) (lf 1581213) (lf 1581213)) (node (lf 44535388921869) (lf 1103490770289606676) (lf 44535388921869) (lf 44535388921869)) (lf 16577781975) (lf 1008923973604081750))) (node (node (node (lf 1335435) (lf 8265096193911231774748) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 125356540412004) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490133)) (node (node (lf 81605370723245044590002182) (lf 954855485617012776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187621) (lf 126450683035720) (lf 3557187621) (lf 3557187621)) (node (lf 15101321425) (lf 7969885237237047148570) (lf 15101321425) (lf 15101321425)) (lf 1008892084880637963)) (node (node (lf 12282159251) (lf 1035927981933772852) (lf 12282159251) (lf 12282159251)) (node (lf 55530505183301) (lf 1080987063388209242) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574823) (lf 8781650087062056714310) (lf 69826572574823) (lf 69826572574823)) (lf 12214952062)) (node (node (lf 15235113123) (lf 954865387798429754) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1103500666297057306) (lf 6376005711) (lf 6376005711)) (lf 3482023) (lf 1117015862219309152))) (node (node (node (lf 13221568645) (lf 8412724189696705167388) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 105561572573248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 8191237149027105013768) (lf 66526426882133) (lf 66526426882133)) (lf 3424615)) (node (node (lf 5435957257) (lf 1116985074618417192) (lf 5435957257) (lf 5435957257)) (node (lf 8120705077) (lf 954875279644983372) (lf 8120705077) (lf 8120705077)) (node (lf 195719848542244) (lf 7305703377987562766374) (lf 195719848542244) (lf 195719848542244)) (lf 1026913083077722152)) (node (node (lf 50031738740763) (lf 963869282075738164) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687899719) (lf 1117015861346893920) (lf 56630687899719) (lf 56630687899719)) (lf 16175177937) (lf 1035933476740448320)) (node (node (lf 125905692598437) (lf 105565331112000) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843418185) (lf 1103512761730449446) (lf 62127843418185) (lf 62127843418185)) (lf 3162391) (lf 8412471988117571960860))) (node (node (node (lf 1122313) (lf 7527082322370501181480) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 8265105220901695832128) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885013) (lf 8191246158425383026700) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 10134659219) (lf 8855247897879028072492) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 963886876946251860) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 7969786166841337839658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954862086377865268)) (node (node (lf 4228112411) (lf 8412670159695316156468) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (lf 1728691) (lf 1008918473160097803)) (node (node (lf 10847144907794660253702) (lf 1080976072969683020) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1080987069898653840) (lf 1103512763743715396) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195179) (lf 954863187030343708)))) (node (node (node (node (lf 286739) (lf 918820090991411228) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 126456051843162) (lf 11342766245) (lf 11342766245)) (node (lf 1098995421161226388) (lf 8781325793804024987656) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162439)) (node (node (lf 81000833945388945089052676) (lf 100066833449000) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1008918473160097864) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418591) (lf 7969849206241004863510) (lf 69825364418591) (lf 69825364418591)) (lf 100066028216348)) (node (node (lf 14295408773) (lf 1008900880974168108) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 8486511197877514797142) (lf 13356277955) (lf 13356277955)) (node (lf 130857051963562) (lf 7674737355146901635140) (lf 130857051963562) (lf 130857051963562)) (lf 116560447463508)) (node (node (lf 1843345) (lf 1008905281033994292) (lf 1843345) (lf 1843345)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (lf 206716307161176) (lf 123154362794074))) (node (node (node (lf 1597603) (lf 9150539909450900865052) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 131953610178672) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441649815) (lf 7231916385199915925512) (lf 119311441649815) (lf 119311441649815)) (lf 3490135)) (node (node (lf 1695889) (lf 918826689000734760) (lf 1695889) (lf 1695889)) (node (lf 134152566751396) (lf 1026943867054456904) (lf 134152566751396) (lf 134152566751396)) (node (lf 6913040483) (lf 7674593222366639472676) (lf 6913040483) (lf 6913040483)) (lf 1035913685262712860)) (node (node (lf 118209782145171) (lf 864790089333997620) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 1117018059967332442) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175194319) (lf 8781650096957661364312) (lf 16175194319) (lf 16175194319)) (lf 105562176553024)) (node (node (lf 55528357437477) (lf 1080966177365033018) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 1103490771363348516) (lf 14027448523) (lf 14027448523)) (lf 3260681) (lf 1080989264223535204))) (node (node (node (lf 11074183301) (lf 1008892086894460956) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 8412634137495366893632) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 8781541966586139164680) (lf 53332287332425) (lf 53332287332425)) (lf 3375473)) (node (node (lf 11879456909) (lf 9150611973642008690728) (lf 11879456909) (lf 11879456909)) (node (lf 171531867521076) (lf 1035940071327088716) (lf 171531867521076) (lf 171531867521076)) (node (lf 15906676901) (lf 7969849215037097885734) (lf 15906676901) (lf 15906676901)) (lf 810742500255236140)) (node (node (lf 711654513434574986) (lf 1035926877187407924) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 1117018060370149476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811091) (lf 105562176995392)) (node (node (lf 99517413499013) (lf 12214550600) (lf 99517413499013) (lf 99517413499013)) (node (lf 101553310987325458780586000) (lf 1103490772168654896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293463) (lf 774704903854850076))) (node (node (node (lf 9740205152082650513412) (lf 8264952085320225423400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91880723694654925561987088) (lf 9150548936441364922432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 794715) (lf 7969849205141493235732) (lf 794715) (lf 794715)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 100067101442092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893935505438) (lf 1080980466318393428) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16712081639) (lf 7305793455477668479024) (lf 16712081639) (lf 16712081639)) (lf 1008905281637974068)) (node (node (lf 1302683) (lf 954862085505450036) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 1103512759717183496) (lf 48933166948361) (lf 48933166948361)) (lf 2007253) (lf 116557561413716)) (node (node (lf 127005875314855) (lf 116560447094868) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430150867) (lf 1103496271471706186) (lf 14430150867) (lf 14430150867)) (lf 3178801) (lf 1035927980323160092)))) (node (node (node (node (lf 1138821) (lf 918820091930968092) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1026943872557416544) (lf 11879653541) (lf 11879653541)) (node (lf 48934106587159) (lf 6125057697579801018376) (lf 48934106587159) (lf 48934106587159)) (lf 3342663)) (node (node (lf 112711552835717) (lf 7896071247040891846696) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 1008922871206674504) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926440472734) (lf 7674737329858134196246) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 85770967253020)) (node (node (lf 117110136348821) (lf 864791196093382708) (lf 117110136348821) (lf 117110136348821)) (node (lf 14161600707) (lf 8855464093750886432854) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 8191327254005001420868) (lf 1941677) (lf 1941677)) (lf 12214550539)) (node (node (lf 2885984291) (lf 1026919679543509044) (lf 2885984291) (lf 2885984291)) (node (lf 1062963875027697860) (lf 1103489670912180246) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1999084) (lf 136348502523994))) (node (node (node (lf 2483101701) (lf 9150548916650155622428) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1116994970223067194) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8191327264458147414166) (lf 8781442887394336833544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375461)) (node (node (lf 1695879) (lf 954855486019764264) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 123153758814280) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 7969849213937586257956) (lf 15369789603) (lf 15369789603)) (lf 810740301231980584)) (node (node (lf 14563860629) (lf 864790090541957172) (lf 14563860629) (lf 14563860629)) (node (lf 125907840311429) (lf 8486529217773582450784) (lf 125907840311429) (lf 125907840311429)) (lf 1974385) (lf 954868683447631936)) (node (node (lf 88255274414891845003001860) (lf 954868686333313088) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198023) (lf 1103512761596231716) (lf 13893198023) (lf 13893198023)) (lf 3195149) (lf 126452897923174))) (node (node (node (lf 73735) (lf 6641602578033813061672) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 7896161332227578953792) (lf 4228243499) (lf 4228243499)) (node (lf 123709622509781) (lf 8781623031379431981064) (lf 123709622509781) (lf 123709622509781)) (lf 3482023)) (node (node (lf 14026940553) (lf 819754099771080748) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 8486511192379956658252) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 7674737338654227218470) (lf 61029808136231) (lf 61029808136231)) (lf 100067638149131)) (node (node (lf 15944730714125) (lf 918833286070501428) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 1103464381204840456) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007267) (lf 125353654517832)) (node (node (lf 8412490009117514285188) (lf 131953610063944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132505178595533) (lf 1103492972131467326) (lf 132505178595533) (lf 132505178595533)) (lf 3195173) (lf 7822230220953321111580))) (node (node (node (lf 106507) (lf 837769597523804200) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 1116998268757950528) (lf 132503030833321) (lf 132503030833321)) (node (lf 794709) (lf 8191327227616722354196) (lf 794709) (lf 794709)) (lf 3187075)) (node (node (lf 46732801122309) (lf 1080963977670688812) (lf 46732801122309) (lf 46732801122309)) (node (lf 864796144299327646) (lf 8486511196778003169364) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16175112361) (lf 8191246178216592326704) (lf 16175112361) (lf 16175112361)) (lf 1035926879402246196)) (node (node (lf 10671579287) (lf 8855401024664405458996) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 1103473177566429196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147495) (lf 1026937272601968724)) (node (node (lf 8486322021408760414342) (lf 1080980471016194132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 1103512765085892696) (lf 14430134419) (lf 14430134419)) (lf 3473717) (lf 7822257242551085383708)))) (node (node (node (node (lf 1204359) (lf 8855355975473992138780) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123157517156448) (lf 1400875) (lf 1400875)) (node (lf 52232641470535) (lf 7969732104954111623176) (lf 52232641470535) (lf 52232641470535)) (lf 3162443)) (node (node (lf 7527046286980976582794) (lf 8855301938875533361192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 1008923970718318664) (lf 12282388627) (lf 12282388627)) (node (lf 122609909481630) (lf 8781650060673777647638) (lf 122609909481630) (lf 122609909481630)) (lf 963856091224653852)) (node (node (lf 1252017190627065862) (lf 963870387895713844) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1613893) (lf 1080981566769725526) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 7969930297422576746566) (lf 15906676941) (lf 15906676941)) (lf 131953610252400)) (node (node (lf 11476983971) (lf 1080962875072053300) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027648652) (lf 1103512760656707606) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1720444884563509310) (lf 1026943869671735392))) (node (node (node (lf 2483200005) (lf 1035913683048022044) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1008911876090298432) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 7969849198544423469064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506533)) (node (node (lf 1140957193) (lf 9150539916047970631720) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161174) (lf 8412670172889455689804) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1859779) (lf 7969885242734605287460) (lf 1859779) (lf 1859779)) (lf 92368037019688)) (node (node (lf 1777813) (lf 8855301945472603127860) (lf 1777813) (lf 1777813)) (node (lf 1026937276495052932) (lf 8855473106447699329120) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 202317723467824) (lf 1008911878976176192)) (node (node (lf 99517413499043) (lf 1026926280371372096) (lf 99517413499043) (lf 99517413499043)) (node (lf 16040714439) (lf 1103492970520854566) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 7084306414808068325404))) (node (node (node (lf 1122439) (lf 9150359772062875484200) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 8486457142587358347328) (lf 7449600047) (lf 7449600047)) (node (lf 15101272279) (lf 7969786150348663422988) (lf 15101272279) (lf 15101272279)) (lf 3391859)) (node (node (lf 1204243) (lf 810742496966901804) (lf 1204243) (lf 1204243)) (node (lf 104466155454634) (lf 1080976069211586636) (lf 104466155454634) (lf 104466155454634)) (node (lf 13208400242012120989734) (lf 7969930279830390702118) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 98965106786356)) (node (node (lf 10537312397) (lf 9150503893848021368884) (lf 10537312397) (lf 10537312397)) (node (lf 44535120453701) (lf 1103475376321282056) (lf 44535120453701) (lf 44535120453701)) (lf 2023635) (lf 9060728904)) (node (node (lf 1368103) (lf 963882482657837132) (lf 1368103) (lf 1368103)) (node (lf 132505178579089) (lf 1103490773510832196) (lf 132505178579089) (lf 132505178579089)) (lf 3227943) (lf 9150395794262824747036))) (node (node (node (lf 1155211) (lf 954863187835650088) (lf 1155211) (lf 1155211)) (node (lf 132504104607913) (lf 8486529200181396406336) (lf 132504104607913) (lf 132504104607913)) (node (lf 696349) (lf 7674593214670058078230) (lf 696349) (lf 696349)) (lf 3383707)) (node (node (lf 12147925139) (lf 9150449846254446313516) (lf 12147925139) (lf 12147925139)) (node (lf 105015844192414) (lf 9150611997831264501844) (lf 105015844192414) (lf 105015844192414)) (node (lf 131956832239784) (lf 7674728344649111994430) (lf 131956832239784) (lf 131956832239784)) (lf 1116991672963498036)) (node (node (lf 1302685) (lf 1026919677798596660) (lf 1302685) (lf 1302685)) (node (lf 13758980291) (lf 1103500665357533196) (lf 13758980291) (lf 13758980291)) (lf 7986798679) (lf 1117009265149542484)) (node (node (lf 22542605918217) (lf 1008923976489762902) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 7231790284410349322248) (lf 46734814781461) (lf 46734814781461)) (lf 3277113) (lf 7527136358968959959068))))) (node (node (node (node (node (lf 286725) (lf 8412580074508629049372) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 117659959017558) (lf 2751766537) (lf 2751766537)) (node (lf 1098997070630109380) (lf 7674521149379438624776) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309887)) (node (node (lf 24740957921293) (lf 1035927981128466472) (lf 24740957921293) (lf 24740957921293)) (node (lf 1080969475564863632) (lf 9150666030031676768320) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825498701911) (lf 7969786155846221561878) (lf 69825498701911) (lf 69825498701911)) (lf 123154362793995)) (node (node (lf 12147990677) (lf 954857685043019820) (lf 12147990677) (lf 12147990677)) (node (lf 1597507) (lf 1117010363385856086) (lf 1597507) (lf 1597507)) (node (lf 130857723248810) (lf 8781541996272953114686) (lf 130857723248810) (lf 130857723248810)) (lf 105565331218496)) (node (node (lf 1843357) (lf 8412724202890844700724) (lf 1843357) (lf 1843357)) (node (lf 42336231399437) (lf 1103492969312894996) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943) (lf 1026938372113596502))) (node (node (node (lf 1597579) (lf 8412670146501176623132) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 1080990366620844134) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 103367511405016791359471638) (lf 7674593206973476683784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3359063)) (node (node (lf 1187979) (lf 1026913080728682536) (lf 1187979) (lf 1187979)) (node (lf 3557187605) (lf 131948912263240) (lf 3557187605) (lf 3557187605)) (node (lf 15101272273) (lf 8191327230915257237530) (lf 15101272273) (lf 15101272273)) (lf 1008892087766876188)) (node (node (lf 14429642899) (lf 1080963978207559732) (lf 14429642899) (lf 14429642899)) (node (lf 55531042054213) (lf 1117015860944044122) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 8191327260602071187536) (lf 69826438291503) (lf 69826438291503)) (lf 1008908580172857402)) (node (node (lf 8338730055520019054755) (lf 963872587053187130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 1103473179177041956) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 123154363039840))) (node (node (node (lf 10000375941) (lf 8486511165991677591580) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 7822338327135587500096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348809) (lf 7674737322161552801800) (lf 53332287348809) (lf 53332287348809)) (lf 3457383)) (node (node (lf 5436219409) (lf 8412724196293774934056) (lf 5436219409) (lf 5436219409)) (node (lf 8120606761) (lf 8855401037858544992332) (lf 8120606761) (lf 8120606761)) (node (lf 1603336999258325028) (lf 7969786164642314584102) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1026913083346157608)) (node (node (lf 85231410240267290920763402) (lf 98962086887476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 8855473108646722584676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177905) (lf 1080969472745799744)) (node (node (lf 99517145063557) (lf 112162400469064) (lf 99517145063557) (lf 99517145063557)) (node (lf 62128917192781) (lf 1103486373719425066) (lf 62128917192781) (lf 62128917192781)) (lf 3211543) (lf 8855193845887406506012))) (node (node (node (lf 9740061023700435124228) (lf 7822230227550390878248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446957) (lf 8412679173491640680512) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950553) (lf 8191327223218675843084) (lf 16711950553) (lf 16711950553)) (lf 3375481)) (node (node (lf 10403094675) (lf 9150395803058917769260) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 1008922871206723668) (lf 69823350956091) (lf 69823350956091)) (node (lf 16175128805) (lf 7969849217236121141290) (lf 16175128805) (lf 16175128805)) (lf 963869285364187188)) (node (node (lf 4228112407) (lf 8486457135990288580660) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 1103496267042521096) (lf 48933166964745) (lf 48933166964745)) (lf 1108019663920054450) (lf 1008918476045942860)) (node (node (lf 10847144907794593103878) (lf 1117004869988712524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1103496271203270726) (lf 1728595) (lf 1728595)) (lf 3391789) (lf 963870386285101084)))) (node (node (node (node (lf 548899) (lf 954848888547246108) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 131953610063962) (lf 11879653543) (lf 11879653543)) (node (lf 1098997070629994644) (lf 7305604282303086018568) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211591)) (node (node (lf 81000834017446539126980612) (lf 864783492264230952) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 112158642372680) (lf 3557187619) (lf 3557187619)) (node (lf 123710025162959) (lf 8191210135125922136086) (lf 123710025162959) (lf 123710025162959)) (lf 100066027339787)) (node (node (lf 14295670933) (lf 9150593961442522431532) (lf 14295670933) (lf 14295670933)) (node (lf 13624713411) (lf 8855446079352376918102) (lf 13624713411) (lf 13624713411)) (node (lf 1974509) (lf 7969885260326791331908) (lf 1974509) (lf 1974509)) (lf 116560447496276)) (node (node (lf 1843393) (lf 8486529193584326639668) (lf 1843393) (lf 1843393)) (node (lf 130306155323589) (lf 1103473178237517846) (lf 130306155323589) (lf 130306155323589)) (lf 16712130777) (lf 123151745499147))) (node (node (node (lf 7158066364012550996100) (lf 954848891365916700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 136351656689784) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 7305703361494888349704) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 1302667) (lf 8412634124301227360296) (lf 1302667) (lf 1302667)) (node (lf 134152566751380) (lf 1035951066443415624) (lf 134152566751380) (lf 134152566751380)) (node (lf 15504023779) (lf 7969741127546529169444) (lf 15504023779) (lf 15504023779)) (lf 1116978478555529244)) (node (node (lf 118209782210711) (lf 7527136372163099492404) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182403) (lf 1117019159478976602) (lf 125908377182403) (lf 125908377182403)) (lf 132507192058063) (lf 105562444988480)) (node (node (lf 55528894308389) (lf 102266796228666) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448519) (lf 1103492970386636836) (lf 14027448519) (lf 14027448519)) (lf 3293449) (lf 1117018061242564708))) (node (node (node (lf 13221666949) (lf 9150611967044938924060) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 8486421113790339317824) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 7969930263337716285448) (lf 66526963769429) (lf 66526963769429)) (lf 3408241)) (node (node (lf 14026940557) (lf 9150666016837537234984) (lf 14026940557) (lf 14026940557)) (node (lf 171531867521064) (lf 1080976068271882316) (lf 171531867521064) (lf 171531867521064)) (node (lf 15369543845) (lf 7305793449980110340134) (lf 15369543845) (lf 15369543845)) (lf 864785695783780396)) (node (node (lf 837755303000948874) (lf 1116991671688036404) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 98531217821735768159698950) (lf 1117019159881777254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811059) (lf 116557292929096)) (node (node (lf 125906229502117) (lf 123157516910664) (lf 125906229502117) (lf 125906229502117)) (node (lf 101553901283135817486237712) (lf 1103496269726875696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326231) (lf 8264916049926136627228))) (node (node (node (lf 11342520453) (lf 8412526037910170271784) (lf 11342520453) (lf 11342520453)) (node (lf 91882494649641645491159056) (lf 963875881829974080) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 745557) (lf 7305793440084505690132) (lf 745557) (lf 745557)) (lf 3473785)) (node (node (lf 1220629) (lf 100067101589548) (lf 1220629) (lf 1220629)) (node (lf 106115691405495) (lf 1117009263874228308) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175128745) (lf 7674728336952530599984) (lf 16175128745) (lf 16175128745)) (lf 1008905281906409524)) (node (node (lf 1302679) (lf 8265105214304626065460) (lf 1302679) (lf 1302679)) (node (lf 48933703852041) (lf 1103463281961631756) (lf 48933703852041) (lf 48933703852041)) (lf 2007221) (lf 1008922873824018516)) (node (node (lf 127005875298467) (lf 1008922876978135124) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 1103500669920936016) (lf 14295916739) (lf 14295916739)) (lf 3244337) (lf 1080963976596946972)))) (node (node (node (node (lf 1204357) (lf 8265060165114212745244) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 1035951071812173920) (lf 11342749833) (lf 11342749833)) (node (lf 52232775721031) (lf 6493992579054663139336) (lf 52232775721031) (lf 52232775721031)) (lf 3408201)) (node (node (lf 112711552966797) (lf 864783493472190504) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1117009263874179144) (lf 12148170899) (lf 12148170899)) (node (lf 123160269340830) (lf 7969885235038023893014) (lf 123160269340830) (lf 123160269340830)) (lf 918820095219302428)) (node (node (lf 117110136283269) (lf 100067638313012) (lf 117110136283269) (lf 117110136283269)) (node (lf 15235342531) (lf 9150611998930776129622) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 8781623064364780814404) (lf 16175177957) (lf 16175177957)) (lf 123157517230176)) (node (node (lf 2886000675) (lf 8855473082258443518004) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 1103490770423824406) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826438225983) (lf 136348770959450))) (node (node (node (lf 4630585349) (lf 963856090620674076) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 1035930177333149754) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9076798002144061571222) (lf 7231979435594699227144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391845)) (node (node (lf 1695903) (lf 8265096200508301541416) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 1117018059967332424) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892579) (lf 7305793448880598712356) (lf 1892579) (lf 1892579)) (lf 100066833522728)) (node (node (lf 1237129) (lf 8265006135112823734324) (lf 1237129) (lf 1237129)) (node (lf 125908377182341) (lf 8855464099248444571744) (lf 125908377182341) (lf 125908377182341)) (lf 62129856716849) (lf 963875882433953856)) (node (node (lf 95119098552483) (lf 963875885588070464) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966972619) (lf 1103478676869480486) (lf 14966972619) (lf 14966972619)) (lf 3244301) (lf 136348502573176))) (node (node (node (lf 188423) (lf 819749701456068648) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 954868680159297600) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043093) (lf 8781650052977196253192) (lf 136903762043093) (lf 136903762043093)) (lf 3506545)) (node (node (lf 1450129) (lf 7084360466799689891884) (lf 1450129) (lf 1450129)) (node (lf 1414164371814629402) (lf 9150593979034708475980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219142) (lf 7969885243834116915238) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 837768495797583924)) (node (node (lf 1946378261) (lf 8265060178308352278580) (lf 1946378261) (lf 1946378261)) (node (lf 1035941177349128326) (lf 1103466580228128776) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007251) (lf 126452897726536)) (node (node (lf 8412526037914533249156) (lf 136351656640584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 132506252353743) (lf 1103496270666399806) (lf 132506252353743) (lf 132506252353743)) (lf 3260709) (lf 810733700873879580))) (node (node (node (lf 221195) (lf 864791195288076328) (lf 221195) (lf 221195)) (node (lf 132504104607917) (lf 8412724209487914467392) (lf 132504104607917) (lf 132504104607917)) (node (lf 794701) (lf 7231862349700968775702) (lf 794701) (lf 794701)) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 100067101884460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565935583414) (lf 8855446078252865290324) (lf 105565935583414) (lf 105565935583414)) (node (lf 16711983273) (lf 7969930285327948841008) (lf 16711983273) (lf 16711983273)) (lf 1035926879670681652)) (node (node (lf 12819095707) (lf 9150548929844295155764) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 1103486371706159116) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147479) (lf 1035944471588290644)) (node (node (lf 1035927981128999046) (lf 1117009268035223636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 963886882651390098) (lf 7305541231908302716936) (lf 963886882651390098) (lf 963886882651390098)) (lf 3522869) (lf 837755298638151708)))) (node (node (node (node (lf 1335431) (lf 9150503880653881835548) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 1035953270835429476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 52232641470487) (lf 8191093033839028895752) (lf 52232641470487) (lf 52232641470487)) (lf 3244369)) (node (node (lf 253969) (lf 9150449844055423057960) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 1117010363385823304) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 7969741122048971030554) (lf 1843297) (lf 1843297)) (lf 85771235835932)) (node (node (lf 10256777031044682629126) (lf 100067638460468) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 46734143692867) (lf 1117010363788755030) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676909) (lf 8191291226307494019142) (lf 15906676909) (lf 15906676909)) (lf 136351656763512)) (node (node (lf 12013854883) (lf 1116991672091082804) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 1103472078994309146) (lf 1695823) (lf 1695823)) (lf 3162371) (lf 1035951068658057312))) (node (node (node (lf 9463472261) (lf 1080949679992815644) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1026926274868215872) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (lf 3539301)) (node (node (lf 3288473613) (lf 9150548923247225389096) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 8486457149184428113996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859747) (lf 8191246171619522560036) (lf 1859747) (lf 1859747)) (lf 954855489039663144)) (node (node (lf 1777801) (lf 9150449850652492824628) (lf 1777801) (lf 1777801)) (node (lf 8412670172895966150788) (lf 9150621011627589025888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194349) (lf 1026926277217255488)) (node (node (lf 125905692565667) (lf 1035933479626129472) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1103496269055787046) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 7822176177757792567324))) (node (node (node (lf 1237127) (lf 819754099502645288) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 8855392024062220468288) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 7969849200743446724620) (lf 16711885015) (lf 16711885015)) (lf 3473779)) (node (node (lf 1543675923) (lf 8264952087519248678956) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454618) (lf 963886874530332756) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577847527) (lf 8191291208715307974694) (lf 16577847527) (lf 16577847527)) (lf 98965375221812)) (node (node (lf 86321998758028) (lf 7896161325630509187124) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (lf 2023603) (lf 954875280517398604)) (node (node (lf 10846892702916925472774) (lf 112162400583756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1080987069898670284) (lf 1103492972534120516) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3260711) (lf 864791194482769948))) (node (node (node (lf 1269899) (lf 963870387090407464) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 8855464081656258527296) (lf 132504104607889) (lf 132504104607889)) (node (lf 630813) (lf 7969741119849947774998) (lf 630813) (lf 630813)) (lf 3408255)) (node (node (lf 14295408787) (lf 864785694911365164) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 1026937271729553492) (lf 1581121) (lf 1581121)) (node (lf 136354878750888) (lf 7969876249829001691198) (lf 136354878750888) (lf 136354878750888)) (lf 98965107228724)) (node (node (lf 1581215) (lf 1035926877187555380) (lf 1581215) (lf 1581215)) (node (lf 927853687049044106) (lf 1103512759985618956) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130791) (lf 116557293273172)) (node (node (lf 3288670247) (lf 1026938374999277654) (lf 3288670247) (lf 3288670247)) (node (lf 5973385237) (lf 7305577260705321746440) (lf 5973385237) (lf 5973385237)) (lf 3309881) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 548869) (lf 8855301932278463594524) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 123157516910682) (lf 3288670217) (lf 3288670217)) (node (lf 1098997070630109332) (lf 7969669054559328321544) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3350935)) (node (node (lf 24740957888517) (lf 1080963977402253352) (lf 24740957888517) (lf 24740957888517)) (node (lf 1080969475564830864) (lf 1116998269160849472) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 69825364451415) (lf 8191147084731138834454) (lf 69825364451415) (lf 69825364451415)) (lf 756690508365234204)) (node (node (lf 14295474325) (lf 8265096202707324796972) (lf 14295474325) (lf 14295474325)) (node (lf 4765294659) (lf 117656200626262) (lf 4765294659) (lf 4765294659)) (node (lf 130857723052202) (lf 7969930293024530235454) (lf 130857723052202) (lf 130857723052202)) (lf 12214919240)) (node (node (lf 15101075613) (lf 8855446060660679245876) (lf 15101075613) (lf 15101075613)) (node (lf 44535388872717) (lf 1103496267847827476) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871) (lf 1117010364392734806))) (node (node (node (lf 1335443) (lf 8486457122796149047324) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 126456052039782) (lf 1417261) (lf 1417261)) (node (lf 122610110881991) (lf 7969741112153366380552) (lf 122610110881991) (lf 122610110881991)) (lf 3424599)) (node (node (lf 1187975) (lf 1116985074618269736) (lf 1187975) (lf 1187975)) (node (lf 3557072917) (lf 136347495645256) (lf 3557072917) (lf 3557072917)) (node (lf 123709958062288) (lf 6494001601647080685604) (lf 123709958062288) (lf 123709958062288)) (lf 1026906486007955484)) (node (node (lf 12282224791) (lf 1116992775226589236) (lf 12282224791) (lf 12282224791)) (node (lf 55531042086981) (lf 123153758814298) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 8781623070961850581072) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1116994971229945914)) (node (node (lf 1351717) (lf 102266795933754) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1103478676735262756) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 1035953267681312868))) (node (node (node (lf 11074117765) (lf 8855446047466539712540) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 918839883140268096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 7969885227341442498568) (lf 66526963769431) (lf 66526963769431)) (lf 3162479)) (node (node (lf 9731940489) (lf 8855446054063609479208) (lf 9731940489) (lf 9731940489)) (node (lf 8120705065) (lf 963882478899740748) (lf 8120705065) (lf 8120705065)) (node (lf 195719848296484) (lf 8191147093527231856678) (lf 195719848296484) (lf 195719848296484)) (lf 1035920282332479528)) (node (node (lf 102814874558611) (lf 1008905279020531764) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16174948529) (lf 1116998269764829248)) (node (node (lf 125906229469349) (lf 116560447045704) (lf 125906229469349) (lf 125906229469349)) (node (lf 62128917192777) (lf 1103496269324222506) (lf 62128917192777) (lf 62128917192777)) (lf 3227927) (lf 9150341751067296202780))) (node (node (node (lf 9740205138888510980100) (lf 7896017203845363302440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695672337) (lf 8486466149786613104704) (lf 62125695672337) (lf 62125695672337)) (node (lf 1117015867454570708) (lf 7305586274501646270484) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408249)) (node (node (lf 10403111059) (lf 810742499382820908) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956079) (lf 1026937269984641108) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711999717) (lf 8191327239711350259754) (lf 16711999717) (lf 16711999717)) (lf 963869285632622644)) (node (node (lf 6375596055) (lf 8855392017465150701620) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 1103500665089097736) (lf 48933703852101) (lf 48933703852101)) (lf 2040053) (lf 1026932874555457612)) (node (node (lf 100616656707747) (lf 112162400878668) (lf 100616656707747) (lf 100616656707747)) (node (lf 5839167571) (lf 1103500669249847366) (lf 5839167571) (lf 5839167571)) (lf 3440941) (lf 100066027847708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880998428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 136351656640602) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 7674539163777948139528) (lf 1761367) (lf 1761367)) (lf 3260743)) (node (node (lf 112711552868493) (lf 7527136365566029725736) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 963886874261880904) (lf 12282405043) (lf 12282405043)) (node (lf 123710025162911) (lf 7305793441184017317910) (lf 123710025162911) (lf 123710025162911)) (lf 100066028249116)) (node (node (lf 99516339626117) (lf 9150666019036560490540) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235326147) (lf 9150593984532266614870) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 7969930296323065118788) (lf 1941733) (lf 1941733)) (lf 117659959091286)) (node (node (lf 1008911880251736208) (lf 8855464075059188760628) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 130306155323533) (lf 1103478675795738646) (lf 130306155323533) (lf 130306155323533)) (lf 136905708437720) (lf 123154631229530))) (node (node (node (lf 872488965) (lf 963856088204754972) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 954865381624414266) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 7674638242969750470664) (lf 122609976533143) (lf 122609976533143)) (lf 3490145)) (node (node (lf 1695883) (lf 9150503887250951602216) (lf 1695883) (lf 1695883)) (node (lf 1098977826827436180) (lf 1080987063388209224) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876195) (lf 7969759141945038684196) (lf 1876195) (lf 1876195)) (lf 1116978478823964700)) (node (node (lf 7896026205551422750854) (lf 7822284277342989189172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 1117024657037197402) (lf 125908377247941) (lf 125908377247941)) (lf 16040911055) (lf 918839886428602432)) (node (node (lf 55528894341157) (lf 105565330669632) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 1103496268921569316) (lf 14966989007) (lf 14966989007)) (lf 3326217) (lf 125353654730852))) (node (node (node (lf 13221798021) (lf 1026906485403975708) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 9150503900445091135552) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 8191291192222633558024) (lf 66526426865737) (lf 66526426865737)) (lf 3441009)) (node (node (lf 1187977) (lf 1080956278002286632) (lf 1187977) (lf 1187977)) (node (lf 1531963) (lf 1117004865827717196) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 7674728331454972461094) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954857688062918700)) (node (node (lf 837756402512576650) (lf 98964502806580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127008023044291) (lf 1103458883646619656) (lf 127008023044291) (lf 127008023044291)) (lf 1666396739890462770) (lf 117656804573256)) (node (node (lf 6641602578041397330052) (lf 125356540198984) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101553901350691461298454544) (lf 1103500667773452336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195163) (lf 819754098697338908))) (node (node (node (lf 11342585993) (lf 8855247895680004816936) (lf 11342585993) (lf 11342585993)) (node (lf 106114751766697) (lf 1008911876090445888) (lf 106114751766697) (lf 106114751766697)) (node (lf 745549) (lf 7969876226739257507860) (lf 745549) (lf 745549)) (lf 3506553)) (node (node (lf 46731190509573) (lf 1026920782142144556) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691372703) (lf 116556688998484) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711999657) (lf 7674737344151785357360) (lf 16711999657) (lf 16711999657)) (lf 1026919680147488820)) (node (node (lf 1564831) (lf 8412679166894570913844) (lf 1564831) (lf 1564831)) (node (lf 12101460473106039095364) (lf 1103464381473275916) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023543) (lf 1008922874092453972)) (node (node (lf 819747502366670982) (lf 1026937275487649876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14295916691) (lf 1103503968455868496) (lf 14295916691) (lf 14295916691)) (lf 3375413) (lf 1116992773615976476)))) (node (node (node (node (lf 1335429) (lf 8412634117704157593628) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 1080987068085960800) (lf 11879653513) (lf 11879653513)) (node (lf 52232775720983) (lf 7305649318299359805448) (lf 52232775720983) (lf 52232775720983)) (lf 3457353)) (node (node (lf 6346382602072256233604) (lf 8265006128515753967656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 116556688949320) (lf 12550856883) (lf 12550856883)) (node (lf 123160269275294) (lf 8191246163922941165590) (lf 123160269275294) (lf 123160269275294)) (lf 954848891969896476)) (node (node (lf 7822230220957683957892) (lf 918834391621926964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161633475) (lf 9150621006130030886998) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 7674755370644922777670) (lf 16175177933) (lf 16175177933)) (lf 125356540485732)) (node (node (lf 11208532131) (lf 1035926878798266420) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697804) (lf 1103496267982045206) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1720444884563640414) (lf 9060728922))) (node (node (node (lf 2483134469) (lf 1008892084881145884) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 954868679756546112) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076770979996205891734) (lf 7305766411889671651336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424613)) (node (node (lf 927828394321723526) (lf 8412670153098246389800) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 855784546461073558) (lf 954875277229064268) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504007363) (lf 8191237164420267802660) (lf 15504007363) (lf 15504007363)) (lf 100066832744459)) (node (node (lf 1777815) (lf 8412580087702768582708) (lf 1777815) (lf 1777815)) (node (lf 1026937276964839618) (lf 9150612004428334268512) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 202317723713616) (lf 963875882702389312)) (node (node (lf 99517145063587) (lf 105565330817088) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040714443) (lf 1103486373450989606) (lf 16040714443) (lf 16040714443)) (lf 3326221) (lf 6641584557038233780252))) (node (node (node (lf 319495) (lf 7084324435803647606824) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8265096213702441074752) (lf 4228243495) (lf 4228243495)) (node (lf 14564384981) (lf 7969732107153134878732) (lf 14564384981) (lf 14564384981)) (lf 3539313)) (node (node (lf 1712273) (lf 810742495758942252) (lf 1712273) (lf 1712273)) (node (lf 1414162721943142426) (lf 9150611993433217990732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012121219110) (lf 8191246172719034187814) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 864790093561856052)) (node (node (lf 10537361557) (lf 8412634130898297126964) (lf 10537361557) (lf 10537361557)) (node (lf 1035945575395639430) (lf 1103472077786349576) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007219) (lf 131950455947336)) (node (node (lf 8412526040113556504708) (lf 12214845512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353741) (lf 1103500668712976446) (lf 132506252353741) (lf 132506252353741)) (lf 3162407) (lf 8264952078723155656732))) (node (node (node (lf 352267) (lf 100066833006632) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 8855446067257749012544) (lf 132503030833297) (lf 132503030833297)) (node (lf 794653) (lf 7674584207470803320854) (lf 794653) (lf 794653)) (lf 3416479)) (node (node (lf 10182981059645083369476) (lf 864785691287486508) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565935583390) (lf 9150593983432754987092) (lf 105565935583390) (lf 105565935583390)) (node (lf 16712081577) (lf 8191327243009885143088) (lf 16712081577) (lf 16712081577)) (lf 1080962875676033076)) (node (node (lf 12819095703) (lf 963869284760207412) (lf 12819095703) (lf 12819095703)) (node (lf 12175256455500821782538) (lf 1103490769752735756) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 8523800679) (lf 1080980467862077524)) (node (node (lf 1384489) (lf 116560447389780) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (lf 3178809) (lf 8264979100320919928860)))) (node (node (node (node (lf 1597575) (lf 918820094346887196) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 1080989267109216356) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (lf 3342673)) (node (node (lf 385041) (lf 864783495888109608) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 117656200593480) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457315920) (lf 7969849208440028119066) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1008892084880637959)) (node (node (lf 1252047976952643590) (lf 1008906384169500724) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 55531042021443) (lf 1026943867054456922) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 8191327255104513048646) (lf 15906480301) (lf 15906480301)) (lf 136351656640523)) (node (node (lf 15235080355) (lf 864793395250855994) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 1103486372645683226) (lf 5436465227) (lf 5436465227)) (lf 3195139) (lf 1080987064931844192))) (node (node (node (lf 10000343173) (lf 1116978477548650524) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 1035933474257174592) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 7674728314962298044424) (lf 53332287348821) (lf 53332287348821)) (lf 3359079)) (node (node (lf 5435957261) (lf 1008898681950912552) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220062870) (lf 8855392030659290234956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 7969930278730879074340) (lf 1876069) (lf 1876069)) (lf 963862688294420520)) (node (node (lf 118757323341960) (lf 864790092957876276) (lf 118757323341960) (lf 118757323341960)) (node (lf 1026937276964839556) (lf 9150666047623862812768) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175194321) (lf 1026926277485690944)) (node (node (lf 99517413531813) (lf 1080969475899916352) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 1103500667102363686) (lf 1712209) (lf 1712209)) (lf 3195157) (lf 756690505345335324))) (node (node (node (lf 1368199) (lf 7084360464600666636328) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 9150539929242110165056) (lf 62125695688749) (lf 62125695688749)) (node (lf 136904298930389) (lf 7674737324360576057356) (lf 136904298930389) (lf 136904298930389)) (lf 3506547)) (node (node (lf 1812111379) (lf 8412526040109193527340) (lf 1812111379) (lf 1812111379)) (node (lf 104466155389082) (lf 8265105231896812109908) (lf 104466155389082) (lf 104466155389082)) (node (lf 16040911015) (lf 8191327237512327004198) (lf 16040911015) (lf 16040911015)) (lf 918833289358835764)) (node (node (lf 1302559) (lf 954862083089530932) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1103486371437723656) (lf 40136939708425) (lf 40136939708425)) (lf 1859795) (lf 112156226453515)) (node (node (lf 88859811084653856798556166) (lf 1008918478931624012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1080978823360118928) (lf 1103496271069052996) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3309863) (lf 100066027700252))) (node (node (node (lf 1400971) (lf 100066833154088) (lf 1400971) (lf 1400971)) (node (lf 864788446778294416) (lf 9150611986836148224064) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1826911) (lf 8191102048734865047574) (lf 1826911) (lf 1826911)) (lf 3441023)) (node (node (lf 99516339626131) (lf 954857684640268332) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592305) (lf 1035944470984310868) (lf 4362592305) (lf 4362592305)) (node (lf 136355549855912) (lf 7674737351848366751806) (lf 136355549855912) (lf 136355549855912)) (lf 102266796335162)) (node (node (lf 1843359) (lf 1080962874132348980) (lf 1843359) (lf 1843359)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 117656804606038)) (node (node (lf 26940786663433) (lf 1035945574254035030) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 6124994647185017716744) (lf 48933972254741) (lf 48933972254741)) (lf 3391803) (lf 7896071240443822080028))))) (node (node (node (node (node (lf 548871) (lf 9150449837458353291292) (lf 548871) (lf 548871)) (node (lf 97318121824421) (lf 125356540199002) (lf 97318121824421) (lf 97318121824421)) (node (lf 9002984002601856041108) (lf 8191029983444245594120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 1116992774421282856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 963882476215304264) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 7305766419586253045782) (lf 69825364418639) (lf 69825364418639)) (lf 810733703893778460)) (node (node (lf 12147925125) (lf 954857687458938924) (lf 12147925125) (lf 12147925125)) (node (lf 5033730115) (lf 8412724221582542372950) (lf 5033730115) (lf 5033730115)) (node (lf 129757540335786) (lf 8191327250706466537534) (lf 129757540335786) (lf 129757540335786)) (lf 12214952008)) (node (node (lf 1581201) (lf 9150593965840568942644) (lf 1581201) (lf 1581201)) (node (lf 5167947789) (lf 1103500665894404116) (lf 5167947789) (lf 5167947789)) (lf 2039929) (lf 117656804900950))) (node (node (node (lf 1597587) (lf 8855392004271011168284) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1117024661198012528) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 8191102041038283653128) (lf 122610110881943) (lf 122610110881943)) (lf 3473751)) (node (node (lf 1302673) (lf 7822338313941447966760) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 8456454216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1859683) (lf 7305658340891777351716) (lf 1859683) (lf 1859683)) (lf 1026906486276390940)) (node (node (lf 14429905047) (lf 100067638755380) (lf 14429905047) (lf 14429905047)) (node (lf 117111747289283) (lf 1080989262411497562) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175194343) (lf 8781650092559614853200) (lf 16175194343) (lf 16175194343)) (lf 102263642112058)) (node (node (lf 29140078370853) (lf 1035930181091246138) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 1103489671851704356) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 1035953267949748324))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 8265060184905422045248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882121) (lf 8191246156226359771144) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 1187981) (lf 9150593959243499175976) (lf 1187981) (lf 1187981)) (node (lf 171528109326376) (lf 1008918473160212556) (lf 171528109326376) (lf 171528109326376)) (node (lf 15906676933) (lf 8781442903887011250214) (lf 15906676933) (lf 15906676933)) (lf 1116985075893731368)) (node (node (lf 6862900449933387776138) (lf 1026919677798449204) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821732469624815622) (lf 1080989263351119972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1085498367919390896) (lf 1116998270033264704)) (node (node (lf 125905424130181) (lf 117659958689864) (lf 125905424130181) (lf 125905424130181)) (node (lf 62127843385361) (lf 1103500667370799146) (lf 62127843385361) (lf 62127843385361)) (lf 3277079) (lf 7822194192156302082076))) (node (node (node (lf 79791760605864921497911300) (lf 810740297943646248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 8855401031261475225664) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376087627) (lf 7305658332095684329492) (lf 6376087627) (lf 6376087627)) (lf 3424633)) (node (node (lf 14161207443) (lf 864791195556511788) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956063) (lf 1035944469373599828) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504023721) (lf 7969849220534656024624) (lf 15504023721) (lf 15504023721)) (lf 98965106933812)) (node (node (lf 6375858207) (lf 9150539922645040398388) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 1103503963624030216) (lf 44535120437257) (lf 44535120437257)) (lf 2007269) (lf 963886877550231636)) (node (node (lf 127004935774371) (lf 963886880704348244) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107619411) (lf 1103512763877933126) (lf 6107619411) (lf 6107619411)) (lf 3522861) (lf 1008906382558887964)))) (node (node (node (node (lf 1106053) (lf 1116978477548503068) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 12214845530) (lf 97318121808009) (lf 97318121808009)) (node (lf 48934106587207) (lf 7969687068957837836296) (lf 48934106587207) (lf 48934106587207)) (lf 3293511)) (node (node (lf 112710479093893) (lf 7822284270745919422504) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 116554273030216) (lf 12550840499) (lf 12550840499)) (node (lf 123160269340878) (lf 7674728322658879438870) (lf 123160269340878) (lf 123160269340878)) (lf 864776899690758172)) (node (node (lf 117108525670533) (lf 837769598329110580) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624729795) (lf 1008923972731666518) (lf 13624729795) (lf 13624729795)) (node (lf 1941709) (lf 8191291225207982391364) (lf 1941709) (lf 1941709)) (lf 12214919258)) (node (node (lf 2617548835) (lf 9150611980239078457396) (lf 2617548835) (lf 2617548835)) (node (lf 130305886822541) (lf 1103486372377247766) (lf 130305886822541) (lf 130305886822541)) (lf 2007277) (lf 125353654517850))) (node (node (node (lf 1409359877) (lf 8265105201110486532124) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458404) (lf 1008908577555562554) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9076798002144061571270) (lf 7969786148149640167432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 1302663) (lf 7896161319033439420456) (lf 1302663) (lf 1302663)) (node (lf 134152566636692) (lf 1117015860944044104) (lf 134152566636692) (lf 134152566636692)) (node (lf 15369789635) (lf 7969786163542802956324) (lf 15369789635) (lf 15369789635)) (lf 85770967695388)) (node (node (lf 1237141) (lf 7896071253637961613364) (lf 1237141) (lf 1237141)) (node (lf 117111747289221) (lf 136347898544218) (lf 117111747289221) (lf 117111747289221)) (lf 131957436235982) (lf 954868683179196480)) (node (node (lf 88253503491431971867082756) (lf 918839889314283584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730831) (lf 1103500666968145956) (lf 16040730831) (lf 16040730831)) (lf 3178765) (lf 1117019160485757030))) (node (node (node (lf 1105927) (lf 1035913684658733084) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 918839885556187200) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 8191327221019652587528) (lf 66526963769417) (lf 66526963769417)) (lf 3457393)) (node (node (lf 11879456905) (lf 1116985075021316136) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 8412724216084984234060) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 7969876236634862157862) (lf 1892455) (lf 1892455)) (lf 100067638829108)) (node (node (lf 1286173) (lf 7822338320538517733428) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1103463281693196296) (lf 127008023109831) (lf 127008023109831)) (lf 2023669) (lf 123154362794056)) (node (node (lf 8412526040113757855906) (lf 126456051843144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 123709085573325) (lf 1103512762401538096) (lf 123709085573325) (lf 123709085573325)) (lf 3178789) (lf 7527082315773431414812))) (node (node (node (lf 756683911430455428) (lf 810740300359565352) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390276241) (lf 1026926274868363328) (lf 97318390276241) (lf 97318390276241)) (node (lf 745501) (lf 7969885233938512265236) (lf 745501) (lf 745501)) (lf 3539321)) (node (node (lf 46732801187861) (lf 1035927981396901932) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911309471) (lf 8412724220483030745172) (lf 105015911309471) (lf 105015911309471)) (node (lf 16712081637) (lf 7969885249331675054128) (lf 16712081637) (lf 16712081637)) (lf 1026919680415924276)) (node (node (lf 1826975) (lf 8486466143189543338036) (lf 1826975) (lf 1826975)) (node (lf 12101460469257547055112) (lf 1103472078054785036) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8523817079) (lf 1026937272333533268)) (node (node (lf 1035920284480454790) (lf 1035944474742407252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 1103512764549021776) (lf 14430134467) (lf 14430134467)) (lf 3391797) (lf 100066028142620)))) (node (node (node (node (lf 1597573) (lf 8486421093999130017820) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 1117015865104990304) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48934106488855) (lf 7674584199774221926408) (lf 48934106488855) (lf 48934106488855)) (lf 3490121)) (node (node (lf 7526974222789667537028) (lf 8412580081105698816040) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 117653784674376) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926440472734) (lf 8191327228716233981974) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 954848892238331932)) (node (node (lf 1237015) (lf 954863188640956468) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 1035945570495938646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 7969903275824812474438) (lf 16175177901) (lf 16175177901)) (lf 126456052113510)) (node (node (lf 11476967587) (lf 9150666023434607001652) (lf 11476967587) (lf 11476967587)) (node (lf 1062962225558880396) (lf 1103500666028621846) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1720444884563640382) (lf 1026943869403299936))) (node (node (node (lf 4630618117) (lf 1026906483659063324) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 963875879145504832) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061472918) (lf 7674701293364533772296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457381)) (node (node (lf 1187857) (lf 8855392010868080934952) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 8265096220299510841420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007331) (lf 7674737337554715590692) (lf 15504007331) (lf 15504007331)) (lf 864783496760524840)) (node (node (lf 1220745) (lf 8486367063997741006900) (lf 1220745) (lf 1220745)) (node (lf 1026932878448541828) (lf 1026943868799320160) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 202317723713584) (lf 1008911878707740736)) (node (node (lf 125905424130211) (lf 1008911881861857344) (lf 125905424130211) (lf 125905424130211)) (node (lf 14966972615) (lf 1103489671985922086) (lf 14966972615) (lf 14966972615)) (lf 3162383) (lf 819747501627473948))) (node (node (node (lf 581639) (lf 774711500924616744) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 8412670166292385923136) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930391) (lf 7969759128750899150860) (lf 136904298930391) (lf 136904298930391)) (lf 3359091)) (node (node (lf 14027202705) (lf 7822230229749414133804) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 8855473095452583051340) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400238163494748198) (lf 8781541983078813581350) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 864790093830291508)) (node (node (lf 10537361549) (lf 8486421107193269551156) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575865442438) (lf 1103473177297993736) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023651) (lf 136348502523976)) (node (node (lf 8412526040113757855876) (lf 954875283403079756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 123709085556881) (lf 1103512763341062206) (lf 123709085556881) (lf 123709085556881)) (lf 3211559) (lf 8412526031313100505116))) (node (node (node (lf 614411) (lf 918834390816620584) (lf 614411) (lf 614411)) (node (lf 106114751733905) (lf 9150593972437638709312) (lf 106114751733905) (lf 106114751733905)) (node (lf 696397) (lf 7305658333195195957270) (lf 696397) (lf 696397)) (lf 3359103)) (node (node (lf 10537312403) (lf 7822284272944942678060) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550622) (lf 1008922873220038740) (lf 105565935550622) (lf 105565935550622)) (node (lf 136355549855972) (lf 7305793463174249873470) (lf 136355549855972) (lf 136355549855972)) (lf 1116991672695062580)) (node (node (lf 14966841503) (lf 1008905279020679220) (lf 14966841503) (lf 14966841503)) (node (lf 13893214411) (lf 1103496267310956556) (lf 13893214411) (lf 13893214411)) (lf 8523800663) (lf 1117009264881107028)) (node (node (lf 2751782949) (lf 117659958722646) (lf 2751782949) (lf 2751782949)) (node (lf 5704933445) (lf 7969624018563054534664) (lf 5704933445) (lf 5704933445)) (lf 3227961) (lf 864776895194464284)))) (node (node (node (node (lf 1204363) (lf 954848888949997596) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1117018064128245860) (lf 12550774955) (lf 12550774955)) (node (lf 103367511432038939215151174) (lf 7231871349203642138632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391829)) (node (node (lf 385055) (lf 918826688061177896) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 123151745499208) (lf 1482805) (lf 1482805)) (node (lf 15101321433) (lf 7674737332057157451802) (lf 15101321433) (lf 15101321433)) (lf 1008892087498440732)) (node (node (lf 10671546515) (lf 1026920782679015476) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 1035951066443415642) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 8781623065464292442182) (lf 1957999) (lf 1957999)) (lf 12214919294)) (node (node (lf 12013887651) (lf 102266795786298) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1103489671180615706) (lf 5436465223) (lf 5436465223)) (lf 3318163) (lf 1117015861950873696))) (node (node (node (lf 11074084997) (lf 85770363420700) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1116998268757803072) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 7969876220142187741192) (lf 48934106603593) (lf 48934106603593)) (lf 3408231)) (node (node (lf 3288473609) (lf 1080956277062582312) (lf 3288473609) (lf 3288473609)) (node (lf 4362510377) (lf 9150539935839179931724) (lf 4362510377) (lf 4362510377)) (node (lf 195719848542276) (lf 8191327236412815376420) (lf 195719848542276) (lf 195719848542276)) (lf 1008898684568207400)) (node (node (lf 50031738724379) (lf 954862082686779444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 1080987064327864416) (lf 1630279) (lf 1630279)) (lf 16175194289) (lf 1035933476472012864)) (node (node (lf 95119098552453) (lf 1116998272918945856) (lf 95119098552453) (lf 95119098552453)) (node (lf 53331750395977) (lf 1103503965637296166) (lf 53331750395977) (lf 53331750395977)) (lf 3277077) (lf 8264898035527627112476))) (node (node (node (lf 1630343) (lf 810740296735686696) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 954868682575216704) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 7969885229540465754124) (lf 15101272277) (lf 15101272277)) (lf 3539315)) (node (node (lf 1812127763) (lf 8486313016404165951532) (lf 1812127763) (lf 1812127763)) (node (lf 102816283967642) (lf 9150548947436481200212) (lf 102816283967642) (lf 102816283967642)) (node (lf 15503777959) (lf 8781623047872106397734) (lf 15503777959) (lf 15503777959)) (lf 954862086109429812)) (node (node (lf 2080595991) (lf 8265096207105371308084) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1103489669972656136) (lf 48933703852103) (lf 48933703852103)) (lf 1859763) (lf 112159514902604)) (node (node (lf 10847144904496058220550) (lf 1035940076695896140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1080987069898670224) (lf 1103500669115629636) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162411) (lf 918834390011314204))) (node (node (node (lf 1663115) (lf 1008906383364194344) (lf 1663115) (lf 1663115)) (node (lf 1080969475564863656) (lf 1026926276613275712) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332690034775) (lf 8781397859094644441110) (lf 53332690034775) (lf 53332690034775)) (lf 3473791)) (node (node (lf 117108525670547) (lf 1008900880974020652) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575601) (lf 1008923970718351446) (lf 12953575601) (lf 12953575601)) (node (lf 136355549839528) (lf 7969885257028256448574) (lf 136355549839528) (lf 136355549839528)) (lf 105565331185728)) (node (node (lf 1286289) (lf 1116991671688183860) (lf 1286289) (lf 1286289)) (node (lf 44535388921925) (lf 1103489670777962516) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743) (lf 1008923973335646294)) (node (node (lf 2751782921) (lf 1080981570527821910) (lf 2751782921) (lf 2751782921)) (node (lf 5704818709) (lf 7231799291609604079624) (lf 5704818709) (lf 5704818709)) (lf 3244351) (lf 864776896402423836))))))
set_option maxRecDepth 524288 in
private def p20689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76a6f8c28d055103ce06e80f29bdf143c2834dd980b637626f6c4a1031937ae17a8de985ee0a5416f4de782ee0eb26f2c1771a9d378e2978dd18966141a6e2c529016936a628a85908cf303840964675805e018a339c03f00dd03ce01c82a501e50c76256850683630c740d845c79b3e171c0f0467185120b42334c3390a320e522a0c5410b21198601483368cbf15942c8465d883a046a32dc37d079519462d380668c5318a432d40c5818a01ba323c4cb039d19161848338871b031c1c680968c87018c6cb8d9e857b075c2d58062856b0ad42ad82bc8373041c0dc464180e2371231ec05f1b510d1e0388dd080cf0144033406380a2018a034c05100d101960288064828701cc0a141db80aa076a045c0710115015e02b8346868b015c1a2408780e2021a1b9c07706e50d2e02b834a8693015c1a441df80aa077a0eec05503b9078602a81e08237014c08d411d80a604721b8c07706e10dd603b8374811301c4044421b80ea086a31ac6690c81189633486248c5f19a431a45e38cea178a2fbc6610bed16de33885b68b3719c42cd46198ce21912303c6710c3117ce30385f28bcf181c2f3462d8c5e18b2314c62f0c51188631786208c2f18bc30b46378ca2190a30ac6510c2918ae32886368b3b19e42ce461d8cf218f2302c6050c3917ee31585fa8bf3191c2fc400d8ce600322e8c6730ba1153632f854c8cb719742a646578cb615322cec6570a9900362ce800c8b37166c0064251859e058412882e89b1701546c54d9f81be014c6cf458d8afa16326a3c0d51a8d0dee03f837a855b15ac15641ed80ba07b20f8c05d03e107be02e81ee83e701740f9422380fa088a6a1c07d1a8510162b4840486a7017c1a9412d80b604b204bc079012d025603c8094813301e404c44cd8ace1332205c5690815101e2b48406880715a420144098ad21022155c56b05550abe2b582ae829301ec0a4414780f6051a0a5c07b02950d5602f835486af017c1ab435180be0d426aac56b1aa935461878d509bc312e40154ddf8a1e16426cec0bf1b390e361c685909b3305bc24c41fd83fa36626eec0d507b9180e31586028677009c19d4ddb804e004c19c42c781b60b1a037c05900dd083e01f820e9bb305ac05a45bb832a07420f1c05503c502862dd80a09b53035c6d443ad81ae0eb405a45bf8c8e16fa304c6090b45362e1278d8a9baf01f405a434384ea02d2002c05100ca00141a14dd580ba02d26e9c0d301693746016808a9b9f031c05a4dcd8b4e186a300c0a10b76191c30082e88b6f16dc0504dcb8a8a0f7a32cc6750cb215326ccc0bf000121c617188708bbb01440fc803100c500262d385ea80030144000862b0bba076c00480031b31000602885ab0b9200026e4c6470c01184630286109b8f14fc14245bd8b7a03ca6e2c0510172021c0328dc38b4e16ca2fec6750bf9370602c803d019e01ba2dac61d0c0a16d26dfc0c9047609f26d5c079019208ec6d54dbd887204d421746678cd2199a30fc6750c3d0b4e14482d29b7707a415b4db982ea0aea6dbc577090616626c3c16d05e935d60638d868cef19e433b8d748b7b16f433985a49b6b0ebc05a4db3877612522efc6710bbd36c60bb80b48bb319842ec45a78cc2169a6cec05503fa36722d8c6730b6136be69b86309b5b13046c8c54d1b2218c26d5c0450129178633985e09b530eac05a45b98b720282307c5dd0c56183a6d1c133042d04660298da28003018c00081189a8b00fc6a24da781be368a6d2c3a90169368e6d180a08b8b19842e24da38b76355c08c4d8780f205646c342c780a60a9416381190bea170633885c09b43018c6c4c0a11b12168a6cac16d016917566ca85d49b3f057c08c4d9d805e018a6cdc6710ba9173633985cc8c1319c430445c78b8e191c2ed4d998232018c6cbc5c11b2b19c42d14d938ce616f26c8c6790cad363e02981188b9f173c6c6c1910b3f0a9401c81ae83af167c2ee41cf839e00540eb4d8b8326076a134c269014217a46c4c6710b6d361e02180948c9f01740ca81ec87c30f842cb45a18b42193a6c2c56f0b2e34e669c85889b07005c01481cc829b01ec0a64d81876e12626bfc3b7094916362b484530b1906760cd819d0ac535f62308d5e9af715a42c84d79824e0aea6bbc5710b1135d62b785988bdf19d42f74d73820635be2b58d6e9ae315e41a0841e9adf0a341554d6d82ee0bd26b5c57f1abd35a62be856508b616326b3c1031acb159414782aa9ac715a41f48455020a10126b0c569051e042c1554d5f8aca16326aec3ad01aa02d26adc0d304f9188e33c862284f709ec05a453b8a7616426acc59507c314d433b86790c910f6e1ed80a907c110de1878436855315ac1544d578c8e171a6aac28f0551354e05680b10055354602f83b106a1353e1dd80b49a9b155c2ae84329a9705bc2484d49814a02bc0c64d4789420eb41ef420f80b2033c107806e9a8b0164109806e837303e40dc802a886f01fc1d8837a886310dc2ac8430871301fc18583888927017c1848352891f124c059848e87130e241d4837a9a8706641114d418cca18ce33a86329a7f154c69ec51d0b2134ee2b0855903d20aea69cc6631a6f19e433b4d3587d60fb40154d3384c614e2698cd31058a21fc222887a9a6326cc22289b69a5f0b144424d2d84c608ba695c34106d9) (ReplayFast.packedGroup 6 0x16ac02f80590c4e313c68e83611ad61c1235cc05f00b61e943a986bf0c4e10c435e84430d711d4e2d586271abe016c02f8431016215ec2bf84f50a5e1c343288c9906d61d543a985210eb1333609e81031a9131f62bf8e9e8f4b16ac02f805d00b6189c2188d1b199a33543d28c7c9a37016c02f843100b207fc623865106be1d3266dc3051bf91b5636a81ab0e7532d62be8cb4999b017c02e805906be0dac6104cc58dfe099c38c4cb580be016c1f484348ca3017c02d8059189e301c20b8c468b5716ac02f805b00b2189c2188651189e301c62384171ad61c32328c5ab0ca2357a64cc05f00b634a4690841719311e9620b874c8ca316ac313857b0afe1e9435984f50ca21c5a3d2c0b1014a01740ff820519b6372c6624627816202bc71f84968b57116c2d580b1015e017c02e8059092e194427a862719b6309c66a8545198a081474d46278b5602bc05884970ca213bc27a84cf08761e9430d854508c2189a3d2c05f00b2313468d81ff1d35194626780b1014a017c02e83df0a5e336c68d84d11a4d16ae2c58587016202bc052805f00ba016c02c801d001e118422d84970f4a0f7c6268cdb1a3619440ff82b50576333414a833905ea343c17d803306ba0b2c2d580688f4b0074007801b09ea13a427786c50e2e1d4c3b987a506723a7c19181d30de206ac65a4ea388c23a62750c23504f9390e28d81cb1c860aa274fc05d00b60a3415d4e9d88e21c2274dc6bd06821ae2618c05d186208141018ca49863017402c8c1d04023042313c01d001e0ce402c8e9b0c4e1dcc3d286c5064607ec0ff8c288c4f016431384d106821af40fd86c183fe30c2313ce9d0d7a1aec36083e5064635c41b686150c4d3a7602f805903f607fc6154e9b80be016435c875303f607fc61884d118553a663a584710e9d3a5e23887668c5315e43148d709d2b1afc23886ba999b139427986c48ca3016400e800f0e0a1c343848651199a0d0438b84ed09ca1acc38a833903fe0c8c61e4ccd8e121c1402f8059003a003c62181ff0d6613cc38a8339199939ee1a08ccd86463422328c70500be017402c801d001e3344611834106ba1c5c66684e50671186e05880a51cf500162d4860d06c200120eec18f04ae07721e4c3c90ca2186a6a9cd5306a5166e26f859a833b06740f6424f82c6036c6c741e3849e078a749c56b1a793a461f48e8f8b0a158a746c321097d3a2e0b68dd68677004c19d4dd180fe01f46e84e898c5e1932743c07900fa146c0e582449d0b04dc15744218c461082334c07f00f2008c008866907251ab63c9818508de1ab2741c7a108d21e4a740c4710ef139fe37c80ef0d5939f61e085349cf714f41ef4e7988c6357a22bc4571c7d39ce73981811cf211bc0c5878c9cf3062c3514e779a6e165a736c07f00fa0c7403c80230022143c7364e73830211d4234869a8e0f14543834e6d86720e5a390c47b08de1d7a2f8c62b0be11a3603c807d04e61a32385c4511c551c1e03f807907aa0e52381c02d00c50bc61788e6d003e02ac0968d690dfb1ab423787928d1b145c12142f1803e02ac178812d0d1a115473686fd08d61a5a37ec46f0d1b007c05582f1025a1164736869b08ea1e32178c0ab003e04b4736812f1c560bc43b484790d3517ee634815118b50bc6055801f025a04bc7158e6d0dfa01ec2fd82f10d1a1c2c381813f0e420b8c3838c9c8bf7062c2fd4707889a1c1a2fdce6d1ce516ae2fd85aa8b7b02e42de80629ceb11bc3514e7388de11a43514e7187be0e52737c02d00ca370c1a34e6d80f201ec097815a9cd706640f748a7832a081c0f748a1916a229c19088a09cd3049c1f48403086610d41db84928343067c0d085628b37065410481ee874b01540c7859a80ef01dc1d285b6835f07e40c781ae9c0b041c15746778aea165a304c0d31b29177e0b780b4874f0ee41ab43758a1614021b9c235032e088a129c6770cc505066eb80b500f60b7a044c5a10cd5002e1cf83610c120d22003c3a704a602f41c080890b5e177c303837306ea001c0058e050282086a043cdc3010d399e06085dc9ccb143c2814e63896a39862c185629cbf14cc1354e5d876e0d5a72dc2eb052a0b6201ec03d00dd396625484c09caf135472ac61d0c6136b62548dac9ca7040c1554e5182160aaa727c55b0555393628585909c97146c2c84e498aca391e28885909c8b14342c8433d8aca377a19ac335002e0cf2721c55f0999390619184be9c7f15f46af4e3d851e0b7a71dc50d1c1938e614782aa9c6f0cb42044e35824e38ce2c284389c630a347114e2f8b0a0ae2716c1c5055d38ae1f484049c5315bc2c44e27851a0ab2712c32d0999388e2c28127057138862b585909c3f087c16f4e1d895a140270dc5550b21386618c84029c2f16140938455086538560de8df09c2712c4257802a9c2304142024e0f843e140a706c5670b21382e14782d89c1309cc2a342d585120b52703c111055d381603b83a70b6d373e03c8dce9c07011c04b4ded81aa37b2304c60900cd35760b78d5c9c0315ac2b381d29bff12cc2804dfd80660d741a2860900c937ee0b880e5028d37d629f8282819f033c0208df49bc3073c0e88291055500de05e8037070a022a18ec50d063912ee25d8de086270c4c18885629bf30fa42014df785fe361a6fac21500dd37ce0c785dd0baa)) (q (ReplayFast.packedGroup 6 0x3d4e23484750fa53d4608284089e9f3d3c523846d14d93d3e2348473148935066a0858890af06b442b4f4d8ffe11a44004641852a19027a5c31908113d2623a86aa9e8f04240154f4588be12927a1c31901d6102279fcf3f103611cc4234f3f88f611d456948159e7e11cc23a88149e833d04523847b10013d0623984750ff13cfe567847b10813cf679e895308f61f5279ec47308ea1f3a79dcaed08da2b0279cc565052a15fc2b14f3793d211a44f54f3593ae11b44f44e098a2e382240fc81f08d211bc410481f95c611d440f4f3394a611a452a4f3188da290a797caeb08d22bd2796c95d08da253a795c5150cbd38362898e0c90ab06b40d588549e4f11e47934f2989c213ac0f64f2788d611c441a4f2588d63c92778c1e91de13c9623b89509e4711c42358b2294e329c415f88c09e430b144334f1f88d611dc2388ac69e3b11ac2388b249e370b144374f19818e0252177c29505be0bbc0a44f178582225a6f4c1491bd20b7278ac321127d3c4e24185949e2309e41804f0f88ea257a786c44f127d3c2e14a8f098b060aea783c4710fa93c162c2812708653c0e13c85469e030f542524eff88f62ae277ec47b129d3bee23b88149df311dc3fc4ef78582200a06bc0d704f93bd62f982a69de70a5417582da9de3160c72b4eef948611ec3fd4ecf93e63b3c48b489585862252770c2c11dc13bb625f8d411c513bae2b98a6a9dd30afc4564a4b8582292a446c2c311193b9e16288609d570ea47554ee58b2e3b8e170830094930b045244ee1857e231a6f4c1491bd10bbe14a82ef05b11f1615f87c49dbf0b640b98148886304bc2184edd8af6138276dc54704e213ea442c2c311093b6605982f69daf11842014ea98d9e3aa437f4ed595060afc4654863858a218a769c2c311253b4616082c311393b3e16089b09d9b0b044dc4ecb858229ba764c26d048d3b1e1608a7e9d8b05e405a4ec383ee135275bceb712b93b062908d8481cb05c4072814894b30b0452c4ebf81aa0f7a75ec46912fd29ee1608a7a9d770d6c2694eb98aea14842ca4eb788d2257a75ac2bf11113ace222844f15193ac61f885628247048c21c4b09890a2c22757c3f1025238ca756c16902913aae1da85469d530b0438d4ea7888e3612752ce290b1215cc4ba4ea39c3a25aa74dc04d07313a661608a62969329fc1608b488cef148433b4a73858229ca74ac27306013a46224844b087a2a6a72fc16903193876224844b12950f2606083c88eab15d43aa40058182001260dc0c31cbd002e060800a8e5f115439741fd849207f23bac5111835015601a8774801b015400646418ad23a420d7c031035d0e760168640860f0e741834ded82de37b21a3c0b9068d32d62868e1c818b114c65a403b807603123aec46908e61d72734c4eb06a5395e14a82b69c9711746af4e37804a004c0e94dfd832a07c215ec1ff01b600bc6fe8d8f013e026c15e81e09bfb00bc0ff85c91aae075c2d481e1013a018a6f9c5610575372e14782da840f081c32741e3831e07dc0ed41938326078a6c0c049022934e6235847908ee20422fdc5fb19392d2e2bc85730aee2d2a694c585085a0aea44fc3250646227a043c02d010d10ae2158d809a4f3a2429b4d1b831e09540ed4c99832e0742647c4b700550dc62b78d390b290c1e183837f06e131ae16f82f8810f02e4043806298cf143c25c83790a01314e01780bf00c5309e0ba82f69837087c1204c03895239642908e5697ff2ffc3b584450ecd2ffe22584410efd1e9602d87a506ba0d846474bfb80b6017c21880b1015e125232ec1650cb901d602f800f003638045d4400d80ea064c0064bf98aba10223d2c05b00b22ffc1ac8c028eeb08b404547558a42134a3a9c36717b11cee0fc8df28e5f161473446f58a2e1642378c55d0aae10d2376c4ff09fa12ac26646d9814a150c27f851b05011b5625484be8d7b0954000462987d238da313c56f0b2916ae28e80930731162e0d684c4898f1d4c2d584c709ea162c2fcc6bd0e25162e313845b08c2131c27984ed0ea6162c21d805d00b60aec14385f90ed61dfc3cb879b07ca18a22fcc62708c216ac3a984c709ea17e2263c7530c4e131c2d5805f003a003c00d846108b63a5436c87370dfe1cbc39983c518fa1d0c27784e906721cec0e986d50e7e0c8c1a08cb28db3189c22d84610ea616ac02f805d00b2007400782bf0dda1c4c384870d078a1c6427484ef0e2e1c5419c834106461b6461d46ed8c4e116c23087530b1610ec2d5805d00b631f415d86e90dbe1b8c14383c507ca1bd427784e90dda1bc4314c4a90c511d4e7518626898f189c23084c70272189a362c3e51ae1131e26386270b5600740078e990ea60ce427984e509de116c36285f9878a17e43ba46c580be017402c877f0d7e1e6c1a08c6703fe2fea2fcc4710f39131e17d85ab0d8a17e474c85ab0aca017c02e836106ce131c66545f9805e03042c381ff00c616a42fc82ca8db307fc66546c58d8a1d2c0c0869101de1b6463e87048d8b189c22d8755016202bc02f805d00b200740078497188e309c620833909e6139427784cb0a5e306c62981f709a21b123aac5ab016202bc02f805906b2125c623475380be1d4c1b0836718d51d4e02f805917f60d645fc46bd878a1c62263c591003a003c26383388d73392c0e946278d72) (q (ReplayFast.packedGroup 6 0xa3472882b51f663a7c5ff82e10f46160c760879a9813017c02e805b18123b742bd855f19af0aec3894c7f8ed61a7e23c869e9813131c3d1805f00ba016c3cd8521181231fc66b841d1ad21dfa604c4c708fa017c02e805b00b21c4c0ff857f057630246248561083a38cc3bf4e0f8a22383a804c58309c13c9e2068bff0eee10f43cf4c038aea300a002c39f0009306e1268c1a903f3c9c40f4e258a32389202ac0bb00a9401e2bf8e788c1f183c0f0403386ce00cc03250058c6613126dac0d51b69400e22f840484a7094c7144d438a06350c270500180f201fc1cb4129825210d474784329fc72c0c7f14fff82420aea7fec1271e0a15847174ffb9d9e11c47c34ff99eae3aa2656ccad148a11dc5294fe788d611dc3af4f879ede24727aec2c1124d3c3609282f4962b15bc58a4b239f0e3c3244ac1051eed0b767ae889516450516015814505b93f561f783169f1f0a547d94f31895a13325a5c5851f1d297e5a58a5e90c33cc416282c108e62182798c47311193ba60aa8ed39b9605b45694a699da60b145344ed392520b0c445492b9dd22562446c88d12553ac6538897e9cc707340ca8fb29a273b4c4984ce19fce21a2657c28d1cc528de7ea8441089a28da656c46b1e61315e19583eb081116062c08eb098ab01ec03e82de8457344c67d42298452338462c822b195d08a61148227045a315a114cc55045232b2689cd110b26344a13ec0a904f93fde06d811a9feb0ee421c4ff382223fc62048fef8ac20aaa7c3cf87089e3fba58acb4b16293a3e1db835299db0a347474ceb858a2222616cc2d19d60d746764fef938a272c22589d2913b160c44e499f85c6267a7f6cfa91ca53fae15f88a49fd3222c534c2c110bd21c64388872917722ec15f8a689fcf11c44314eb3950a24bc448c2c31121218e759886312593c7675b8f1c9fcb0aec07385629fc7161475840fd81fa00aa7d4c291052600aa581c29716053d5e02e8b169da316140938f95086a02cc1a94d719f5235c2581c29900552a161608f56912b120c5814869912a21a249ec7a30f2a11fc3c348cf927a3b4446782bf15093f861f384851ae13b8670e82c11dc13f7e0ad817902993f7675a8a5c9fb7024c1ca4fd9824e0ad27ebc103055d3f162b082b69f1738d423249a385c6268a7bece1d1dc20b04786cf8b13e53b867708a3f14ba112453b4ee19e1a11342258a389d8b2bcc585843f15593ad645c82bf12cd36e60958e32933705fc762493d927a266a44ec2b71b720bd2437c86f1d6a2272499c2c311312256770889514ed21a64c38869058a24ca58bc05b015e0bd415a4a5f8ae22c5a443c911110e24924b4c96914bd24467be89109c8f159c7234a5b85822352520cfc514b525364a68a409fab28d42238a509dd738a42c482c11dd53f4e2b7857316312c562ba8b149fa3029c17b4fcf8ab6357a7e6c30906a93f2e235847713b53f262358fac9f8f11ac4be4fc5858225927e1cfb705513c562958546929f3c544a74ecd9d9a247a7e0c5810ac6323e25a8c8e9f7f0c9c2044fbd809a0cdc7ddc02903a1045e08b82b49f73092c0618268884310843314fb7836a070c015494d858225327dac927058227024b4c2c112d13ece2c28d7894e729cc4c14fb1858225827d7c47115f13eb64da82c112353eae10c822e9f53188c3314fa788d62c7273bce770c913c7678e8af69f4b11ac5024fa38ac23e7a3c4c46b0f113e862388afa90af06ac42b4f9f820a11842024231835a162c11885e70c753e0e2388f829f3711c47cd4a8f88e211a45474f9d9d1214e27ccc4711f313e6e2348ae495cf11a45734f9988d225727cbc1ad1cb13e5621984351f270edc24a4f91851e394a7c7c3ef0ac525de4af846b12ed3c7e2418eb89d6f11a42388aec95a70bdc16d4abf95a611c42398abe95a72bd423b8ad295c73dc40448d76956b3c7c55a4ab79e4a3ada55acab708e611a455a4ab7956e11b45714e618ace12ac730491190b60b144884f8d896206dc2664f8b942e11244e94f89858621e2786cf8914a9387670e894b130e11244b34e1d9f1638747864f8b928a11344af4f89889e28d27c3c9eb089a272a7c2c47108d629b27bfc8871efb0b0416188729d670b04161888e9ce301e403f80a3015a39c2748cf7f1d223acc7be4f8388d22ba214ec29d05b13dfe7c28f831efd3e1656e8af5088e2a427c1c441089a2a627c0c05b00b204f27bfcaaf087e2c327becadf08862a4a7bdc1051ecf118478dcf670809254e7bd8952927b3c6c49e4f7b88e611a44a842dd85b60b7403e829c9ef301ec03e82dc853b0a6c14e802a9eef01ec03c815a9b4f0f146994887910e0afc4df405380a6369a7bac5211ab136ee2c18dba9caf0bac72b4f7384c614da313c4850c4d3dc629085349edf285c16089b69ecb159c7b24cb38b163a246994c7598e631d41b38359182931d663a841d196d31ce659841d18e53db61a087549ed70f142ba8521090635627b4c4a91cb218c43158d370c3a19ac75c8755082635da7b3c5591af93d9628c8590880f10ec2034f639ec611b42348ad29ec72c8c2398acc9ec3152c1534f5f965211a459a4f5d890a12045864f5b9eb22c8c23788469eb311a423a883c92a7254c23689769eaf0b1443242ef852a0bbc07182de9eab25e423489829ea73d4c3ea846f12ed) (ReplayFast.packedGroup 6 0xc21d82d50832017402d85c7058207f420c805d00b6173415a857d0302064a2bec2e10afa10622fac4750d0917360c0866e8b8f1bec24187228afb10ec165c48304a507f637f809d813a2c5a0c9c4750d5d050e01680030f0e10ec02e805b0e1a0ad417086bf04a500b601687850832000c2308e96827f120c263402d85aa1064016813f03023d2209fc05d00b61c6c7fc809d852a0aea016c0030832131c23084830e9d000e02d8059027a00b4001878705aa106404e84451afa1eca04ec02d00061bec05880af092e0b5402e86bf098e1ecc160871f0e92041472b879b0d5e1c9c651813f0f2900b63b58003816202bc24b84190032003c0018115013a120c32884c71e4e016c64b805d19ba07fc0aa81591946318c05c802d0c85027600c800f0006045420c82d50dc6050c04e857c8287131c3c2809d85820604399400380061df4082846f0d31000e35f84c7016202bc24b82d50832029402e80190c36000c3c881050d5605240c682cb013a105c651813f0e36395c392409d80b617d464b40038c36194420c80af00be017402d8019088a347466e8c970e26050c0a781491946367c2e481d70586171c0ef809d0006190a0a1c419088a017466e805b192e017c68e87130c36194405780190036041434481491946057c06f8d9f0b8617242e681d70286064c1668ce5058607f41118b170d0a09b467a461b898e106437b84450d9e186c08286868c371b9c0578019029e0524651813f0da63bcc6a445f588861d5a2becd5f0be90b5616a857d098e10642bf868285ab0b546a4861b0dd21564387843b1c222ffa387c4190c361ba422585851ac61c22374c2d51a92186c2ac870f08763844793461b8dd2186c263841908d21e42374c61b08321ba4387857f0afa1a0a387c7850b0a1c6a374c61b083210342fa8419090615fc38f461b85aa1ba430d84190e1e1ccc24187488e1f161437f46e98582186c20c86cf0b0a1ba4371461b85aa017402d861b05821b3c15a87370df5186e02e805b0dfe0ad439b874885ab1e7430d877f05aa10643cf870f0f2a1d6438f83e70b061ec46b88d768e1f10643d184690e1d1e8e39b87968f3f11a43be479d88320b5430d8445089e1d323cdc0af00321e5c17581478302051a3cbc05d00b60ad23c4c47108ea1a523bfc61b0d7d1dae20c874f88e21dea20fc3e5083d1cde17082528e47017402d825305c20ad4367471389a20dc216ac61b08320b5437b86e3098e1ba624186fa8d7f1afc20c42d58c36106416a86bf927a120c240877c8beb1ecc241878485ab02c405784970832131c3d987850eae0b2c1a087af0b061c6a165c48305f6017c02e805b00b232546238cd50e3607fc15a82cb05c20bac2fa8db70e4a17046cd867b1b3e362c2fe82d48d071c34241871e8c37186c2c284191ac619be23a86888caf106423886de8c3710642c28e9c883310643bf861b0b0a1c4a30dc61b0ac2017402d8cd68c3710643bf805f00b610d422a86568bdb11f4129441988321e6c30d879f00be017402d87130b060ad426d82e109c2147c3d18ea70e9d136e02e805b0837157c2ab82ba8833186c3cf805d00b61c4c15a841b0dd20b0420c873705d61c8a20dc7130c361e7c26d86bf1be206940e2879709521304315866b0e9e111c6bb44198e26017402d82b505c2106430d879f0ae6103426d86bf016202bc14487a3092e17b43ce84f10e9e1e5c22384a91aee094c332841b0cb117b626780b100be14c42908ec10a5e105420b8d208833186c3cf805d00b619bc34186e905821c4c39b82b505d60b843d18723051217b421d87890c361e7c2b9805f00ba16241298d850cc6106428f84d10b3a1e6c25390088d0719bc2f6843b0c361e7c2b984db0d7e02c405281391c5a0abc3cb81a50d061e6c275874f07be16243d2869f8cca0c64802468386821d3a337c05f00b601646008789081a186c3cf8683016202bc02e804f0e260ad43378c651ade1ba4160873705fe1e8c24b8c81192a02fc1248d9d090e12246c4466f827217b630d879f00be016c2f68c93088e1d3a2f6c05b00b204f42f6876b0cde040c34f466f8c361e7c00c800f0dd2045416081810e6d17b602d8059027a03ac08581050dd23524389861b0f3e15cc26d86bf00ba016c02c82b505d60b8417f87a30e46085c14481a5054e17b42f98d370cde16642098e288f13016c02f805d18ee01645fe84db0d7e02c4052874f06c20d0463c879b09d60f7a32bc7890ed5186e263847d09b61afc02f805d00b6186c389857f09ea0aec3ce84ed09e61584143879b0f2e1d3c71984a90efe15e41a0841b0cae18dc3aa87a28c37136c35f80b1014a017c02d8059003a003c27a84f30c361d3c1ef8c9118020d9c1b58c8d1926118419c461b89b61afc27a80b1014a0f7c3a784ed0f3613cc00e800f0f4a0d0419c80c50efd136e389861b0f3e131c23e84db03ea017c02e805b003a003c00d8c7d09de35ac2bf86e903a61e5c15d81ab0e9e158471984610efe1dac19c832318e5186e16186e90e260a346b98e5118fd136e26d86e9201630240fa805f00b6016400e800f00360b0c3cf84c70af613946b48d7d0f2e074c3bf81ab0c361d3c19c8c749d3f160c74f44dba016302426d8e9f0e25402e60480b10a5d3b7612d830098131e7402e805b18121e7c16186e90e26)))) (q (q (ReplayFast.packedGroup 6 0x68411140e781ce04b2187c013004e0cda0ccc19903d909de4d782c1122908ce02681d483833ea401580f90555067e2b58cae814314d474484be81031efc40080810382028442384f5108a067c2878812833f210c119825b0a42143442084a90a6e192c319819f097d08ce18082e10cee19fc34186d28143020428681c110861efc400808104ee2104254850b108a1484050830f0a22143c31987cb102612fc0d683250faa2084113c10b055d07063df84eb0f7e139c3df8801010209dc40684ed0a1e204c28887cb108e2114420856f06420f041a9853904b60c0417081c10b123bb4332854b0c6617f42c584c50faa089c6aa82d10fe90706276884704661f540d681c10fcd0d4e325864d0c66199c2c5858904661f52187c56f0c9619ec29b86510b2d09de4008277061e139c420430f8fce06940e0c4ed108e15bc351841902f6061c05a880d0dd21624332850f0c6607044094277900206944218277108a144c050884084ef210c0d2827705c215f4286884084ef20041088300833f0c8440640a18a1621142be865104b9020640087bf010202843ea856b033e084413b88450a82151a13bc7bf034a071442082110b9a211c13b8843180615f47b481d905c220bc3f38585051a0ada13bc7bf038a21040d28211033e06f40da880d0b9a211c2b78277104212cc2818d61044509de191844d04d33504262425d8a42349c72c419f8a3e071442081a5101a067c42184ed108e15bc0bd84ed108e1a8c20c8db50466162433286330a5a13146e7831906420e644094233887611342238821105e042c715419f833e211413c8f110b9a0b841198846833f15d42548e590c62187426986330c9618ac33585350a6e0d7c12d8d770b9a211a050c08110021efc05087f5033e211412e84f5108d09760d287e704ba3c42132c66b1aed0976144856f09e2210417084eb101a210c254825d0b3211f413286650b1210ec2268447104220bc1f48f0484cb0a2431985ef0cb2130c15383e307f20c6407584091041097633d867d0c6617bc32c866709860a9c1f183f90b120c640758407104108ce254856f0b2e361433d867d0c6618d475d84c283830c84262419f8f7e197c42387e7034a1a8c20c82110412067c42184e70b06210440681c10a3e12cc2818dff09c2065c1878d511f66088c0df8b02838315bc772867b0cfa19fc31986670b4213142c483650a69067e10987f5051206940cf867b0cfa17bc33382a71aee03ac21d813d101a049c223882e833f084435740a18142197c42340a190020b340d287e705d6396c14a82191e22211477888430a42388c4178f691082067c29086a10d3a07043e5825d04ca02847b884d91d820dc40b383a10c0102863f386a10d3a193432486671a6e35dc33b8eb9087611f40b38ffd05d220bc6e484870141067e0d285370c9618cc2f18e591082070411787ca810320043df85c7108e15bc1b6884106a6129c422826904b609b413b87cb0fce37c43ea81ad0102396c10c822f0bca179c333862f0caa16242c5853906ca2032040c7cb108a020432585370a3e148442181e90b06140c6ff8d430446067c7d98d50810306b431985e30b1608cc18c8081070e204c1cc83df06ee0e5a134c80106da21043df85c706a6129c42282690fce085c25385c70a520b8417582ed0fea1b8c423856f0d461064036880d09ee02d437485891b0a199428f85fd0a06086433846e98b0610ec2268447104220bc1f48127069e10d2134c8470ade1a843df869d03b21f9c0f488430952148460184d50c6e18d433f864d1d7219dc7b8853702ce092c13481ad0dc737c43ea452982660ad2253c27902f61a8c20c840f030e02d2207ceab0a5214021a9c8010f7e171c423855f0aae0aa43ea87e706a60aec15b82eb0fea0a24207884504f2368a207c55f1f6620bc2ab82b705c2129c20784b310851366223880c881f15bc33b8ec10cf619f432c8635081e1d521a9c7bf1002171c1b688470abe0aa43ea87e7094e21042b786a10d3a07640f4884306a621146018521035a135431b86350cfe193475c86771ee214dc1d081671f710d4e42081e9108607642af84a70aba15bc351841904f2203437184b909b20d4c71486650cd618cc31b8e8d09ae135440983410a3e20bc2a381271c6a38bc1ec8db08dc712e44068841094e157426c8e290a5219942a3863307a23a3440946bd85c2076415b44238c6e19fa1b6c36d0f7e13c42e38847095a108a328c2e11db91366406843b088e3b4441744238f7e139c421880d108a133426c88130782108c57144d99c4a208423588348847159c3518419088e1134417882107d20ccc195856316061f9a1b6c7bf09e2211432885c7108e15bc2ab84cd09ce0c6440688430fce1614417844706823b042c483710cd6198c0b386150c6e188c1b6836f0eaa13641e386bd0a92108a2e3c5c70da713cc42045c78b8e13b442185210da6096c13685370f96192c3198e59035a1f546f887e68da713b442186830cfe1abe77186768d071484254862b0c6e168425f87550a6a0d6440646518a42139c421461b838a37c22e6c4ed10860c04170857d0b8f13d4422457d8cee36bc72c426981860e8413441fd90de249c15f89c0832705a403d80d51b49050e02c83b300fe033405a409d88e21062016c05d00b60272001c143005a) (ReplayFast.packedGroup 6 0x2fc41128df483db015c2b385650ad60a945d782111b7e122c0e7888716f203bc11282b3010e07fc5de41d7800a034c02b85670a9e15542b581d7026a04cc0b58beb16ca03040f682a5175e08442458e37039e03bc096822504760adc5bc839d0b36081e1b08be483db159c2a785550ad61b9448c82b704163754432839b04062ebc453859b032a074c2678be5009a336c5ef41d78a9e15542b582b9123215542a782b90aca15a40ccca01028f0b044f389b301de06043f14005800a082c108821503ea015c07585551f66051c5f58bbd027a2d945d780c10bba168c6cd8d1b17aa0bfc6134147800a082c2aa8fb3042208540fa85670aca04d40a3819905f609e427b84cf03ae081c0f68ba3058e2e2a0f6c25503d9081e04f816303da2e2a0ccc199000907b60f085db1b36355c2d1824f16a22e547338b8883af2ed45c782bd16b9066622c820b0aaa3ecc2b485650ad63fea0a3c16d05fe0bda002c0d301d6159c2a785550aca15a42c7856b0aa600144438e231af205b402e8d5b000e116427d818d09be3ddc6e98e3507663f6c55a40078a9e15942b58555110e35e402e8e230e26112c37440058ace1594002853f09fd001617f85551c46015c73981d7005e00145f586610c9e159c2b2856b09f613fc267827304f6073c1a78baf17ca080c005400580ae075c017877f1ce60bfc069825b0ace15442a785650ad2154c0a38135030205ec27d84ff03da133c13984e108723ca40cc8dd507660054014839b012a0ce400381e30d5e172c6ab86110b5200145f1860117b10016002834906960c6c5ee41e38dc62e4c5c880c119b5051e73985670aa2153c2b28169028e078c0f6c5670aca081a0ebce7305fe0bec2b38565056204ec0eb8169028e07b4103c05f09f613fc1a7827a83db159c2a8854f0aca078e27084fa828f05a417f8555033207b416c8025028d075e5ae85550ad60b6c5a981d70332081c5ac8b55059e0a9448741d796d209642a8854f16ae075c2e4824f16a2109c2148b6716c213842c984d11449075e30181d704a2078c5ac837316a90ac673985670a9e15942a98b650c9e1984099843508660edc13d84fe80af0ac402b876b024e1d623bfc5650ad227cc2b48f890ad215ac48b477d858624723b5c43b0cc21cda3acc5650ad22c8a39bc54f0aa63e52374c6610aca15ac443818d024e033409e444b8a9e15942b585531eee060444381271e0a10d41db899a80af0ac402b85650ad6122c39286e9030221a422588ba8dd3015c24582b10dd11c962b285690ad63a8c4ad46e98bca112c0a840bf818202fc5e546e3972a15145c646d3975a15145d241df831e07e40ef42b18312062c02b843b0aaa15942b582b1110e1c4c711466795f206ac45c42b18306062c02b856b02a22a1415843fd87fa1ba2307c5650ad6221a245c5650ad215ac4578adf0586256a1fdc5670ad215ac57788b30356257a040cd91097d01b6040884880af015c0c0818b0ad2207a02bc48b0e6e01b403586e30cce15a42b3833907f60c0c0fa856509ee35141068215099e1b4c1528ba517462ea4124860f00ad1b4e2aa856b0ed50fee39b806b0dc6199c39283fb0876153c2b285690aa61b4c21a8ade8e4b10ec2a785530e4a113436984348dc71d6439b806d1a8a0834371854f0aaa15942b4856b174e0ff436982bb1d9d1b8e3be82a50dc51df62aa8fb30aca15a42b582a51d9e113449247598e6e01b42aa856b0eb235141068ba7054a1dae3718fb312251d662b285690ad60ff45498757927e0b0451a474f86d20dac5ee4737887603ac09e83fb0da51b8e2b2856b0e4a25ca369c5650ad215ac76781270e4a2b7a357c1631fed1a0e2b28a268c03030401941518aca15ac3714007973a2f0c5b98bd717a62f440a8800689171abc0c586af0d0610ec369864f0c02122c0be80b48917122c1e984a48c0310ec30047278aca15a42b58a93129603bc40746d38d5e15942b5872512e6060c36947258ad228dc2b5870f058211344ad472385821b92389c17d0aaa154c3278f050916050417a470f8ad215ac51b82c112811ba62b385690ad6253c4b046e392e61b4e2b2856915be03bc41846af8876153c2b285690aa63a443578433086a10ec2b485651d2219847c946af8ad2159474881270ad63df42b486a18302207a34ec84701de2bd2300c54f0aa6008c0568e69086a049c30046838312061c036843b01d615942b4856b1d22129c7be46718aa2163c03e807f0a0d10be1dc842e8ccf159c2b486448cc3153c2a9816f02d610ca32ac0eb0aca15a42b58f771cfe1de2300c5550c01193e2a7855300b6017c21a460198aa0bc2248c0ad092117962b4856b105e25ac0778adc856315a42b58a51125e03bc3fe426f84de091a0cec4e1033a0ac42b1419b8c9e07b40cd82a88b9b305c1b18cb68b8f0054330459985220aa22cac32d080510c67f1802a86eb3e74262430d861a11cc46d430d88ee235c1f484a911aa3a343188d3706fa12f438584510a2623942018575066e0c2c184830d086211f475c859511c2147c1ba459787d2152e2c28127086914a61f48e168a271c2c22884d98096100a253c1270279101e29085751ab10fe62938dfe874315647e2438787560d5a06ac0d509490db61b6891f034e23b21b6c1ab035223421a9c03100c90c9601183368343)) (q (ReplayFast.packedGroup 6 0x11e4516411b823628bc23a87f2823711bc23487f481e320fc23a8b2481db3d3423a846f14d9032603e807f063902de10f8775048a032404b4067896206ec712405589c2354428040398f9e11dc3e8400b89be13ea004c0f10012001402b800b00aa1a0a005c057000a002400580f100ce0a942b38565007204ec09a845900aa13dc27f84cf016e03b40c08f6f078a274a076c5650ad21c9c1e2869c816f2d8c5d68b9504120af45dd403980ae0014004800b01e2019c32a85550aca2fac5e686610c9e14cc5f88039016e05441808e23137d02de2b2856902fe061c52e80ef100d00e6005864f0cc2015c002800901e2019c32a80eb0aca0bec08d803902a203bc0bf80cd094e1fb2033c6550aca15a42b58967132e050405b818902fe061c06680c7130e1f6449d817901da2fac5e68b6516f20f141e1826304ce019c0cccdc3068d05062b58565132e1bdc0a0893b02f22fac5e68661023614cc0a88bf082f315a42b2856b03ad05062b2856b0ad2259c0c5819881e3002c0048655000a15942c7856b0a8e03c437b81410602061c0bd81519bca02d41dc82b08283015c0028009001603c40a085650ad624ec2b4896702a206bc08d4151800a002400580f10ad6159437b858f0a8e147c32a8278828315942b5856912ce06240cc411b979a0bf45ea40f1801215a42b280f1000a163c2a3800b0caa046c4148039031611d457a4039854a002c00480050a9e15542b285690ad6297476782bf00723ad208dc5690aca1ddc2aa856b02fe06040bc8ecf024e388c17a824f028103c607780090aca11ac7918183107900e66bc81270412083411d400b801215942b481508013002c00480390ad615a405fc265125900e60058009000a015c2b285690ad600e429880551d9e246405f845908e2247205fc56b17d62f3429982fd1b0a3d7202ac5670aca13fc27b82b3026a2fac5e680c303c100e6005800500ae159c2c7856b00722a1448c896d12e2151c275851f12de12a413d89748073002c2a785550ad600e40788922807300242b285690ad600e47e48ece807300142c785470a3e002408d84eb058a002c2a785551af2049c711805d04120834128823b007201545ad8b8d017e07b4031423b96aa02fc11d40558b1e091c2b3856b049a036c08e85c31aae16c42d48c53169a08b402a88df061a2372126c58f048e159c2b58b9516a22db40618675045a169446e85b1049909460b68079018e09446e7424d8b1e15ac1238b6d00aa08b418688de84772d5411d8b888237159c2a785550aca163c2b5888709f613fc6bc84dd0a8d002e16182c1054a00242a785550ad2002c528888f13621cc46bc81271c460824106811b16aa2e2405b823a80170b1c00582c1054a002400280570aca163c12682cf0416299c2a384eb0a3e299453584a904f5093616085650ad6221c4d689bd064613ac12689ba859f03ac00482c101de0c6c163800b05860a942a785551af2388c167811a86373ddc34742cf815205fc06687f7100a1ee419184eb04122e9c5aa8bad09260d845d442c7858200242b385550ad20b1a005c2c10012159c2aa856900160b1e53189b90e7a295c71180ef100605fc08d400b8a620b04004854f0aaa15a40058a51136203c61638d788017015c15285310586159c2b2856901e211c41ff84c50c5619ac6bb82cf17d62ebc5ef84ff009a1914109800a859f0b0400485650ad604d415989b308b23e1a159c54f0aaa0b1c15d400b97ca002c5b2427b8ae2153c2aa8e291b0a19ac1708637056e076426a426588d624c2126c4a9098618ac132414786ee1402004c147000a0c040b6818b030e002409387370a9e15546bc816d0aca15a42a9811b0042004400f8023015a12547c584df1aa5046e2a785551af20174093816d000a163c05a824f0a8e0b1a004c147000a153c2a98009027604cc21982b308690026002858f060209ec28f85470ace159402b82fb09fe07d427b811b026a2fac5e68b650186002208dc4cf03ea046c5e58b5b171a00bc15e800b1766137c5e4411b899e07d4170811b16c62e5405f823a8237093402b80c3074614cc60d85eb0bd2169c2e286190cea14945a8811b04a5002633a800918350b1e2b3856509fe07a427b42b383160c040b68425085a1cda158c54f0aa636f213dc147000a0c040b682e100ae15546c2871f04f601ec03e8c6a84f70014180818704f305b405a825180ae153c2a980b104a22fc46f2842e84a300142b385650b1e04d409d824f16d2151c5f78bcf005e081427b84cf069e002c5f3424f8162153c2a98de51fe9092627084f6828f001418082e100ae163c1278beb179a051c2a3851f1b0a06042b4856b12ea2b840778832828f159c2b284ff09ee030c12780570ad215ac0c581810bca07840a38971078a25020f0c4cf03ea153c2aa81e9177a0aec12481e10266366c5b285a30ce9093e2b285690316119211dc67503db036c6cb811c83af259c0d7c459033311c44c3411b81b6059408d415195be05440c18471161900162b2800503ae0bfc0d781ed0332082e45d82c1112106662a785550aca15a410582bb033107b62a785550aca15ac4b9892f150a082c15d8918835f075c17f800501a6015c2b2856b026a04cc5f58b65018200bc0f68973125e2a1416282110416018c5d78bbd0b4a1cec2e88257035e) (q (ReplayFast.packedGroup 6 0xb5c0a640358076015c2b2856b094a050c23e88cf006a0a940378b9107fa2e5a01acb85006a2e02037c5650ad60024152806f17be2f945f5825306b2252a037c41707fa2f6202bcbaf17122ea402b8b7c80d304cc138803b0a9e155428b82bb09be112a01ec27104ea00f201acb7f06b200d2032c03f0ace15ac0ca81d280c7036c08c40318ad615a400c8063008608dc03c80710aca09c413a8273044a221c101809b026a37640b581270062053c0ab818300ee2f1c5c38ba10322167c07985bf0ba500c61cd8203006214c40c6849b07a612941db806f1c060df40328069079216942e8808a80cb027c032836317c5027e1038bea80df01bc3a783fa813715ac2b288870a9e155415c816d013637a46fb409b82da055c6f5404382b2010a045cbc51b1a2e1203bc5650116082c39240759e2e21aa031c06300e209c4139806e80af105c02b406380e200c42b385650ad209c411285450a7e13ec267807716ee2fbc05c80751776137c5f1835d17ba0cd41be83470b66169c0314075817201d203bc56504e2159c27d853f00e203041b08077013600c4031c20300c5026e1b083670ace15a411285a50b620d1c1be8381066a2f6c21b8bd880ef133c5bd8b7509be2dc403ac1f90bba17540ee407180e208d42a8851700ed01c604d809f16de01c405c82251cde0e145d38071013e2dbc05c85670ad2089429883350a7e0df45d883470746124a038c09f16de02e40388517048a01442b385650ad209c413a825b044a13ec2a2853f0da62ec41b3836107462e9c5d48075066a137c1be839517460d1c1d882570b5e375c0ae85b6813f14fc04f40438086045204fc2370a2e1544281409b84b61b4a04bc04b022901de29f8502806f159c2b582750a2e0d0c6eb807900670944122401980320094138854f0aaa00cc07082730ad6159444382bb03de133c07180370ace38dc01380130ad214c42a284df00ee00c4101806f0672025c1b383ac812f2e7c3218b9080ef159c2b48b8917362eb45d48d9f073e0d8466d85cb174e181432d833a80df15ac1018fe9094d0066138854f0aaa00cc07082730ad6159444382b901ee00dc01380130032007c13a8517018202e42b385690c1205b409c818d07a612945bb833907660e4404b40338aaa154c019811f02d203a2019c56b04e21594139811d04e203642b585671c6e00dc0378019003e0d0c091809b004e004c2988077175a0e6c2b3854f0aca15a42a98339174e0d9c01985ad0c0a0f2c1e6837f09362eac23283b3076210e203bc27101b215ac2b38e37006e01bc00c801f0686048c04d8305004e004c2b4851700ee0ce41cd85670aca096c29f84fb03c6027c2d183530bba00cc1b08bb709be2f6204fc5650ace13ec267839b0b82181c30c81df087a027c1d883b7069e137c1c88bb9177e2edc1bf830706ce2a1c2428a8a813f133c2988d8f013e05940b1852504a6129c1b08752894f159c2b2856b156622940d5894a887b133c5f08bc119b6137c5f341df9b36077a0f1c4cf17322e440f1803309be168c5c58d9b03f2077203bc03704e203642b585671c6e01bc00c801f0686048c04d802700262e5421e85a3073601442b385650ad20ce45ee853f09f62fbc2678cdb17c60ec41db84df17d22fb45dd816504ae01da21ec037004e004c2b385650ad209c41a985dd17760ce427d84df17ba0eb61ae8be28137089404d80c101722e145bb8135046e2e545e28d8f0b822eb410185ce8247006400f854f0aca15a42a9863d075a0f4c091846480df00dc030827104e601ba1fdcbdf06ce2faa182c03704e209cc18243458aca15a41e98e9080cb03041b583cd1b9a0192182c43b00c201be2b58565023a04f201bc271002609d40378036811715942b4856b060a022c21e844512cd022e18285650ad6022c1fd43058ace159418283fb08822cd40d588c6860b159c2b28569087a111433341218a9e155415d411d8242221a01bc0370a8a2d8a01bc013004e159c2b48339096209cc13a8271044a2d7c29f8b690746183c0908b5101b2159c2b284fb099e129c5b08305068a182c30685b11aae00dc6cf811d0cba2d345a9841716ce055c72f849f16c9129e090854f0aaa129a258c27304e2004c3078121004e159c2a785550aca15a419c84fb16be0d645b084a789be0aea045c441130d00d65c08b6b16fa2e145c1839f006a02f41c0808b092716d41e5448b808201ba225ce6b114e0912217c5550aca15a42a984651f1619c46f38e2282e70b7c0b982d8885b11c423a87ba8853217442a8896884f11e423d8aba884b0b04358439d85ea3f621b9c6dd05821cb2163c2c70dc10ace159846d0d250d2e0888f768693040c7bb431d8d920b04365431b85821b6a186c7210d350c061608738859f0b3c3b684730eb50b3e23884770ec50b1e16087308563146415842bd857a11e423d84750eb61c1c3b642bd8d2e11dc23886930e0e1a8a159c47508de1c84383878c85630cb4800427b84f61d8c234875e84f711b4239878c84a30044010825103a509e67f3876908da1d6a132c78f08de1a9a128c27103a9093e2888dd0849b1464738423b8d8e1be415f874683db1e64234878e83c30a5462a41d780fa01ec71e41bb8a2e197a0d7c32d17f238920bcca5508ea1fea0a8c47508e2208a0a0c14108de11ac3f841418fe6) (ReplayFast.packedGroup 6 0x13cc27784e50d660a1438c87170a5e164a062c71f027e1c14016801d001e1c5406283390e120c8c1158597046e1c5a09fc45b08c61c3409f841884571c1401684f50d660afc3678715018a1c24191801d001e0ce438f80af05ee017c02d8059027a00d471f81030a7a37b4386843f0455165e38a870500be016438c859703ba0ef401a40c58e3e016c02c8461018a04f4386810b0d9e0afc6af86b30ab215ec27a84030e2e1c6418c859b89520d0425f8e550ea9165e38287150162029402f801d001e116c23084630e1a0ce438483df0bf239ea2c9c521198a1b04663402d8b261d1439486ff0b2e1ccc223805b00ba0ad4170802d0e861d247ab8ec11e161cfa2cbc05d1f1e3d5a2c9c6ff0b1f02bc02e805b056a032c26d8f3905e9154e02c8c3103ee15460fd8c128a9f13fc2a6c23709f1149628b8e20805b1bfc292802c8a7f02bc0528e53031914962a78e4c860b125c64441bd80e23e040c58455000501c672882af0a6639cc6b785610526069421d845f08c211540de8fb703021064038852b0b121494182452b8ae61c32292c6650c663d2c262430588ea1a920dece510ac23efc0c0853308c2117c79f8e510ac23efc0c0853308aa35bc0de857313b211ec3f141bd855e070c72885611f7e060400e853308be10ec0d28e730a4a20542c4869f093d06760ce8e731ca20a4c2b0852502160abc204804d0056315c6f0419d9ce63944149852502160abc0e4802b060a15a472885610ab6157c6be8e7302160abc0e581bd09fe13ec74a81870a560672299c10b0a0f39442b084048493082412441a18342141a295c52b1b2914961488e508277033409d848b0815066e0cd88868a27164c68244dd88e22b9a268cb3d08d22cb2267caab08d22a82261c4c31252222c1618a3e8987130c1608fea8987252c162885e8707317468a83831a11014e0398052896302ac0eb82f4894f161421a86f10ac210c2251c25f04ce24321cfc573073d12362468826893f34d42044431969610c220ac417082a33c224bc497083a105467f44979a02105c6834493943e220416289b8862b1edc3ed82c50fd9067e18a819e891b34e423d8abc88970ff43ec443d9256293221bc8cb10b2098c44d41ab82de129204bcd81012e13320abc1ab1dea055a219c57f1af90ed603b83b51c1d10be239847b00d906f60de82ae884701f46a74421890211fc54e43d387a63532207c413082a321a1fec7c5100d0fee2ca855d1c490fe62378a9e87c30fa404d8455060e0dfc1848402864b00441924007891a001a1eec46f10cd0456013801702290f4e74786f0836706cc0df802a879b02e4381417982f211e4238880087973b544cb43c9949225521dbc8c914fa0afc4c743b3911a0ec61608ee684ef09dc4f143ad858229d21d5ca3b128e0b04559439f8ade280a1c2c47b10690e0616e8b2e86ff03ec7a343538aee3c4a005c57100150d1e285840e860f11542cb41558b0e0c1a09cc15502710d1628583f886870fa4289433b85323f9218fc56b19d90c1e2b78a5e860b0c24188840885af2a5c5538483153d0ae67d68a0c819715646f94035819600d41b1835f06b630f2065c0cb05720da41b28c42857334241b58c3a8197032c685427588ba129212dc52107c1095e1de840681cf039c33c840484a310842c442458a3a35ea11bc57b1abd082e2548e408197032c68c40d581aa0f742524207878a34aa0fcc4c10be206420f7cfb51455078e2548eb908461d520efc52f0a01077629080a083a708840d1419185120a9a0bbcfcf055105a6170847d1ff9059617582951c4505762868f30807f049c6c1803f1606398a0adcd6f1be2041c2dd4159835a18cc2f78f610981055e25485790a99031e06388ab1142031c18f88a2818f227c4504099818e02620a7c049008a056a0a6c0a3015606320a1c0e3029104e60718eac826b268c4d9412b85ba2d02091c511043e091208fc32f081104761468107055900fe024803f027903de1468fb281e7147412340e980fe0ecc2ef40e189022c2a06dcb0109062c7a06cc5590ac20ae2065c03506ce3112050c4a90141027e1f4859481371154715408b82ee125a03bc511043e141a038cf49083101be0158d351f7d01a67918f2e80cb032c04a40578abe155c15b40438a5e0ed4283403d874609642dc4037819a351201ac035187e0d84686403586b20d7462540319692264200cc9bb05c6269a005c4a909ad00265818e2e800f04ac2c28432800b09cc1388031006a183c2a7855500122d9400282bb1f66016c0b58037068a14fc2b385510a9e15942b484fb1d2235fc27040058a8a0024018803504e609c400c82750a2e001c26f8004800f2d942a885690ad6112c73588a700f2010c5aa813d000e01dc6ec84a50776140a002c03500620024138827316ca2d8c5b0835f0a9e15942a9800b000a2d3c09784350e1e2a6a005c5650ad215ac20684171d222d440c1812f169e1c9c2208862801300d4018827304e2183c2b3854f0aaa159409c8135169e0aec15c805d02da00dc02b800900162d842068b510aca15a401e40578a9e155409a82bb00ba128c1d5842e807b1074232849f16cd00d62b2856b04e209cc4438133027601a41398271007a00642a7855504ea145c112853105760ae403282e102da00ec24582450a8a0e6401a818d02b6))))) (q (q (q (ReplayFast.packedGroup 6 0x38120d1c21d034517062348812884f17a421385c0807300e423c8efc891b17742464019803228922dbc6050c15036e06d8481161116a62d485b7159d182e77f88228bd3109c412410d8bd2277423b89ea80b704340e181b500b517a6239847113ad043615482af021a0c7a02dc31f00b60aaa2edc5db08ea17a2304c609105611dc40e460988f211ec56046079dde11e477c460588f23bea301cceb1381180623d87cc8bb71f7c23987e68b27164c4eb847b0fc1164e23c84770fbd05460a8859315dd10b62ed842d116517e62368473163d17d60e28fd6813711541f4805d06fe026a2f8c47b08de276a2f6c2c10fb517a623d89dc833b07140ce45e593ca11ec3f745df88f211ac41d45dd88f211dc40c45db88f211c43df45b181520a0a1f8c5b11e1e1f42094c3f1025117561f681c7036e00aa2e9c0a70501173e46285cb88e222da2e4c22b0b870dfc80143bb87763d12257c58719c104a62c2812887b30b0479e43d394b623d204fc455013d0f4625783d2831b0f641e880b4816702a4059818c813b027451e45c188ee205a2dfc2710ee916ee160896e8b732b9423788228b6f11dc57745b593060b0c461411390ae219a080c113020116ce25a840508060c9c1bf44b587d608ac1bf832f08150d0e25b855d096a0dfc202433786860cda26cc4d908090cde19b8df88b6311e478343ad875a261222dc18908b50406080802a8b5f11e4235883685330a647ff45ad94f626322d4c47308e22ae22d3ce9912d9167e77b87d68b2f3b1c4c8411d838604722c9c15108f221020dcc28d1ade06e4154455394f20b044c54489935a0b1443a43ef88e227120e6c3ef091106f649f846b1285050e0b981428243048423c81bc82430484405405980b2136a037c4511bf101660c081cd00b23f5c72982930522060c2c988951fe6013403785528b27060c4e284711395163e16b8481090a2a622a9c9c308e6272a29fc52d016901c60858071033914f611584048a57042c7134525821635ba26dc7dd08de2722263c4c708f611d454444c7901a11cc40441cd93a607344d644bb88d22a9224fcf8708d20ae2001c003093d108e0018422894f000c2534431800610c20cec00303390f8600183e08367000c0d9437f80060dfa01fc003007d03a600180e8892f000c647448980063f02243c0031b89116e0018d9480df000c03740098006002221ac0031c250a76001829c8327000c0c9441980063fb20e0c00303810516001814487ff000c4cd431f80063ea216ac00316050b4e0018fb68597000c74542858006375a129c0031ab906e600181b8816b000c05a402b800600aa115c0031a6907361608912837b11d4548413f8ad63932090c47908e2203207ec3ff02b103ce2388aae818b11c455640b188d611c454f40af85c20b4a002c547000a36a2052c5651a7902761608948811315a47264085800612ea041c0f900bf000c7e1405d864e100a02dc003021a03f202cc9ad003a040c489401d8582274a001c0031ad2021435f84c6803714e40448588801f3a2472c4003810a006c06280590036003c00e81810832000c2fa801d055e07140de40598036031400d810b0005006e00e8181010a1e2420c400f83ea003c00d8059013a38042c884c9015e13fa02cc05903ea1c6c36c80a480b3021405880591e4e106423887090f2e0b84165877a80b302c400e805d00b6119404180590e1a08140ff879705fe330a02dc0b108323a74161805f00ba016c3cb80f7019638d417086fb1c3a17b2058c0b1010a0314001810b1ade1c32062c45517f502c60428419081a00740018181021635bc33740af801e006c057852503a1016602c805d184a00740fd8c2f0e1a0bfc3cb40af801e006c05781cc814b02942c840af801e006c70086b8814b017402d8120813b154c0ff8c30810b062c00e404f892e322a016c09301e5007600e802d016202140628705058a1acc09f871506320c8c0278708803b021400e804f0e12027423c8688813b060c04e404f809e031405780a508be14fc2b08f510319007601680b1010a0314027843b058a1acc09f8715015e029400e800f0672117c22a818d0a563f5c0d28268827f07147eb8689044e08aa058c0b10e36021601680b1018a013c7ab80851ae6358416a40859aaa3a7c21d82c51ae63584042877308f21aa2042cd770cca18cc042868508f21aea042c1a5038a39643b784790d49013e06280b1005a04fc7ab8e391aaa35cc6b082d51d3e016c02e80cb09b60c7c1628285009e020e041844d088e1d9a041c74d08821d2a027c05b00ba032c26d831f0106013c23c874a810711e43b3404f80b6017415a82e11d3e017c02c804f08f21dec35d87730d0238541a086cd1aea094c6c28c4518be02140418489090e148c6d0428580be007400786850d221a543548699038a11341a083390d4a0c8c685413f827e031402d8059027a060c085828485ab1aac23c8776850b1a24115c4790e1104fe062805b00b23332062c0b100be017402d8ea9019604fc062822b00060b5421a422b83061a1c23786e6818b02c4754802d058203140c186ab08de1e4209fc0b11d52017c09f822b00060c1c32b422b88be1b7c23586e6827f00b405882c1018a117c3bb846b0f210316058802d0582017c001830700d102c62c780b1014a017402c871f018a) (ReplayFast.packedGroup 6 0xb76458847111790b4e13088f883e3230c23a87c082bb016c0f88dfd0b310436064810d02b90aee23487bc856f19bc2348473115105d633a846f08f222c20a0c6110ca904c63bc846b0f25017e22e8d6a80b7016c0ba81410262017a0ebcc2d06ce1a2202fc1d700bd0a4e085822680bf017c113805f0c163d6a111cad508e62cd20ebcd7300b5070e1a0821c836b2b5423d884a834335b475741318afe0a3415d81311ad505d66b7805a82ab123423d846d1079017e02f8e1500b5017e02f861b00b505061048df0827f35cc40f411d890e140a02fc13f00b6149408e805b00be01c40f485830ad612cc19d828d056e3c240ba85871f6612c40a082d306263a44270852d08b5050614682f9056d020e2be86bd1805017e2b5805b051a047402f81d71aaa06d40e181a500e235cc04184b908620504287869d18ce077c19283af012a0e520a0c141038a16bc14982dd0342109a0a0cf3b08822b142368b0480bf055402d8d7300e2207c02f81a50282071411182e308a1047602d8525023905566f8805a823b016c6b9805b051a15ac08e831703ae38e404180f902aa160c0f48ef1092e0c4c17084e10a3e3614111415580e2016c08e83171c7235540da81a503ae020c146856b05de086425c843102aa162433285e3038a0a4c69682dc862f016c1468071062e07a444e431780e2207c0a081c505ba088c1718ec100be109a185c5211ee5019603283908447191423c822285bb177c2fc4293852611e4237890285b317743f542938f8e11ac3e442638a3e319a12ec50f1af5088e235883e82e70b640b982f6821f05ac0734101821e04042db410f99ee30cc1b18cfa821b0ccc087410186d20d6c61a405b80b6060c080405b82023e44080810d00b5087625484d31caa1302086c21d021a319a10ec029021a12e410e850105ba1444111421d86160974080410d8202043402dc34900b50436080810d00460ee41ff410d843a04040868e2104c60e3c729810305263f7a131c1011ca6040c2b0855f1eee0c5c02d421d820201fc02d8379021b043427982630202087472981030ac2157c7cf8335062e3ddc20c4325815214ba086c10d0ad614ea086c1010bea13dc08683250a5a0ffa086cff30219098e080807f00b60c2c12ecff3156904d609a8a02820304042b58dde8343098c12e410788c605da02fc60b043a1a74736810700be06d425c81a0844f1a14575846f105107161f685b8820304042998592829b27d44d882e313410406080845f0b250406080881e820f0abc15481070ac2156c2af814c8343088c6f7414d8ad61a7428781a0820301c40858227055606d42ad8293038a35f40a681010c7a3cfa0e2c10b044e07140d28507087611541cf856b1fe2377c18c82691029141628585048c1311bc23a8ac68b6f30e41ae8cfe8a131a0c57c40438446010a246c81b08de2b32228c5b7091a109c2be860884b715d412d438186f237ba16ec4b90a1104ae16e812b070211fc58d4337878a1272037c45100de0c2419b46878d0e080c0ff8ca88d0f305c0fb8c22850302a41404581909611bc59441cd8b020734015436786ce0d8467442f99be2355417c4071830201c4343469f9aa20e9c65a469d80fe0de402f469b98420d6c60f40438086140a282c5030a0a01fc0424699983232f41b08cb88097012c19c4037806e3a12347c4cb0d1d1a5e34b8c2306be308234bc36306d6334234ac69503f607fc6174695984a0814661458f8b1e3092349cc2519a60d8466c4691874e0c5a347cfbb0671163e667835d19a513262648e208843081410181ff19490b5e2c782d708422ac2344cc2906b230aa343c18b103d1a1623c846b10791a0e23c884a80e301c411345f995d211bc413430d8bf22b242348ad085670acc186438588e611b41c24645905611bc576462b8c8a11ec315465b8cb6291423787f88d031a043e9846b0fa11a0623c846f12b919d63de846b0f7516e63fd846f14a516be2d785b88ce3210c2378b1e8cdf1efc23788bc8ccf15c42b98a648cc30bf429b465d93ea11e43f744359f963cd20d7c7e708de2812084c2b1035e389407d810908690b7e38582de85233a1c14843ed88f20fb2148c1cb0521090e22a8df88067145c03e80790066090a32dc47b08da1ffa32bc657148611cc52a465788e211dc52342918a320aa42af8293052213341948331005517a62f48f9b1f4d195658e846f1081193e327844d088e256a327c941088224fa067c03b019e091a322c7cf08da1f4a1f6c46b0ffd0a0e051828280cf0ac403384b50b290b7e09d845f080a04f41f6817d0259050e0a182de8c87146437645f1905e11bc57f44299aaa382c0d28faa821f0cac18f40ff821e03fc21a41a990aa10a40d488d28b831f6c23d89ae87a317c43ef846d0fc90d562e0881086230d54188840281070a3c041419d89560f42038c19d00e118f61f58fbe816f144405b429d9ef20a72315c46f12a109be6a88390811b1474046826e8c33062c35040f181e211a423788488c2311a423a88368c1b183423c846b0fc918364f4846f0fc1182e0858fef2005047e2b08fbf023d040608082d3055d047e1488101023e0c7a302cf3708e23e922f4cf9b15dd017e18f805e83cf0a1416c41a383ce068a0e0c8851245017e0e0802500bd17762378a0a8107020c71c421d8386)) (q (ReplayFast.packedGroup 6 0x23da044c005097a022422f809100b614ac0858fbd081502460448005097a060c0d1818308be08cc201840b0ac20fac1bf8195032e0e8406581431e1902262928426810b0b140ba40618b0e0c4a01dc03b0ce603441cc40578e461cd2019c31904d10026294816f0729001e5258956800b00cc1278009006600140dc819f0689001602b818b00ae001c2c3806110c600cc004800508ee01da030c007097a15a4726858709fd015e02b8d73062d015e003800900ae145c0308085006612bc139817b030e063478a80b4810b001c00480570b0e12f41d8827302f6061c05a808509f5018600380090066091403081a303021092030c057034a0184139817b030e02d4042c4b3068d01862c38a6900ee21a414d88ce80af1a341f94033897a161c00384fa8013001c2c384bd09fd001e25e8057001200cc13884eb0a2e161c22c8189030601840d182411a7e0dec78080070845018628b82091c363eca019c009031612f42c384f70012015c005c1e908b2049c7ec8f8f1a76001c17a40098012002c74a82ed0d1a145c0c38351005b06040d181bf04120212005c00900ae12f42c384f703d21614093817b1f660a6420d8555052e002c28e8e71005a3b240488147039900b627b81bf036607341a68db30275002e25e858709ee05ec00582790b0e13dc0bd800b066a06040f48fb3052e1554093841b0b0a0a640d181bf036607341a6818701d23f52005c3070a520d3c24a40098332002404482710412057c02d802d07a1002600480570112066427584bd00b600cc138815f079a14747c78fd91f660b84143800b048e09040488219048625a419180610c2618542fe866b05a235dc519400b9f1e085a004c0570112066427584bd00b600cc138815f079a253404e80091f1e08242df4009842e12a4714866b0c6e15bc093851d048e024412181d903ca002c26a833f0a3e319c01581a10011090e7ec8fb305c20b541318d84842f08246c38fd88333015c09380890a3a161c25e84f703d2386c784415f8112147402b8243060e14a43978327065e137c69484eb1ce20b52044c08902bd01860938fd90196085c17a80611ada36e419f836e811302246b180568113016c1ec405780ae06042c3808900ae091402d83490306024e122826d01260df40fa822508ca34f45bc819916c909b610a82130059022602b8181011207a42c1805702fe0236046812502da0ad2044c057030602240afc05b07fd022625e8587011213da046c511049e14fc02a405780ae062c40f805704da10e40f48583053213ac28e817b031639c428e80550a7e02340af81b2887314740bd8587097a13dc346818706a306342438f0284db015c0d18209097a161c0df808509ee14442c1817b049e01540c3853e810b09b40bd868d030e02d41a385570532021214aceeb1d49015e02b805b07e1015e02d84410b0613ac0f484390a3a03b422f805d016e01f403f80ab015a07846f182f506a2015c27040b788be01740f48583053215a41a181b308a2361c14a80b7096a158a228c1e91b760e8414b85c281db03b41608f528883161c25e84f70a2e10e422083d506f6117c78083bb1b311106220805b1ea5110616080ec887b0c9c63383790d21057e0af832706f208e41cb443980b60fb2217c2f501b10fc634082c103890f460bc82c107e1023e0478e9a876b06041c742ef9f3225da110cc671cca0884015429d85de14020a3c50f092a36cc0a34145853a05120f7c5870c06016c0f7438f835e0e3c305860c871f0ecc7d6838f08de17b21d9c18b035d0e060fd8c0286f70f5476d400587aa143c2938004862b235c23588d8853b088414e41af835e11d418a42bb8cde11d415d4333866611a4237884486672c8423a883a86430c84234846f0f950c8648484750f910c5623487e4856f11d43f442338b8e08ca14dc56f0642113c134424983ca3eca0d1c24903460fb2124cdf1049101be037830684ef28f44948f9707a509260d18333049221dc0d182490b0e11ec18a4249834609240d1858700b6180413b42498582170210fc4a90c5e18d47618e588347068c0c583d11be20ada0d1c1f503160bec2178354825312a47b640b7896e02da013c0270251057e25c838080bb0fac02e413b849213fa05bc29b0345014e0af805280ef0ecc21e4017826e04ea009c21f016e004c00b80770abe3b7c70f407780ee0ed41bd44378a4239f2218c4750fad109e7a782c112a510962c3886110d1106679282c11959102652c89628763218c23b83b119590ffe32b82c1156d0f661ec8f4087e70fcc162842487e71b5c16186b687db196c160862a86ab18241aa41d383ca074a1f4c93312710f762b985710b76199a1e6c5871dc100e630382c100710ee6093845902790e7e43184411d6503fe2ae80ff08110cae1958402839b07340158561069a10e215bcf3d05860ada1cac3e908aa16140938f94833b049c22c819c87231df443f438f8f9a11bc48d437787ba1ed21b3cfc712c906660cc83cc869328dc160864e824702dc0238122819b0334245410d9fae043219dc27d0a8d04366f880710b0e0432199c2c50b810436154810d00b60c9618a847910f20b144d842d385a610da128c57304a10c5e292881e8627016c0ba81c5058a055217cc01f00460fca02ac4b300a90b4e2518a8309460b4a177c3770169) (q (ReplayFast.packedGroup 6 0x35bc007c13f001e001405a86c70df20afc3a386ad02e902d60ba8183000a04fc0078195097a05d43ec847b12b213fc05a847912cd06560ba8183000a003c09f819507fa11bc538418988f601da05ac45f07aa16cc0d58189002a009427d84970169067e23c8fdc832b062c0bac175027e06540078869000a3af20cac175027e003c43480050329066642c82bf11f105d60c08174832b11a45384175800a3d6c09fd007032a04fc0ba41958a4a05d60ba8433032a207c0c0816e832b003c459846b117905d66b5800f02a611840b7817482f315d4290821f0c9a14dc100838082eb11a423888b082df021415f82ee82bf015472c415588ea1f0a0a9c1810afe35f440f4147828e10842a88c10828f08040fb8203183903de0d681c281e7192c33d8146801f03cc007800501ed04a622c81271aa610bc2a540f7a00e060c37e40f3801e028c05680f309ea0f7c03f80790046004425e80f706720e4c16740f7886603ce00780051d0503163d08023003e00440108d53060e3a0202ac6310c6634dc3258146801f00140078055200e02c60c18226810739dc7b9400f801e0154350400f80aa003c27a8152801f05546b480f302be03dc02a800f0106031419180b0818b03145488a5515e22b7457b812902b718dc31a867f0c9a051a062c31909ba03145468a950242120c12b85aa818b13742348adb068205e475b408382be031402a815a801f01540af80f302aa05d42bf805b001e0c8c2388aab1532251447f8ab107ca15e40d68083050e36b2007c05502be03cc0ba805b001e2a444af8af1120a2b741a081ad0af205bc10e400f82ea016c26e8195151a29444ad800f1201065604282ef032a06b472c86310c6634dc3258f1f1a660f1454a419591fa3dac48341798906078a0bac15b018b0c8c062400f878a06b40078d3281e713b40af8055000a3cbc19180f282bf05546b4815502be13b402d817508e205e436a86310c6634dc32581951562051c51c41958daa18cc32586311a6e06545308147161d065636a86390c4218c430e84a907ca10fc2bc81290b3a1004151898882f311ac58f417580aa05540af84ed00b611c45858b39130a3b141f2857909521b54040863905461884200415f80aa057c0ad817514aa2bc436a86310c6634dc3258af7028f14840a3417582ea0f1454741759e3a077426e416f8a422bda0afc4ed02a9056e7c18af282ab01540a9c00500d1051e330867681ef2ad402ac0550316051c09280f6828f015407b84bd011204ee80384f681ef001402a900701b3060c0aa406580ca0e5a05ac515090e0a7202ac00500aa10cc7ad40af870a0d5202ac25d00a901ee5a08469165d01560028f7b1ec5001602a8011004200142c384bd00f607440578df107e606140d1870709fd02be057807b030212f40028055002200840e88df101a102be25e800500aa0044010807b03a20fcc29580b480f701ec0c580f680f701ec02a800500b603dc25e80110042075405680a300fe01e4011818103460ce41c982bd07bd01ee02a800501ee02ac0c0839500f602bc06c8780815f111473a878c80f701ec779818105f6016c7a980af01e103de25e800500aa0044010805b03aa03dc09d84bd002200840ea81831cda068a09dc13b00161cba09dc07908be016c18e807d0306068c38382830452015c223811b86361caa07bc05500b6039407b811388e20b1a07bc055112a03b2072c3010dd501b64bd8ae312f9015602a807100aa062c07b806d01a30aec1618f5280db01b407b881e80db12f4004805501ee03440fa82fb01b217c4036844707f1036623a8469088a20b2068c4bd000a002407b805502263d4c714866505f602bc1758ef301ca036405f8320815f38a433285fd0c6607d4190811b035a02fc0ac8e5907c61584068806d0ce2054c0578dba81a338a43318d3708ea11a441680d11071044e07b80f081fb0b74234846b116503de0c0805481a307a408b40bf8c6605647a1858a80ab015400284bd017e03dc02d815a817f12f402a800907e2060c02a84bd001202460a380859f0a3cca037c29704910026004872f01360a5c0f58fb2801301bc004405580aa02446b981c5012201546b9805b010902d66b980b5058a05e205ac05b085902462928055816a0154759839f000a218c2b985890cca18cc04880d1098a0c8c5344091800a15cc16285890cca18cc4318a69064611ac08984c480c30b04204896911ae0c2c5204055816a00141a4805507ba162433286330c3e018413b809102be24da048c13b06460242030c349058206f416083dd0b12198c31186650c660184191846b0daa25ea030c40912b625a47f0895c80ab02d403081e902de02fc0028349052a199430f86330122015419180fd07a501561a482950cc634dc2c1896914a2143c02a851f0c4e294a048c091098905be0f484eb06920a5433585a1058200142c1850f00aa147c18a8f7306cd057e105892c828f0b04177413b88123e5c47b41179b6e120c170811704a1024604884be824b15a46d440e989ee022622f85b303ca0a5c02e845106863c240928089032e062404e4089852e0222068c4bd0351032e16082c510da369c42840b584ba018204ec53f1cc902260e982f480c3022404e8d7300c10276044809c81231524048409d995a10641608f2c81230b040d682a50802) (ReplayFast.packedGroup 6 0x2671d803f0012401c0c58183000a00ec00281b4807f0024002803f0b5101860028b3680bb05bc57c403f800600fc0bf843309ee160c0f4808c807f001440a8009807e060c004403f8012062c803805d000a018401f859e80c30014284405d800600240c580b70276002600280030012060402e83ab0072010c221809280bf154c5a2405d814a000a021c5a7162500e65398b34801300140a04007800a2052001c005000e00240018e3b00e900ae68982c11e41000e01584f1000600e40c18005000e002401dc3c908f6167a01cc00303060014004802b000e167c092803e8057000c0c1802b0012001c001803b0346071c0db803908be1724115832a807700ac004800700060fc422f805c805700ac00280070012167c01d847b079100ee00280070012167c01d803f88f205ba01dc0070012161c0748002800f001c015c1830005001e004802b000e000c803844b008600ec22c803f0312138c09385670c860cc405a8fb303d6137c253403b808600ac27180070012000c803844b0312002400380030056401c03283cb05a609fc02184ab08961464261805f0c86069401d8061077a0f5c29c864b0bc608bc10c817d0139018613781d680bf0cb40cf40438056000c00390071c1a13f2015c003000e062c0029007076d009e0ce802707c2049c22c8567012e0ee4035802b094e0c2410984cc800f010c001800709e602c2021c00300be001c22f805d01b1001e0018183000a018427a884b000e001427a884b024a010a030c00500c21424803800280c30014004800300be212c030808900850186001805f09ed010e23d8ad48013062c001400788f22be2001c00702a2000c261807b0122001e0038009000600142788aa8800f010c0048007000605444a282c11472139c030872f0d4101862738aab155a2ac4030843b1d2201740c084c680c3148416b83708087002400180051551002600484f100860024003800308e2027c3ab40438086002427380030e5e060409040438012001c001804308e22a5423980611515010e2738469099e2a5c222848306e214845514009800a000c00389470582054c51d400780060544557800302a212ea001c005000e01a40018009008638342da4043918a0b0c4c24009801201a4002800314e6001c27883ac8013002427880af000600140048069166e13ac0368b068013000c0348007000a2ccc273800902ca010a004cb3f09ce2ce458584471aee198c3118fe11641000e03480cb01da000c7068005001211c445a82c312c1032e0768069089e001c0848e290cd6168406d80cb07d1036e034800701da000c0bd839501b5042646682c31331010e037850d095a010a076c0ed09e203b42738003000e1cbc7c140ff94de0b044bc40038006383400280ff00d2042403ac075058a0b0c49a4109830207c4161843081ff000c27880ed80d200140a9846901fd036e23885cf05862592001c00700d2000c2278fd30b1219ac2d080cb07d20604199400380d2001c00184e703d2113c7e985890cc634dc0028b471622045c1f38b268007001c03480db089e3f4c2c486630c4611cc07680031f0503b656b8ac315b23f8456540db889e3f4c2c486630c4600145a38b4316223f845934085808a3c62034c00502a2001c2688e0d1ebd001e0a8800703ea01a40428869012306040684085800e01a416281f508d203440c08d1280d3001c0fa815100d201ec4344069800e11a40fa81511eb225fc0c08a7080cb0664471400782a2001c034806510d101a6003800500d2021406d8a7309ce1cbc04840db8d42021405784e70e5d02be00280090bd10216002800700d20214539809f1eca0ffa04fc0ed084d0216350815309ce000c0c080ae80071464001406d8ae6111c2c486630c462cc47f08b1c80d3001c0a88005166a01ec0348005166a139c5a08a771216001459a8b3b0a423dcc3248d3700d901a6273872f00d101ee0a881811eb5000e256832d02123e340e3822b000610f41bf406d968204ac75c84e71675001e2988151000a001c234847108e62304227806d10c601dc03a809f1d6615cc2c4866b0b42032c449406d800e01960c082ba800f0f14036847100f6113c0038065010a25a457184e70811021604f8d6307b10196002800902dd018628c832d1f1a04240e3822b00063d441bf837900c9001e0ba807b089e11cc23883c50a620a5433585a109ce01840038ae301b6369c527406181da018404240ed8a320cb47c68109038e08ac7a880ec82eb01ec234800501fd05be7d88a5681ff3b2c7aa407b82a2001423a847100f605bc07f8abf1ac63cfa0b7c84b1ac62be203dc15100f503fe28c80691eb20cb408481051f1a071c001407b81e201ec273816e81e300147af40db91f60b04472406d82a60f140a884e708d2036c75e844f130214c403640db89ce054407f80db030203c206dc44f078a2b8c06d84dd013e0c3206dc44f1c5219b431680db066d03fe2348b2f08d2139c0b78b2b078a148429a864b0bde11cc23480691eb22b34314832d01fe146407584cd0c8206940c88a3082df11a41e28b1502563dd4595405d80ba0fec2ea859482a700140c0814082a305440a9843301fb05bc07e41518afe00142798d7d0bd104fe0028150801f21340078990816b0ca419882d4801f03bc57d4005801e35cc09f80050526)))) (q (q (ReplayFast.packedGroup 6 0x364c2e880f5008e0abc15582390392338c18f83030019011e78c8085008e32c467d818f03620e92043c29f012e05ac069808704fa09fc1428dab01320ab428a855f0239025e6348c9d01ba00bc62d85fb0b79021e11282af1b56316c2fd80868127001c1558561080a01460c1807a800f040c00387b70216024a024c5430cbd00f666481fb19cd001e047809d1b820004048808f0c1e00b407c812f0206052c01e8049184a080c0038caa809307dc0ff8c19000f15140038590807b034c01e81f703fe30646078dab1b8e01245fb403d81a633646128c9b18f60304028807302c2367c2e28dc7007a337a024c16100e609540ff8c51180a312c1d180df017a0462016ccc903fe30e2000c0911c16355471c8dcb01c600047508235014e09fc0168148800338e46aa804901220a3c047860f012e339c6618255013e21cc44482e7026e04bc7748c2f1906000406080b919e60e3462c409f811e38e404ec1370d29025e71c828f013a07ec7748d61012d027671c80911b960b3414f808f19920bf4125809d0b0e027c048808f199231ec0b182e90bfe17dc164409f82e238fc33c409d937e35841478e530649026e3f585210fd1025e3db809388f221e2036cea100d902460b682f6811f066c11b81f2811b19dc32885368113000c1da407b8006181203cc43f0d8901de001849e804f000c01340758006124a037c4cb066901b614781728017002c182406b80063b32034c6970d25007600e81810006136a00ec065005601140348003003a000c4d64069808a000c4d68003057e21d427984ed139a273c4ea85750952057c02a80f30daa0a8418c865907c60fdc76b89c48057000c4ea800300b612244e9887500d2272c032802b139a05e40358237139d01ae001806c8057000c034805b0912274c01580031396016c43a80650a36390c14881cb019e0f6c4e184e502ba01aa015c003135a019402d887504ce12244e988e9005613944e7406d88c20fba015c0030a4215d40154069800626b4032805b10ea099c24489d308c639e44ea856d0af613e44e780690a4223a4015c08301e60b84015899e80d70f0c3434069839605da033c57b09f1019600189d080c3072c086405f8006271a02ec6990b9a0dac1af8c1480af000c4e9404f800621d2022c0031225010e0018910807f000c443403b80060e3a016c02d0306142c6bd8ab4805b142c706802d009a011404783970326053a018c5651c9900b60cb81d500b63262015c5e30851009e5068469142e11bc0c187ec804733d4008c415190a104c640400b881e013a003c23d04fd001643888888007000c003800b000a12c471840058006001c02d800b004e401c0028011051a008c01582f91cc100ae00380031ae6009c803802b0e0e0aca015c05b09f9008e005800700b6000c0028027200e0044295810b08be132c20540118d861cf416287aa801701c4003c007005600b40018d690062002c0558023003e004401081e1025100b60018d690062049c055802d03d23c2c1ce402d800600ec01680031ad2031201dc0230a523a3c183402b8006001c01390070062001401584e7000600140038027200e00ac01d813100fe01e41a483dd0236015c16385890cd6185423b83730a3219a41cb83bd063234ac37982c10e8100ee0019007000a00ac158818300060fb437e403187e608ea013c0030192009a016c11301c900ae377873d05821eaa003c0030192001c00180050dde1b0c16187ab0afe39e421980310f31001e00384e7000600ac0c2800504c900ae01384e7000d009e001800503d9001e0c58003004e13c4003824d1569009e0138003000a1e9c3d5802b000600143cc802d006311c43b8402d81560e52015c003000a1e643c184451aee198c69b87ad003e004403e83531e3e147c28287a8804f000c05680a300fe01e4011801f00220084002857f1cf213cc6b4843309ea1e643d387511aa61e0c19c87a907be0f141a0839307061d92003c2b104f5000e0018007099237c2003c003000e00146b9810b0b5d00261c38357074e0cea003cd6f000700248038007005a000c015846b004d000e0028009200e001c01680310006117c033802708da01da018c075076d00b60c58009800e00c4004802d10d100c62bf8d5f0012001c23080fc80130604004402d88d2009a015c8631fb9009e0158eb08013207c003843301a23d6a003c0070306002400284f1006200b42cf846f01fd00260038183000e000c0048027006200b4004800708ae00142d68459001601bc2a983e100ba165c1d58521089a3b040b483708063002400380030062009e273851b08b201bc01340318012001c22b80050b0100b60c580079c76001400480071ac600b42d44007800e00b6004806f013600b42c38005007606040188a7280770024037809b027d00b60018e47005900e623e8d58806311c402e402d800a00b41118009000a35ac22985a8805b00246b48005166a3ebc037809a801300242788009007613d4002802d008600c41d584471c52198c31180ff1fc213ac02f402d83160024278803b001213d40018005005a00e4238847302de09141e4402d80760024001802d0012000c74a82e102da00ec00284f5031a382428f825d1d2236147d0806080770024278803b001213d400281830b0100ee01d84f1001100ee00484f501e1) (q (ReplayFast.packedGroup 6 0x1c19f834100560bcc02f82a9009a3a4c037402b9cf2156c7298071000635940158fd11db20b2c0a14007803639e42ad8e530172115c001800713ce11e43f1402b9cf2156c155813905b5001e00d80371cf215ec001815d003639e42bd855b08c6115c038806103ea000c0348e5d1f9a0e1c155802b000e121401840698036118c0fa806d040a080c0ff80691982329c065854509960092036c01b0172118c03881f500063114610843f03f607dc6158c15010a034c036408585e6053461a4061803607d4001806100e202bc51584571cf2118c05c8a030ab627d421f8007055501860018079124d006e00d806100cf02e403d406180c202c4042406180ce006e02181f5004e000c01982c5003626f47068074808701c4048401b83ea000c05a801b00e2024c053847503021f3200dc0b5008607d4001803f004e02bc16280610ade26dc47383c5089e098400d40b58086000c03c806700f602e42728927010a24847b5858d1231010e0fa8003016a01c40218079124a00b417740b583ea02d403a8033004d02e66be810b1c9d02d6001807b016228645088d7d02f215ec5094079814e02c4023c2bf0006011c14f81f5010e115c4d989c10056121473c857b1376156423189ad016a13bc4de8eb90cfa19fc31285a100f210dc04c8595135d02d615f8003008e0a7c0fa808708ae26cc73c857b137600ac1f3855b137211ac04c82df01d604e40be815705122b4c4ce40a783ea029c14f8090805b118401640b188d200aa04bc46f0055024604b809100060614016802b016211bc3f640b1830a000c161846f0f99025e048802d012d029665f82a518e1024601e8091012f00ac0fa84690125024604882c30056000c04b40918056000c052845f012102960158469011d025e22f846b13e5024e0018093142d024623589168107120424289f88057000c0158047141a0b0c038891a808f00f4016402b800626d416280270056281c0238a05012e39e2023c003136a0b1401382bf1236011c2ad82ab0216020a023c49b008d020e23889e88057000c4da82c5004e00ac2bd80a48057000c4da82bf12360b1401380910056072c475808309de282a041c003136a097c15f891b00e615d4290808301e60b8417185e308522692015c003136a0afc48d8073058a009c6aa89a505c613bc505802b00e615d400186770a4219fc04185a111d610dc14889da814b39e4023409780e615ec04881790ab6000c2b28a0b136a0afc48d8e530fca11ec6d489da807b118c01e409180062822046c003141501ce0018a0e80cb118c03d405d8006019402e82c1058a1b4402d86b480cb023400183b500bb000c02e846f0e21017602e8065030601ca046c0030e0101ce19e875d0ec211b43c54067807a00b2032c0030e390176001868a806701ec00183b5015e15bc1c78d6300ba016c7038ff301620694019405d8006161c1da80910b0e11a405140418816010429e402d80e200b46b5818b0302025c23a87cc80af11f425240499a3a0e1c691403180620da41b28c4c8063343c1b58c40805b357c2ac8073006200b402b8d6b143a012427984cb00ca0334006818b1c7e08dc7e680c91ad627fc1a08a15014a110c02e8203188901260168057046e38fc6b58a1d13fe23c427984cb00ca3f3400680b5034e32e42218048805b0c6402b829f019202e46af856d0ab608dc71f8d6b05f612f4254802d145239244788159035a162c0fc863f0c7626a42f982a70516019c066800d03e6073c0a385d305020bfc0c381e680cf162c31d85e7035a27fc25481f500ca02d407b84d70a46076c2eb85d90bc217ac10d8231045e02ec135404983162852016c1bb1c7e08dc7e68d6b09ea033425e829f0aca073c01681f30092051c027854100b9015e6b5818b00ae019c03d405781b203440678319019238fc6b584f30316148402b86d50c6218cc69b864b0119015e02b89fb1ed6284206cc5310a99007e00f830e81a3062c0648e3f1ad6280c06884bd00ae0d042798889046e033c7e684cb0a6228641e28443197234640d380a511e5034671f8d6b1406033c18c80c9144212a425f86390c2e27540c58a190886081a067cd5f0ab201ce0c580728197163c34d836906c6332a064cd6b046e062c5098181056d029605283da817302e430c40c5909e03bc57e40b981d63c6a05bcc05189e107462240b594460d044ff40679ef635f42ac85950bb500960338e78803f009400f85b31bb5026600189b080bf04d4080805e801b02dc4628155001a02dc46281050b95003600688cb1ece02e2006c00d016a026446580b902223e8c15540b9816e01ea04cc09900e2226205bc183016b1f0c23788be8163000c6984089800607f2021c089008502be00181ee814f000c7bf40a380060ae2026c04d0d1d027e1d783ba8133000c69740578132007404f82c300ad027e001801d09e221d204ec4f50039015e27780568133000c4e6409780f610cc48e409380060e42048c003076a3e1a047c0031239021e042800310fd021600189b7057e2472039c40300f5011e6af803d88c201ea017c0350856100a016c36d10b6214c0d68880801b000c0e040018122023c6648001005a00f40fb820f1961000601b8007012231a40478cc900020a7c61c8093005e04f41788dfb193a01cc06e8097010e339c6ce85a30b4a) (ReplayFast.packedGroup 6 0x21e02a806793f6011c0334059800600f4040809900b2001c02e8087081a01d402d807f02fa12647a2407f8126022c50a80db142201fc509408780ba014402ac073004e27fc4fd86d500aa280a02cc08101323afc6ee80cf0ab2155c043809b08060164022409b87160e240ef408781323afc067855901023774001803d00ea021c02dc0bb00b5021e201805f8716017a02cc46b00cd007668e8cd3192633bc637816704aa030c00e40298002021a010c029004201340558c34805330dc67e80591a09008661c804b19fd00560148021002a0512036c06d0102026c2a74087801a0214016403388fe12140454017802e00ca016c02d010d033e73c8032801300b400440bf805a035a05ac02d1db102ce01680b2803300b400c40a19c7e00ca04dc4e90065026627a803280e700b4039408189da00ca036c4e5006501a601689ba80c300b44de403d89e600ca01cc0e1163100de01685b080630004001887a800f00b400280070062060c034808680630004001806d0f6d001e019800709da000c51280330072001c02d846109da034427980b109ea000c0028a21124e28a450184a90af2025c68c80930116060c73c81ab0bca15642ab80e7080a100c26c8c9101f60c6420880a10102147c0188036800f00cc27a8003000e13b4279803d00c201ec058846101a202642038083008902664ff80cf1429018601984f5000e13b4279803d0006118c0c184a508fa101c16c403d806600f417e80390006001404c89211446286c05885390c96194c3168025030639e43f4855908f602fc4ef806111dd00960138a13004a024c24e4007805a00cc27a8039000613b4003825b13e202c423080d113fe025c68c8cfd01263f4476c852f142a060c73c87eb0aae0b2c23d8e6513c1001e0018007030601b43f44007806600b401c80990162009c2308003142600940498d23000e3412032c3f500f611e40c187cc80730004001803907ea01ec23c81830f6d00e601984ed00660fd4032803300060fd405a853100f611e40c18e79094a197404d856d007102d6001800100660fd403d847903061edc27a87ea8133000c4f740918006286a01ec033007a00cc11b80331c7e00b404c8091000601cc05a8d19012e26ea05ac02d074e39741ab8d251a463b642894099806600b405a8091150213cc53f805100e6025c68c8fcd01a234340238098816b00b4000800310e50246019802d000a03642bd84ed1cf2021c0498091016a01ca06cc0331ad200cc016807300ea026406c800301b609d423e89bd1376101c4e040db805a024c4db40d9805a00cc000800309ea21ca069c03d006502260168005011103460588fcd0621033e04b80931a31032e24280448193247c49181dd1241031e72580328173016c05c8071800601c205cc0330172000c27984f509da02ee016809913e227bc4f680970952056c3aa40b980ce01ea03bc457006501c6000887880cf00cc001845713cd016e00189f480a335a4019404f8aea15dc0134037851226aa016c619005a00ca002c033000a019a012c0271426120c5124005800a00cc038800300ee115c2318e790af6014401b82f3004a132c34f805b00f230d40278cfe80f302740518c3880b733ec619805919ed00960198457006e01c473c857b08c6000c02882f3000202e402d802500860cd40638cfb186601640268cf7070e33e203bc1070065001602880710006016c0024051806638e4147800300e2359c07c8ead1da500ce03c80bb00ee0144082800100b6394c1a58183023e00ca03bc18300ed02ee0c0807880a3014403c40b5813202c62c68d6300f102be0578bf3009a3172057c0ab00b22fd203ec07d193e0134605407d815601646064033806601f200dc359003502ae1af801a814f0f1c00d40a386ba006a04ec35b0035025e1a0801a8127110c00d40918892006a046c23f00bd022e0018a18806300c41104085878a006a03fc0550da901e6022846f000601e2019c4730066231a03ec033115901e63f68033800600ca03ac43f003500be1df801a802f006c23182750356005c0174035806a006a039c0031365010e0218da880d7010c37a405f80861642019c0431c8a01ac02f803280d70ed42c3806b00b601d2037c46b008901b6237804480d311a4022400580020012022c069008a3dec0284069808a060400080030146016c43e40638782006a022c063008a028c034806f003601cc23184f509e601b473c857b0ab2115c001808d141227dc2cd8e190c1901be000800310f901b60018a0680d3000c0d7406380060eca030c0431a790116001805b000221f2021c0030086011402fc183071d01761b2801a80b30d8c00d404f86d2006a026c36b0035012e1b0801a808f0c8c00d4045808a060c02140458aca15a411340438ad201ea01fc115009500ee51085211439006e00d8001013a013a018c07d00fe37ba015c0ab0921009e00189fc803b0174031401b80060162003ced9011500060038027058a000400180431359001e00080071e560072003c0070172000c21a4007800201e402240018036060c001801b0936001c0238001012e1f32003c00103ea024401f40018036000401381830075000600d845700e207d40018e7908c602e42bd800713fa27bc21f802b00320002003c1f5003600dc73c855b0172118c22b80710006))) (q (ReplayFast.packedGroup 5 0x76035800b00da391c27c401b8002220a00cc00110ed005600088808027000c429400f8112002e001800f001601ea007c077001600f40408099007d002e009808101a202c400780ad007a026400180b5008e007400d81370082101420585590632031c02a80b3091e025c0058015003100760018047001e02d4009808101a202c401e80990096028c00380551a8e025c005809114460094512401b8006011c00980b1007a020404c801b180a02ac04e800700aa351c2098c068037000c023800f016a004c04080d1016200f404c801b000e351c00e805513fe27ec501802500f1007620b80b68037000c023800f016a004c04080d101620e6c01e8099077a02ac03380350042288c5128069027a007c05382e5020a014c7568c0e8027020406880b1001e0e6c054803d0132006c00983bd00ba01340018055016a011c03f80c70306027c2ac84050806136400f81371d5a00846008c4900fa096402980bd018602bc615808d0129004e0078007075e02646a3808101a202c400180b5008e004c0058d03004e27fc2908a028027000c023800f000e011404c8d470036020406880b1003a27fc0308a290126121450a82fd05c6008c1e78183135200dc1088012803b000c0078007008a0ebc04c8d470036020406880b1007a007401289fb0122121401d8d20804b000c02280b10102009417e806900e612142034025800a000c0078007008a02c401e8081013214e43258633004a031c1e7855908060c6436a837500d200640d281830246032465988ee804b194c31686491a6e020c75c8024803b000c50180930116060c1e785e480370204068800f0132006c0038d470752011468e84671a2d006e04080d10006003c02380b519fe02c41cd801b0306041409e8215041a123c00e401b8006011c64980b519fe0e6c05980cf013e156468f900304b204dc07d8c451d5a03040298ca0801f0264007801b02fa033c2ac8403016212647a2805f01a9006e040800f01a202c402c8003007a02640028ebf1a96001c00d8d1d008a00cc01c808513f1006e02380d10162012c00d806700aa016c05b81370426011401980a4808f02c4087400f80a2000c01e80810132003c75f803f808e021a007c0050132020401e80030092001c0338059001e0d5c03d8183007e02e409b821300c9019e00d809700a901966378cb9054a019202dc08f010a264a024c0810092009a01fc005027a00fc01a40498132020401e8003008f01bc02d400f86ae04cc097816b025a007c01a83bd1d7e351c0c18045001e31b402a8d0b1a22025c24280c51329003e033805b008e003c04b8090801f01246378485001d) (q (ReplayFast.packedGroup 3 0x2fc00080130062005403a8071080a100c0be80e71aea00440658c61045a191c65d401581963472006c4a1000d0026018801b012e0e1c0168093090634740158252800f01b4003801d0142002c0028003000200c4009801b012e0034014802d1c1a024c01781cf002a006428a8009197206b442d400d800a028400580310006006c04b8001003a004c007804f000e033c0c18559003e013403a807101a2005c1bb80cd004238342ca800d00c60062010c1cf002a06b460a401f80ae060c00d80970026007c27c81cf002a010c00c847700e203441bb81ad1971007e04b8e0d001a018c75c80190cfa1654312841f00e1) (ReplayFast.packedGroup 1 0x1a6001c03680a1070e000c00e800f00160014018801b012e00240678559001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20689 : (runProg 6 (evenMask 217) (s20689,get4 s20689 0) p20689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20689 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z981 28),(R Z5479 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2160 u58 58),Z6757,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3610⟩,⟨⟨Z247,(R Z5096 u27 27),Z247,Z247⟩,⟨(R Z1231 u87 87),(R Z5646 u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2404,Z7241,Z2404,Z2404⟩,Z3935⟩,⟨⟨Z476,Z5268,Z476,Z476⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5791 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7779,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4319 u27 27)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5396 u109 109) u127 127),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1928,Z6142,Z1928,Z1928⟩,(R u121 Z3058 121),Z4596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z5498 u27 27) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,Z3713⟩,⟨⟨(R u7 Z317 7),(R Z5128 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1290 28),(R (R Z5682 u100 100) u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u80 Z2489 80),Z7379,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z4095⟩,⟨⟨(R u76 Z522 76),(R Z5322 u27 27),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1724,(R Z5820 u109 109),Z1724,Z1724⟩,⟨Z2830,Z7831,Z2830,Z2830⟩,(R (R Z4368 u27 27) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5421 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z6278,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3335,Z4668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R (R Z5597 u100 100) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,Z6860,Z2245,Z2245⟩,Z3787⟩,⟨⟨(R u7 Z341 7),(R Z5170 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1407 28),(R Z5716 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7581,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4166⟩,⟨⟨Z615,(R Z5354 u100 100),Z615,Z615⟩,⟨Z1773,(R Z5852 u127 127),Z1773,Z1773⟩,(R u116 Z2916 116),Z4452⟩,⟨⟨Z903,(R (R Z5442 u27 27) u127 127),Z903,Z903⟩,⟨Z2042,Z6446,Z2042,Z2042⟩,Z3422,Z4915⟩⟩,⟨⟨⟨Z141,Z5077,Z141,Z141⟩,⟨Z1195,Z5618,Z1195,Z1195⟩,⟨(R u76 Z2284 76),Z7019,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3854⟩,⟨⟨(R u65 Z415 65),Z5205,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z5760 u127 127),Z1553,Z1553⟩,⟨Z2665,Z7639,Z2665,Z2665⟩,Z4276⟩,⟨⟨(R u7 Z719 7),Z5376,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,(R u121 Z2963 121),Z4527⟩,⟨⟨(R Z942 u27 27),(R Z5461 u27 27),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2082 u100 100),Z6626,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3519,(R Z4956 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4991 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1000 116),(R (R Z5483 u27 27) u109 109),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z2187 u110 110),Z6763,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3642⟩,⟨⟨Z269,(R (R Z5101 u27 27) u127 127),Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z5656 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2420,Z7261,Z2420,Z2420⟩,(R Z4062 u27 27)⟩,⟨⟨(R u76 Z481 76),(R Z5285 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1689 65),Z5797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7798,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4330 u27 27)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5402 u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4622 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5019,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5507 u27 27) u127 127),Z1079,Z1079⟩,⟨Z2224,Z6831,Z2224,Z2224⟩,Z3722⟩,⟨⟨(R u71 Z322 71),(R Z5140 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5687 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),Z7496,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4102⟩,⟨⟨Z535,(R Z5340 u100 100),Z535,Z535⟩,⟨Z1744,(R Z5826 u109 109),Z1744,Z1744⟩,⟨(R u117 Z2854 117),Z7850,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4422 u100 100)⟩,⟨⟨Z877,(R Z5428 u27 27),Z877,Z877⟩,⟨(R u71 Z2007 71),Z6374,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355,Z4684⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5041 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5602,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,Z6868,Z2253,Z2253⟩,Z3826⟩,⟨⟨(R u71 Z363 71),Z5181,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5727 u109 109),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u116 Z2599 116),Z7601,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4192⟩,⟨⟨(R Z647 u109 109),(R Z5358 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1790,(R Z5862 u127 127),Z1790,Z1790⟩,(R u57 Z2945 57),(R Z4466 u127 127)⟩,⟨⟨Z907,(R (R (R Z5446 u27 27) u100 100) u109 109),Z907,Z907⟩,⟨Z2052,Z6506,Z2052,Z2052⟩,Z3428,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5081,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1203,Z5623,Z1203,Z1203⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7141,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3861⟩,⟨⟨Z436,(R (R Z5210 u27 27) u100 100),Z436,Z436⟩,⟨(R Z1574 u27 27),(R Z5765 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u116 Z2697 116),Z7705,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4286⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5381 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1833,Z6026,Z1833,Z1833⟩,(R u126 (R u121 Z2997 121) 126),(R Z4560 u109 109)⟩,⟨⟨Z952,(R (R Z5465 u27 27) u109 109),Z952,Z952⟩,⟨(R u121 Z2112 121),Z6654,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3545,(R Z4961 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5004 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1009 116),(R Z5488 u27 27),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2193,Z6793,Z2193,Z2193⟩,Z3651⟩,⟨⟨Z292,Z5118,Z292,Z292⟩,⟨(R u121 Z1270 121),(R Z5665 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2449 u109 109),Z7273,(R Z2449 u109 109),(R Z2449 u109 109)⟩,(R Z4074 u100 100)⟩,⟨⟨Z485,(R Z5314 u27 27),Z485,Z485⟩,⟨(R u65 Z1700 65),Z5804,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7812,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4339 u27 27) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5407 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u110 110),Z6202,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5027,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5564 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2237,Z6838,Z2237,Z2237⟩,Z3775⟩,⟨⟨(R u71 Z329 71),(R Z5149 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,(R (R Z5692 u100 100) u127 127),Z1378,Z1378⟩,⟨(R u121 Z2542 121),Z7535,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4128⟩,⟨⟨(R u76 Z576 76),(R Z5344 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1757,Z5838,Z1757,Z1757⟩,Z2878,Z4432⟩,⟨⟨Z888,(R Z5433 u27 27),Z888,Z888⟩,⟨(R u71 Z2016 71),Z6398,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z5608,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2269,Z6880,Z2269,Z2269⟩,Z3830⟩,⟨⟨(R u71 Z367 71),(R Z5193 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5733,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,Z7613,Z2632,Z2632⟩,(R Z4255 u27 27)⟩,⟨⟨Z657,(R Z5365 u109 109),Z657,Z657⟩,⟨(R Z1813 u100 100),Z5962,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2951 121),(R Z4492 u100 100)⟩,⟨⟨Z913,(R (R Z5451 u27 27) u100 100),Z913,Z913⟩,⟨Z2059,Z6578,Z2059,Z2059⟩,Z3489,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5088 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1221,(R Z5630 u109 109),Z1221,Z1221⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7167,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3866⟩,⟨⟨Z460,(R Z5219 u27 27),Z460,Z460⟩,⟨(R Z1600 u87 87),Z5769,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u116 Z2705 116),Z7715,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z4294⟩,⟨⟨(R u71 Z742 71),Z5387,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,(R u57 Z3020 57),Z4568⟩,⟨⟨Z967,(R Z5470 u27 27),Z967,Z967⟩,⟨(R u121 Z2125 121),Z6698,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3568,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5009,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5493 u27 27) u127 127),Z1023,Z1023⟩,⟨Z2200,Z6802,Z2200,Z2200⟩,Z3661⟩,⟨⟨Z297,Z5124,Z297,Z297⟩,⟨(R u121 Z1277 121),(R Z5673 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7291,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z4086⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5318 u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1712,(R Z5815 u127 127),Z1712,Z1712⟩,⟨(R u126 Z2815 126),Z7823,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4358 u27 27)⟩,⟨⟨(R u65 Z849 65),(R Z5416 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u110 110),Z6230,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R Z3234 u61 61) u64 64),Z4652⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5031 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5591 u100 100),Z1108,Z1108⟩,⟨Z2241,Z6852,Z2241,Z2241⟩,Z3782⟩,⟨⟨(R u7 Z335 7),Z5155,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u92 92),Z5711,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7548,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4142 u100 100)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5349,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1762 u100 100),Z5844,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4444⟩,⟨⟨Z895,(R Z5437 u27 27),Z895,Z895⟩,⟨(R u71 Z2022 71),Z6426,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385,Z4908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),Z5612,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2275 76),Z6988,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3835⟩,⟨⟨Z387,(R Z5200 u109 109),Z387,Z387⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5751 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2638 u52 52),Z7623,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u80 Z689 80),Z5371,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1819,Z5982,Z1819,Z1819⟩,(R u121 Z2956 121),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z917,(R Z5455 u27 27),Z917,Z917⟩,⟨Z2072,Z6602,Z2072,Z2072⟩,Z3501,Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5092 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1226,Z5638,Z1226,Z1226⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7222,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3881⟩,⟨⟨(R u76 Z469 76),Z5245,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5777,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7771,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z4308⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5391 u109 109),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u117 Z1903 117),Z6086,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3032 57),Z4584⟩,⟨⟨Z973,(R Z5474 u27 27),Z973,Z973⟩,⟨Z2145,Z6740,Z2145,Z2145⟩,Z3585,Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4985,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z984 28),(R (R Z5480 u27 27) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2183 u110 110),Z6759,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3611⟩,⟨⟨Z261,(R Z5097 u27 27),Z261,Z261⟩,⟨(R Z1232 u87 87),Z5650,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2407,Z7244,Z2407,Z2407⟩,Z3947⟩,⟨⟨(R u76 Z478 76),(R Z5269 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1659,(R Z5794 u109 109),Z1659,Z1659⟩,⟨(R (R u117 Z2767 117) u125 125),Z7781,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4320 u27 27)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5397,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1931,Z6146,Z1931,Z1931⟩,(R u121 Z3059 121),Z4600⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5015,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u87 87),(R Z5500 u27 27),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2213,Z6813,Z2213,Z2213⟩,Z3716⟩,⟨⟨(R u71 Z318 71),(R Z5132 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1291 28),(R (R Z5684 u100 100) u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u80 Z2498 80),Z7392,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z4096⟩,⟨⟨(R u76 Z523 76),(R Z5324 u27 27),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1726,(R Z5821 u109 109),Z1726,Z1726⟩,⟨Z2843,Z7843,Z2843,Z2843⟩,Z4394⟩,⟨⟨Z859,(R Z5422 u27 27),Z859,Z859⟩,⟨(R u7 Z1987 7),Z6350,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5037,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),Z5598,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2247,Z6864,Z2247,Z2247⟩,Z3789⟩,⟨⟨(R u7 Z344 7),Z5172,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1409 28),Z5722,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7584,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4168⟩,⟨⟨Z620,(R (R Z5355 u100 100) u109 109),Z620,Z620⟩,⟨Z1787,Z5854,Z1787,Z1787⟩,(R u116 Z2917 116),Z4458⟩,⟨⟨Z904,(R (R Z5443 u27 27) u100 100),Z904,Z904⟩,⟨Z2044,Z6458,Z2044,Z2044⟩,Z3424,Z4918⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5078,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1197,Z5619,Z1197,Z1197⟩,⟨(R u76 Z2287 76),Z7031,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3858⟩,⟨⟨(R u65 Z418 65),Z5206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1557,(R Z5761 u109 109),Z1557,Z1557⟩,⟨(R u116 Z2693 116),Z7656,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4278⟩,⟨⟨(R u7 Z722 7),Z5377,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z6010,Z1827,Z1827⟩,(R (R u121 Z2964 121) u125 125),Z4528⟩,⟨⟨(R Z943 u27 27),(R Z5462 u27 27),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,Z3528,(R Z4957 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4992 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1003 116),(R (R Z5485 u27 27) u109 109),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z2188 u110 110),Z6772,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3644⟩,⟨⟨Z270,(R Z5115 u100 100),Z270,Z270⟩,⟨(R u57 Z1244 57),(R (R Z5662 u100 100) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2432,Z7262,Z2432,Z2432⟩,(R Z4063 u27 27)⟩,⟨⟨(R u76 Z482 76),Z5296,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1692 65),Z5799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7799,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z4332 u27 27)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5403,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,(R u116 Z3105 116),(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5020 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5508 u27 27) u127 127),Z1082,Z1082⟩,⟨Z2226,Z6832,Z2226,Z2226⟩,Z3756⟩,⟨⟨(R u71 Z324 71),Z5142,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5688 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2535 121),Z7497,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4114⟩,⟨⟨Z538,Z5341,Z538,Z538⟩,⟨Z1746,(R Z5830 u109 109),Z1746,Z1746⟩,Z2857,(R Z4424 u100 100)⟩,⟨⟨Z879,(R (R Z5430 u27 27) u127 127),Z879,Z879⟩,⟨(R u71 Z2010 71),Z6378,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357,Z4688⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5045,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5603,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,Z6874,Z2254,Z2254⟩,Z3827⟩,⟨⟨(R u71 Z364 71),Z5190,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5729 u109 109),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u116 Z2602 116),Z7605,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4204⟩,⟨⟨(R Z650 u109 109),(R Z5361 u100 100),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1791,(R Z5868 u127 127),Z1791,Z1791⟩,(R u57 Z2946 57),(R Z4474 u100 100)⟩,⟨⟨Z908,(R (R Z5447 u27 27) u100 100),Z908,Z908⟩,⟨Z2053,Z6514,Z2053,Z2053⟩,Z3430,Z4930⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5082,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1207,(R Z5624 u127 127),Z1207,Z1207⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7145,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3862⟩,⟨⟨Z440,(R (R Z5214 u27 27) u109 109),Z440,Z440⟩,⟨Z1580,(R Z5766 u109 109),Z1580,Z1580⟩,⟨(R u116 Z2699 116),Z7707,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z4288⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5383,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1836,Z6030,Z1836,Z1836⟩,(R u126 (R u121 Z2998 121) 126),Z4562⟩,⟨⟨Z958,(R Z5466 u27 27),Z958,Z958⟩,⟨(R u121 Z2117 121),Z6674,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3547,(R Z4963 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5005,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1012 116),(R Z5489 u27 27),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2194,Z6795,Z2194,Z2194⟩,Z3653⟩,⟨⟨Z293,(R Z5119 u109 109),Z293,Z293⟩,⟨(R u121 Z1271 121),(R Z5670 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7274,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z4080⟩,⟨⟨Z486,(R (R Z5315 u27 27) u100 100),Z486,Z486⟩,⟨(R u65 Z1701 65),Z5805,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),Z7814,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4342 u27 27)⟩,⟨⟨(R u1 Z823 1),Z5409,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1972 u110 110),Z6206,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3231,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5028 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5580 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2238,Z6848,Z2238,Z2238⟩,Z3776⟩,⟨⟨(R u71 Z331 71),Z5150,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z5696 u100 100),Z1384,Z1384⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7539,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4130 u27 27)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5345,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1758,Z5840,Z1758,Z1758⟩,Z2888,Z4434⟩,⟨⟨Z891,(R Z5434 u27 27),Z891,Z891⟩,⟨(R u71 Z2018 71),Z6406,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5058 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5609 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2271,Z6882,Z2271,Z2271⟩,Z3831⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5195,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5736,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z7614,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4258⟩,⟨⟨(R u46 Z659 46),Z5366,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1814 u100 100),Z5966,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2952 121),(R Z4494 u100 100)⟩,⟨⟨Z914,(R (R Z5452 u27 27) u100 100),Z914,Z914⟩,⟨Z2064,Z6582,Z2064,Z2064⟩,Z3493,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5089 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,Z5632,Z1223,Z1223⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7207,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3868⟩,⟨⟨(R Z461 u12 12),(R (R Z5221 u27 27) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5771,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u116 Z2707 116),Z7723,(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z4296⟩,⟨⟨(R u71 Z745 71),Z5388,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u53 53),Z6066,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3021 57),Z4570⟩,⟨⟨(R Z968 u87 87),(R Z5471 u27 27),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z2131 u109 109),Z6724,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3570,(R Z4971 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u53 53),(R Z5494 u27 27),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2202,Z6803,Z2202,Z2202⟩,Z3691⟩,⟨⟨(R u7 Z304 7),Z5125,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z5678 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,Z7328,Z2454,Z2454⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z515 u12 12),(R (R Z5319 u27 27) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1714,(R Z5816 u127 127),Z1714,Z1714⟩,⟨(R u126 Z2816 126),Z7824,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4362 u27 27)⟩,⟨⟨(R u65 Z851 65),(R Z5417 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z6238,Z1977,Z1977⟩,Z3317,Z4654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5033 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5592 u100 100),Z1114,Z1114⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,Z3783⟩,⟨⟨(R u7 Z337 7),Z5163,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),Z5712,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7549,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4150⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5350,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1763,Z5845,Z1763,Z1763⟩,(R u116 Z2905 116),Z4446⟩,⟨⟨Z897,(R Z5438 u27 27),Z897,Z897⟩,⟨(R u71 Z2023 71),Z6430,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,Z4911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5073 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z5614,Z1182,Z1182⟩,⟨(R u76 Z2278 76),Z7005,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3839⟩,⟨⟨(R u1 Z389 1),Z5201,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5753 u109 109),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2644 116),Z7624,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4268 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5373,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,(R u121 Z2957 121),Z4516⟩,⟨⟨(R Z938 u27 27),(R (R Z5456 u27 27) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2077 u100 100),Z6606,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3503,(R Z4953 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5093 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,Z5640,Z1228,Z1228⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7223,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3882⟩,⟨⟨(R u76 Z470 76),(R Z5246 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1606,(R Z5778 u127 127),Z1606,Z1606⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7772,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R Z4310 u127 127)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5392 u109 109),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1919 u109 109),Z6098,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3046 121),(R Z4586 u127 127)⟩,⟨⟨(R u28 Z975 28),(R Z5475 u27 27),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z2149 46),Z6741,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3586,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4988,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z987 28),(R (R Z5481 u27 27) u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2185 u110 110),Z6760,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3613⟩,⟨⟨Z264,(R Z5099 u27 27),Z264,Z264⟩,⟨(R Z1233 u87 87),(R Z5652 u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2413,Z7245,Z2413,Z2413⟩,Z4050⟩,⟨⟨(R u76 Z479 76),Z5270,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1663 1),(R (R Z5795 u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7787,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4322 u27 27) u100 100)⟩,⟨⟨(R u80 Z800 80),Z5400,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,(R u121 Z3060 121),Z4614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5016,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5502 u27 27) u127 127),Z1076,Z1076⟩,⟨Z2220,Z6814,Z2220,Z2220⟩,Z3719⟩,⟨⟨(R u71 Z319 71),(R Z5136 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1302 28),(R (R Z5685 u100 100) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7490,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4098⟩,⟨⟨(R u76 Z525 76),(R Z5325 u27 27),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1729,(R (R Z5822 u109 109) u127 127),Z1729,Z1729⟩,⟨Z2850,Z7845,Z2850,Z2850⟩,Z4414⟩,⟨⟨Z864,(R (R Z5423 u27 27) u109 109),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6358,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,Z4674⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5039,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5600 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z6865,Z2248,Z2248⟩,Z3818⟩,⟨⟨(R u71 Z361 71),Z5175,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1412 28),(R Z5724 u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7585,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4170⟩,⟨⟨Z631,(R Z5356 u100 100),Z631,Z631⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,(R u116 Z2923 116),Z4462⟩,⟨⟨Z905,(R (R Z5444 u27 27) u100 100),Z905,Z905⟩,⟨Z2047,Z6474,Z2047,Z2047⟩,Z3425,Z4919⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5079,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1198,Z5620,Z1198,Z1198⟩,⟨(R Z2289 u100 100),Z7046,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3859⟩,⟨⟨(R u65 Z424 65),(R Z5207 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1562,(R Z5762 u109 109),Z1562,Z1562⟩,⟨(R u116 Z2694 116),Z7682,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4280⟩,⟨⟨(R u7 Z723 7),Z5379,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z6014,Z1829,Z1829⟩,(R u126 (R u121 Z2992 121) 126),Z4532⟩,⟨⟨Z945,(R (R Z5463 u27 27) u127 127),Z945,Z945⟩,⟨(R u57 Z2086 57),Z6638,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3530,(R (R Z4958 u27 27) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4995 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1006 116),(R (R Z5486 u27 27) u109 109),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2189,Z6774,Z2189,Z2189⟩,Z3647⟩,⟨⟨Z289,Z5116,Z289,Z289⟩,⟨(R u121 Z1265 121),(R Z5663 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2434,Z7265,Z2434,Z2434⟩,(R Z4064 u27 27)⟩,⟨⟨Z483,Z5310,Z483,Z483⟩,⟨(R u65 Z1695 65),Z5800,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7808,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4334 u27 27)⟩,⟨⟨(R u80 Z808 80),Z5405,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1966,Z6190,Z1966,Z1966⟩,(R (R Z3120 u92 92) u128 128),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5021 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R Z5543 u109 109),Z1088,Z1088⟩,⟨Z2233,Z6834,Z2233,Z2233⟩,Z3762⟩,⟨⟨(R u71 Z326 71),Z5146,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1339 u94 94),(R Z5690 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7508,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4116⟩,⟨⟨Z545,Z5342,Z545,Z545⟩,⟨Z1755,(R Z5835 u109 109),Z1755,Z1755⟩,(R u117 Z2863 117),Z4428⟩,⟨⟨Z882,(R (R Z5431 u27 27) u100 100),Z882,Z882⟩,⟨(R u71 Z2012 71),Z6382,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5046 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5606,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z6875,Z2256,Z2256⟩,Z3828⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5191 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1447,(R Z5730 u109 109),Z1447,Z1447⟩,⟨Z2611,Z7607,Z2611,Z2611⟩,Z4214⟩,⟨⟨(R Z651 u109 109),(R (R Z5362 u100 100) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4478 u100 100)⟩,⟨⟨Z911,(R (R Z5448 u27 27) u100 100),Z911,Z911⟩,⟨Z2055,Z6518,Z2055,Z2055⟩,Z3443,(R Z4937 u27 27)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5085,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1219,(R Z5625 u109 109),Z1219,Z1219⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7148,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3863⟩,⟨⟨Z458,(R Z5216 u27 27),Z458,Z458⟩,⟨Z1585,(R (R Z5767 u109 109) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2701 116),Z7713,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z4290⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5384,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1839 u52 52),Z6034,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3018,Z4564⟩,⟨⟨(R Z964 u87 87),(R Z5467 u27 27),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u121 Z2119 121),Z6678,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3563,(R Z4964 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1015 116),(R Z5491 u27 27),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2196,Z6799,Z2196,Z2196⟩,Z3656⟩,⟨⟨Z294,Z5120,Z294,Z294⟩,⟨(R u121 Z1274 121),(R (R Z5671 u100 100) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7275,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z4082⟩,⟨⟨Z491,(R Z5316 u27 27),Z491,Z491⟩,⟨(R u65 Z1703 65),Z5809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),Z7818,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4346 u27 27)⟩,⟨⟨(R u65 Z840 65),(R Z5411 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u110 110),Z6214,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5029 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5588 u100 100),Z1103,Z1103⟩,⟨Z2239,Z6849,Z2239,Z2239⟩,Z3778⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5151,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1388 u92 92),(R Z5709 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2547 121),Z7543,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4131 u27 27)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5346,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1759 u100 100),Z5841,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4436⟩,⟨⟨Z892,(R (R Z5435 u27 27) u109 109),Z892,Z892⟩,⟨(R u71 Z2019 71),Z6414,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3380,Z4905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2272 76),Z6955,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3832⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5196 u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5741,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z7615,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4262⟩,⟨⟨(R u80 Z679 80),Z5367,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1815 u100 100),Z5974,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2953 121),(R Z4502 u100 100)⟩,⟨⟨Z915,(R (R (R Z5453 u27 27) u100 100) u127 127),Z915,Z915⟩,⟨Z2070,Z6586,Z2070,Z2070⟩,Z3498,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5090 u27 27) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,Z5635,Z1224,Z1224⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7210,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3875⟩,⟨⟨(R Z464 u12 12),(R Z5235 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5772,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u116 Z2710 116),Z7727,(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z4302⟩,⟨⟨(R u71 Z748 71),(R Z5389 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1895 u53 53),Z6074,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u57 Z3029 57),Z4578⟩,⟨⟨Z970,(R (R Z5472 u27 27) u127 127),Z970,Z970⟩,⟨Z2136,Z6726,Z2136,Z2136⟩,Z3581,Z4972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5011 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R Z5496 u27 27),Z1054,Z1054⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,Z3696⟩,⟨⟨(R u7 Z305 7),(R Z5126 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R (R Z5679 u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7366,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z4093⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5320 u27 27),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1720,(R Z5817 u109 109),Z1720,Z1720⟩,⟨(R u126 Z2818 126),Z7827,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4363 u27 27)⟩,⟨⟨(R u65 Z853 65),(R Z5418 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z6258,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319,Z4662⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5034 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R Z5593 u100 100),Z1115,Z1115⟩,⟨Z2243,Z6858,Z2243,Z2243⟩,Z3784⟩,⟨⟨(R u7 Z338 7),(R Z5165 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1392 u92 92),Z5714,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2560,Z7557,Z2560,Z2560⟩,Z4154⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5351 u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1764 u100 100),Z5850,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 Z2910 116),Z4448⟩,⟨⟨Z901,(R Z5440 u27 27),Z901,Z901⟩,⟨Z2030,Z6434,Z2030,Z2030⟩,Z3413,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1186,Z5615,Z1186,Z1186⟩,⟨Z2280,Z7017,Z2280,Z2280⟩,Z3840⟩,⟨⟨(R u1 Z392 1),Z5202,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5754,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 Z2646 116),Z7627,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4272⟩,⟨⟨Z705,(R Z5374 u109 109),Z705,Z705⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,(R u121 Z2961 121),(R Z4523 u109 109)⟩,⟨⟨Z940,(R Z5457 u27 27),Z940,Z940⟩,⟨(R Z2079 u100 100),Z6610,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3505,(R (R Z4954 u27 27) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5094 u27 27) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u87 87),Z5641,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2401,Z7224,Z2401,Z2401⟩,Z3883⟩,⟨⟨Z472,(R Z5248 u100 100),Z472,Z472⟩,⟨(R u28 Z1611 28),(R Z5782 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7777,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,(R Z4316 u27 27)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5394 u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,(R u121 Z3047 121),(R Z4590 u109 109)⟩,⟨⟨Z976,(R Z5476 u27 27),Z976,Z976⟩,⟨Z2151,Z6751,Z2151,Z2151⟩,Z3591,Z4982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4989,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z997,(R (R Z5482 u27 27) u109 109),Z997,Z997⟩,⟨Z2186,Z6761,Z2186,Z2186⟩,Z3620⟩,⟨⟨Z268,(R Z5100 u27 27),Z268,Z268⟩,⟨Z1235,(R Z5654 u100 100),Z1235,Z1235⟩,⟨Z2418,Z7258,Z2418,Z2418⟩,Z4058⟩,⟨⟨(R u76 Z480 76),(R Z5276 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u1 Z1666 1),Z5796,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7791,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R Z4324 u27 27) u100 100)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5401,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u46 Z1942 46),Z6154,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3071,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5506 u27 27),Z1077,Z1077⟩,⟨Z2222,Z6815,Z2222,Z2222⟩,Z3721⟩,⟨⟨(R u71 Z320 71),Z5138,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5686 u100 100) u109 109) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2507,Z7494,Z2507,Z2507⟩,Z4100⟩,⟨⟨(R u76 Z529 76),(R (R Z5326 u27 27) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1743,(R Z5825 u109 109),Z1743,Z1743⟩,⟨(R u117 Z2852 117),Z7847,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4418 u127 127)⟩,⟨⟨Z875,(R Z5426 u27 27),Z875,Z875⟩,⟨(R u7 Z1993 7),Z6370,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,Z4676⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z5601,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2250,Z6866,Z2250,Z2250⟩,Z3823⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5176,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5725 u109 109),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u116 Z2598 116),Z7587,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4184⟩,⟨⟨Z646,(R Z5357 u100 100),Z646,Z646⟩,⟨Z1789,(R Z5861 u127 127),Z1789,Z1789⟩,(R Z2928 u128 128),Z4464⟩,⟨⟨Z906,(R (R Z5445 u27 27) u100 100),Z906,Z906⟩,⟨Z2049,Z6478,Z2049,Z2049⟩,Z3427,Z4927⟩⟩,⟨⟨⟨Z164,(R Z5080 u109 109),Z164,Z164⟩,⟨Z1200,Z5622,Z1200,Z1200⟩,⟨(R u46 Z2297 46),Z7100,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3860⟩,⟨⟨(R u65 Z428 65),(R Z5209 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1563,(R Z5763 u109 109),Z1563,Z1563⟩,⟨(R u116 Z2696 116),Z7701,(R u116 Z2696 116),(R u116 Z2696 116)⟩,(R Z4282 u109 109)⟩,⟨⟨(R u7 Z725 7),Z5380,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,(R u126 (R u121 Z2996 121) 126),Z4554⟩,⟨⟨Z947,(R Z5464 u27 27),Z947,Z947⟩,⟨(R u57 Z2095 57),Z6650,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3534,(R Z4959 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5000 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,(R (R (R Z5487 u27 27) u109 109) u127 127),Z1008,Z1008⟩,⟨Z2191,Z6775,Z2191,Z2191⟩,Z3649⟩,⟨⟨Z291,Z5117,Z291,Z291⟩,⟨(R u121 Z1268 121),(R (R Z5664 u100 100) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7267,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z4072⟩,⟨⟨Z484,(R Z5313 u27 27),Z484,Z484⟩,⟨(R u65 Z1698 65),(R Z5801 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7809,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z4338 u27 27) u109 109)⟩,⟨⟨(R u1 Z814 1),Z5406,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1969,Z6198,Z1969,Z1969⟩,(R u126 Z3204 126),(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5022,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5559 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2236,Z6835,Z2236,Z2236⟩,Z3763⟩,⟨⟨(R u71 Z327 71),Z5148,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5691 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2541 121),Z7518,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5343,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1756,(R (R Z5837 u109 109) u127 127),Z1756,Z1756⟩,(R (R Z2876 u87 87) u127 127),Z4430⟩,⟨⟨Z885,(R Z5432 u27 27),Z885,Z885⟩,⟨(R u71 Z2013 71),Z6386,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372,Z4702⟩⟩,⟨⟨⟨Z88,(R Z5050 u127 127),Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z5607 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z6878,Z2259,Z2259⟩,Z3829⟩,⟨⟨(R u71 Z366 71),(R Z5192 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z5732,Z1461,Z1461⟩,⟨Z2613,Z7608,Z2613,Z2613⟩,(R Z4254 u27 27)⟩,⟨⟨Z652,Z5363,Z652,Z652⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,(R u121 Z2949 121),(R Z4486 u100 100)⟩,⟨⟨Z912,(R (R Z5449 u27 27) u100 100),Z912,Z912⟩,⟨Z2058,Z6530,Z2058,Z2058⟩,Z3488,Z4941⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5087 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1220,(R Z5626 u109 109),Z1220,Z1220⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7154,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3864⟩,⟨⟨Z459,(R Z5217 u27 27),Z459,Z459⟩,⟨Z1591,Z5768,Z1591,Z1591⟩,⟨(R u116 Z2703 116),Z7714,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4292⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5385,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1842 u52 52),Z6046,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u57 Z3019 57),Z4566⟩,⟨⟨(R Z966 u87 87),(R Z5468 u27 27),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2123 121),Z6686,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3564,(R (R Z4965 u27 27) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5007,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1017 u92 92),(R Z5492 u27 27),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2198,Z6801,Z2198,Z2198⟩,Z3658⟩,⟨⟨Z295,Z5121,Z295,Z295⟩,⟨(R u121 Z1276 121),(R (R Z5672 u100 100) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2452 u127 127),Z7287,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z4084⟩,⟨⟨Z493,(R Z5317 u27 27),Z493,Z493⟩,⟨Z1706,(R Z5810 u127 127),Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z7819,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4350 u27 27)⟩,⟨⟨(R u65 Z843 65),Z5415,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1975 u110 110),Z6218,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R Z3233 u61 61) u64 64),Z4650⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5030 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5589 u100 100),Z1105,Z1105⟩,⟨Z2240,Z6851,Z2240,Z2240⟩,Z3780⟩,⟨⟨Z334,Z5154,Z334,Z334⟩,⟨(R Z1389 u92 92),Z5710,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2548 121),Z7547,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4140⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5347,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1761 u100 100),(R Z5842 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4442⟩,⟨⟨Z894,(R Z5436 u27 27),Z894,Z894⟩,⟨(R u71 Z2021 71),Z6418,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382,(R Z4906 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5065 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z5611,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2274,Z6978,Z2274,Z2274⟩,Z3833⟩,⟨⟨(R u71 Z370 71),Z5198,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,Z5744,Z1487,Z1487⟩,⟨(R Z2637 u52 52),Z7617,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4264⟩,⟨⟨(R u80 Z680 80),Z5368,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1816 u100 100),Z5978,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2955 121),(R Z4506 u100 100)⟩,⟨⟨Z916,(R Z5454 u27 27),Z916,Z916⟩,⟨Z2071,Z6598,Z2071,Z2071⟩,Z3500,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5091 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1225,Z5636,Z1225,Z1225⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7220,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3880⟩,⟨⟨(R u76 Z467 76),Z5237,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5773 u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7769,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4306⟩,⟨⟨(R u71 Z751 71),(R Z5390 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1900 117),Z6082,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3030 57),Z4582⟩,⟨⟨(R u28 Z972 28),(R (R Z5473 u27 27) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u46 Z2141 46),Z6727,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3583,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5013 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5497 u27 27),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2210,Z6810,Z2210,Z2210⟩,Z3708⟩,⟨⟨(R u7 Z314 7),(R Z5127 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,(R (R Z5680 u100 100) u109 109),Z1288,Z1288⟩,⟨(R u80 Z2487 80),Z7378,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z4094⟩,⟨⟨(R u76 Z520 76),(R Z5321 u27 27),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1723,(R Z5818 u109 109),Z1723,Z1723⟩,⟨Z2825,Z7829,Z2825,Z2825⟩,(R (R Z4366 u27 27) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5419 u27 27) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z6262,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326,Z4666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5035 u109 109) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5596 u100 100),Z1118,Z1118⟩,⟨Z2244,Z6859,Z2244,Z2244⟩,Z3786⟩,⟨⟨(R u7 Z340 7),(R Z5169 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1405 28),Z5715,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7561,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4162⟩,⟨⟨Z609,(R Z5353 u100 100),Z609,Z609⟩,⟨Z1765,(R Z5851 u127 127),Z1765,Z1765⟩,(R u116 Z2911 116),Z4450⟩,⟨⟨Z902,(R Z5441 u27 27),Z902,Z902⟩,⟨Z2041,Z6438,Z2041,Z2041⟩,Z3417,Z4914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5076 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1193,(R Z5616 u127 127),Z1193,Z1193⟩,⟨(R u76 Z2281 76),Z7018,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3841⟩,⟨⟨(R u1 Z398 1),Z5203,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5759,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 Z2649 116),Z7629,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4274⟩,⟨⟨(R u7 Z716 7),Z5375,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,(R u121 Z2962 121),(R Z4524 u109 109)⟩,⟨⟨(R Z941 u27 27),(R Z5459 u27 27),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2081 u100 100),Z6614,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3517,(R Z4955 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5095 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u87 87),(R Z5642 u127 127),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2402,Z7226,Z2402,Z2402⟩,Z3884⟩,⟨⟨Z473,(R Z5251 u100 100),Z473,Z473⟩,⟨(R u80 Z1640 80),(R Z5789 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7778,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R Z4318 u27 27)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5395 u109 109),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1925,Z6138,Z1925,Z1925⟩,(R u121 Z3048 121),Z4594⟩,⟨⟨(R u28 Z978 28),(R Z5478 u27 27),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z2154 46),Z6756,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3609,(R Z4983 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20689 ok20689)
