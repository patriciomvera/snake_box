import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s37786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 90117) (lf 90117)) (node (lf 15944730714125) (lf 1008923974476415000) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 1008923977966075980) (lf 8120623157) (lf 8120623157)) (node (lf 52233044189267) (lf 7674728322658879438870) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 106507) (lf 3457357) (lf 106507) (lf 106507)) (node (lf 12013887651) (lf 102265856147496) (lf 12013887651) (lf 12013887651)) (node (lf 6778560579) (lf 1117018059967348836) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076773038304280612) (lf 999890383049900068) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456909) (lf 10201653272) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267570048622602) (lf 8633913994989921583156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 7305658325498614562824) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 8781559999676346351658) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171548823) (lf 1138790) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 125356808634426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 7453250294686092181516) (lf 132505178579089) (lf 132505178579089)) (lf 974903))) (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051498) (lf 9150639015030982262860) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122060489179290) (lf 909811792090529818) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 88858040197222780681601030) (lf 9150666016837537234984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954875284410613892) (lf 891817187676307518) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 909834881834975268) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 11274616843) (lf 14161191059) (lf 14161191059)) (node (lf 8633913990596238000266) (lf 9150503893848021368884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132727140421) (lf 7674701293364533772296) (lf 51132727140421) (lf 51132727140421)) (node (lf 131957436268718) (lf 7453367415764194721854) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1677910025) (lf 1117010364661170262) (lf 1677910025) (lf 1677910025)) (node (lf 1466419) (lf 9150639005135377612858) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 5903633724897170210836) (lf 14295916739) (lf 14295916739)) (lf 761917))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 4094074909) (lf 1053958868151615572) (lf 4094074909) (lf 4094074909)) (node (lf 123710025195727) (lf 7674737332057157451802) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 385055) (lf 3375473) (lf 385055) (lf 385055)) (node (lf 2751782949) (lf 7896125292435443646508) (lf 2751782949) (lf 2751782949)) (node (lf 117661100425350) (lf 8559955857719852957704) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121098345) (lf 7231979452087373643814) (lf 8121098345) (lf 8121098345))) (node (node (lf 86321931657363) (lf 1116987274916986924) (lf 86321931657363) (lf 86321931657363)) (node (lf 96768634470540) (lf 1116991671688282164) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 8781587002582412951560) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 8781695118660283990078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 720660063086346376) (lf 8043483061248158040088) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187605) (lf 131955623329876) (lf 3557187605) (lf 3557187605)) (node (lf 14295908500) (lf 8191147083631627206676) (lf 14295908500) (lf 14295908500)) (lf 3260675))) (node (node (node (lf 581639) (lf 3277119) (lf 581639) (lf 581639)) (node (lf 123705863938193) (lf 981870487519576092) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 1053965472737607770) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 8560145022098342395936) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 97318121824393) (lf 1053965469650599980) (lf 97318121824393) (lf 97318121824393)) (node (lf 860229) (lf 7010483398720960593928) (lf 860229) (lf 860229)) (node (lf 131407411962059) (lf 8560289140584953397286) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6641530511650192507012) (lf 1080966174479351866) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 8043699250522946633782) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 8781316788803793485836) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 8781587038866296668234) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 15301656676) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 855766396733521942) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)))) (node (node (node (node (lf 548871) (lf 3326235) (lf 548871) (lf 548871)) (node (lf 85837127663781805736230924) (lf 981868288496320536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 3557105689) (lf 123158993354828) (lf 3557105689) (lf 3557105689)) (node (lf 52232909905947) (lf 8560181045397803286550) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778626117) (lf 1080992560946430054) (lf 6778626117) (lf 6778626117)) (node (lf 127558718603460) (lf 909820588183601188) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 14026940553) (lf 954846693215076376) (lf 14026940553) (lf 14026940553)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 8560036922513145774088) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 7453340386469849055280) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6715326495144419672198) (lf 16644104312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118928) (lf 7231979437793722482700) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16712130775))) (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 4228112411) (lf 8855247889082935050268) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 9150548947436481200212) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 7453232287984164061210) (lf 6241869901) (lf 6241869901))) (node (node (lf 112710479093893) (lf 3408231) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811120685952352403462) (lf 102266124582956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 936857581996605510) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1044946171204288548) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 1080956277062172683) (lf 12013756563) (lf 12013756563)) (node (lf 33538393350187) (lf 1008923976355463220) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827885064449117683724) (lf 7674728314962298044424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344681134) (lf 7453376422963449479230) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2214797333) (lf 125359359090788) (lf 2214797333) (lf 2214797333)) (node (lf 12282405043) (lf 119860458373196) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7674539170375017906196) (lf 14430134419) (lf 14430134419)) (lf 210014640652382))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 1318945) (lf 10469818396) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 9150639019429028773972) (lf 4228341815) (lf 4228341815)) (node (lf 122610245099727) (lf 8781559990880253329434) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187979) (lf 3482023) (lf 1187979) (lf 1187979)) (node (lf 26940786663433) (lf 8633995055385167888428) (lf 26940786663433) (lf 26940786663433)) (node (lf 581701) (lf 7010438362724686807048) (lf 581701) (lf 581701)) (node (lf 136904835899561) (lf 8560145025396877279270) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525670547) (lf 12080734260) (lf 117108525670547) (lf 117108525670547)) (node (lf 11812577420) (lf 8633913996089433210934) (lf 11812577420) (lf 11812577420)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (node (lf 16175145169) (lf 8781560013969997512772) (lf 16175145169) (lf 16175145169))) (node (node (lf 87971199090824) (lf 94568200896536) (lf 87971199090824) (lf 87971199090824)) (node (lf 33538661720085) (lf 125358687682646) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 7453376399873705295892) (lf 1761367) (lf 1761367)) (lf 3178761))) (node (node (node (lf 1630343) (lf 3457347) (lf 1630343) (lf 1630343)) (node (lf 1008894837821505680) (lf 1053965468576858140) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97322144410151951708749891) (lf 125359358787684) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181492323) (lf 7453376406470775062560) (lf 7181492323) (lf 7181492323))) (node (node (lf 1140957193) (lf 3539325) (lf 1140957193) (lf 1140957193)) (node (lf 96768366002312) (lf 8855464070661142249516) (lf 96768366002312) (lf 96768366002312)) (node (lf 663561) (lf 7674566185375712411656) (lf 663561) (lf 663561)) (node (lf 130857656139978) (lf 7453277332776530870314) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7822230220957683957892) (lf 14228217940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 1026943872557416502) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 7453178237092054122508) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8781695136252470034526) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 10201382936) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 15704342630) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 7453232285785140805654) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178773)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 88521223348365) (lf 9150611964845915668504) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405152774043533336) (lf 1026932872072429644) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 12765561280206010400794) (lf 8560199059796312801302) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 909801899371872264) (lf 117111747289283) (lf 117111747289283)) (node (lf 15571132612) (lf 909823886718533668) (lf 15571132612) (lf 15571132612))) (node (node (lf 7674638256168252833928) (lf 1116976279800709144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167038635) (lf 125356405981236) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 7674611221371986198536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960551) (lf 7453376415266868084784) (lf 7449960551) (lf 7449960551))) (node (node (lf 7896026205551422750854) (lf 123158993657932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 9150539925943575281722) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8781505939988143390732) (lf 1728595) (lf 1728595)) (lf 2039929))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 6375858207) (lf 8043600157037493141532) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454618) (lf 123159530225748) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241755165) (lf 7674611231267590848538) (lf 6241755165) (lf 6241755165))) (node (node (lf 7526974222789667537028) (lf 3391851) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617059360931) (lf 117659287601196) (lf 100617059360931) (lf 100617059360931)) (node (lf 47834057990211) (lf 5903588682303826657288) (lf 47834057990211) (lf 47834057990211)) (node (lf 7584161895) (lf 7305676356389798494246) (lf 7584161895) (lf 7584161895))) (node (node (lf 29139004497941) (lf 11543085063) (lf 29139004497941) (lf 29139004497941)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 8191246156226359771144) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 8781541996272953114686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797321) (lf 136354475368568) (lf 2214797321) (lf 2214797321)) (node (lf 12550856883) (lf 131955086458956) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 909808493555646484) (lf 1744981) (lf 1744981)) (lf 2040049))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 1297054836638056472) (lf 1008918477186629660) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 860289795624386718) (lf 1080987070233444438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973726) (lf 909815090625413152) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (node (lf 3288670245) (lf 8412670155297269645356) (lf 3288670245) (lf 3288670245)) (node (lf 7047094343) (lf 7674521149379438624776) (lf 7047094343) (lf 7047094343)) (node (lf 136355549880488) (lf 7453376409769309945894) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 117108525703317) (lf 1116991672963498036) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367650955440) (lf 8781560015069509140550) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50031738724379) (lf 9150395792063801491480) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148162708) (lf 136353804124246) (lf 12148162708) (lf 12148162708)) (node (lf 5839052823) (lf 8560289130689348747284) (lf 5839052823) (lf 5839052823)) (lf 3293449))) (node (node (node (lf 92918464454789) (lf 3293511) (lf 92918464454789) (lf 92918464454789)) (node (lf 2617548835) (lf 9150666010240467468316) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 128657893703782) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 8560199065293870940192) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (node (lf 1044931881915957384) (lf 1116987273641771052) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663051) (lf 792708304429416456) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 8781505956480817807402) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517438318590189256710) (lf 14362435670) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 9150611981338590085174) (lf 16040452263) (lf 16040452263)) (node (lf 7583965263) (lf 7674566187574735667212) (lf 7583965263) (lf 7583965263)) (lf 958549)) (node (node (lf 6862900449933387776138) (lf 1008918476918194200) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855784546461073558) (lf 136355146301546) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120885333) (lf 7453277321781414592534) (lf 8120885333) (lf 8120885333)) (lf 3293461)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 86321998758028) (lf 9150341751067296202780) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638710399003) (lf 1053954470105104460) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 7010483408616565243930) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017446539126980612) (lf 3342687) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88255274414891845003001860) (lf 1008922876038512680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 111058526748708) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 999903577189629988) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 10470121500) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 136351522422836) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 7674638242969750470664) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 8781560002974881234992) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910037) (lf 1117004867103031372) (lf 1677910037) (lf 1677910037)) (node (lf 8855234388183685070992) (lf 1080987068354396218) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 7674755338759085572108) (lf 6107619411) (lf 6107619411)) (lf 16712122600))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 14966595743) (lf 8633913981795782049820) (lf 14966595743) (lf 14966595743)) (node (lf 4094124085) (lf 1026937270118940756) (lf 4094124085) (lf 4094124085)) (node (lf 6376054863) (lf 8191210137324945391642) (lf 6376054863) (lf 6376054863))) (node (node (lf 139275) (lf 3162479) (lf 139275) (lf 139275)) (node (lf 819750800968704134) (lf 128654404042796) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 98531217821735768159698950) (lf 5534689829625983565832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 7305703377987562766374) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83417800140907063963435012) (lf 123156846174252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941055082509) (lf 8634103146174271488052) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 8191264170624869285896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510795824) (lf 8781560010671462629438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88520954929301) (lf 1117021359777448042) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 15034122324) (lf 12550824083) (lf 12550824083)) (node (lf 6241820693) (lf 8560036929110215540756) (lf 6241820693) (lf 6241820693)) (lf 3162371))) (node (node (node (lf 882786900221427845) (lf 3522875) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 123705863954589) (lf 8412670146501176623132) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015575691422) (lf 9150639020528540401750) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321425) (lf 7453277327278972731424) (lf 15101321425) (lf 15101321425))) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 57727112224777) (lf 1008926174841880620) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047012361) (lf 7010456377123196321800) (lf 7047012361) (lf 7047012361)) (node (lf 13355938164705535475786) (lf 7674755353052736733222) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 99516339626117) (lf 963870384875814966) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 12214648886) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 7453151215494289850380) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8560289158177139441734) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897477251082) (lf 102264782405656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309031) (lf 1835110) (lf 4228309031) (lf 4228309031)) (node (lf 118211661586583) (lf 7010483406417541988374) (lf 118211661586583) (lf 118211661586583)) (lf 3260685))) (node (node (node (lf 684626317392527492) (lf 3195211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6644097059) (lf 98967321215016) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 1117021365481701482) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 792724797103849508) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 702645114081869848) (lf 5436088337) (lf 5436088337)) (node (lf 58827026571307) (lf 100067638165556) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 1044909887320260616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 8781541985277836836906) (lf 7315742765) (lf 7315742765))) (node (node (lf 87421443301523) (lf 1835019) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688749) (lf 9150666024534118629430) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573325) (lf 7305658327697637818380) (lf 123709085573325) (lf 123709085573325)) (lf 8121147495)) (node (node (lf 8043618172539877081226) (lf 1008922874964770840) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220062870) (lf 954875278034370636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 991317) (lf 8560145016600784257046) (lf 991317) (lf 991317)) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 18143888187405) (lf 9150548914451132366872) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691323417) (lf 1008926176989364300) (lf 3691323417) (lf 3691323417)) (node (lf 52233044189259) (lf 7453376400973216923670) (lf 52233044189259) (lf 52233044189259))) (node (node (lf 221195) (lf 3490125) (lf 221195) (lf 221195)) (node (lf 15235113123) (lf 8633913988392851816488) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128323) (lf 8855491123045232099428) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 1044926379994693668) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14026940557) (lf 10200743947) (lf 14026940557) (lf 14026940557)) (node (lf 90068884532266470469812234) (lf 8855274923874838855732) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206375243971) (lf 7453232278088559411208) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693613) (lf 8191291210914331230250) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782161559) (lf 15704612970) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124826914795126800) (lf 12483084346) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 7010555458514021908492) (lf 132506252353681) (lf 132506252353681)) (lf 7986798679))) (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 4228128799) (lf 98966515908636) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051482) (lf 9150666036628746534988) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120410617757850) (lf 999883785980117018) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 909831586185822270) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118569510) (lf 909835981346619428) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10403111059) (lf 11275427880) (lf 10403111059) (lf 10403111059)) (node (lf 8633913991695749628042) (lf 1008922876843819060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162629) (lf 8191210127429340741640) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913600174) (lf 7674728344649111994430) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1677910025) (lf 123159933182042) (lf 1677910025) (lf 1677910025)) (node (lf 3691421747) (lf 9150666026733141884986) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 7453160227091591118868) (lf 14295916691) (lf 14295916691)) (lf 1711431637323710524))) (node (node (node (lf 1409392645) (lf 3260721) (lf 1409392645) (lf 1409392645)) (node (lf 14966579351) (lf 119857237147676) (lf 14966579351) (lf 14966579351)) (node (lf 4094009373) (lf 1080980466318491732) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195679) (lf 7674755346455666966554) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 647199) (lf 3408241) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 8043699245025388494892) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661570228358) (lf 5903633718300100444168) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584161833) (lf 7305766428382346068006) (lf 7584161833) (lf 7584161833))) (node (node (lf 99516071190675) (lf 837768496066019380) (lf 99516071190675) (lf 99516071190675)) (node (lf 11812577450) (lf 8855491096656953032756) (lf 11812577450) (lf 11812577450)) (node (lf 5436465227) (lf 8781695088973470040072) (lf 5436465227) (lf 5436465227)) (node (lf 16175194321) (lf 7674737355146901635140) (lf 16175194321) (lf 16175194321))) (node (node (lf 87971199107220) (lf 9150287705672744402968) (lf 87971199107220) (lf 87971199107220)) (node (lf 4094074917) (lf 136353669906516) (lf 4094074917) (lf 4094074917)) (node (lf 117112082825364) (lf 7453340371076686266388) (lf 117112082825364) (lf 117112082825364)) (lf 3293443))) (node (node (node (lf 1122439) (lf 3309887) (lf 1122439) (lf 1122439)) (node (lf 123705863905425) (lf 9150566931048665137180) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 1080987070501879898) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 8781505950983259668512) (lf 1859683) (lf 1859683))) (node (node (lf 1695919) (lf 3441021) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 1080987067414872108) (lf 128104984289447) (lf 128104984289447)) (node (lf 565257) (lf 7231844327605877866504) (lf 565257) (lf 565257)) (node (lf 131407411962027) (lf 8781650069469870669862) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822122132367603810436) (lf 1116994971498381370) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 1008918478931460150) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 7453160222693544607756) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8781650089261079969866) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841255) (lf 128658162139236) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553951430) (lf 909809593067274262) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260687)))) (node (node (node (node (lf 155659) (lf 3490077) (lf 155659) (lf 155659)) (node (lf 88521223397525) (lf 1080987066072694808) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606761) (lf 1053965471798083660) (lf 8120606761) (lf 8120606761)) (node (lf 52232909840411) (lf 8781541974282720559126) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1269899) (lf 3424597) (lf 1269899) (lf 1269899)) (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778691653) (lf 1117021358502264934) (lf 6778691653) (lf 6778691653)) (node (lf 15571132642) (lf 936842186350477348) (lf 15571132642) (lf 15571132642))) (node (node (lf 11879587985) (lf 123155503054855) (lf 11879587985) (lf 11879587985)) (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 8781397851398063046664) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 7453367408067613327408) (lf 7584211051) (lf 7584211051))) (node (node (lf 7895918115861830975622) (lf 16643981323) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 7822338323837052616762) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609906966672) (lf 7453340366678639755276) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712130743))) (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 6375596059) (lf 9150395794262824747036) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1008926177526235220) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 7674593216869081333786) (lf 6241869853) (lf 6241869853))) (node (node (lf 112711552835717) (lf 3424615) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218610196643) (lf 9150422824656682041388) (lf 96218610196643) (lf 96218610196643)) (node (lf 6912794691) (lf 1071965570817966150) (lf 6912794691) (lf 6912794691)) (node (lf 7047274597) (lf 1071967769371164708) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 1116985075893731368) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131661) (lf 9150548929844295155764) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 8560172030501967134728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 7674737351848366751806) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 15033524326) (lf 1677893641) (lf 1677893641)) (node (lf 12550840499) (lf 15034056780) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 7305631310497920057364) (lf 14698569923) (lf 14698569923)) (lf 210014640652350))) (node (node (node (lf 4630814725) (lf 3211577) (lf 4630814725) (lf 4630814725)) (node (lf 18143888220177) (lf 128653330300956) (lf 18143888220177) (lf 18143888220177)) (node (lf 11732412989545260630046) (lf 8634058128869695373398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099679) (lf 8560226083593100328986) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 57727649128487) (lf 8855355984270085161004) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047012421) (lf 7231799291609604079624) (lf 7047012421) (lf 7047012421)) (node (lf 136905372803241) (lf 8781505954281794551846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136283283) (lf 954862086377865268) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 666609713080860684) (lf 5302214727) (lf 5302214727)) (node (lf 16175145137) (lf 8560226106682844512324) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269787) (lf 9150359763266782461976) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 14362132566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376054867) (lf 8560181044298291658772) (lf 6376054867) (lf 6376054867)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1008894837821472912) (lf 1080987066341130268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13356277955) (lf 1053967672163516516) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 7674737335355692335136) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 127555161366694) (lf 9150611975841031946284) (lf 127555161366694) (lf 127555161366694)) (node (lf 7047094281) (lf 8781370829800298774536) (lf 7047094281) (lf 7047094281)) (node (lf 130857656139946) (lf 7231979454286396899370) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7822230220957885309060) (lf 14362001415) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 123157516959798) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 7674539165976971395084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 135255098540210)) (node (node (lf 120407194820755) (lf 128653061865496) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 16107044966) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553853078) (lf 8191102048734865047574) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3195157)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 720662262378037388) (lf 9150638986443679940632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11511308763640348606488) (lf 8634103159368411021388) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 12765570287405265141786) (lf 8781559988681230073878) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 42334217805837) (lf 3473755) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275589) (lf 131952670539816) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 792710508083281932) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 1044931877552914468) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 756690508633669660) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 12080431156) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 8191120055436793167880) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833871) (lf 8560181059691454447664) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1253401) (lf 1026932874555457612) (lf 1253401) (lf 1253401)) (node (lf 132503030800529) (lf 9150548933142830039098) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167571) (lf 7453367388276404027404) (lf 5839167571) (lf 5839167571)) (lf 991351))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 10805829787) (lf 1008906382558543900) (lf 10805829787) (lf 10805829787)) (node (lf 104466155389082) (lf 1053965472334954580) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 7453277323980437848090) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3441003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6715398561535624495238) (lf 15033794604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630151012419) (lf 7305541231908302716936) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454243881) (lf 7453250308979743342630) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46731190542357) (lf 11543863340) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124898317) (lf 123157382742068) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 8560181037701221892104) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 7674755366246876266558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797321) (lf 1117018061242564708) (lf 2214797321) (lf 2214797321)) (node (lf 12282388643) (lf 136353133035596) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 999880487445233684) (lf 5704933445) (lf 5704933445)) (lf 2040033))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 1297054836638056464) (lf 8412634117704157593628) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015844192430) (lf 1117015867252473942) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008928926708908190) (lf 7453232291282698944544) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1302667) (lf 3539315) (lf 1302667) (lf 1302667)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436399625) (lf 8191029983444245594120) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621449384) (lf 7674737338654227218470) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 99516071190661) (lf 12214919222) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7010429357724455305228) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 8191291226307494019142) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 6863008534118911098904) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482900) (lf 15034171482) (lf 1482900) (lf 1482900)) (node (lf 52232641372183) (lf 5903651740395191353366) (lf 52232641372183) (lf 52232641372183)) (lf 3178765))) (node (node (node (lf 92919001325701) (lf 3342663) (lf 92919001325701) (lf 92919001325701)) (node (lf 2885984291) (lf 7822194198753371848744) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 131956428636262) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 8781559994178788212768) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (node (lf 127555161366664) (lf 8855491092258906521644) (lf 127555161366664) (lf 127555161366664)) (node (lf 58829979623499) (lf 909801896485879816) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 7453367404769078444074) (lf 7584194667) (lf 7584194667))) (node (node (lf 84023517546404981246148614) (lf 14630871130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040583343) (lf 1080963973644075062) (lf 16040583343) (lf 16040583343)) (node (lf 7583965261) (lf 855760899175383052) (lf 7583965261) (lf 7583965261)) (lf 958517)) (node (node (lf 8043492070650799079562) (lf 8412634115505134338072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 136355548954736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5839167513) (lf 7305766419586253045782) (lf 5839167513) (lf 5839167513)) (lf 3162391)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 87971467526284) (lf 94568469331996) (lf 87971467526284) (lf 87971467526284)) (node (lf 33539064422427) (lf 1080976068271980620) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 7305631313796454940698) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1368103) (lf 1008923975550156840) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 855777395541000234) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1044939574134423588) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 954848892238331932) (lf 10134659219) (lf 10134659219)) (node (lf 6862972516324592599178) (lf 7822338320538517733428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 7231979435594699227144) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 8560226095687728234544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619768329) (lf 123159530528852) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026328720) (lf 9150611983537613340730) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586627) (lf 8560199054298754662412) (lf 6107586627) (lf 6107586627)) (lf 958557))) (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 10671579287) (lf 9150422815860589019164) (lf 10671579287) (lf 10671579287)) (node (lf 4094124077) (lf 8634103163766457532500) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 8560145018799807512602) (lf 6376054815) (lf 6376054815))) (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (node (lf 819750800901554310) (lf 131952938975276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393151171) (lf 5682263782215928414216) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161893) (lf 7453277330577507614758) (lf 7584161893) (lf 7584161893))) (node (node (lf 83418980732527781374738436) (lf 1026915282369413164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 8855464075059188760628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114362968260748) (lf 8560199052099731406856) (lf 114362968260748) (lf 114362968260748)) (node (lf 13577312604388730732592) (lf 8191291221909447508030) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84122774184073) (lf 1117024658312331376) (lf 84122774184073) (lf 84122774184073)) (node (lf 6863008549520194945170) (lf 125358553464916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726246480931749908) (lf 8781397857995132813332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3187075))) (node (node (node (lf 73735) (lf 3162431) (lf 73735) (lf 73735)) (node (lf 123705863954585) (lf 9150539909450900865052) (lf 123705863954585) (lf 123705863954585)) (node (lf 860289795624386718) (lf 9150666042126304673878) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025113761) (lf 7231979448788838760480) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 3288670217) (lf 9150566939844758159404) (lf 3288670217) (lf 3288670217)) (node (lf 663621) (lf 7305604282303086018568) (lf 663621) (lf 663621)) (node (lf 13355938164705535475754) (lf 8191264187117543702566) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 117108525670533) (lf 12483387450) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 7674512144379207122956) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 8781650087062056714310) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 9150422813661565763608) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309015) (lf 15705309290) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 7453205264187376533526) (lf 135804653068487) (lf 135804653068487)) (lf 3293453))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11476983971) (lf 9150395800859894513704) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1117024664016584816) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 855775192826560548) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5436219409) (lf 810731505138958360) (lf 5436219409) (lf 5436219409)) (node (lf 58827831877675) (lf 9150404814656219037748) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 6494001586253917896712) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194661) (lf 7674755355251759988778) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615582834835) (lf 1835147) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 116560715481146) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 7453232280287582666764) (lf 132505178595533) (lf 132505178595533)) (lf 8121147447)) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 8634031101774372962380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696345) (lf 8781505945485701529622) (lf 696345) (lf 696345)) (lf 3293463))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 85837127663781805736280084) (lf 1008926173499703320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120623145) (lf 9150566957436944203852) (lf 8120623145) (lf 8120623145)) (node (lf 52233044189211) (lf 7674737329858134196246) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 352267) (lf 3342673) (lf 352267) (lf 352267)) (node (lf 1017911383730471075) (lf 112161460944936) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 55531042021443) (lf 9150639028225121796196) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304034852) (lf 855777391849848868) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 10805715081) (lf 10201686040) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 9150422829054728552500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 7674593206973476683784) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315497005) (lf 8781587021274110623786) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782145171) (lf 16107266160) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795094032) (lf 128655343566906) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898670284) (lf 7305703363693911605260) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7986798647))) (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 6375612447) (lf 8412526031313100505116) (lf 6375612447) (lf 6375612447)) (node (lf 11584825526706189451290) (lf 1008923978502946900) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 999919527894007962) (lf 7010510430214329516058) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120682653817520134) (lf 9150395803058917769260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 936853183950094398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 1071965570347876388) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 123156577738792) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8781505937789120135176) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913600174) (lf 8560172060188781084734) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 204823) (lf 1117012563684425818) (lf 204823) (lf 204823)) (node (lf 3959857203) (lf 116561923440716) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 7305604288900155785236) (lf 14698602707) (lf 14698602707)) (lf 7986864223))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 14966841503) (lf 15033663516) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 1117009263874326612) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 8191264180520473935898) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647215) (lf 3441009) (lf 647215) (lf 647215)) (node (lf 57727112241189) (lf 1008918478260371500) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583311200390) (lf 6124994647185017716744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 7453340380972290916390) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (node (lf 96768634470540) (lf 9150639001836842729524) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (node (lf 16175194289) (lf 8560181070686570725444) (lf 16175194289) (lf 16175194289))) (node (node (lf 84122707067016) (lf 92369177608216) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074901) (lf 119861129461846) (lf 4094074901) (lf 4094074901)) (node (lf 117112082825364) (lf 7453367392674450538516) (lf 117112082825364) (lf 117112082825364)) (lf 3318163))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 725166411895472272) (lf 1026943870812586012) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5570617411) (lf 1117015867520909402) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 7453367399271520305184) (lf 6913040483) (lf 6913040483))) (node (node (lf 7600842271574581133446) (lf 3473789) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 128104447402121) (lf 1117015864433901612) (lf 128104447402121) (lf 128104447402121)) (node (lf 7046995977) (lf 7305631303900850290696) (lf 7046995977) (lf 7046995977)) (node (lf 131407411765419) (lf 7010555475006696325162) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822230220957885309074) (lf 13691347020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 1008922876978036790) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8781650092559614853200) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 15033630744) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 131956697071716) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917328870719638) (lf 6494001593950499291158) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293455)))) (node (node (node (node (lf 286731) (lf 3522845) (lf 286731) (lf 286731)) (node (lf 88521223397517) (lf 1117015863091724312) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120606745) (lf 1080987069562355788) (lf 8120606745) (lf 8120606745)) (node (lf 12765570287955625001034) (lf 7674755344256643710998) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 1400971) (lf 3490133) (lf 1400971) (lf 1400971)) (node (lf 55528894308389) (lf 15033761832) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778560517) (lf 1117024657037197414) (lf 6778560517) (lf 6778560517)) (node (lf 127558718603460) (lf 855780690384781348) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 14027071633) (lf 123155503054859) (lf 14027071633) (lf 14027071633)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 7305676339897124077576) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211047) (lf 7674728336952530599984) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026202252887867526) (lf 16644137080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97318390276241) (lf 1008922877246472250) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670224) (lf 8191210129628363997196) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577650871))) (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 8560036932408750424090) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552966797) (lf 3457383) (lf 112711552966797) (lf 112711552966797)) (node (lf 100616656707747) (lf 112161729380396) (lf 100616656707747) (lf 100616656707747)) (node (lf 6912860231) (lf 5460866824533992112136) (lf 6912860231) (lf 6912860231)) (node (lf 57731273498665) (lf 1044957166320730148) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7748434236364146507923) (lf 810742500255236140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59926672416811) (lf 1008926175378751540) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 7453376393276635529224) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856913489) (lf 8191246185913173721150) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677893641) (lf 128657893941354) (lf 1677893641) (lf 1677893641)) (node (lf 12148170915) (lf 125358016593996) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7453205263087864905748) (lf 14698569875) (lf 14698569875)) (lf 210014640521278))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9463472261) (lf 9463472261)) (node (lf 10625473221738958618640) (lf 131951865233436) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911309487) (lf 1026943874704900182) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708973774) (lf 8781587012478017601562) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (node (lf 2751782921) (lf 9150503889449974857772) (lf 2751782921) (lf 2751782921)) (node (lf 4765294601) (lf 7305586267904576503816) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880548) (lf 7453367402570055188518) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 86321931657349) (lf 123157383012404) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719403) (lf 112162400469046) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (node (lf 132506789224625) (lf 8781695121958818873412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482930) (lf 128657222615126) (lf 1482930) (lf 1482930)) (node (lf 6376054855) (lf 7674755343157132083220) (lf 6376054855) (lf 6376054855)) (lf 3227913))) (node (node (node (lf 1677860873) (lf 3227975) (lf 1677860873) (lf 1677860873)) (node (lf 1008894837687255184) (lf 1117015863360159772) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624713411) (lf 1080989269927788644) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 7674755349754201849888) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 1044931881915957384) (lf 1053936877919060012) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 860169) (lf 747672307484622856) (lf 860169) (lf 860169)) (node (lf 130857655943338) (lf 7453340383171314171946) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 1053965470321688630) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 7305631306099873546252) (lf 1712209) (lf 1712209)) (lf 991349)) (node (node (lf 120409073901723) (lf 131951596797976) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 16643981414) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 8560036930209727168534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 87971467575444) (lf 9150666008041444212760) (lf 87971467575444) (lf 87971467575444)) (node (lf 1405189058061467672) (lf 8855464088253328293964) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122610245066955) (lf 8560226081394077073430) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182403) (lf 936825696159399948) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 882809985133166628) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1543675923) (lf 810733704162213916) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 7231916385199915925512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076833839) (lf 7674755358550294872112) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143619768341) (lf 1053954472319729740) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 1008926175781404730) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107603027) (lf 7453376395475658784780) (lf 6107603027) (lf 6107603027)) (lf 991337))) (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 10805829783) (lf 9150404801462079504412) (lf 10805829783) (lf 10805829783)) (node (lf 102816283967642) (lf 1080987070099226708) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376087639) (lf 7231979445490303877146) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980976582794) (lf 3457387) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 783718705347707014) (lf 125355869110316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687883331) (lf 7453115184498247565320) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032807) (lf 8781415882289246978086) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801155093) (lf 963864887586111532) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926403964941) (lf 1080987067951743028) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 8781541966586139164680) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 8191264200311683235902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 270361) (lf 136348770959462) (lf 270361) (lf 270361)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 1071938082556903444) (lf 51132995625029) (lf 51132995625029)) (lf 1974497))) (node (node (node (lf 13221601413) (lf 3473723) (lf 13221601413) (lf 13221601413)) (node (lf 1297054836638023696) (lf 9150503880653881835548) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015844192414) (lf 1080981565830119510) (lf 105015844192414) (lf 105015844192414)) (node (lf 1008928926440472734) (lf 8560036935707285307424) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 2751766537) (lf 1008923975818592300) (lf 2751766537) (lf 2751766537)) (node (lf 860231) (lf 8781325793804024987656) (lf 860231) (lf 860231)) (node (lf 1925227) (lf 8191246172719034187814) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 12214255627) (lf 117108257235077) (lf 117108257235077)) (node (lf 3154468903) (lf 15033876534) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 7231790286609372577804) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8560226107782356140102) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 100065759117336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 136354072559706) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 7010456384819777716246) (lf 122609976631495) (lf 122609976631495)) (lf 3195149))) (node (node (node (lf 92919001391241) (lf 3424585) (lf 92919001391241) (lf 92919001391241)) (node (lf 2886000675) (lf 7895981175048344272936) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 136354475212902) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 8191291205416773091360) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 9150638997438796218412) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 936823494652755976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 7453376411968333201450) (lf 7315742821) (lf 7315742821))) (node (node (lf 84023517546408279848181766) (lf 1835015) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8781505959783715651750) (lf 1116992771199909942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965201) (lf 891789696731217932) (lf 7583965201) (lf 7583965201)) (lf 2023543)) (node (node (lf 8043618172539944263818) (lf 7896161310237346398232) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161174) (lf 1008922878454431820) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 991319) (lf 7453340372176197894166) (lf 991319) (lf 991319)) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1117004865827815500) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7453205266386399789082) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 95117487743109) (lf 3375461) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628540153895) (lf 8634058103580927934504) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182341) (lf 909820591069544490) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 1071961172301299748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 10403094675) (lf 10403094675)) (node (lf 8633859947400709554314) (lf 1008918478797242420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 7305766411889671651336) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 8781587024572645507120) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214797335) (lf 1117009265149542484) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026295952) (lf 1080966172667330618) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430150867) (lf 8781559983183671934988) (lf 14430150867) (lf 14430150867)) (lf 893021))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 4094124061) (lf 8855464092651374805076) (lf 4094124061) (lf 4094124061)) (node (lf 12913148743045081579550) (lf 8781505947684724785178) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 385041) (lf 3309935) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 5903624711100845686792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454227497) (lf 8560081975002093977638) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840614172431630340) (lf 1053936880133685292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 90673421238057828838834188) (lf 9150611980239078457396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713499443340) (lf 8781559980984648679432) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194345) (lf 8560226103384309628990) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 14227914836) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 7453250299084138692628) (lf 117112149942421) (lf 117112149942421)) (lf 3195139))) (node (node (node (lf 188423) (lf 3211583) (lf 188423) (lf 188423)) (node (lf 88521223381137) (lf 9150548916650155622428) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 1026943874973335642) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 7453340377673756033056) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695879) (lf 3375485) (lf 1695879) (lf 1695879)) (node (lf 7046832169) (lf 1026943871886327852) (lf 7046832169) (lf 7046832169)) (node (lf 7047094341) (lf 7453178234893030866952) (lf 7047094341) (lf 7047094341)) (node (lf 13355938164705535279146) (lf 8560199068592405823526) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 117110136348821) (lf 123157785698362) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 8191020978444014092300) (lf 16040730831) (lf 16040730831)) (node (lf 13651122103079349665842) (lf 8781695123058330501190) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 87421711769747) (lf 112160387203096) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691307031) (lf 16107962480) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 8781370837496880168982) (lf 122609976533143) (lf 122609976533143)) (lf 3162383))) (node (node (node (lf 756688309476966532) (lf 3342667) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12013854883) (lf 100066832859176) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1053967664244637796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 909818389160312868) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731940489) (lf 837753102903230488) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 102266661453876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 7010510420318724866056) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194637) (lf 8191264189316566958122) (lf 7584194637) (lf 7584194637))) (node (node (lf 118207768879251) (lf 15301959780) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 117660227125306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353741) (lf 7010528436916257636364) (lf 132506252353741) (lf 132506252353741)) (lf 974951)) (node (node (lf 18143888236565) (lf 8855392002071987912728) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 8855392030659290234956) (lf 3691421737) (lf 3691421737)) (node (lf 991257) (lf 7305793441184017317910) (lf 991257) (lf 991257)) (lf 3326231))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 548869) (lf 548869)) (node (lf 85837127663780156267462668) (lf 8412697165899917639704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8120623129) (lf 1026943874033811532) (lf 8120623129) (lf 8120623129)) (node (lf 51133398212635) (lf 8191246163922941165590) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 614411) (lf 3375445) (lf 614411) (lf 614411)) (node (lf 29140078338083) (lf 116559507521576) (lf 29140078338083) (lf 29140078338083)) (node (lf 5704884293) (lf 9150666049822886068324) (lf 5704884293) (lf 5704884293)) (node (lf 128108474425541) (lf 891806189405683748) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11879456905) (lf 918817896196046872) (lf 11879456905) (lf 11879456905)) (node (lf 96218878664867) (lf 112162266251316) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416439491) (lf 8191102041038283653128) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 7231979457584931782704) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 16643981319) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 131953878499386) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229322190992) (lf 7453277316283856453644) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986667575))) (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 2080595991) (lf 8633886960198017777692) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 8634040113371674230868) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869909) (lf 7305658335394219212826) (lf 6241869909) (lf 6241869909))) (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026937276964839556) (lf 1071961172771455038) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243941) (lf 936859778536783908) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 1080956277062172679) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 7305793433487435923464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436039342) (lf 8781532989073698357310) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 18143619751945) (lf 125359359058020) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 7453178241490100633620) (lf 14430134467) (lf 14430134467)) (lf 7449862207))) (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 125354795368476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 8855491114249139077204) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025162911) (lf 8560199061995336056858) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81605370723245044590002182) (lf 3457393) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670247) (lf 8412634126500250615852) (lf 3288670247) (lf 3288670247)) (node (lf 5436399685) (lf 6493929528659879837704) (lf 5436399685) (lf 5436399685)) (node (lf 132506789388457) (lf 8191210143922015158310) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516339626131) (lf 12080021515) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611226252) (lf 102266795671606) (lf 11611226252) (lf 11611226252)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 7674755369545411149892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87971199107208) (lf 8633832914803465977880) (lf 87971199107208) (lf 87971199107208)) (node (lf 3557072917) (lf 15034138710) (lf 3557072917) (lf 3557072917)) (node (lf 14295793812) (lf 7674728321559367811092) (lf 14295793812) (lf 14295793812)) (lf 3482023))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 1008894837821505688) (lf 123155772129308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6644359235) (lf 9150639022727563657306) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 7674728328156437577760) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 8634103141776224976940) (lf 128104984289417) (lf 128104984289417)) (node (lf 860241) (lf 7453205256490795139080) (lf 860241) (lf 860241)) (node (lf 129207851638955) (lf 7305703380186586021930) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230218758660702340) (lf 14228185172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 9150548930943806783542) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 7305604284502109274124) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8781695128555888640080) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (node (lf 100617327796375) (lf 136354743648356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 7305658333195195957270) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326223)))) (node (node (node (node (lf 548875) (lf 3178785) (lf 548875) (lf 548875)) (node (lf 86322065875085) (lf 8634103130781108699160) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120508441) (lf 1117015866581385292) (lf 8120508441) (lf 8120508441)) (node (lf 12765570287955625000986) (lf 8191264178321450680342) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 29140078338053) (lf 125355600674856) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 9150666053121420951658) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781444) (lf 891809487940616228) (lf 15369781444) (lf 15369781444))) (node (node (lf 14027202705) (lf 123155503996952) (lf 14027202705) (lf 14027202705)) (node (lf 129204227498147) (lf 15033860148) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 7453250292487068925960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 8781532981377116962864) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7896026205551489900678) (lf 123158993625164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 8412670162993851039802) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898653840) (lf 8560145011103226118156) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 136356019486902))) (node (node (node (lf 1597579) (lf 3195179) (lf 1597579) (lf 1597579)) (node (lf 6375596055) (lf 7527091322972686172188) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454634) (lf 1026943874570682452) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241820701) (lf 7453250302382673575962) (lf 6241820701) (lf 6241820701))) (node (node (lf 6346382602072256233604) (lf 3359083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617059377319) (lf 116559775957036) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912925767) (lf 5682227753418909384712) (lf 6912925767) (lf 6912925767)) (node (lf 66528037642343) (lf 1071984262045827108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220629) (lf 837764098019508268) (lf 1220629) (lf 1220629)) (node (lf 33538124898341) (lf 8634058110177997701172) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 7674737322161552801800) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 8560181067388035842110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 204821) (lf 131956428857456) (lf 204821) (lf 204821)) (node (lf 12148170899) (lf 128656551526476) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 7674566191972782178324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 210014103650366))) (node (node (node (lf 10000343173) (lf 3309881) (lf 10000343173) (lf 10000343173)) (node (lf 10625473221738958618640) (lf 136349911810076) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911309471) (lf 123159664443478) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265145767599913156766) (lf 8781650062872800903194) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (node (lf 7046766631) (lf 1008922876306948140) (lf 7046766631) (lf 7046766631)) (node (lf 663623) (lf 7453160220494521352200) (lf 663623) (lf 663623)) (node (lf 131957033566376) (lf 7674728331454972461094) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 99516339658901) (lf 123157383045172) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (node (lf 16174948529) (lf 7674755370644922777670) (lf 16174948529) (lf 16174948529))) (node (node (lf 32437539397651) (lf 8633886957998994522136) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148162708) (lf 131955757547606) (lf 12148162708) (lf 12148162708)) (node (lf 6376054807) (lf 8781559987581718446100) (lf 6376054807) (lf 6376054807)) (lf 3260681))) (node (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1117018066946818148) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8191264183819008819232) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 127554691580040) (lf 1080958476085936172) (lf 127554691580040) (lf 127554691580040)) (node (lf 12101532530699875680264) (lf 765686706262540296) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 129207784521898) (lf 8560145027595900534826) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84022336846697872777953286) (lf 14362001419) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 1080987068085960758) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434573) (lf 7453205258689818394636) (lf 62127843434573) (lf 62127843434573)) (lf 958565)) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 131957099724906) (lf 135801968320663) (lf 135801968320663)) (node (lf 712789) (lf 7453250300183650320406) (lf 712789) (lf 712789)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971467575436) (lf 92369446043676) (lf 87971467575436) (lf 87971467575436)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8781695096670051434518) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88255274378863047984037892) (lf 9150503887250951602216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 909811794976522266) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427989127207) (lf 909831583300042788) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812111379) (lf 10470088732) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 131953475846196) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 7453277314084833198088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 8191264192615101841456) (lf 7449927759) (lf 7449927759))) (node (node (lf 13745439023113) (lf 1080976070084001868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080961229026328744) (lf 1026943872825851962) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5704933443) (lf 7674737324360576057356) (lf 5704933443) (lf 5704933443)) (lf 16712130793))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819112095) (lf 102265050841116) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 1117015867118256212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376087631) (lf 7453340374375221149722) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980775231620) (lf 3539307) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 819747502366670982) (lf 11543560236) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 56630687948871) (lf 7674476113383164837896) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274537) (lf 7010555472807673069606) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801187861) (lf 123156846141484) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538393350181) (lf 1117015864970772532) (lf 33538393350181) (lf 33538393350181)) (node (lf 114362968260804) (lf 7674755336560062316552) (lf 114362968260804) (lf 114362968260804)) (node (lf 13577312605488510992432) (lf 8560199081786545356862) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 204809) (lf 1080992562758418538) (lf 204809) (lf 204809)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (node (lf 6241820741) (lf 7453232284685629177876) (lf 6241820741) (lf 6241820741)) (lf 16644964576))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 88521357631641) (lf 1008922875233206300) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015844126878) (lf 1117010363385954390) (lf 105015844126878) (lf 105015844126878)) (node (lf 1004422578034032798) (lf 7453250305681208459296) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695883) (lf 3449251) (lf 1695883) (lf 1695883)) (node (lf 7046766629) (lf 9150548925446248644652) (lf 7046766629) (lf 7046766629)) (node (lf 581641) (lf 5903651732698609958920) (lf 581641) (lf 581641)) (node (lf 61030076604459) (lf 8781541983078813581350) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136316053) (lf 12214951990) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 7305577262904345001996) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8781587036667273412678) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 1008906382290108440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691405351) (lf 15302656100) (lf 3691405351) (lf 3691405351)) (node (lf 122609976631447) (lf 7453178242589612261398) (lf 122609976631447) (lf 122609976631447)) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3422871587) (lf 9150359772062875484200) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 1080992568462671978) (lf 15235342531) (lf 15235342531)) (node (lf 1053967672365564066) (lf 8560226086891635212320) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 32438747504683) (lf 9150666019036560490540) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385855918090) (lf 999873890375467016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 7674737340853250474026) (lf 7315742797) (lf 7315742797))) (node (node (lf 84023517546408279781031942) (lf 1835143) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 9150639002936354357302) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220432) (lf 909804095509135372) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 991351)) (node (node (lf 8043618171440365453450) (lf 8043735262827291246616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107986125593821334) (lf 8412670172889455689804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 712729) (lf 8191210135125922136086) (lf 712729) (lf 712729)) (lf 3227927)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 8855491109851092566092) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244826) (lf 7674566195271317061658) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 112709673787525) (lf 3391845) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540137507) (lf 1116985074618515496) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276964839618) (lf 909823889604427824) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798886) (lf 891820483057057828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 11275395112) (lf 12013707411) (lf 12013707411)) (node (lf 8633913991695816810634) (lf 918833286875807796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 7453340364479616499720) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436268750) (lf 7305793463174249873470) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 2214797335) (lf 123159664746582) (lf 2214797335) (lf 2214797335)) (node (lf 1080961228892078224) (lf 1116994970223165498) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698586323) (lf 8560226075896518934540) (lf 14698586323) (lf 14698586323)) (lf 892989))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 4094074925) (lf 9150611997831264501844) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 7453376403172240179226) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 647185) (lf 3342703) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 7822338316140471222316) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263053914246) (lf 7453151213295266594824) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121032805) (lf 8781442903887011250214) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980840616371656237060) (lf 1080958477897957420) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318390292621) (lf 1080962874132447284) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362968211596) (lf 8560226073697495678984) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192074449) (lf 8781587032269226901566) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954912905) (lf 7822122132363240767512) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187621) (lf 128657088397396) (lf 3557187621) (lf 3557187621)) (node (lf 14295908548) (lf 7453277320681902964756) (lf 14295908548) (lf 14295908548)) (lf 3227907))) (node (node (node (lf 319495) (lf 3244351) (lf 319495) (lf 319495)) (node (lf 123705863938201) (lf 1008926173768138780) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 123159932878938) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 8191210140623480274976) (lf 15101206689) (lf 15101206689))) (node (node (lf 1433759) (lf 3391869) (lf 1433759) (lf 1433759)) (node (lf 7046766601) (lf 123156845871148) (lf 7046766601) (lf 7046766601)) (node (lf 5436383241) (lf 7674539163777948139528) (lf 5436383241) (lf 5436383241)) (node (lf 13355929156955920744490) (lf 8781559997477323096102) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 117110136283269) (lf 1053944576715079738) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 8559955859918876213260) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 8191291228506517274698) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 7986405415) (lf 16644833400) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068439) (lf 747680004066017302) (lf 135804653068439) (lf 135804653068439)) (lf 3211535))) (node (node (node (lf 756688309946753158) (lf 3391821) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15235080355) (lf 9150404808059149271080) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1080989262411513956) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 936839987327189028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715085) (lf 10200743943) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 8412553066105004310580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 7231871349203642138632) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194605) (lf 8560199070791429079082) (lf 7584194605) (lf 7584194605))) (node (node (lf 100615985504407) (lf 835595) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124826914795126824) (lf 15033909306) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709085556881) (lf 7305676342096147333132) (lf 123709085556881) (lf 123709085556881)) (lf 974935)) (node (node (lf 18143888236557) (lf 9150539907251877609496) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421721) (lf 9150539935839179931724) (lf 3691421721) (lf 3691421721)) (node (lf 1794139) (lf 7453367393773962166294) (lf 1794139) (lf 1794139)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p37786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a887c4051711432602f90c8a21b041c013801f2205442e087855901c9442608791078ab6039283ad0750131441615e807aa2070b9c03d501d80ca4072880c1bb00ed1fbe45d87eea1ff021484650fd864a0df287dd0b704a943e623190dea0ab415406350f786aa404a87ac10f21e521ae435887991b621e2879c08d06c20392289c08f0a2543c61c880e4a0af031c82b81708a2f023c28b50ef80ce0d8c07250eb8452020c87550ed87b2404a875c11921d30f8484650e7860a00440ea50e581a20e72871d08f1061406e80d80c68fcf1f9c06350e180b6066c0b850df8dae13e2867c0cd01a6433a86ec32706f9436e3ee80c6a02b405415150d9834240a2466c8e1119a1d7286bc74d0739435602d82c3007e01ba869c41d089543468478840a19f14d405850cd833603c4164834f2053016c833889710520a8400880052051419e02d87d10ff6419a82ad055054d218645d8860a197031c817d02f04a9432608c8227010a10741f081d5217e4164401503b802e031c81d87bca18f225c41a50c58452020c862487390ca21ca862c44b03aa218c44b8806a0eb41d406350c38fbe031a848d0910499430684787d6a17f04640b750bd86ca115a17ec08505f90fee11e83faa17708cc10d50b991de214e4708852a16f416440950b5917620ca859c2ff21630254857c835112e1f6a82fc0cd01b2417a448c8ef11c22242856d059106142ae3f280c6911323844444fc7905a3f1c1be50a9809a03f4853c06320d542961d384490845428e07f905280fb06f403e50a18aba039284fc0fd20e5402e06680d32015427602f87e3104e031c38b82a8a1370bfc84cc0c7207620ba84bc8d91059425613a869b0551424e46a8824a123204c847c8d50f99421e02f82c9210d423602e80c720ae05da428c8ed10a1422e236853ea11320bc8308380a10f00f4037508591b61f52841d00f07013e063ae87a31f02232a840c8eb0f5941fe3b68ffd11d71e8c7c088eaa0fb3ddc44e50238eba408c44e507b810a017c13a906d05fe208c83cc8db105d415682a8824a0ef017c83650758fba23643e950738112013405747e18fc2031a436c8d510d941c632985e2a0df20a444b8870a0db09d4151506b832601e25cec2fb173941a623185d309713f0e0278fc2a0cf01bc001816e870703ec2a48382a0cb02541be90638faa418646d883ea0bf013c03b505d811e155c072505ba0ae031a422c845018d416646a87f6a0af1fdc82ac8d50fc121163f18fbf02dd0e0e06387310fca0e0c3e2c7c51089414e044821120151fce46c87f2a0a301743dd504f80ba00fc078819b201b01bc063900d0f91413645d8804a0973f241be504987aa114a812d0251041411e113816ea08b018c03c504391b22082820c06300ed40fe46d8800a07b031c400903b91b61f7a81cc085069a03dc3dd501ba0361f9281bc05f058e0a8481ac24d1042236440750338a821eea818c0c7205f403440741f5811607d23ddc0c70fba1eec407824ea05b046c0c4502b8ff222ec413502982de01bc813c7f3204b23643e447eb91b61faa811c8ed1195408607b9010a03f013480ec1bd00f13ece0478fb2a0370a8480cc7c51051405e47788b191c222c280ac829018e1f143f241f9811607e2809c275054107e609181f8a0230df4807c0c7107a403646c87dca017014c057407d80c601f2804c8f3118f1cdc3e3c7c7118d401e0288f92a00b022c0fc44558aca195a229c45501be114a13fc27d04fe1daa801c18307ed4006051853e9fff07441024ffd8eee1eb27fdc14f1ff30ea41e74ff7848a115c7fac0e30ca93fbe2ce8fee9fe71e043d64ff1829e3fb27f7c15d0b813fb61d583ce9fd7054410a4fe98b3a3f9e0a885c0919f233c3ae488b91ae222a447c8ed111d3f962188433076e0c72423c8d7108d3f8e01880330ced3f860518261042d3f7e1b5831a9fbb0da418e4fdb892e14da7ecc5050a6d163e3d4873511d623b446045858b0a03442c74fd7803a00cc2504fd58bba17540964f9d88e63e727e9c08f0abe11cc28b4fd183723f3e08d816098373f3c60d86a70d72307260dcc230d52306a7e7cc17182a1abc6084fcd9a6634fc26a8d2e9f970e047e4c8211f8f236441e485b91b2216a699c4e7099e34ca7e2c069097d3f0e0318105037e01e27e0c86f1f7f22ec3fc4fbd87560f327ddc0d701ba00da7dcc6fb1f6f1dbc3428fb58f46228446b88e28bcb1794034855f097d12f6034855f09793ece2b085169f631e243264faf820a08d40de82649f5b15a40724fab8ebe1d942f3464f8ab615de11c864e84db150c2bb426784da03341334fa98cb63e9e2ad858c9f4b0e747d1c0df04d13e86085839a9f3f0d9c3934f9d811e157c28745eb8bd61d842f24f9b8ab6163406686529f333e5c2f24f89811e11b47c44f978ab21946034846b097d193632880e10c993e562ac858c9f27018c084807a9f2308e432d8f8f8ab6194a7c6c0630ab212fa7c5c063021201e27c4c52f0aae143a7c3c55909793e163b483cc9f0718343d1888f1f0323b446e4f7f84f60c6a7bec6f709e61b7244fc8e1113d0cee19d8f7b8f4620e446488e48c2718dc309854f0f513de631484f30c213dde47688ea9eeb04ac0f94f73949a10f45c34f718b42168c01b4f6f84f60da415d4f6d8bea2f1a7b5c573181d) (ReplayFast.packedGroup 6 0x135c71f515f84ea017c0428831105e235446d87bf104a1f7c00b906d018e12ac2a084bf1c7d457607f90e703f609928adc3510fca065c6818e2900b603cc20e915b032606e46db82db007a01bc3e488d9105a44928adc23500ca062408d8db705b600f4089841d045203cc02d808521fa07ec0ea880311aa1f340d6806ea1fb03fc13250d38226007420e808506a2022418290e7105e07ec46d80af107e43f23f2c7e51c66434c75d514b80ca08d40de8188a1a73ba4858c35b20d7020c13a841d060a20bc46d885d04520f6486947e5832e0d44858906b1c5e020c3f28e5701ee452c6c081ff22b60f64516915d0376084a8aec06500f2275406681a90312046c6de515b80723a2415f833920c9452e72b80f71c5e08a41a880fd009a0f6403c8193037636f40fe9053206d01e60328078a0d70d4404282750fca41ac8a58d691c3a0cac17f882f11b620fc1639150a2a703b419581ff22a54566089811b21ce455e8ab81ff03fa35628abcd6f040236b28a9c085083a0c1441a88970fb6439c0018094a2a30d448a6506b84ea017c1a8806501fa01348a58e1d044603dc1ec82c72026209446a906b22a9452e13a808500be0d4420e83051062235441283d9229543b641888d5104a017c1a890eca29b03dc1be4fc79f8e0bfa8a0c3d9226544e619583271aed439e0428229083a44e40ea50b186a23acc7148085045210743f28e5301ee42c46bd832b03fe0c0441a88970fb6201c8ac50b181ee1074114835100ca03f402690b1064a41cc0fd880120d60932400c085102a204445d88db1066200487350b186a2107407b80fd045202140328301105e236c408883f10ba0df486982bd0806440412681fd1b6d4186830882e8fcb019411a81bd031200743f24821a1620c023f2c065037a041403c4197832e1f947628f091c6e3bb46fa834f044e09d43fc8e5d01ee20846c581ff07ba067481b48219c6e1fe472e80f704ea04641138083069e03f41ee82c7033a40dc8a98275069e017c03182ff20f620c441788d511b61fdc3ef8171018e172425b854109863ca23fcc2750232089c041834f00be1fe46c5832b05fe20c446a882507ba452a3fcc275069e017c1ee82c72026209c45d88250ff223540b7883103320bfc6e1832521451f963f28e331d763ba46f88083045210741ad827507c245023f2c351226245448a68e2f1bde3604041822902320f84258c4b11d111f0e85b824c896303b402f806304e20afc19c8045054220a4410889711b21f943e187db0ff620f40638017013205dc1c0845d096215bc2e48ef51f0e3bea8a6c351010a09d48ab914d1bad456604a800303a9455e13a808500be0d441f0915907c209d4042805f06a210748ab8304a2b335a419582ff22af455c418515186a23acc7148de91af60214114841d02320cac1808835112e201c0ea81ff0402394c8a7cfc31b6d44c689880771c5e37bc0d283e1217e1fe445d882700be0d4416382a120a709c4744407786a2453c6eb822d07c201dc8a8915901ee387203bc275010a017c02680fd00c6064c03b82bd2026209446a883105fe0c940ce819920a638728acc3e1045a09d402f835122a238748aa915791aa20948a55155810a03f44098831049a0bfc8a9c1fb064a41ca8a8c275010a017c07e82c7202620a4412889711aa1fec418816f05fe04541929053a0a6369a8a7c275010a0d448a6c41d060a20c446a882500be0d44893914b858e404a85fc22900be0f8485f5131809a03f40318eb31c5237a4042841d045244c407d80f71db2394c8a6906b2295453620e83512249452e08c805d106220d446a88970fee201c0b881db0b92173c2ff8edb0c9f196c32751319bd20464759841d06a244c40c9914b03f6449c862514b809a018c07e8077057a0d448399125064a3f1a898cde900ba08a4759841d06a2449441888d50fee449c85f4197832e44c471b514981e6451417f9147905e236c408824ea28b03cc03780411e42022419280b30a6a450e2748f32a05f40bc889513b804a00cc25f485f810644ea0cbc1971d763acc6818e291bd2449c42f5125810a0c1486cc2731cf9217e0d1822900b60d4485f87f711aa217c86950298c6a18dc8464197a24a449c1ad805f21b233747198e2f1bae03cc164808504ea08b4866901320523874412819711aa369c41890a3064a0bfa86cc35b010608a486c841d04ea4506182882f11b6217486950d9a1b23ba289fc069098943661ad82291bde343c16490d8a27b416442f513b83b644e64028304a26f194c32a90b58b4a188a402d0b5100944d60868588a24b44948988229224e44d475d8eb31a0637a41a882db01e60684869906710c7225c431513584520d6c89491351a2e37c46c381a101d240a289ac35b045244cc6f78d0f21b303cc86c513386b6017c11490d32256404a894c2c7225144c67628f091a3e37d41a780f305920684897c227225b0f74814512b904a235442f5129859a345a893c3d907b637a2892ce291c6e33747198dd706b60b241f080f3034208b4814487d90ca21f2880c04f22011ffe46c87fe832b04540ca816ea247022c11f9108a24300cc00e84a480f7018c03d511f823a00da88ec23501c9446e0bd812ca1334264182511980a23e2a88bc36d0e5144560829044a22703ec2a380c6a2231ac42c747e38fc6)) (q (ReplayFast.packedGroup 6 0x1740bb417180ba05c20b9c05d02e505d602e817482df01740b744f7810e13da04bc081012d0f2e3b983ca8b771dc42dd4305810a0c1227cc08709f10c0604283008d0b1dbc342467f8ede19fa340c76f0d0122f603291009177235c46748ab91ae22aa43ac8d710e9228646b88a09173238446e487f91c221fa3dfc8d50f7d206e46a881a8fdb23543f6489b91b2436a3dcc8d90f7121de46c88b890cf236443b485990ce216241dc86710752036433880c912b226c44a488d91362232441c89b1105202e44d880a88d3232423448b5919222d2456c8c91159220646488809147232445147c191da1f02457c8ed115d229e47688a690cb219445f489990ca2262442c8651109225e44b88bc909f225c427481f912e207a426c8bb1099205645d88148f7b236c3de481991b620623d1c8e90f45237e47387a291bb237c3d148d391ba1e8a468c8e50f45232e47187a28ebb234c3ae486991a21d723e0c8cb0eb911a64348468802f1f0400b47bf8f7e005a3dec7bd002d1ee63dc8016a01703c4410c05b10413f7e20e822906ae112a7eec05f21ed3ea608c805d208d20a610f88289f2b03f402690409f0f02347ee4f7f811a3f7a7bac0691f0d3dbe0848f94907f04347d4450f811e143a05bc089016d02ce04480b28567019c1594511811e144228ac08f0a290aee03382ba856f019c15b42b580ce0ad215cc06705710c8e04683228637023418d431d811a0c7218fc08d063d20d60468f7e86430234190418980ca06220c7c065031d0646032819080ff018c03f40b1811202c2057c089015d02d604480b4831b01940c6418b80ca062a417c08b1ee907ce04581f283e3022c0f841f7811607da260c0690981130e03484c2897b11cc25e47f780ce3dba3f2c211037e43f23efc04d01fa018c88280791c52076475d8eb307060c9c73e47cd882e114a1c1c193046e03f403180890232089c02e8ebb069a02141be90111082150446a80e50fee0dcc0b88edf0b92173c1c18edb1db2196432a41d9809a03f482240c786e6428203cc19703b23b147848e371dda0d3c04182750fca397407b80791b160cac1638fc680f33c243f28e5d01ee38dc10f8eed04ea020c1a7805f011201e468f82c9034e370c02980c703263f1c19284e91e66040c8a280af0f9a07ec3ef40c78236014c16480f704ea0d3c02f8065031203341218f35018e0c9480581fb036203dc84891488fbf2354409824e818f09d41a7805f05fe20bc46d87df018e444c2a88f331e523e5c416c4e31e41069e10f81a680f33c243f28e5d01ee38dc10f8eed04ea020c1a780fd00f2064c0dd8dc303fa093440a88bb10660bfc192821520e501e602680fd00f11f9677682751c6e020c784834f1072370c3f28d8b01da0cac0218201216516e60fd813b0b2e16e47c047e59072370c71b87d51a3e3c240798eed04ea020c1a781ad210e1f2446c882d05fe1f761938e968fab03fc2b7c065203d07660cb87e503b220d41a8856f0faa38a466e8d691c5e38741648081065609d417f906122a11f5611487d500be1f746878d811cae03cc164803b03fe06c4410d09100dd1f760418351083a09d418287dd059243b23eec35119ce454c65a47d581060d447598d031ca635ec20e80f303fe00ec19588208adf20fc7178d811a1e20e46de81ab04023acc68782c901e6017c1148083007a0d4484387c90f961f3446c88db11aa1f743ea8841018e025c1c285190a821cac2b791351df520fe1a88085107e38a466e8d6904ea03cc164832b1f8d20fe042883906a208a420e883f04ea0c1441888d522cd404e65f8201196920fe0428d7b1b6e0cac08b8201060220140ea4839846a01940dc902c83b31f940ec88359c663aec25fcee9010610741ad8275097d20a6041811703fa07520ecc7e503b23acc68782c907b20ba453e48258ce600da0d3c0f3034e07f484890868bb3097c3db44ab919220e20ecc3510fca065c8ad81d9032612ac2ec8cdd1c3a03cc11190130c6f20a444b881704a9176613a808506a2107425fc305106223548b044ab8326340c7148e5305b60d440798229083a016c04284ab060a001403787cd11aa204c12a44ab81e620bc46d915c83b345a40ec8cdd1c3a0f640d889d483b309d402f808506a20194114841d060a20c4417883511aa236c44b88250fbe20fc40384ab21a6046c0c4818d048612fc07982c9018e41b407080df04520d441be83850e2e0c94395900b0e4e07ec7b1863703b112fe121811b00a608a41a88ce71a7203dc88980c71a6e154431b8d2d03b217640fd8163219e16fa255c351010a09d420e8305105e236c3ef883111aa20943df822900be045c87381fd19ce03cc164803d018e41b400b854108ba12ac25f8e68a1a70d440428275083a0c1441788db107e1f7c41888d5104a08a402f8065197e03cc16480c720da0e142a0872b0e1e373c39380cf01be434c0c4516986a2340c7148e5301e608a420e915d11b620bc892515d902206cc12a4801900209328adc08506a21f940cb915b04ea45740c981b922ce23544188305083a33746d3915f204a404a8b3c35122c32094809c05f07b244a4809515f81e6421a8aec275046a02141a880650312063c01981130236457466e8da701e60b2401e916122be0bfc8b2c3271c41458e33686eea2c308c472285dd1c7f) (q (ReplayFast.packedGroup 6 0x44148ad8d6f065603b47e3515ba2d203b465a8d7720963f0c6ac5105a20a064c8ad81d919cd45ee20c8830a2b701dc11b91050326454c42e915aa2e71cc41c2515381fe44e60c9864ea20b0e0c88280ed22a635bc0768275069a44e46bb82ff1062424c15083d522d6412c41c8d58a2a744141c1807722a6339c7288275069a0c9c17f883121260a841ea91312096376c6d68241037645ba8a9c38322e6454a8aec65f04d5454e13a834d19e60c9c17f883121260a841ea9153197e20e48ae51739f8645cc1c15179a262384434a87df1c2545de7849175a26238328b9d173037a44c46f1904b1b4545ce02680e7208944161c1910522d145c6120916f823606228b6c827109a10428b5d1311ac545a613a9165810a414c7e3832b1aed44161c1910500a6459467380fd208a459e0dd9160a2cb09d404290a3064a3f1a8aed131199d44161c1910522ba339a844c34d21120bfa8aec27522b945868988ddaa2bb02148598fc6a20b44148adccbf22a7412c679510b86e6115a882c383220a0c9c88581bd229344c46f14e039f1a380a8a2cfb50d0544d66d1913187ba444e7ee902b1f51442e02680ff208944161c1910384ea44060428fc68c9f013482243838c9e0e0a87cc095000a0bfa87bc0fd00f543b63ec90eb902a0932873d08f00dd438e10f81fd007a402a870c46b0945437e08190db8a6a02ca869c46b0949433e86382fea19b09cc01f82ff21c601ba1c1c383219942be0228273012a42bc17f50cd9ca603dc8298e7ca1670c94843c215213d41ee19281fb213d414e042832720f50e0e1a683831af60cac076908720a60af441b8db70402010c04a87d3212e436417f50879af6421c73e509d8f9a42561ea8458a04f409c037508781da0cac042907b84e63f1a1c1c64f0705414e16d8d0287070e0c1ea8077046e414c6db904b1cf941a6238846f0ed5419e0c983d5046e018c0de8de900ba089c7d48fbf0fc6150407283731dbe15542a48edb1db2415632d9136a0a70d3485187e510ba0c946818193037203cc6f4822720ce3ea48638fbf05fe1f3c002806e8f9b01bc8138fa887070e0c68182db0706340c03b82370f9a39f23efc37308b11f36079834d007e0c9c139904b05fe36dc418885d211e064c03743838706193e1688e7c870701dc11b87e51b6e045c1c181fb0faa37a411381990fbe03ec76c87cd02e217242e785d11db63b443278f750b56188a3e6c7f5207e1f340ea504b869a0c9c02483f8870708dc07f909f21fa0c940de8de9070603ec76c8f098cbe09a21fcc273078e0bfc14a8079903620c203bc07907aa41a403b83f8906f04140df804f20811f76100906c835b07fc744834f057e03b4022833920a901de83482c700f241a40d680771b0220dc3ee8e88906f0d3c1ea82768fbb03b4821883d069e0ce41be47c18ae6149c34bc88311bd12fe74480ed069e09c419c904b054106b6834834f00ee01e41ea8275035a35a419584bf05fd06b613a834f035a12fe4189093058e0a8220cd0931fb906b618282ff083a0cac6c54077a0d201dc0d68f09097e38ca1bac19b1f5106b603b906900f21f747178d0f035a395c0d883d505920d3c13b80f320321f4413cd0d51d1106b6164834f07aa0fc40d68193037236f48af87c9208609de82982a0835b0fc411a806507aa21746de81ad04f209dc13890fd03f606ac01e811701fe03cc1648eed0452020c1a780890122017c8af87c90f961f443ff904311361fac3e281d503ae0a9c2a0813b083203942ca862706ea1a5c41b838506fa1bfc19e46978a8203fc64e888f0f82183434b85471dfe3bec39f90758cbe16320d6c23510ba36f4164834f054240643e881ad20e7457c6de885d842243f23eed069069e01dc03c83d504ea217468f82c91fba208c83c87dd05fd217613a834f07aa41cc1648cdd083a3f7c182907910b941ce13a834f07aa3f744119079060a0bfc20e9164a0cb1e341f94077a0d201e41ea807707f33c247198ee906ae10741148275032f4194182407780ee41a403c83d5032e0fe472b8e2f043e0d3c0ec8193206f06ec6de81fd20a640da1fcc34f009a03f413a83f91c6e387411180f7058e3f7484990a722a90fe616383f8a0db045c7d243f984ea0d3c7ee882320f20c1417f841d064a397484f821f03f607640c9903680ef0134834807907aa01dc7848e331dd20d5c20e8275060a20c484982a1057a01f41f8c3f10ec60fe203bc04d01fa01dc776901d226101de02680fd203a01da3fcc795082901de83480771bea1fe471b50699c523b141148eb306ae107403c83d5224a41964198861089540be07d902ea05308c4814503781ee40da7e3c34d1f8d41560409064a09f020483a501580be4052823c05f20a940b61ae909ca03f013c8224fcd8442413a7d2c35721cd34ce1a8838491db021c86f48e9810e43e2473c35b21d52396030909491c7153483448e18d4a3f3246ec10b1f49236e7b68bde832b08840ca48d980d2440a46bc0692215235611090e0919f088486648c986aa41ea45fc4e91a6501be02d806e8d071dbc34141d581060752150c05f0541026604080988137020404d4303810a0c0a17fc08505fd075e04181d683b7020c0ed40958102025227ac08709e912e603084b8854b017c15242a980be0aa2151c05f05450a9e02f82a682ef) (ReplayFast.packedGroup 6 0x3c5488c8f0b008e3f0c6df8e910e1f0cc41fc457781da3ba475d8e33226237c40de810506aa06646c390450707013c6df8e91034f0804857419981da3ba475d8e3322621f546f8413980920f1c09c40ed8706069c0768199097f06dc68744aba0d212920ccc199036a395a0ccd1531b020b1c0cc8def097e04140c983d522960a7e00e9044833306640d6cfc31b7903b61c181a7058e38bc03b80ed1cae087c0d68d0f053e36041ebc03b03fe402a14fc34f058e03dc10f84e91df61f9407b8103053e07ec126900b102e01043e28ef306fa14d48c0429f820602bc05883250a6a0df477988410082439a0d6ce571c5e06b414f432d9102149a14fc34f058e0a7c8cf8def043e0cb481b81d91b010cb66c080fd01120d3c163829f233e37bc1208063043e03dc0418c9d00be11141eb81d9037636f408b81fd049a204c4088817101e424c81f87c5113620a41be83850a8210ec21086ff01ca21541b984ab1e020cf40248fac853f087c07b87fb0fe61f14407837d049a0c940fd81ff213e3602076c383034e0b1c717834f053e039c07680f31b02343c026870f065a12c67d482778ff6406413b429f80ee08dc1c181a7058e38bc1a784b11a1e44bc6f7829f1b0200ec03787cb0fd621740dc8dbd022e15da7a3c569220121de235913e90bb0b1c687803b00de1f24821834f225e37bc13b8d0f007601bc3e587eb07aa062441c81131b7a15de1008f46853f069c1c1834f1c5e0b1c2588d0f225e37bc0328077046e022407f8577018608ac77e8e451e0221740dc8dbd007a457c3e487cb208621dc14f82a70d363bd42b285dd227e00cc23b847503220fb41f2876a853f38bc08b8083069e0a7c38c87311df6156c82a429f80be0a7c34d87bd1dea11742b291049f5b0f5c1ef88190fd6017c13883c705320a8c3de813d0cca121434d85971e9f11a4434485d846e343c839885d21fa1f2c6de81fb0fd6045c01e8f4782720f1c7444e4586e63eb242bc5651e8d1f96041805f0072014c02a806f1b7a3a2477987cb022e09c41e387eb10321ef409e8485053115de07f8089069e0b1c8978def00ca08dc041805f0fca06e46de811722be1f243ff889b0a8246340728efb06e63c042aa85531dfa3bd432d85dd230a15da3f2c0ff01120d3c163912f1bde019411b808300be1114839885d21fa1f243e58dbd03f61ffc44d87eb022e00f40eb81d50a8204e409d85950c4e10e407283c106e6108478088570aaa4652258c1a71c5e04143f28d811e9e39142584f4f8072013c6de8e89022e080419c87d7878e025409c87ed0fad12c60d387e51b020e0c7178083069e44540de8def02320f7425847e5820a01dc1c181a7058e38bc1a7804d0e1e1f94722c22706591f9611b87e51b7a045c0268277020a209c7df816f06591c3e026810507ba0cb680e8dee834f0e0c13a81a7065603b404282c71f8d069e1c18077034e35a4163870f0326391419681b103b23372722c193046e03fc42e8da70356193c66e470f8706069c163870f01ee414c71049c78376411220cc83107ba1062387c1a71ad238741c182c700ee1c3c66e917d1c411c3e4e380ff046e01343f28da70e1e0b1c02680ff04ea0d3c08a83dd045e3f747228823104e41e47df82ff060a05cc19284170b9202bc327825f1fed3d262ad8654938f08dc163834f138e1f9442e8cdd037203cc8968dd69e8f177426149c7858e369c8258e208e1f40746eb41a7870646240d382c704ea03dc8b241a7a3120e0c03b89c7234606c4164821f01ee09d404281a71f8e0c94387810309d20b248be8ea68e1f014c16480f7069e017c05780b303f640e4126900b0a82204c40b804121261f1483b8385095a1cac2b8870f1e8e14d48808f489e8f3d1c3288f4ea34b159489f41a7859245f40d38db0a34703dc163905319e5440e08d818902c20f541de90a7a2da3f724e3c0fd009a429c8c48383138e468c16380fd0c9e440c0dd83271bc5468e1c182c722620e0a8d0d059233f0f747d449c781fa0e0c16389c6a15f0cc4857519d87aa11421c1ce2907063aca8cdc10306aa09d402f803900823c2c29a80b3064a0bfc464907921863e5c2568f10a3331d2483a51978ab2161a83ac0ff20e9465644a860ca30b4614134518da31a15140348ef4a19f0c948675193806a128a196c32d1c3942de2e7824f216e05c27e5c34f0d2a1cbc7e582a2a323174c0bb518f81ca0dcc78c518d8a8e46341228efca31b15042a480e506e63c023aec8590eb944061b98726938f46241c18275049201348808325138d440e07b9102a20303dc880518b8f8a0e128c4c383058e0cb28c0c325016545a613a9180a20b177489f432da20a0cb48b48382a30f0864132516981e645a2196d105036e0cb28c2c5ff03f6075a196c32d220a45f472851838f924606821909722ff0a84182915b87aa326620b845a900b07544028304938f0854057432da20a0e0c03b81b7065916e62b38650865b271c8be827500be0d3404291311bc606e48ad8db1064a0ca4196811722be00f43e487cb0f72410c3f582a120ee1e141eb866b0b7201542718ea08b73326407f85b9015d271e8be823700d609d41a682e9138e21746d8915f0f92410c15083d50fbe1bb28bec0f3069a0c9c866515b81e609d41a690cd05fe36c4418908f22bd44161c18275010a)))) (q (q (ReplayFast.packedGroup 6 0x6e46f48f110f921fcc84a8fa89e2301bc15e82df09d20e747888edc9e3301dc6818eb31d8a0d5c09e8d7b01d23c6468b4f1790c23c5a78cce291d6601dc681813d1af603a401d8f19060601ba78cc1ff1ca608046db8ec50f92216c78bcfdf07aa20e4893413d80ee340c09e830385aa39f209ec04700ee340c7148eb3027a394c1818f17007e39f278bc21f20151216120910a860703c408081fb03fa36dc73e805304e600fc057806f064a1f2486687f3212e0d5c1ac83031d8a3b7c20b910b048237a48248374827b011c03b8eb31c5204f42428ec51db708dc766c3651be1121676d82111b6e045c86c8fa4827b011c080808900ee340c7598e2903f639f476d8ec506ca08dc09e80f51db2235c26b8ed0827b08dc132803f04e6016c037813d1b6e06e484e8de8827b1f2c40c87eb0f92020c08b83c70f720a5414c813d064a12147664edb9a0639f401f8357083a4494418908f00de03d476c865f1db61d3c46e4edb82020bbc78480e123313b3605780551d9937c622b87d788b20ec421a4077808e3acc03b8edb1af638a43eb8df11ca53ba61ab841d13a51f5e6bd82bd020e3acc41b8db7022e08047748ec506ca0e743eb8e7c9e2b15dc0ea47d785ae1f5c76e80ef1e231d3476c4ee9a1b21f7276dc077057a011c5a4c107009a01ea0ccc6ed169101de7148eb30332394c03b8d7b1be339f407581ff043e011419880eda1da025203bc0471c523acc0cc8e5301da3b1410f806301120e0c73e827300ee02f405f80f91db20bdc76d8df11dd206ec6f481190b9e05c43f9880f04a13c2e3a7839a9dd339f46db8e918092396685983f89be307ec0fe909f1b6e0c940dd8e911bd10bde1b28245221101de73e8089043e041c0318e5900ee0d6476f82f71b6e06ec6f48119216e3ba217bc273022e01241e381390fd21fc43ff881f10520bdc14a40779cb202241b2821f020e018c7858db7037637a408c8df1216e150403b4f0b84e6087c08b81390fda455272cc08906ca087c0838063010607ec0fe909f1b6e0c9473e81bb04e637a408c8e59018a0d6476f8e911dd33b6c75dc2451c893a4608c821f0b9e05c43fa87fd20f2226418181d10c79396602e82ff106241e482c90c302e215042e7807780ee039203cc27305fe01e414b4e3382c605ac08f83cc9be3087c041905081db0d5c20e80ed1af607fc07589d281db10741ab83831be203b46db81bb1bd2449c08c90c49be310741ab81fd224a36dc41981bb10c236fe8938fde93a7087c4004465820e41120ccc0471d6638a40cc84651af6274c0de81bf1bd236dc6df80bd1cfa1c3e021870e9b7f080408c87d71cf9361e38d80e48faf010c19887d69a2f42bc73e49d3846e0d9408382651cfa07ec13980450662274c05e80ef07f20bfc76c8db71062446441b881b1d9a0b9c14b867d1db9274e198804504e602543e990970aee0c0a232c365020e38a41c181bd037e37a46db82270232119405e8e7d046e0d94139804907f20c9484f81fb100a15de20b845688cb018c11b808901ca11941ac8edf0aba159c76c84cf1da1119671481bd1bd2089c02e8063046e022407285410106419c8558451218e105c8924383820e193a0ccceb31c523b140cc8d7b1cfa09cc3ee914e833338a47628eb3033206fc6db80ed81da39f20ccceb31c523b1420e8e7d01da36dc1088faf08660fc489389d281db09cc1ab811700923e9483d83f880ef091476d404781da38cc03b8047036e345a023cebb0aee064c75d819901ce011c72c81a9203e36fa023c1931dd20d54854804683333aec77483552152361c0cc8fc71cb1066675d83550706064c88a407781da38cc7748ebb00ee066468b9129226237c42328e59043e3a441eb8d869d233a4408184e91e293a4604480f1043e0904032808306aa017c7488f11206e226c3e4806f2336134c78a4e91811203c410f808306aa017c2748f152336031c0378f190f92412c44d4c9f82360642232cee9226237c413a808306aa017c64f8e9101ce02fc07a80e91e2a361c04480c71e323c2c788869b119241dc19288231056428c83c88651b7e0c1438c8117007a107c39586ff0f7a20fc233846509da3c5c39d87a520731f1c4344f0b9f2e138c7854e9184ea0d5481c8d87007601bc3e4909705fe0cc474850398482019413a835500be022407f903920a63c5c72288571e321a6c788505381fe0224041822b20a615042aa918ea0a7430c44d90790f920bfc0378325007a428c6df503986aa232483b83252032428c3e88dbf007a01ba7d6d04320ed031e1208065018d06660768ebb0aee03b40cc8e591d763ba413a8e3301060d5402f8077226237c47d680e701d603e46c38f15009a41140dd8dbf022e07f481c8f111d2201241fc8139064a1fa405987b90a6a117c78550399c6639646df81fd022e3ba404185591d22407613a805f009204e43f487b908ba3f127d6cebb1c6644c46f88e59043e020c1aa901d037636fc0fe90391f5a361a81cc24100c60d5402f808901fa40e478887bb0482150407283731e32412e2aa88571e2d40e61aa805f0f7640de2a08553231d407675d8e331cb20d540ec8d871f8f07fc7d6d0af1d2121760c58033227d1f561ea8fdc833303b475d81990aef0b04748419981da3ba475d83551c6644c46f881bd0aee0664023cd8701de) (q (ReplayFast.packedGroup 6 0xd940428e7111fa035c81a81bb04263564489811705ce35dc6cd901d09aa365281ac02b048206241ea9033a06a3f72738d1571c8b013c4e3413d8482018c1b2835504ea021402f808901ca15047228eb3043e04f43f181fb21d53916031824106ca0224072854106aa40cc10f822b1cde391417b85651ce639b4734869b119241dc192882b10ca1c64395872d07320b9c738503380c609041b2808901ca15041aa8275010a017c09e87e103f6424c47e8fdd07aa085408d91670311207640e916b1c1f0b046bb481d900220747078c971d6640b612791a110253ace1608e509c1f0d5413a8199064a0bfc4189059233e325e1608de2903b0224400806306ca0d54042805f103a44c46ed88fd0f76091470780e106ca15542a38e13209245d247ec355010a017c81980e4903b20041b2835504ea021402f81fb033204f419280e1048a0bfc83c90c32262383c2aa85471c2645d43a38f9e9003087c1138dda88d308dc228914b024a10d219ac35504ea021402f87e12156424c863917e832b08dc1b2835504ea089c08c8805082e11441ea91131f520af43fa839520f20c9417f413d80c60214044909f01ca0c942a0909a802f01dc1aa8047002e041c080810b19ba347c6738cb5060610740ff8800802f01dc1aa8275010a017c023813d1c6e337447e8e1d04463acc6b480171bae06541ec824d1026203c40a909311363f742a082cf205a391c72483338e823e7a0cac27503f6080c6d3804f023622f40dd82bd02c238841de83d9008a0cc414a8411109a207200bceb31ad223f470e8223192e0d5413a808500be0f848548da70086080c0ca81150fea1fec7df8017210a1fac83c90190fc643e404b813b05520ccc19a862d0906165c33584b308d22342854c3e11d6635a4027909d9c420d5413a833105fe20c4849907ba0a63f72759c8fd1c3a088c1aa827522aa424c71083d91d6523f61aa88fd03f6419c839cd69215e3882833c04d0422369c1ec90671bae01f415e8e211fba0f1c8b6506787b208446d381fb045a04540b787f50fd604e471048fd86aa09d47748d691c420cc447e4ee986aa09d484f8e21064a23f616082ff07b245ea09ec077027a23f440d8355215e3a5c1aa90af1dd2394240dc09106aa09d40fd81ff22ae339c72e804f083a0c144189059103642fc6ed9159037622f40b082bd1ca20ef40228331052923f61aa82751e2e419c68f841d0fba23f4182506786aa42bc74b835504ea10747d287dd21920c14089883121262a0c8a583d51b623f7415e88369e2f02441aa827503f608046f48d1f202610741828f17106541460dc82649bd342c46e1804f106e06fc15e91311bea08d48814a839b4620dc15e89cfa24e3f7209ec07706aa2a0c09e8303139e347c673841d1001273e4e78d8b1dd235ba4e7c077009a37a44e38303139e39741aa8275228e42cc17f4fad86aa3eb26f4c9cf009a41546fa49cf86aa09d420e8fa521920c1408b88312126273c8288ee91b59273e7748dda827b2a0c03b835504ea04f468f841d1f4a0c1408b88fd90663c5c65f413d950601dc1aa8275027a362c20e8fa521920c1408981171ac620c48a58d59117a424c1ea8de8827b018c541807706aa09d4042805f008e0224026813d11fa084476e8dc31f8e20c417f832520ce37d411a81bd01ca15041e98e970fc20f1c11589cf1e6a15a43765067a2620af41ca413d808e0134541807706aa0d9c09e82111dba3ce46e1811720aa37d403e8fad857a0b9c74b8f3702721a547d687e8a0ab44c4829c2bd00f53f1e08b87ed02723a5a76ec35504ea10747d290c9060a045c4188da321263f1c03e4de9857a3f72541c04700ee0d5413a808500be2a0c76e83031bd2347c65a841d01120c14418907920b2430c85f8541199e019407282431a72151c2aa8d371a7a41263a387269bd30d5413a90491bd141467e388bca09307ec1aa8275213e013419282ff106241648248e5d03fa370c825c9c71b3941260fd909f064a013403d903784ea0d5417f883121263f1e15e8f1987b23f7276eca8303f601dc1aa8275010a017c47e8d1f196a10741148089060a20c483c9059218642fc2a08ccf1db3019488e48fd80ee0d5413a808500be018c76c8d8b083a08a4182883120f2416486190bf0a82358c11a81bd01ca10cc47e4ed986aa09d484f832505fe20c482c90931f5e367485f91271bc63ace1608fdc9b3b467c6fa4a8383f601dc0238367027a367468f8cb5083a0664679838708661bb41608a829b3b0d5413a8d9d1bd3362c8ab841d009e0c144189059217e271c6b14d9d83f63672181c229043e39720ccc1fb213e02bc673805303fa32fa09ec35504ea017c09e80df1e1104f60238367010a06641818d9d1a3e04f469e4d9da13e01341c3807a83333ccc69b841d1f5e0fc489384330331345e6c58197883a08a41ec8196860702146c58d9d027b10741148549213101de0238e2900ee340c09e8d7b1e32345c729821f1bd200ec181900a9a2f011c7148eb300ee340c09e8d7b1e3237a41b280e90076042c68b83591dbe3b643e59085012a0cc473e4d17808e3acc03b813d1af6345c78c4ed980de0af41ce87410e8e3b742758ed89a2f38a46818de901d2345a78ac7ff1e293c4615e87b5073937a61b280e9007607ec0ff82011ca636dc085823704ca) (ReplayFast.packedGroup 6 0x36f416683651c5e020c02f808902021f940578e89064a09c401f90d50f921f2c84787f31032467c14a8def077a09047e884191cae150410f87e106ba3c043ef848507ca10d2181ce2f059a3b6c8718e56849b010400b80771dda0d6c16683d91d1209c486a90250541010600b8077008e0c0c20883651a1e041c71780411b0209341a383948adf467c6f7424d820e0b9c7448eff0ade37bc126804504e2020c02f8117078e080409e87e90fe21fbc3dc881f0fb2117414c80970cf219f428c8ef300a2128a2b7ce89008a09c41738eff0106017c08c83dd233e1fd43fd87bd2032117415082a506ba1a647808ef50967159c7e2404180822d2468740419a1e041c7178041043e089c72b856f1bdd01066878e89009a041c25982410b2e01041b2811702723c543f44597809a07ec7d78e5703fa36f40dd811b02c20624262c3a9079912ce68782e71dfe3a24138808906ca041c0318def02320f748cf87fb20320a84152835d0d323c0477a856701ca091411b8efd1cae42dc04483651a1e041c031856701ca08dc0cc838f22010c0e00b8077060610461608e888607005c77680471a1e38bc03b8e8907b20d6c13882a1104e3efc85f8def109a041c20883c7049b39146de413d822e04e2020c9c71b79005e03b8047002e04f4020824d1ad20b341814447821e435a181c03b06ca0d5413a806f0f92410c84b8fdd060a0f5420b83dd0e9a375a126c2cd00820d94126821d1be10936080808906ca111c1aa808500be410c44d8fdd0a820f7420c8dd680830b34020821f043a0d941aa8275049a0c0c6b7803b230601ba181c4c5049b010476d8101011208ac10f8365100239bc032841905ee159473684d31cd10106166824d0b2e09d41aa8041060a105c1b283030f92410c7ee83d509661d36120845a89670d548b583d70965165e12684c586ca0d5411b91690f9201bc01d891322d50c0e86a806f007635da126cedb059a0d94044810106aa017c04283030f92226c2a0841904ea425c17f83250f9e20543f984b3049a438c6cd424d8202014c05781fb049912ce8978dda8833019412080e486070b3486a810106ca01bc01c808906aa09d4042805f22923944032824101ca23f42a081fb2156433c057413d802e04f40238077060638dc1668d69007601bc3e490431e310c0e71b8303059a1064223c7c921aa388220cc35504ea410c84b8fdd088e0c12181ce3706063874166810106aa09d41ec8fdd1046209c80c9079102a1f4417f824d00de0c940fd8039015d0c0e71b835504ea0b341ec8fdd1046406483c87d105fe01bc192803d2146369a09ec01700ee011c09e81010216043c8a1830306aa09d420e8305059a010209ec01700ee0b3409e43359aee1f746d8424f8486062209ec01700ee0d5413a824f045204f46c5803b00de1f2484b82ff06623a5a09ec22919460c0c115835504ea021402f813d2146370c08b803d00de1f243e59043212e1ee43f58fdd20ee0c143358785083e073409d8597119a23bc7f9433389663ce2127c077002e0ccc1aa8275010a017c20c8041060a107420f8ca31b1600ec03787c90f961f3c821889b210a1fac40a8fdd20ee0f543c283351b8620e472e81ff049d0cd63ff833480830d54042805f106241e48479093218601bc83b8541008200ec2568d930ca23652259c3670e8a0e6a20cc04700ee005c20c833306aa04f42598e5d21c6370c02980af03f60d54042805f049a402c409880f0082424c44d8f2120ee150425686511e5112ce044806506aa09d4042805f046a428c6e18117007a01bc3e4904311361ee483b854108ba12cc0728f2906ce131479c85dd0aaa3cd220cc35504ea021402f841d060a20c483c908f2126430c86a806f20ee150402084ad1d4219447514335822e08043dc81d7012e04ec33584b30b36120c7a7433386aa09d41998df5083a0c14418908f21aa378a199c355225d04f619290cd1d2d005e03b8047002e04f466e83350666375c120836506aa09d420c90951fb90cce19a83328aef0f740b7433585823882199c35504ea0cd410e833308330d942bb8822866b106419a8e1d07ba40ca19ac10700c60d941aa8237066a1504072808920e5106608381fb083235a44e982371c3a080c6d3804f0e99274e0fd84191ad2041c0318365066a1504072801b0e9b0f7484e441986aa09d484f832508320bfa199c3dd1fb904f61b2835504ea021402f813d019a034408381010216043c65a8ce71a6e07fc10f874d059e34ec19990c30aef41e42bb8304866715241998d3c8e9b087c1aa89d3049a105c4099093233a3f7209ec13d0e9a333c489c2411d991d361b2835504ea021402f8227233e44c416787f51f7e0af469d90790fc60bfc19283990e821d3469e85491a6d04f61b28355027a024476d8e71205a42bc48982bd117a3aa410f8e509d530d5485782bd06aa021402f8e511b620b3c0218ea921da025419283990e821d347558ea7049a152481849139ca2087c120806306ca394447e90350376084c48982e71d52139c27084d51d4e3a847cb8ea2a05b090404881fb22ae013c45e81bb057a440a738cedb06aa200473890af1bc640b4728501d803601ea738c09103fe455c6ed804f20a9366e8cf8da2903b07ec1008265037e44d209ecedb103a04f47078edb027a35bc10f824100c6))) (q (ReplayFast.packedGroup 6 0xf647ee8823105641e443282ff064a3c2c071836720ea4664724872b1c8e1a5438c403d802e010407480f5007a366427184d71b263e5c6ca403d802e010407a80f101ce01dc0238089007a014c166804306ca065c73691610482106406388d71ce60f5c7344197846e08441ca9176808700f400b804101e201dc13a80bd00860f9472e404384ea428c19282ff106241648498fdd07aa20e48938d9c807b005c0208077008e010c1668365011203d40788275017202f4073805f1db636b47368117007a458412080c711ae39cc734869b20ee232441183250f7a117c732805521b504e683484a08087010403b82cd002e010407a80b9017a039c03b8043032a045c3f2813900aa20b209cc03d04ea017c74b83c707f20c9405780b303f614d409c8f210fd21fc43dc881f09020a620cac27507ca370a09dc5591f89010e13a83e51e65010600b80bd00ee011c0208cdd008638dc1b2813b1ad203bc0758e431c3a065c0ca8fc31b4d065e15e82cf088e391a09dc0431c6e0d940738e2102760b040cb8e1d01f2390c3a7839d07360b9c1928e4711921a5472481998aba1c9a0cbc237042206fc132413b808638dc0268edb033238846d38049017a3962021c13b008635a40758e1d106e38841989036808704ec1ec804f0176039c83d80431c3a3ba40fd8827102a09420cac70f1c4104ee6d38e2107b20f1c16090a68087419c7744041802e01dc02380410086065c09d8cb501d6107a09dc13b057a20dc0ca413b809e039c76d89c70275106e2ce85be832f010c0cb85970835107e76d8ce68837014c044836501ce44c4667824108320e5467380f91a6e031c46b8d3d1a5a0f5e34d88c9064a02cc2bd839a872b0904199c21120a1065e02980e70332271c0cb419981ce414a0cbc0e7017a065c1b2827522c203e48ba91310e9e0e6c19282ff119220c40cc90930fa906661b2874f073a0b9c70891790d2a03843938e12832f08440cb404386ca09d405d80bd0332010c65f9013196a045c075880519ce105c181c23708ad010e05d80bd0086455c3ec819504f203ac6bb813d0fd6204412842799ade1c3c72841959d6603ac707413ba2d603ac8b040438086026e10c8fae80870d9413a80b9017a039c02f8279057a0e5419282ff1062431c3f690590fb6366c08b830301de0804021819502761efc04d8e0d0906401c6ff4303a33e358a13cc237017a039c8b5881d032a368c3878de283330d9413a80bf017602f407380890332324465f81171db60f5c673880501f2107c20d8d370b2e44c466780650482031c17b88d71a7a34e4696869b20ee2324411882b207e21cc43281d70e32181431a86090dfe1e9425c84671f010666073804d20a6039c05e8edb01120d9413a8199048209e407c8333018e235c843832505fe23244188833212641347ee83d508a2105c4148302866702f46e68e911d4d0c0e6e7869b1b9109e66d68e911ca106660268275017202f4073805f22c203e48ba9149033201ec17391311b46384409e811700921fa482187b920ee117434c8e02833344c4181419786ca08dc02682751f5e09a484f832505fe20c484980791e223f7483b83d522f101e6173807a8083005c03b804100f2065c4008199196a03ac6734197808201dc13a8017017a065c02980e70332414c89889c71be9066613a80bd01ce107418288311066424c4308f19057a22f46df407983320104023807704ea005c05e827900f2065e0cb8d1e80f302f40df8837057a0b9c1998d8b1d2e3cdc0778045066201e4799867d22323c82199c837057a04bc13a841d21920c14418909315063f741ea883884f304bc1088de904f10666020812f00ee09d400b80bd01ce0ccc40d8d1700ee005c05e80410332093667982c10909066613a80bd01ce04bc1998199064a0bfc418905900a6412c13a82ff1062424c0978333103607ec12690371179093612689ce866707ec78b8de9196a09e613c856f0909010603b8275002e02e405e80e700821d34199881320d6370c72e811701f23ccc74b82c1009a09d402f804907f204e419287e901661ee429a845d1e423e3422f8f2890271f6408b8fa51003362c0758e5c8fb336b40758d58866701dc13a8047002e039c05e80410e9a0ccc3f787cb022e3e943ec47ef8fca370c6c5870f1d2d1f9613a83e4866709d40268edd1b86045c7e3883105fe0c943ec91311bea01f47d683328fb30b0474b474d9a3e41b465f404180821d343e581fd1d651f2e1608db08e9b01040fd82751e2e09342b78d8b066b0b0419a456f857a15bc2cbc2c119e515be026807c849b09d413c824d04ea427c19282ff106241646ce90bf192d09366c5824d1ac509e613a8d1f199e093620e90bf215a0c12020c04104ea0f9413c4041890a07ec78b80411f5e0932242c2751a3e0f9620e83d922f60c12126d149049a45ac024909f064a0fe21ebccbf03fa339a181cddb03fa368a13ccdc303fa3972126cd1f199e0f8488940419bd232fa00bc017008e01dc020824d060636f471782cd04f2360401d806f0f921fcc8cf8def090a1f2c8428095064a0f9472b821f07ad0f961208365021606e41cd87b504d509e624283031b7a38bc1f282111cae09e410f9090890b0c0c6de82cd1c5e07ec1f28d81007607fc0378e570f92042c11b82650fe606e42b743e58606) (q (ReplayFast.packedGroup 6 0x1a6c25c4da79cb607fc71a4da39066145a6cec35b04621f826cdc15307a536660d181749b271df43d54d8b821608dc0724d7b821635de11c80e49adf159c2614d698df6244a2edc5a70bb611dc3b54d638b4a193a69dc6670d0534e628e851b1aa934de0d18d44912322443074ce7821a03fc6ad43959c12382c34a8de6812f0d3c1a98dba808b011467340098a9e1b5c1ac80ef0a3a025c3e9909710ce13d427b8009002a0e540e98304812b430404a4d2d811a0dac0724115822a04646a34d1f80ba415a68bc0d1019e1c92681c34d06fa418417e4cf3869a09cc19382fe99cf147419c809920c60e0266ec0e301a20ad4667c01f00f532fe11d81230321328e2b284c2904b157c4124c9d8442416c0ba4c9788563dfa648c6db11eb111417a842e8853225447a8893116a1c2c36c87530f510e7e22b84291be10e5e1cf80cf072d2d2617d870b1de12a0e056821a93a715a47cf49cf809e01ea4e3c7b3161d244e332868091fb1a7c464c8a7113921a681c873690bf053c1e748338b4a187a0b5c11d03e105960b5801d02c920c638587aa905b0dac22c48298b3e16fa412c4731f89207633f881b914222ca253c0ad0691127e24f8021094d1cee46887c70e75204e08180b290230154299846d094120163b3868e9003167c2e047ff8a0a01b23f8c3ab08691b7637986dc8fdf167c2e247ed8f1a17b23f4c3a90f711f963c683f48fbb16742e147db91a222d436f47d98b3a17023eac4970b8d1f2e0f387bf8a0a188a3dec4970d1d1ee63c6818307e91e9618884348dbb1c2c36e475d8cda1ba23a6c5050c391c3e40588de8cfb11fc2df466b8f1a060c2f3464f83ce187a308c671006d18261b584568b37056c2e245978ce219bc01b456f915e234a25fc59f0c3912c61c490f087cb189c1f2426184c20964072448582ba0f42241c3110dd51206336868a88d3234c1d288510849119e188842e88bb0c4420fc3ab085d10460ae83d287f3199c36f43e58b2a18421ebc05f10e221b480c87e1001a0a8a1cac0870a9e226a1c1c8ad10d10cd602a80b08587144c8458516853308e4086910684f301742e988e31f8205da128c3510895075e1a881d5a156218c22541ad809a02c20d4c649032f169430e413d8476048c0f8411787b605ba03cc10700a201e2036c5a50c7e1872023c1f103ea04ac30e403d864e09cc8444017808e005c01e806c8137038c2c4406d897e064c083806d1cae06a480f8dbc80db06bc0d640438106017c1ad8229203500f600b804300da00f203bc23504d500f604d8043007a005c03b81d50086039c00b8193203d01de1aa819701ce064c03f9045057a01343ec807701d609e204dc09b022e3f0c66e4117813600f40238edb04a1026e00b8117007a005c02381d712260d5404d813d0fde06bc3e5413d86aa064c7ca82bd02790a5611b826a84ef159c23e42519f86026a126c5cf02ed075e0d781a51b4502fe33a88248087005c0db8017008602fc0eac1b519cd069e1f08fde832f339c0d48cbe817f011c083803d002e064c80f80bf1c3a06a46d340bf820e0d5489c915700ee42bc6d881a91ca101de6ac81a91add010e01e80170326011c085804300ee3f0c66e80bf22b906561b2839a817f0d5413a8085043a08dc11a82391a3e333c69c841d02320f84814885e80ef01dc0d78cbe80ef045c0c9810b00ee193c10c40778216099411b864f017d010e023803d04ea017c03b8fc319ba34dc0218ecd01370d541264077808e00f413a805f002e064c03b809b19ba06540fd8edb0e990656021810b04c9026e00b809b022f06bc6d3409b808e005c01e81170432011c04d8016827b06bc0ca41178326042c04d80bf046e099205fc3550fde1f2c05f8d8b034e3a5a05fc2750669026e08591388087087411b82391a3e010c69c4077835e3732024c47708ea1daa01ec017007a06dc68140438a8e010201ec047002e064c083901f007901060428357083a426201ec0171b6e00f40d48e52807b011c00b81931cfa36dc7148273020e00f46bd87dd1d8a08dc8c3403d83260e0a00bc04700ee005c07380bd017600f471780411a1e03c407a80e91cae3bec6c08049059a08447848e89046e08d41388eed008637ba024ce2f1d1236f4161804906ca08dc04d865f03f609a2024c2c304e236f477683c707b245b4150404387c242fc81582a0808300f47178017017202ec05e80770082395c02180eb1b02039c0268411017a41140dd8def07ba12c2021ce571c5e327402f8dbd022e07f47448271009204f41e387e90fe21ffc82187b9103e20a40eb859b058209c415082a30cd60a541d3843b07b20f7c3ae842080833f0c03b8017007a01046c084111c5e02ec05e80471b7a08040218365046e3a2404dc11704e204f43f487ff208607548ad82a0808700f47178041002e02f403b8043013637ba021ceed07c209dc85f40419f86011c03b8017007a104471780bd1b7a010c1b28e8904e201241e3804103f604f43f487f32086467c1508def07aa11a2020c2711f5e427c6f783250082467a021ceed07b236f402181fb1d1209c409e82a120861fa2021cfaf213e37bc7448325217e09c402483c700830a5440f87fa807b005c05f80bd01ce01dc023804101e203d4074803d1c3a390c6b482cd0112010c1b2823711ae38fa021ce3704ea) (ReplayFast.packedGroup 6 0x3c02748c6f51d210936117824c88531bcc2144d8b86ca362a08bc22d022d34ce07b8d3291d3152c47448e586b22392471c06111c540d611f9034a02708fc8095029820240a2774c2351dd134ee37a8d3a9ca71bcc7294d698d4e35a2856c3710575236608388d88c2f08fc30b493b8e0a24ea854c04d21ed20d61b48834a123424485380b28a27144c288803508f2193c19050a7803e0084851c31d01c6144284ec1e70c4142660f390958c3e1da421a5091819e034418e80350a21422e2b4908986da0392843c291067942160f39050922b0ec41f9428d851a245283dc77f0f5141de72e8838a0eb046c00e80330fb21292839c3dd20b541b637d867ea0d71da41fb5067875610c2831c18f193e0722830c56306da1b94391505b84e20b041504edd84ea3b7282bcb7b087a28fa65cc43d148132062478d3a93ef27dc64086fd0df6304a640c9f719061c0460f49f78de61bdc37a8c14937f11042218aa4835f27dc31589be835706ac0d281af19712386087810b0cc122fe35d86b10d823202437c86f0f1a328a437c56500923f1204ac09511c11f0e083839c8bab025445f8d3e812b135c437403b8076025222ac5d508a9185e09586168233067408c81ff01d61f0a82ac27106b60a820d6c0fd035941462cf861ea09708fc0b54fff8c563ffa22dc43508b53e1e13d8f86a0930d6c1ec9046812b03a404a806ea073041403f4333846a03fc1995037836203c403747c384421f0c08b50358ac218643294f298ce6140c3744721804211b477983a91e511c7e38f80e30e4140ce188834291fb19946b4870d11f940c63af876505c609fc816c363056940a619f902580aa02ba80fc0512089406e380867e9e671a6c7994e1b84e2386a809c61903e5403611080f71a3d16be2d7876aa01708bc2e981709fa31a243b285c49f8f338c67484c719c933462638cd09f830f844674821833620827b4c70d0d393d6e13a90149eb30d5483b4dbf8f1a36fa009c0130971386e15f8fa49c0f424486a486f89d213b47aa486d90de21b47df87e1001605c26d0c6670dea1a026b6c7650ebe17a26b3c6650cfd34c601d900c99af18740f942038406386c1008d6c8407080c0fe8d66997b1ddc3d44cbb8a0a1ba2658c0ad0a7d32be6578cbd195a07fc65d4caf995e32c41008cd6995f080c0fe8cae92b30a4438186848197032c03480651b4217ac7e3895909d234c24acc959099e381a7a9c7891dc701a4032859d0bd134c6034806500c6334c2e88d308197036c06c806900ce01940318da10bd6032c6698d071a620f742e88fc112b1032e6d087b100d20374065858d09ae3d4a6d0c0dd01b201a403286550ca61e242d285e89987069466141ab836206ac0d08da09dc30aa481581769dab3d647708ed50d263b8a7accf691eb21a547ad4f698d321a6c7b44e0780d2019c0328e0707ba3b527e3c0db01b2019c0328fc187e21e2c1fb83b108ad3ebe40283cc9f5b007c1594251844609427d2c34f20293e560d0912c9e9f1d943b482849e6b09c4799c35d05453ca62df81669e2f0084014802f006a170e7b885c29e2b3eec7e24f1181a2033c3944f0b8a663c26236850e8f77088c3dd46178c2e4012780c60b03b53bfe113811902ed3bf602e822f21553bce2d3847b0ed53bb606580c908da015c01b4ee98372062a76ec35505513b6e02b84a29d9b13f40d44ec7893a1a3a762c5630dc211ec2884eb391a222d436c4893916a224a755c065031600ac0724ea980ce0ad401680e49d4f1c142934ea38b3a3a863c6876a9cf71c0473d4e978b42128a748c48b1d1b199c33f4e8983061e3473ec5a50c3a20942f64e7b89121afc33f4e73846e34b2734c4431cd139c610b821500a602ca737c5050a7939a638280931ccb2344440852c9cbb1e342f14e5989fe14ea40ec6fb0e16199c40e86d89caf0ebc0a583d09ca71c2433486d89ca302b41a24e4780aa02da4dac3770e6d24ae45088c48d6726d4359892a9c8b022404683469c7f0f6c73d4e37811e022429d47858f0a19a47c04e358ae61cd2717c6650ede3e02714c08f01161882710cdf707ba3b1a70ecf770f55384e2248b4892971c144a54e118c6641fa707c15707a5383625185c4927b1d9c1e6493b811e023438086f71276458c49e484991462122705c7a3101a081a6c1c331064e360a6b9cd7306563a32704c08f011215f429d49938cce1a024a5c08f011a1be43818992923713cc36c49158d7a1a02484c4f30c1923ee047808b1c1123e647c891511f604dc4844915826604c44a548f991f2245409a891a9c13167c3114e0391a21f1c39a4855916a2152463c8c711a137fe46888a30cfd37d622489569bdf15bc36d48eb91d61eaa6dec43b1b792656047808d0de61bf437d8993932a458c4c949698bf225a24bdc0d301aa116c4bd4de38b1a14ea4bdc02b01a606446f489731bc6256c4ab891903a2035c06a808f011a022c4bd87b50e4e261422486ed1c7a1c2c4c14de9811e022c85a4de78112022c12f82169bc702240458ddb107208626edc0890116085a6ebc089011608626b5c20303fa35aa6e7c7c711a137261b4827b0569370e02a80b29b7f060c2ce85bf0bce17a42b286509b7b1be417d88d310a210826ddc28105061daa6dbc3b71b631dac141843490d7152c23184b910d613e26d6c54f08c6))))) (q (q (q (ReplayFast.packedGroup 6 0x234288ac6690e224452308c6910d16126c30851d7a23a13f40f390990c3e1d943b484310d1e0dac299849b063a085c8c180271ce547563d88bdea3a717c455851d1887e286a8e7c1010ea1460e0518217230608628e6c291091634ea8e5c1cb088a10da858c39307160392640cf87122914ae24786f70ee2237c46590b11106228429583311901471646888b52145440e37a91c4a14f1a9434850a38cd21c4436c451388862a8a283d0a3214e42447c3808f0a26079c6b1821701c603842838fbb0c3e08647f282810ec23ba488151c9a3921c0c3808ac8a3932b9c3828c12a38f0a4464051c58df21bdc5634f7b9ef60cf2851c0310066428a8e1c09311be220c29551c189421a3a8ded1bd14ae18c45fa51bd8c5a18bc52851bba37646f28dfca5b0c622ffa8decba50c6228fa8ddc62d0c5e28f28dccbc3231b463458451b790920f2a8dac7b514892eb637b86f5175946ce8d691b188162a32548ca91162946be08180b0a35b0e3c1a15147880a29e288fc2f3035a0d22542c40b150944762d681ef0c3d442e2ab8510a18311cc2af8510a16f0d0c3a586908faf07cc3eb50778762113c2174fe3885e08f40f94f958cce1bd4759cfb50d012d0e33386f51d652ce629785570b7e16842cf8516945341dc2f5459b8aae1632234c40d13c90a0e0f1821880530c340478283005228a47b890e7061a0a0c2cd8468922f18d43064469861a023c141802914523dc448b846894971dfc31a90808b37023c0148a291ee216fc2e0859b08da145c01b80d101c20514132446988d20c340478283005228a47b885bf08da145c01b80e10f6e0ee41848fe3228d28a601084990156289628b85570a7d245e186828305ea245c5128bda944f051488d4a2580523f4c04784f10b7e170423f852f08da145c01b80d1028a41145eb86f507f222cc4508e8d0d4a025248bc021093202ac28b857b0a7d2386070845888d30c341418029011e11a47b8828300520c3423486dd811e16fc2e0846d223d166e2df852f0cc115be5258b1488d3007401081f301c2145a141c08f0b3e140427e861f122e449c14180ad03ca0784212910b060e36ec88e834901ca3f14083810f11c21edc3cb8094884b12642cd42838506167c30f8917216e16fc24b8f950b3e187c0e582f509e21dcc2b78468850742dc2cf861f122e072c28082f509e2271c14190e7167243242124283a1820bd404784f10f3e289c5a18a290506442c08e85c508fe125c51286dd0d7219f645988a11d190a0e5148a270f3e0bd414187bd144a1b7435c88b3114219f474650c98eda1dbc59e50b78b3e187c48b813d0a021ed43d890c8922f13f428082f5011e13c40f3842b216e167c48b806700ca0fc48d5c945235326242008952922f1ecc48b90e7892e16fa85bc1ef061a42dc01b80a50932439c29f51a788722dfa5c3c439170d468e11e8456a34310e45c446dd96721b728cec0330042059a8cdc7910f6d46663d88b18a32b00c4802518f881a277a8c6c401169d278e20689e296a710045a949eb8f662ee206ec40d13d500a601480dca3131ecc5f84b3b8b4e00da36fc7b517710fe637a83f88dbb1b7c33386dd1675461e45788c0a30b095c072518384ba059a06ec0dd0a2d436e2c6810d042d28e67ca90da944f28e451351818f12178a8bfc2c10d3d45f623d917b88da1a3a8b5d16b163145268a48b16a2f31a9423f8690a2ef1d943af85e2a2eb08ec09181f2a2e716ec23f868ea2db04342c6516b8882293a8b4c6b90e6d459e24585ba9de73bcc28b5165839610c28b0c6650d4e1bec6ff515f8d921a428aec1cb088a22ec1d08430a2b722c48acc8c30e69455e3be870d0f51450e8a18c46a2ab043c1ce5153889e0fd28a7c6fb0e7545262208a4ca28f1dac218878b08b1450e3868c40a2732a4c1fe8b5ca26b1c2c3888c7298871c2c3888c42a26300dc1dc85d58b521daa04ac0950ba944be2d481850fd944b63a7853ea2531d243445063a0c6071a893c02701b60c8a892c0df04d5447601384b106914456257869ca22717bc5e7510b8646036c01b4887910e3ddc64e510387ee116287ec8b511e61eaa87cc7b5161d43de24d868e88d31dcc2348beea1e31db43b88b26993b1c346c949ad846603924d3c49b0a7d25362208a44922f26b44a689a7122e1dcc8584b0380ba327251cc439088228e2514ca29087a2c0a876c81b0d0143ae3798c8695232fc42058a908adf42c42b78be49497110452550e7821e0d222b7c6f30add438e19183610691436e57e843d144543661b68750a1af2c242208a3e9d231aec7484917928a110448b50cf97ce43362008b56a193179446d50c584f60da4191446997c611a45c250c1803e007419180df03e111a637d8468884b234446988b510a2109458a50b7861207b407250b18dea42c2859c43908d142c633387da9f2b10e42208a369c171dc422081371c152c062008b5a95ff323c37d8c84884b1b7c3ad8667084a2bfa512caff087a2892513cb01087a289a5a1ca2b087a2c122b7c56f0db92ce65a18b390de62cea5a1c6fb0dea2d0a410c0f1104139a63188e6881db03ac07640418452010247ec6a711f93da63be8f689b070b347ca4d739b0635ca857c0fb22e5367602f8d9c84f308bc13c4fcb85963f2a146c6fb0519320637a8c809fff10f47ff4f018456) (ReplayFast.packedGroup 6 0x4a7e00f80350941175e2eb876aa53b0144176529b97ea18a461552998c0a2ee294bd2970dee1be4562529798161c1457050a78ce219bc853529589261a3a949d22516314a462fd8a0ca28f451c57c49a78152269a947c0210152126c512528d876e10ba945c68b25131d9c33891b2a49f189c6324023886210cc01183b7249d4a1e32885eaa497059c92552858ebe1a2a941c5f916c94a0693e927f96be0ff454a527d8816100453e527b8816271293cc7b70c0a1b7a93bc0d324b1475e8eb909ca4eb102c54352738ac219526f1c089011e032406b8de2a4e3130404a40238116008c91b526f9fb610ba936c027050a0c4c0725267a4da17e4933524fa49e429a936cc250bea30da935c08b01a6035422c9236a4d3022c01691b2a4cf17bc62952638b1a14da302d2510c0a2c3a92dc6690e121b6a928c3ab0909493e06d831ca4973e6c2189245846e0852920d2410b8948de2188433011a3f6a8fbc08b011a10ca8f7c0c901a609ac6ed50a79fb600dc0f191b2a0f717f42fa8a009fb70edc1dc80369f6319c41424f7da16e3df45af4f9b842a086407f826a9efb0ffc4f74a25944a14f27b1c36106391816302859f03ce188c84285610b7e125c65ec46d0a211a5e3858cbc8c0b18147be8f9b0c9a3fa434b8c650bfa281234bcbdb249e18147b191ef15923df47cd847f24c61a5a7cdc49d092a19342ce86331f62032c2e081491d4e00dc7dd80d30ca53a9e1db86710ed51a5e3b9922f18f6303c57284f3087e15cc34b8ea69efb181420d864c9ec7125c7ed925b1f352b2656486f70df21bcc5654f5f8cd21c446488d9295ab491437c86f315ed263e4c786f70df22b324c7caf50e0a308249bc7770e1a1abc2c7460597a62f6c8f7924f24c6181424b8585131e10fc49b8ae312722b945628f7d09e615cc56a86351ebd263e302849717b6498c8f792650ee62f74385907b11a2234c45a8f77111e393c607898f13223df47b1507b892e1f6a7bec49d092a16748c087d90292245c3c48037076e1daa48bc6711e2918165ed91ef249e181448b87a1087e2b8c562841b09e6494248bd2650ee6245c38587db11a2234c45a8f77111e393c20d8f63980218d483d4e4f8e1613cc7be924b0db20bd422287590866072c7bc4e498f161e6248bcc0d09e618a420d88d318a2223c48b46058ee648cc7ed853d0206181c2b6926523ee1c2c91b860511a21f1c85387348c0f15742c646058c0e3d8c3028e488c0f180c3038e4ea3ef106c628871f226a31cc31a91f723d623bc45c8607246e393a932c6f30df22b8a931d1ef2335497638686af0e6947be5e9924f24ba2f6c55991ef09e62eaa930cbdf08022d528f7c6f9087e1dcc8f7525f8ace44fa8f7c7db23dd497624b925b9fb61d24348524f811e493c2b090350ca6496606f82451fc9493e1de924ea4af125c92ad2410b7d494e3528736a0ef0bd483b524f97b600a4927525195aa166431a84290c19493e9278ab2922f166448b524f8df242147e984f10f6e46049274c8187623202927cbd3178e18d48fb8bd8a49b125c91c524b8e161b643a987aaa4931b243cc5247a132475c2835245991e1bfc57a4c1f85223eda579c4af1ed12b265648c1f0e0a2bca921c46d0a292b2637e86ff159146062ce9180a4831d94347523f8d821afc6414ae7a47e1bfc37d8ae6a47f320c3818af2a47b014c05740298f6a00a45ed523b887e2ae291cc1510b8d48de10785c6a46b0e2c17440298f6200a2919c43f1565482e21f8291241548c603d81c680531ed4014522f98ca18a4607522d908e48ae3ad83caa45310fc5104c81990210ba913c2911579489621f8abc805300a45ef521f88b23f92909c053020202ba904c63518a529b6632862b14d943e658e8629165900a601490f8a36b02a424c853ea36710d4218836b063942de200840d13a91f6e5d5862917a500a636f8029236a1ed420689e51fd2236a23dc1511fa100a63da80292412199c37a84410eda13c48f687db05ea46cc23d5077888a10ca23dd1ed0eda484c5594029a4121b7c014851508da11e42df402983f61b7c23d87b523da00a485b921f081a43344f390770b4605142e2522389ce138426a8f42a44318d4626521f8a660d1a90ec767085d42de24b90b6a3db18ac5e9447b8dbe07ec3da8bd7092e11ec8be853f0a2e038c06880e123da02bc00e87d6a417232c341c84711420f2c9058682a43722cc455869ca423167c90852198d8e1a4290bc6710d15482690487b50dbe43e42cf8401081a2d544f2866b11b5485620689e6a4271afc8f052118b7e2004907c46d1db548362038af8a41711fc09785c4a4131ed45ef520787624816226842ea40729b43188c0ea4032eac3188a44a3ff301c3188a64a3fb1c4485190171b2547ee1d8878b0ed547b68fa831c9ca30c247285129985618ac52b46dfa3da1b7a23dc5571f12145c23d9128a3f30e3c1a451f7a146405c8f545138a26288a8e8c44123a147ce31791f2a3eb19c43474c618c4e31828f6c7b123d947ce3138a5ea3e323bc8f551ed8f6a47b28f7c8d1116a428c5ec51ed8bf22f7a8f5c7110efa1ea28f0c43f23c147a60568346a3cf189c5e951e58c4e18b460151e3806a0c728f0c2911f2941de1d8843520ee07ca3ebc1f30fae10ca8efc5d31ab947764508912a3b7113c69651d98c5a)) (q (ReplayFast.packedGroup 6 0x1c2c3c08de91f0222cc47886d90c064aa241dc3ab07721da40f3862310764a225a2d2930ede2f548db8627241a3e023c3c76f16622c9c5a28b2b15f646dc31386670f0d358e31f8d62a2b3227c8ac4ef38cc21914779853aa467077c93b5139a272234a90ac627112948363bf878116cd482e3d98022a3e31aac5f551cd81a2195a8e3d2690046079c8d98fe1004e039427e8641213946de2ca85991851460e3538709065145962bf857901c9225631a8894a1db22e48f850cda42a2c4270ed0cd1621008e8768e1d0762008c93050ed9c3a0eac5875087852210fc8db8d3a9fe31dbc9054e1da10e43b47f48e1d08d23fc2876cf6d1c3922562cc88df1496225422291650c1d421e70e90038bf22ee27f8c3cd161d3e6e24885c49f2b04bc72745f38e1617ca7a9d20d13993bb67be8b189c9f11fc2e346838ede23bc4788683119938760118bde9bd30e8c3c088ba96a71e34801467d8e061bd457a45f38d720ca2197cb5316190ca6381876f065222e44698f95118622bc39b83271dd10ca619488c3113e22c44c9832f1dd1141e33e8ee881973bb429f40238046032c5eb43379c3a2302065cbdb1f7a141c2f980cb0ede324419b8e4f15b22b14279862916861c2c6f44e4f8fb6106c23f86f50ede234c46887b11eee223c45788a31a760a445968b1d1c9e2cd219bcc910dea1dbc8f288d31eee223c457833715b22b147278de98f622b8a19bc76f19221bd48f288d1114637a47a98337239a2c727a9cb2d238e300a6f4cbf516460a442448d3a8a0f2acc3d88bdd1f7a1ec42f987890196199c37a85071fd2167420d91ef0b8211fc7a9820f226a1e643528e8d113a227c45788c30db21cd4278856d0a75141e5e987b11772189c28348918efe166431a88910f5917ce2f980cb0f621bd45598bd3178e2c3c5ee82910efe18d438587a911de227c95b4c91a4662c3a45bc635180117ce1d584851fe214ae5e38bb90be62792283c76f17ba2c3c35d91e0815302a410d40cb8a0e358c31980cb0b4a079c3c48db107720ec41d586490c9644dc6f4921f019e22dc7cd81890a563d4c87648b79ac619242d281e70f1236c46f4883b218214442f48021254202cc0dc82169077079c28092b31fb514ae13592888a0f141c2cf92b48a0f492c1de81e70dea4ad428387650ed216b464887b124d210c421a91b32566111417a8f87230620ec93684fd213a18cc89a852a9077079c95a8769086a0bd4218844524d2492c1de8c9124661bd412b9259042e188404884f107f222dc41d908723fa2b7a925c1e70dea4ad43b487b1086210d422282f524963fc45948b350efe1c2c87e524b83ce492c95a46838b221a0a876c789218217a280bc3b9236514ae77490170f5d0cde279852a8653199c39b8329066e43b47744f538f12167420d8f5302b64ac46d84ae795ce1bcc37c86f515d14ade35d89929f3708547cd80df046e3f9287ed0fd1dd3199c36d450783ce4ad43b087690b5a46cc21a801f1f0e4a8428392770caa20b406880b307ee3ba410b4db19b6246ca925c7692366007c2d6859f1f7a492a283c1e70a0e188295ac1e70c9e188c93b9272914b3ed4746433d887e0a444ac833d10762292959c14d01520862648c59f19214ac62488fda87cb0f94449c8930db14abe14886ab1225472627985268f0f1e1c7c05103a2064722955c049227d4a663b78f94a52f179c2f485650ca54a2e2b98526a513085410b805302cd49e60688654a4cb13c4729525381c2161a923c40513a948c61bd8736a3af169c3b5402380463ef45875139911e183a853c15907a13c6e3618f1a80470ef40114c9183ce32427bcd2a11e3b015410c482d886a20b42184f0f846e48c2648c7690b5a46cc00f924a8b6f229c4604023804648cc7bc877324f22f6c3d885b725152dae3d88bdc8c0b18b460645b7a52e49e430286a50d9216dc45c88df11a6230c4778895115e2dac923863323d62f625b5d13516d61cdc9558ac51c9e2b625b5cc63181a31cc27990a28b6f181493c86c90e3e44d42db86a5252e479492386330c5a2b146068c09255640248f545b78b0a0e5c5678bf5186a4aac2b98f1c804748cc93c87731ef216dc5ed87b124ca22e447786052532008c8eb8633214e47ac92987a90f022daa011d28f24f23de43b992330b6e2f6c3d89265117223bc94491350d1e124c01184451b262f622dbd2791ef218145ed929923ce475c319928b23ce494c3d8879d214e032c3648de3227216dc9558ab28b6f1ec438f86c9072e1e7464887690b6e188c787850109363f6a955c37b1519494e3d89134a14f4a241d891fb086a10c42d282f5088a44d43d788ef11621b6c33485ef189d3246385928b1922494a7bcc1e703961dcc3029233214e4a5c8f288d3115e2f6c955923317a61dcc46f88950b2a3de45d552ad86c210ba955cc2b17ea13cc8518c30a14f079c93c87b125564a645ed926517ba1c2c95681e7251e022c4bb90a70d154ab6919877311be2254465888b1172230c0e58bd30b2a0f9427886a50d921cd42b685370a7611fc107820d215216ec0e4813513c94aae0f391e72531324646188c111623ddc3d487af0ea63242954c70b0f021ea2953c70b254b22e447787a8a5371584288524783ce491c31046978c661a5a8f2d1e525354a8e048821aa543085410c80ff0165) (q (ReplayFast.packedGroup 6 0x17bc5e84a85950a2c1a300c5f90c014bfe31f8832a5fb13cc8fe52fb82a22002920c15d1bae490490ac49d24293c5e24a8f16a5f3079c10b52f78c46022c01b51958116023421a4ee5986e18b46074e85a32a0c6a6becf110ea135ce6b98ee51afa0ce474252e1811e4b8297ac05707a54bce1228430a16b42d47a48620a5e3053c13552ef8cde4bb62498688a5d7023c30881e5042d27d60f289f49d43169475052e986c20d9c3755253819a494a973c23b03154b9611d812303114b8e11e9004a5c311b401b51c1803e00d48e052df86d60c8a96ec15d0b8a1da41e752db87ee0fcc120818a8e8319b43a04b758f5a3fcc5ba52d98f6a45ea8e6c0cd239943c63b990f098af1dfc62b52d78cda1a3a96ac18316a61f9484ac36f0569307e84a8a79983e27342078a78a4e749cc31152d386e61ca2968c5651f894b3e2f59266a59b19bc34752cb8a0214da925c0df01c63f1483840db9f7600dc2c380db24954b2609d84b30ea14b1e32592c583c2187a961c1df089e095c0bf8246a57b49a43b5529188d63c5293fc46b24d149f6585840b151149d693a8b08a4f70fdc093876aa4ef033c06684568bab1e342ea493d927a1a2a935c6ef0e3a0c6a0a3c68b0ece19bc33883d1028e00da934c3ad075e00da90ac495242949461d992509563019c06d8ab0a1bf015486f47418e821baa928c3b5006d492e3948750a4770dc415a521f841a083c0e4521582ba2e82906cb8908922d7a905d291186d2e8672b83d1075a00da5cfcba10e222e7a5b3cb67161d47860f082570429280e3418a02a3b71e342d483b50ed542de7b890b7006d474e0c1866b0bd6169c7e251c7815a14ea8d8c18307e146360a783d2a31339743c691858ed20fca859c773216545ee8018bde984b097c3304b758efa2dd2502cc250c6a30aa500ca050c6a28028a3cc3518a317bc62850b78292170284acb19152a10244f7508596be2a5420189ee9dc72dec2248b4e9be31e2c6f84eaf823e04843b54e018eee48326fec0d101c209aa6f8c3b507e537a611c8654990309748c24c2784d6084a3a0c66d0e821a2a48fc989123e10144a947418cda1bbc2b183430e82225260fc40d24f52d9e8d88bde968b09d40204a4b8c52292a558c06501b2115c1f849f58b5a187a4c9c647030e17b244acf9f0685180e12c8602865319b418886eb0652079c84a843306e609146f84329890a0ca2301d27f1631121618891e8865319b418886eb0dde158c8bd850e84b349f48a3420b887e307a013c0230f6a0ca412c8027041612142fa8bcc890b082c9058bf084170ca412c802715ce180c24288950bea2ac2013c027076249a401187d90b3a1e3475185bf1b623b8c248820a912b0ec435f877710760a444c9889d1eee22bc44a85f5179d2256385924b106120ee2fa8b0a8c07180c9058bf28c07180c385920b244e1aec38f86cd1d5d180e12c8329090b0ec4242425984b2180c35cc5f9177d180e011918904b30ca412c8ae70c061ae42fc8aae8d7317e43c6889517821ae458482910eee264c44e8c811eee111441846038c060ca45738895004e1dbc01187b325262f5431388d111463a445f9460380461ecc5e1425995ce0ca401383b10ede225412c923b2416180c4fa425986522b9c44a802704b220ec8e98aae907717e45db866716122f045da82910eee1ae438586350d0241f43d4425986522b9c44a802707621dbc12c920b25262f54569921515ad09665738329241620ea013c3b10046079c12c8fe1086a46cc2188579004e476a41dc89507624a4c5e18b4517aa2c64313883a968b0ec401181e704b23f8421a8431131215e48ed49f59892319c90a8c5884b3079c21a91b304b20c4c8e3489587620f32161c2c30a750ca601187b506510b0e16184fb1f650ca6194889524a2008c85b92b51ea5225644a832913bf17e48c6489587560ca442f87878bf217f44ef46838bea17e42fe89f48c0717e42fa8c268c0317d45da432995ce0ca49058abd17e2199c949876f0f0e49ac8428b1905222f545af83a30f021a0c44a8bf32552167430186011fe12256148866707461a0c5e88bf30c6a4aa241dc76f23c2225435d8c5a8f0f2fc433392930ede008c3c38d6317862c645ea85950c4e232c6f48b5e8f0f008c3c3883b0cbe37f23c3cbf10cce4a4c3b7878717862f545a2862707420e8c44a8b668f0f1dbc5958b310f0e2c9c1d092149077008c0f38259105a1da432792bd0cba023c90f80db10750966011927704b21982194d20b157a482c5f883ab24a238049058bc30046358c5ea862710be0ca42fd8a1486531c2c35d83289c030eac905885f140537f601181e7042e1964298909c940737f42fd8a029bfb30a42fb89fe940717bc5014ccb9c02332c2698dfca40b17a412785e29de7199c73d420b8cee077c105820f1b76481477950b7a16e4ad67f4815104be4ad465f8214a5830ab47a752bfa16e3d4a95ec1e70c453bce8b28ef2a5771d842df52b9855a0baa95bc5bd1449421601181e7210a10c48d984351fc248cc32080271a594ad60a881c2a4d71da42df8425092226249358fdaa47748ec58a4c578efa315a959c0cf019a1162913d2271631478e06791e2a56311ac26052a38cce1b62944c6ab191949b61b2845896032c0458a52598f6a008a925c8f51dd146de09792a28c07) (ReplayFast.packedGroup 6 0x1aec86346af8eda1abc463539d891e3a328b4c6fb22d14e6e1b986eaa733158c88051dd8a62040c2ab8588878b0f141e391dd1195408e811867ea72f02941a453958a6a0cd29c9c2bb05d137fe3328dfea72300a430e48a58dea229209aca5b026a28aa9c7c1010435403e07d900ea71b1e04224843d11d54e2e1c68348a71302841a442ff86ee0bfa9c3c5730e75185623c86150a2d4e162cf85c12097188c825861ca5e70c3421a5193803e464a868c053016d3b5e1d683cc922f245c01b4eb98a0a42726bcc23f25e500167698ed71d7200146bc42d3a6aa0b4c8684a278b3e0ec40f78a26a7071674987c78d030617a2026c04d261d4e062ce866aa6ff1f649bec0570b7d4dee22483a7084124262cc8908a6f3060c0e253778e161b6a9bac39305694dce353870d0efa163a2bec57d0a6d4dc6046836d03b94dbe10f8225044638e28c2c76123093d465c1844916b13b7e1b683229d7b15642614e939d260b7416b82cf1cf13a4e74982c105a23af2749ce93058e3a0a768c489203536ae6d58ed10d263b7a6d5c6990d2a3d426d2cd571b5607fc6d2536d9aaa13246ab5355807e4d529b5c25326d3205442144ad80c212b444d5367806205829b2c02f09454d8e7578160a6c336ec18d535f847a10ac023535d8bfe07ca9adc47109454d666dd8f7ea1a343441be5357844637529aac2d300dd4d4e06680e10b114d460938190997b155c65e534f89e218729a4c01d26914d3611f81f0a01f0d4c80790aea69709cc1938d02a69300cc2515347806a00cc1dd9068a1f7088487d816ea02302141a6832720214d161a683849bbf0f646ef4077820a01da9a1c3fd161d3e3e1218f8ea683452c00e807ca67f09ec1b482b2a0bf046c82f8188a5cf048c9734fcf809e3f3a99ec10504d54cee007801520294ce61b390e51f3d40c6818868e8d431aa4350533783b20ba299ac11b03194cce1b882b8a6632d342008b06958317d4560525d8306071a8f9d269006e050c1e7515b8ed21d8c2f350c78ae6122439a892b2035425e47e83d907910e0e1c1869c9ad3111414d83f290f722b447948678ae649723e9c50d0c390f2664e907d1ad10c063fb82ea85ff22d48f94099a2b61b62004c89f111222e434283c90b75001e18b83090045001636b83530a9e1474004832b000e001427a82ff218e21ea004c51d06561b5c1a980fb0a9e002404c87d3212e219c18081d109ed441e0848063048a441a997c08d06d203928c8c22f23214cb633686eaa65324042068944a5d713c43744423874a10e42114deb87b60f646f552a39f6a406a4dac7c71369492e3b3875f07ed47ce77482f5068547462418311243923f63be88fca15f0d4c85751ab815a14f28bbc6f525453ba637a8ee8a25347cc8944513a3a2144a746c6f51d1943263b990c88e4311e4390502f844a40ba422c05d1089075e11181d69c0f03c4703486d80ba21b2610c3d920a9128602b84a0923f0ebc1e741dd821a428206dc0db191e1bf461040db8de61bdc6114019923e1b1c49e891f0032036c05691f881b71ed448f801926421b1c90b80db03ba125c99286890eca17140a48811235600da408c089011e14f20eec0db2356077223dc08b011e188a0eec1dd2432247a0eec1dd123e006499086c7242e124c23d93290eca45dc92589f503ca4b44311881109fa4cb432a823925d54cb60c28d6ca4971d7c3b2847b2496499a8bbd177019e0e2c82282f2a497492c8bb931b830a4c4e2f492d10bcd45de15d931b07260baa613c40d1625245e92885d488f700dc0b3808b011203240698c2683bb006448f86c703ba125c23d41dd81b646ac48f801926421b1c90b89170d121d943b3866f03ba45dc01b8fbb25ef022c04780d3226e38a20eec91f0d8e245c344866f242e4c4c00c9321144a02240ee8036922f247c00c93210d8e485c24993290eca1d9c48b917725c24bda8bbc14113ea0794096862302fa05e427e8654922f4ca400c8493123e4c84996802b01a6035c48b865322ee499a996d3290032124c48f86c70c2207760a0875f0ece1d94933817d252e0774096532b82f60fda994c91f264f1b1c34553238ec21d8c09653218936486206dc91f24e2008a00cc91f0d8e485c00c838f235a1a443458349011a1d9c3af866f0cda015405087b50272036c01290b680331ed400c530f81fa02ca8d5cab12355006648f86c700324c4c01193231562485c9909325261e42da992c66f092a1a22991c019123e1b1c776868b0eca3f9a989c91f24e31b1c24050bba6022f0a00cc91f0d8e00647a94f7da4c22c3a7a9c6910d1619bc2504eed9dda3df47a940198f6a247c36392172432014417982ef06c60aec1c9868b0cda1d9c02b80550042006400d802321764c4c3a79270a643127490c531f8ce24c761568284a6374114177531982fe115a62bc77718ad4c5e2ca85baa62b091422b531383061f9418181c0a17742ec6fe821aa177039485d8218a623167c2d19004a61f375c0a891eea61b1d3c29d5125819e4492985c2332009059e02b8166a4130ed48024c65a4123192984c3b123ad4c1e622871118914c1633891c0a48f00dc0f19236a4830ec45a951d78f1a475a53ec34706920e24191491fa5b229f40ae8ff9123e490253ec7b516cd27169238a7d080e2712923c40f248d4c0e11b882ca603)))) (q (q (ReplayFast.packedGroup 6 0x3552839c5c906ba4f348398d4aa79b209c7df83dd02e94f2e66e8fc4a793018c08380e4a4170f541f4920b1a894f1e16a8d4aa78b02141ab87e0a787135c6ab50f5869e0d546a890f51a9d4f069aa8d4aa77f0fa46a6506f86960d341a78d4f1a9a09ec17282b4a087133c6734ccf999e410606880351f89000e16880029df3154477c8d5c895b133c6ad4003800635342568a7589ae32b2256c4cf1ab60afe2648d55200e0b94009c4d51abd000e0d2834f07ba004c82d8d61104e410c7df87c91dfe05cc0ba8d47000602ec116822f011601bc6a98d5d099e32b41b991071ab501f61bb80971ac2041403184a906e20b946e482b50572353c00f802d0766352c1a0904100fa0c9c6a282d10ba229d42f58ebb0f71025e38384ad012e35147558d51057e064c0098d4d05ca0a9e082898310e1004e1a985531e7a1a6c1ee82a7104e20ac7df8873002605ca755c07910e313246aa42bf820a407c6aa84ad1a960afc6a682e500fd0afe15f845f0d3621c480c8f34812f35842568105037a407c6aa84cf1ab63e2c6a5807f003a0b9c172914b1aa2353404b83d508be41bc82d44ad8b9217446a28105046a06f40c5801d1f1641046ad84ad05ce3542021c5c9277e17446a28235020a06f40c592e7031e3aac00e8d4707aa0d9c1b9836d06e23e2c8208d511aa6353c6a68d5b057a03ec13a8042a77f15a49dcc5cd1ab9477e08280631db203946a2823923bd12b6256936b89a632b21c0c327057e0e027d6cfad00f54bde2658d548c2b0c4401485610c29482e0ce8fa8a2a311844c18d549eb702147ad503b810a021c6a78d590aae34b279ec2bf1a9532f62978cbc9d6b03dc1128eb49e0b156c031810906e63aec0028d5f0e7e1c9a77cc54b0a8a35646ad808f220d219677c8d4f1eb220ac43287190daa1b5c6ac86191fa53be62b2824500c60dac696842b020a185c6a482211a8a177409e8cbf07da371c9b04eb58e5e1a54165834f1d6a0214041800d1a9e351c7e582a308560dac192882b063e219436a87189d6b0d3c02f90152156420c1378275112e0c946a78719192e3dfc36a842723653ac61938d4a895b0d4c39882bd01f60b946a68d4b0d363cd484988410709019612080650312007426784d71ab63e2c65640658106090403284d7195a06f46a484cf0992135410f8d5b1aaa357c08490070ab601e46968d4b057a0b946a88d4f064e35341a780f7229a3d64256883c9d070b046a54e778f4e354a725c4e11aa9389e002872d0e5e356c6a8836511ad388626d8d5a88bf1a6c22f8553097138562ee8deb8f4e35726e6d15104464daa6e3c0a1043536ae2e08fe702d5369690589f98bf217f44fc49dd93ba2c1c2068bb29b3f26cc21d8afc9b032d5c2248b809ae72a9c2248aa899870bcc15c41b7836e330a6b2cb551a1711245bf46a18cca1a825a1cbc3149e04dc58c4aad8bc21daa4e7c1870f1a179a4d9c43f08722aa2292cd391b8d147e2928dcd0a3e356a292c5250a3635624d4c9cf0385268e0108fc49323014c0b4498580ae05a20bcc1790259260e028807a930315547e6497383da419a16fc9731d060b7c676497385aa0b5c68449659bd638824b0c435047a10ba12dc25b0cc1257e3b386e308b5256e329893901c903b60ff80ec92871c0445c41199c963cf470a8e770232367a499c01f006a1292497c15d1bad24b64978943087624b248cc9191265255e0a78dd68f2b266c2f8899e800b1e5400249199232260c4b9896512b60bec0478089011a022c0498d811aca13cc0e8895e9297125c408493f932218a44d1492f887210fc497493b920a10344a44893929624ec556460d89e61bdc449860c9273035c97b4005800a00bc015801b005a3c52022c76f1685001602280048e471bec37989b3274626e2359c7270dd9162e06a80d3011a022c9db8459086500162c580048c1f0e741a2458b85be248a0e7c5990c1d07360e681cf207500166b9804512c226a435987b3203a035c06a93a30e46378c01680d5056a035c064858b130200146d28d0a808b25844ab89a9131a1ec43d993b713564e8c9de808f1bc624e406b80c90b16035406984570e460af4044808d127e26146d5869306be3bdc7738d7f1dea1cb407780451d0d36ae0468ef909a23c1249fd3a30d6224fa002c08d1d62023c6d5808901161a5434980051c4d3ac675a86950d263ac275acef90d323ad24b0c9611319369634c8d3492c303540648089011a1ec44b049bb81aa03241ce4957819203547228da512ad1ace35989ba9b4b0e6c6b9c7b11319080e1018da492af4ee44d4895713192616044808d1ae5255e8fb895b12ae4ef449993a31306035c06a808d0f6226143938e12a77b02240468340a77703540698450935326a44c653b981aa034c22c49a98f621ecc4d589af0d4e26a280ec0c920394ede1d89194a76b023c04686ee92c30d1c1cd47f1811a022c3f8493f927e26dc17d89608277209409d853aa76705140be81c4a7631bdc31888b8a24f0d1c1a4912721e54ebe01985ab269b188c9a6861c867f0cfc1b28435047a039240ec53f0a7611fc278881ca3db47b452253ada7520c3493753ab892216fa9d4c03703de48da9d3c4fd0c8218729d2c66d00660c441dc848322c610d42b181ef0a1d4e8e046808f22c54e861889033273f0d1c08080b0a18f) (q (ReplayFast.packedGroup 6 0x139426c8d5b054f0a9c6aa407d839a09246a581d71aa20b8c6af8cad007e0f5438b87f3051e352481b807d0f9d0a3e11a82331a8a3ea46a341d7839a32b401f83d50e2e0874079806f0f92216c3f9828f03ae354a147c237048208f46a483751a89075e079835105a6112c1928327051d073612483d50e2e010c17281cd1a8a070c0eb428f9a9e105c41a41d79abe08740eb85c902ea1fec42784150d6a27a20ebc0e103ae351c11f8d5d13c20a1e2e984c31aad075e7d487fb109e1fe20e6c2491ff20f540218d4905c2354407b8d4b0e2e0874070824104760f9c1f7818702fe354c6a3821311fe27344f089bd2556240c4f483511aae12dc25a902103ae0a1c14781cc8493092415c8cad110a05fc066807e8573092411a8d490362260412482351a9203c438b806f0f9e205412482351a92087412a424984920ae416c4249808635241248d4485b3351438b821d195a036416c80f10f9a36647df87cf130201ba70ac1a1195929ce021819d1a910b6616c8d49046e354c1198d470e2e09f413d8d4f086e107454047cd995a1c5c06c85cf1aba08fc11c8d471a9203c415c87cd130300fc6a54249849205b406688d5838601fa442c0cd01be3eb238bc8d51a960b5c1688d5f14e6354216ec2dd1aa10b6606f82b481b306c46a482351a6d02e66a2823503623522000c2bd000208dc06c8d4880030af46a9835f0002010c17282e11a92357c6a8819d0e5e03dc1ed8385108241647d48d470f4e0b62000cd53057a32b438b80830002002c05c8d47046635240cd806f0f921fcc08b4717995a06846a987171a9208e46f54717995a354c1af82bd02da09240e08d4b1f9a1c5c4f440d9847a09146a38d5d0106221465680d91302352a442c55505ca0b846af8d5106a61cbc07b918b1df903661a980d911090ae61ea80df057123569e38cac90ef2c0c0428dc91a9d0dd61ba8d4685b308fc6ae40d981c2033406c8cad017a0d641af8d4f1aa639cc120823d048a35246a281151aba066c6a5803f05b201bc3e487f311aa402c2e48d5710ee13946aa44eb89d6356a4c0c237048a35244c08d5c9b1701ec6564d398b9200d492f85d11aad33ce0028cf31a9e0d2c46b8d571a7213646564d3984f63372679c34d06b235446b0810f0aba43ba66ec2e1205929ce1708363221a0ad2398c10b1db11cb63968731110b357c1718d5090bb0b949e5465b85ca13762688d5e89ab0f6c13882c106b60a8441390931f7e1f84005816e86ff0f6c6a240038ba2000a136c7a71ac103ee07d8f8c8087010c6af826d09ce13546ad82a79f2e355a136c043012f392c6af407d909a1fe2021c0971aae010c6a9807d049b3aac6a84097820a025c6a682e5034b4f2c07dc02100f5025e0828d4b053603ec6a9835b012e0af41738d5107b2308441390931f7e21041368d61049a12cc6a78021064e41141be81bd034a4f3a136cd4b012e0af407d8d531842424c42088271f7e0b9c6a883d9053642bc6ad826d034b06946a2426d9a96025c15e80fb1aa63084849884105ce35448578d5b0ab208d40de8e1510b906966a9816d034a08b41f881750b9e2d5432d8d5c812f03ec6a98105130601fc03d8d55032606f40108d45096608b46b084db1ab641cc7ba407d80fa353413682a68087025c6b0837f1a9a010c265c55d09590dfe08284cb00f60b946af837f09aa355a265c05109ba0b942658d5e89bb007c84a44cb9aaa0dfc2658d5686ff018c0828237000a0dbc072855909ce356a17ec4dd1aa903ee07d8042849b159c0828063011a39cc1b68d5301ca3b641ad8239046635146ae83e1022a09343fd9019053f416c6a5426d9a960af461090931082209c7df882320f20b9c6a883d906b6025c6b0826d1a9e02341b6829f01c208cc11a91df27aa351a14fc06326e212b2136c0971ac2352c1938cf306fe1b54395871e808704146a582710536018c11b8e731a9e0d5413682bd05ce35441a0829f064e0a84411882720f23efc17e8417110a355c04b8d6106e63be407280430116006c9dd89351a8e41140c193d4910b018c0828e731a9e352c13682e71aa20d5413882bd053608dc14f82a1104641e46798fc91ac21b5c40cc8251ab109b603181051ce6353c1aa8d4b04e201fc4c1807b037a355400d8021007235146c583dd058235441a082a1064e208c9b68819227e0a5c3ee848b14e503ee07d8d4d05ca337207dc55f0ab2356c2b2854100c6041411b8fc91ac24f341ae8d4b04e20a6c6ac80871aba356c16380fb0e62452c69c829f054220ac442826ca297352c138829b020a407c0de829f1a8a0a8480c8efc9f930dcc2598567005e039214fc3d5020a35341ee8d45229606f414f4ee1883a076a008c22d00ba0f8400687e1211a424c00882a8801b002c0068ee087031cc407d834b06de0dac6a68d4f1e7a352c7ac8fc90701386e70d8d4a9dff0d2c1b183651a9a354c13a83e1055240ac77f53d789d232b29bac221044635141f48d52a68b158c2ab8d611ab61a4c6af82e526d505ce0898033006205b404585c906de019c15a82bb057a0f549eb8d4f27b205cc3fd87c5096644bc75d8f4701ce1cac9ba93451aa14f660d28d44a7af08f41f1836f04f610ac19186e31d42175480253d59dfe35129e9c2450dca188c32b53d18daa0c8a9e7cd5b01f64f366a8807909b6) (ReplayFast.packedGroup 6 0xaec03e8d57018a0d2c01882b5018235441a88d5307d235140018d4a818300041a7407d818a030405e834b022600c41ac83d5076a01f46a983e91a8a05cc6b083531aa2352c15a8cdd057a32b40d0803f204e05ba0b9cd450066497c2d48173025901f61da807d00660d7c1ab8d611a9e1b8c2ea925e86b303141a582c580620aea03ec0c5069600c400082c51ac20d4c6a8807d05660d3e17182e11abe32b467984ea80fb03141628d6106b2353c862835f1aa610ac6a380330056009400e8fdb082e044c00083d507d2351409685ad069e355c22a8fd31aba3564780880320b23ea490581a100f90d3e019802b004a007406282c51ac20d646a790c51fb60d7c6a9842b07d204b42d485ad1a8a0d4c6a88f8707a20d2c1a78d590a2e18547d980d10aae0e746ae8d5b0e5a4d142e98c54869f00cc0158025003a03141628d6106b2353c8628fdb06be354c21583e9025a16a42d680311ee235141ea8d4706a635441a58113000213c41a78d5d221214ec6ad84c71fae35521a7c60b0ba609e438a8c4a858b0b142ae856704990b161a58728818b0d2c012802b006200046a6835d069e0d546b08d511a9e0b14062831d09621c92062cd4d06aa353c1ad8d5306ea10ac019802b004a00747ed82c506ba358401880010dc603146ae83e70b5244c42ef812c87cf4f4c2d68656818b35341aa8d4f06ba35843728d590daa0d6c6a983750856351c20b80c50182044c019860b1e02202443e889909f218f423185c924be355a1bacd4d00020d6c6a983550c12353a162cd4d06ba35842b38d57004a12b415cc35d1ac200042ae90f4854b158c3708da2851f017402f93bf1a890a1e2b3800106ce4f2400d800511b2357a007cd4d04e2355c799882b212621cc00793b9032605d4126cd5b0027133c6ab400f8aa60d7434d819300be117c25c8d55001e01440098d5d02ea12b2009c0431a9208943f080e701ee01ec6a882e7002501fe08782e700fe064c0ba8d5d0002018c80e82491ac201e46aa84c91aae235c1b28e7684930d9c85042439e6a352a0bac1151aae004c08a8d57049a352c084855b022a355c0218d4901ee05d480382bd05ca35341218d611e0a354c11186371841090e0218d4904e203dc03180011e66209c8498815108207346a78d2d1aa6088c12a4175a6da045602192d1004205b47c58115038505b62358e211aa904562ee8ebc81eb00041a583532792354205cc2c51a95025e80c8edc80df010c6a48d45044241ca000c0011a9a01bc6ad80d9017232b40218d49012e35741218245047e35146a9811507c243ec04b8d5d0486351405c8a731959025e05c8cad012e355c07080cd01ea064c4d1904481eb01bc6ad80b9195a010c6a4854701b200046a6805f043a03d46a282410476354c6a3835b0106432a07ac06f1ab6151c05c8cad0086352406c80971aae00046a680e101ea08f46a9835b07c2130c41285c91ab2021c58140f5800235346a3806f1ab6151c04b8d57043a03848cf87fd1132130c41285c91ab2182c31e40d981ea03e403e4097895a01be0008d4d00de357c16780970002353406c8d450482354c6108d4a81b302e46568043012e01bc6af80011a9a03340b683dd0386352c13882a5049200848224097817232b40218d490002353410e80e1104e3efc04b8d45033a03641ee8d5d02ea172414340978482354c413884d00de357c05c8cad0002353404b911903260f643fc409780de025a124c6991f1a355a08bc37705d5036612281171aa501be05c8cad008635240008d4d01b235441a780f700dd036606f82e7088d01be05c8cad1a96010c6a480011a9a03640ce8d45048208ec121828f1aa6351c6ae9093010601bc6ce40d9800235341ba8d5d00de0924041800b1a8e08ec11e8d451aa603641f082b886eb0dd41218d4486eb08fc6a382451aa600046a683e1217e0ae68158001053e3532124cd4b0002353402f821d0fc642ac7df9019051e09246a2428f800235341208d5307b2416a124cd4b0002353402f821d01b2045411e84d51aa503660008d4d043a15da05cc0011a9a02e46a98241047a0ae46a28d4701b23efc8cf40d98172354c15c82371a9203c40008d4d0f9e092205cc0b901b2351411a8d4901e2087412a80d91a8a08d46a480f10476351c04182431aba00046a6835b00be0874407806f113502e605c80d981b200046a683e106b608741ba828f1a9203c46c14375800235343fd9019059a00046a683e120aa352a16cc7470b190ae611b82411a92066c6a24249a1aa352a0b8cdbb064501be2a8854d1032355a000c00100de352402182351a6e32b2037c1b50003092410e82b90fe605c46a882e1195a00040378d530f9e205416c8d4901e209521a6c0e1019a163216cc23506fe0a3a0b8c2d901e703dc079807d9a92010c656400185721fcc03e8249043a090411e8d45022a00040b88d611a7242b216cc21d05b22104421908f102a01bc656804304aa352208bc243047e351408a811685b301f438b8d4b0fee353c1a690dc85a709b46ae42b980fa092438b87c9107a01bc656804305c235246a88d4b0fee353c0e6c34d064e4532037c24900de357c17181cd1aa1075e079935480df1c5c6a5803f00dd073607993c080fb073465682490e2e352c01f81d71aa20b8c6af806f00fa1f22037c06f01ea))) (q (ReplayFast.packedGroup 6 0x1964038863034d005600181130066048c09281271a8e020c00a80c100ca35841b3837306da0dc46a88d531a9e3534079841d00be05bc6ab82d31aba0a946ac8f010a9a40f20b7c01500ca35841b38d5106e2353416383731aa60db46a78f19002a01946b083711a9a017c0918d4706e6354c1b68d4f083a09d41b38d5101e6030407180830006044c0198823212641e481f87e1060a076c2a586d502dd01960c28823002a01946a883631a9a0d946a983611a9e074c6ab83d911c9074e00a80e3227506160918d47002a01946a883651aa60d846a7841d06c6353413a80c101c6000c089803320f240fc18281db0daa1b5c0b7c5ff0a2e3562032c0651a9a061465682db0246351c00a836f1aa60da46a7841d02dd06160918d47002a01946a6836f1aa60da46a7841d019e0074829816f81e64d2c6a54065802a033c00e8065057a0b246c540658182005407181231a8e020c01980651aba15540638fc51aad031e079869b1c35019601980c70a92154c6ad80651aad031e02f80f3018200540918d470106000c01990ab2032031c6a980c10246351c041801501c600cc8828d570d364122063c0e306d6353c13a8f33220a355a060c01501c6048c6a380330456087c6ae8d49008632b488293c280cb17747ba4015818e005489d8d56802b06146b082130056009400080c701ca039c0b78d530182353402f81231a8e020c00181130d36154c8218d49043e1f8c032904707ae40548268d5d07aa005425c86351932076a0c2c2130056009400080c701ca039c0b78d530182353402f81231a8e020c0938125000600cc16286d5049635641a8834f0ed61b8c4af8d4f07aa061413a8fdd1046424c83c88790fc20c140e9829e86a300040b78d5307da1162125c6e10dca092c3b542c5818e05bc9698d5280cb017c041904721560f5480c8064853f1b5427c925f08c6355a109c02b0002031c0608d4d1e7a35449e4821284970fb422d40c78182353474180c684270b3465640c78182353410983511a9e09d42a0805f0246351c04181270006031c6ab85650abe159c6ae86251ab23584115860b0dae42ac3f39015058a406443e8695153a3f7414f8d5f07a61b24597840118cd031e256821306a2353c2a080d102de354c0608d4d0246351c001802b0ab2031c2ad8d571ac2357434d822b1eb5084e0608d4d0246049c06c81dd1ab615642ad85571aae18947418a751a8e03646ad85571ab2156c6ae860b1ac2010c10980431a92353406c8d5b0ab2355c34d8a61049628240078d4a86a3048c6a3835104560d666ae85650ab609321a8c3510abe155c12643518246351c04180030a8203046a6805f0fc641343f3887d00fa42ac80c80d102de354c089801d006235641628323082e3c046ae85650ab6355c6ad84d3195a01940bd9044858b35646b085410106000c02f87e710fa42ac44b86d50eba0a7c3058d5d0aca156c6ab8d5b0d36118c38c857309e90a7e2a08033003a13e427b84610a32128c6aa407d8a82044c01885670ad2158c6ab8d5d1ab2182c780846300f905be0608d4d00be048c6a38083024a000c0898031088a08a40b781dd058a41341a885410ace15a42b187e71aae35746ac887d0c163c04231841d053e13e21a8c02b004a000407282c5209a05bc0ee81231a8e08a422280c11a9a049c0928113006600c41a7835f06a235641ac81731f66353c2ff8ee086a300cc0b7835f05a6355c0ee81231a8e020c00182290182353402f8125024e00ac012800101ca0d3c3f3887d08c61ca402f80010daa13e42ff83750ed61b8c1a843758bbe195a1afc16f03ba048c6a38083000608a40608d4d00be00cc09281270056009400080e5069e1f9c43e82c5209a111408980311aba0d7c6ac860b1e0210746a781730dc61b543b584f908c6355c2f0925e86bf351c1ac861f0a2d0d6602f86d50dca0d465a28d4e869f0d3c6ae85510a9a355c6ac82a5a4be0a94556434f80020b4c6ab85451ab60d3c2a58d58869f1c9c2c085831d8a1dac2ef865485a7177492f42c582de07740918d47045203046a6805f0106000c01987e3058a357416985450a86355c6ac85dd09790b4e019816f0246351c1148083000603046a6805f03ba1f8c01580250002150407282c51aba210c6ad91090212354465682c9070a1cac39342c58aa212cc6ab41dd804a00ac00080e701b203942ae8d5a82df009401580011ac2077407380d902de039214fc6d502e6353a0eecd610182353402f81231a8e020c001822903ba42ac80c83d9053d07760928123006615542a485531aba356c6ab8fd51ee905ce2188322818b42ac4318fde81830b141f48d53004a00ac00080c101ce03640728d5b0aba156c16940c180620ad40608d5700c2048c6a382c507d2354c1148125024e0fbc3b583d50106000c0628d6102e6356c2a290ab10c608a400180311fbe112c6a784170dc63b7a0b9c1231a8e0b141ea83e91aa603046ab8031056a03146b0817b030a0094015800103ba15746a480e5021232b40d889e9095e2782062c2bd00c208a40418003004a00ac01880010aa642ac43187c5018a356c0b780e519ce043c6a48d51229a09441928fdf082e0c6c6a7416f9ab6156c6f540c58cb64daa060c2c507d2354c0c2803324be44fc6b085651bd501f627c841727a1000e1a58031018a) (q (ReplayFast.packedGroup 6 0x363d88da4800700040158025006600546a281251aae01946a380030a82154c2a8854b0a8a35846ae8d591ab618642878f91206a35248b2837106ce0dcc0cf8d4d1aa2354c0ba8fc11959000e0328d47002a35140018113004a00ac000800d1aba04a4008807d1ac203142b480e50106356c6739123021235246a88cad0336403203ec011001a357401280651a8e01f46a891231ab6020e092801280fb04946ab80c11a9a1a6c0068d5d0022020c09480151a8a000c012802b1e7a01f411080e71a91004609480c11a9a04946ab80151a8a000c04380970246358434d80111aa60d941b58d511a9e3cf41c08f591ab620ac4398dad08be35647c48d54812f038c09480c11a9a00346ae81251aae00546a28113017603640798d5b1aa2049c1b3836102ee35846a787fb0d36025a091c1290182353400a8d450006044c1b9836d1aa6353c11683e121fd021e09480c11a9a00346ae80651a8e00546a28003022618646ac8087024604ac6b083731aa608b4874412b824601946a3800d1aba18646ac85ff025203046a681251aae00546a280030d3600444358d530dae0dac6a7412381c604a40068d5d002a351408980bb01b203cc6ad8d51024e0d9c1b081771ac2353c3fa8879024504a60928d57002a17446a240e7853212b2060c00d1aba03041b48d4f06e23584042800306c6354407980151a8a01741b78d53045a1f9c43e812301c6044c00080e71a9206142e48656824701946a381251aae17fc30c88e91ab1039e00a8d45024a355c2e88043195a03041b18d5101e600546a2836f1aa608b41b48d4f010a000c0898d371a3d030606080e7195a04946ab80310cb60ad2073c1251aae134c060c00d1aba020c0928d57002a3514012802b0002356c14c855b1a9203941108109195a066c2e8800d1aba01946a381251aae00546a280030226347c04384cd1ab2355430c8f8881070094015800101ce0364072855b1ab5003604180c107aa00c40068d4d018f0dbc15d40c1801a3534041836f002a351411781251aae174c0328d47025604a40018113006203048468085010e353c6ac842b218a0aec37383eb0ed503060928d57006203cc0ee81a71aa2031c6b04083801a35340928d57004a00ac01880011aa6030404180e701b203cc6ad8d5104920d8c6b081a7018f1a4c6af82e30569020e6a981251aae044c00a8d450182464482c800d1a9a08bc2e9805d000642349e28d4f06d20314136400d82de020c6a881251aae031c6b0869b024600546a2822f0ba6000c08981a7001a4232091c1251aae00546a2811306c20d946a78d5307c2048c8c840c78106354400a8d45045e04946ab85d300ca351c001811300020d9c0ee80c51a3e4234063819307aa0f846a48d53021611440f18264818b01946a38033006202140438d4f018a3562063c0831aa20d9c0ee80151a8a08bc0928d570ba6000c0898184810700546a2822f024a355c2e98003022603cc0418cad008635240968d61018e06160ce8d1e818f00c404280871a9e356406386e51dbd04b607980151a8a08bc0928d570ba6000c34d8f3d00f9031e0328d47024a355c00a8d450226105c2158d5307c2464489e8250810703cc04140c58ac61b9419181ef0a2d020e00a8d45000608bc6c1407d87ae4cec25c406580ca031c6b0812d1a9a00546a28227000600ac000836703ba01f49e48d83195901f60638d61024a132c6ab4065802a35140968d4d07ba3544032812d1a9a04946ab80151a8a0094015800100fa354c04185410a8a3be40728ce7195a233c6a440839aa203cc00a8d45044e020c0928d570006074a03ec06501e6031c6b0812d1a9a00546a28227010604946ab805d0006009401580310002075486188e7018a061481f88790b92174c6a784171aba01f419180e50daa1b946ac846309f217fc8e641d5824a355c00a8d45004a00ac00085410a8a03946ad810919ce32b47e08d4880cb03cc0638d61025a353400a81cb2646351411381251aae044c00080e306e60db46a98d4f07c2107403280c503b615442ff8d5d0cae16a42f440c7825a353400a8d45044e020c0928d570aa607540638d5083ab07540928d57025a353434d80151a8a0d846a785d11dfd07560928d57025a353434d80151a8a07541ee81a683ab00546a2812d1a9a0f740928d570aa600546a282270006020c02e90ab203204b46a6869b055209c46a541a7824a355c00a8d4502260094015800101ce03640728d5b0ab6155c6ae82791ab104b60928d57002a35140898025005600c4000812d01ce03640798d5b1aa20d8c877824922120aec15a85571ac235741ea82e31ab2357c3498278825b072c09680151a8a069c1b4836f1a9e354c1ed80c4834f020c00a8d45044e000c0e5812d024a355c089803105760f540d3412d824a355c00a8025005600c400085410aa615446b08d5d06e20aec07283b5025a16b42d491cc83a7044c0d3c5d12119061600a8d450106089c001805d03a9031600a8d450106089c001805d018905be00a83dd1a89049e00a8d45004a00ac0008126824b00cc0928fc4824f0bdc0878d5321de0f846a64125824a0f5400a8d450062038c15d83dd1a99049689d85651aba00546a28541045e15646ad80d90226000c2af8d59010e21140c980d1003a411470a4123a0563b72060c01506fd) (ReplayFast.packedGroup 6 0x1cd205dc2fb074e112421d84208173091432a409786221bba043ce6f0922020e01b8675063201fe28286ee80fb057c1e84065a49e30da031c5370a7a017608180ae80871d9c3af83f2807b275422489d8804b14c440980212215005638f87270ac61bba009c5331b85004614d83f0800300440008065195900466ad800127ad003e14b881f0fa1002e03480e5005e3f12001c27f056900060008d57001e002c6af8013002a356a000c00b1abe000c6b080010212356c2b38fc508d60bf2000c0031ac2159c0058d5f000a018c00080e5008635240018d6106e6354c111836d1a9e02141438d510016357c1b88d4d0596017c1a580f3001e00446ad87331a66210441e909311363f742a1854707c235646ae8d4508e60b4a001c00b1abe000c3498d570d2a35340078025019e410415a40258016357c00780030d26355c34a81a51a99004608480fa800700446ad800b1abe000c6ab800f002b401c97b4011800601746ab4003801e002c6af800301a215646ad898305f9000e0058d5f00060b74001800b1abe0014000810721de02e46a640038016357c0028001000635340088d51020e43ba008c00f0006353466780431a9200546ae80111aa6088c03e8d5b0a92002c6af872f06ee1c1c0078d5b0ea224a4493900e8023002c6af872f06ee1c1c0078005008635241b791070566356c3a89375051e152400840158016357c3978377000a1c1c00780431a92018c0008555044a1e9c6a9836f01ca0acc084828f1ab61d44008c929201d000e0018d5d1cee15540058d5f000a010c6a480011d6a35441b293c88007002c6af800501ea010c6a480010006030c111821f1aa6351c71388648007002c6af800501ea000c6a8872f004a210484982428007002c6af800501ea018c000810721e64f246a783651aa60f647ac882710c2208c43c8107001e000c00091330896351c20b90050bfe18646ac854f22a223b2007c00b1abe00140218d4900c6000401e8d51002a03646ad80111ac2003c46b83651aa61e9c043400f857a00f46a88d4b05c23534000800b1abe0014031801501b2356c0088d610d2a3cd44138861017602f408380430006003c87993c91a9e0d946a983d92266112c6a38417043607c2007cd57057a00f46a88d4b05c23534000800b1abe0014031801501b2356c0088d610d2a3cd441588730006155c2ad8d591aba36b447185c91a8a003c0c54015807a35441708d4d0016357c031807f05720d746ad8d61050e005203fc00b1abe0014000803d1aa2018c03f8d6100220a1c00a8d5a80ff002c6af8005000200f46a8807f279215041708d4d00be352c15e80431a921a5479a909301061f8411283588107357c6a6869512fd01fe01e8d5105c2353415e800b1abe010c6a4834b06ce0d941b08d611aa6353c34a82231eb615242aa80871ab500f60058d5f01063584397800500c6004c6ad8109000201fc2ac80e5069603cc1bb82bd1a9603046a6932f1a9e0d0404b8085064e00f449890830e262ada060c00b1abe1cbc1a580f30086352434a827105463f2c84983271082353c699836b1aa5020e0058d5f000a018c0098d5b0212000403f855901ca0ddc1b882ea80ff004c6ad810901e60af40058d5f000a010c6a48063000600046ab807f010635842ae80e506e20db41b98d4d1a9e354c04282751eb2088c7d288270a96154440a8d591aba094c0fd90132282351a041cd570026356c15e800b1abe010c6a4872f06a64bdc88c819302ea3574112802526d2031203fc1090016357c002806300021a643498d4d1ac20dc4850405d80161372012c0f3070900562688d568027002c2738d5e8017010c6a480131a8a088400582e705ca35446a68d4b033a41bc1ee905b104e2054062400b802a002c6b080251aae05b42594025802a12b2005c0151ab615240128d5120de03640218d4900263514110805d033a031440b880f0f8a226c857808500160b1c6a790fb1a9a0f5499f40258086004c08388d4802b020c35280151ac2004c6a280431a9204240ce81751aba15546a5822100ba018c00080f320de01fc01282e51a9a0f7482d84d52126354c81d87e0804b1a9400a8d61002635140218d490212067403d80211eea4f2c012407fa0de03cc35280151ac2004c6a280431a9206740ba8d5d0aaa08846ab80c10ba6007c028886d1aaa117c6a682e510ee0f5415b40138d4a004c6ad80151ac2042403e8d5d012e352c0218d4900c600040da80e70ab201fc6a882d1018a205c3e281cd1a9e1e9c6968d5281cf004c6ad8d570182014443840c581e60952060c6a5002a35846a58109208a01ec15e82e5001d01f6021807d1a91025e0218d49044a021e6ae807d836a05d2009c0870086352403e82251aba17740094087800600040c58087049a021c6ab86a5002a352c6b080971aa20b4415f800e812f01e49b640878086352408a8d5d044a01f475e8d5a810701fc6a8407da79a41bc02180d90ada133c6ab807d022a35743308547008635240c98255101e41bc4bc8975113501f66a480d90ada000c000818b0bba357433081b50a8e243448590ca80df11dc374406589ae138c153402580de353200ac0151abe3544012873f03310096079834b06e60db41b88d531a9e35341ec82c71fba424c4208eb106f900562ae8d5f0e7e3e7a008c10f0491)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246a476c2d5059a3a02474c2fb08a9238e2ff850e8d333d0476586991e61205640a8df691b31c0433292a291931994257906d11923da2033c8e3131223644a291a92652019c2fa896c80cf019c9208ab091cf0b1c67848e5833a338a46cc4c512a623644c488e38f6625da46cc4071202383c2fc896691af0f6c1ec8dec8e671ccc76448d58de61c2439a48cf99761d943a648a58dd6008a44dc6650d4e19fa44cc3190869225e02b8f1c910b1dbc8b0487d86361baa43bce2507ba3752439c0e91e8121c637486ef06da4d82436c36b0a9121ae2bd858112b5219624b8fd090c712bc7ae48618f12492228dc7090a361cd242ec6fd1c69216e7a08f370dae3bba427cea722612136746881b903645da100c84d040207fc6d7484d800207f46b848498d762e8a422d23f190a1aec6474843811626b23d3c7a71659210630090ba907b4734330482f905e10c2415ca630c6a2972413c1d11121208606987f108ad207e3c685e91ada1da440b48198ede1dc461f4817a3ae245a40ac5cf0ba23cb2407cb5117a2101454448098b5a16ac01b4807887a2d1c8878a8090072d5c5f38405151d1ff650b8a2d080a293a3fdc23704d11fe62028b5c8e4b455407187248feb261434747f3812e158c24147e7960e110451e47e38dfa122494547e191de455a3e8c43d087228aa088c07504c604423e7cbf3045b27b42068b1684531fdc17442278cea0c3c37542218452089c110822d1c3108a63e7821f045237623e7d3571ba51f3689a8c768bbb177460641a585ca217401a81a5019e0ad21a0c089068224d23e4c08d21151f165fc848b18211e9e31a8b288a4719cc33a85308a37148c28d86d88e8f00a425f473f87ba38fa31bc6371f551cce1ee8df88e5f46fc317862d14a91cb62298fdb10591c96087858c8e4317342e78df28e3314ec81285368e2f1c5c60b870515d51c5e381870115991c5633e8aeb0df23212389c6ab0cca3b42387c30f0cea4c72373c30f05091b861da911a8db71dbc45246d58b3a1f649c1853108d616fa35fd251006e19d4751413580364d92077c0ef02691a867c486e88d03278c586465b8ac6143a31ec647139d05a6019802102d118de9688d6c8c2b044c1b783e08a87150c51b45e59fae26122a1c449145904d628e8543209d04ce2ce8f990b7d04c62f28135026604c459345e593fe270c09b89d08bbb18c453545d59eee364a2e9cbb90c5e29122c1ca23137a1034527457798ea47ac63c45658cda1b24345454d80da18fc2a645598b4a153430e455597ca1bd45f7455385c643141a04551a6622eca2a7c335068115362d28833027a17922a5d0cd17cd15263b1876902e1151e2248ff28a8b15cc6014531828a055401b4507a3ee3f92102c44104090bf63be82fc85a71a9c16944f98a024eba27ac6f326ed13ae314890889cb1de435044dd8df64dca013c679004d0b6608782d889b30c946cf44d583763f3a0dec1bb20bd01de0de807689a316749bf41f9847607e2265c6c91279040e081939489731c0c7f844b78f1a1c8225acffd16e912b61da927a88c71bd487e44618c5e382a19ec7030679117e49d898c88b71e344c944558dea141a228c6e90dde159c84440ff81fe0cd2223c32f17a910762ce8fe919ad10561b18d7a87db0154236853309450fae21580cd019e4b8c742811d1b8d0f9e30c8fb287c31d8483543d787ae135c26784c91a510f5e1eb84e309b634ba1ebcf4309d2349a1c2c75f0ece01221c0c1570fb10dfe254829b23110df638682be86eb4d4464f85c086d305440e4435f8c56074489c43598ede1aac33287011f6a3b421a9c6650d561a72063c0c70fee10ba102c1370c5e08121a8c49f094a015429d434f8d022124151434b962e0cde5ae840117e503a60748c8d0e22323a074c70b0e1a322a040c08100b603a469842d98aba0b6217ec6690e221a7a17bc481222e46b216ec505209616b40b1805700a639ba169c66522ae21ec7b442cb8df61c2c8ac8e8c85931bbc37482c586da1c9a15fc3370e6903d638680f4810b021484d42b98b3e1f6431f806d197a19844128a288567042c13542a98bd2046c90242a78f121e62152c31905090a8e1d284390795000e1fa83f706de000a14bc70d052d0a7e03f87650f7d075605f86ee839b07540e64299891612245fe4297a0121eba147ca1b087628da034c06924fd0a1e0f881f7047e187213cc01f0062058a13ac221104109c60188035253e184425240b581fe02d2136d2a904ab41f47464253842e014c10a425185f60302126c1211675092e32286610ab217aa124c6db10aa1082121c5970d1d08be21e870f1ffd08ae08e81f2844b014c8d7421380a602c2024c0490981077603982e883b71bbc1a385631e15075616782de83a722fc0e986bf0d6a31fa0e9c8bf036a321a0e6c2df059a0b0467c41b78c864b120dac679117e4a220d3c03506360c841b68f28833719d403f418586220d1a0bbc1591fd905d60bf83b122a505be38e8d8682db49a41e8412d891e406a095c4990b8904a62b98e02824f00cc0108160824b023c2b08d7682470a4447e411587624822089c7610ed20fd207dc4af0d4503d637d86a70cca1cd4495867e81e7043c7d340e7836a06da06cc59d21cd031622187052385030e2218705012618c47bd40c18de6496a05ec7090d62) (ReplayFast.packedGroup 6 0x154c1744eef86923ba676e83469dc347a42538edd870e0c8a76cc38705d53b160108e328b7b1dac83485bd09412e2e6c087031ae52dbe2458489171527862fa89e081772b8c63b8b6f01762e624fec5f90bfa27f2410c0d510413aee4978e7709224b72630cc6118653ad667383d2972b0eb4673812b139d2b6656c8eb518c20bec5ca4eb598660bec5c64ccf9b02333a534ca690c62302a5c3cb87162d30d62cc863506bd1fe63fc8a929863273c1e64a67986218bc5334851887a2142535cc350c5e29aa66bcb1308822922523ccd7148d1f7e11e87de848f114c13382469d63029c8fc40858dae0212755c1ed198618843b48d78998707b43114a5382a63fb2178ccc305e1281e5298a069abb1db47428b01065e2e0c9984a599aba301a503ca0714b13a165ac840116253a0e0f790169677171c6e18b3a9d0310ec5bf4b23964618b458e4b6396c618b45b24159a31a39f41e88159049a0aa273ec769075e481273bc3cd07a605644e749b3848a09042f544d9936613645514a33946618c45b14e73945a18bc5a74a538c5e18b45294e4b955e2dec05d8bbe9c7f18c45114147828e1a2c3b390a698bf18a462f4d7d871e48646be834886030e3c18091ac949b2ec43188a4c9c6b0f4c1e68e27892a0eb46734e258b3a4eac5b0c5310fb107a6318862b16c105e60f4817897032ad45f182fb170138862fc8bba9c37100458849fb8bfa17e44fd4e19809a086a70ac0d107352b66567862715b1382e1c6807505e50ad66e482b482c73abc0b14df993fe086a001c767000537ce0c185ea8b5316a46c54deda3d637548514deb901218726f0c3b11ebd361e604862d186118163028c348d6b361c35a4ddf88d6207a35ac6c10d6a2faa699c95f1a653756319934e9ba706ec1f04d178cde19c467342b5856a0d8c1a14cad892632b2303cd170c0d36be8c78b089b0f1ed46c349a399ce268a6d6c66d23b535f60818d7c9b47372491d86ea9b3f0c741b090d89afb0cd40808d7c9b3b05fc22783f09b332f1c2f88bb89b171e3498d4d878d6a2f626c1d29b005135de3b3875f1aed35ee01b859725d9184634884930c2135de1fb83f5242e4252432cd610a7d1a26992849710ca1a246b8c6710a6135b633786369ac316042bd80e4984f0344070826897ef309c4f44b838dee13cc8e24aa9956e10ec5c14a0f9aa61c62147c28f087a110c5544a078c622fda4f9ca0f140e4bf44f945ed8b3a17b26afd22118b935763168c2e9ab716949634d598386071c0278f929aaf167c8254d558eca18726a9c0cd24f1354602a821a9a9f167c3b54d4d9a5a00da6a5c30d06853526226844f01c91b7669686dc99cf057c6734d479a7235162e085bf092214c269cc5a112be14c424c85c69a6f195411f86229a6714c42e04d318a76187404f8808972b189c5ca4d2da6fa1702693c4d10946106a68fc7b51ed933e627884be99e742f4175436984be0da2678c11d03ed339e0a58036904f18ac4134ce3876a4caa66ec149006d335e2208b10999f20c45f144ad895a4b6a656c993102d326631f8e7c991f14343744c81815a085a633c7ff057121460e8862b10a131560ab880096532ca40568b3a85ff1c2c17f485191a621448524c4b84be08540fc81c2986f00fc13a4c219b760c82608c89d115e3ba25fec95f0b812e860ab8ff88137033c04d4b5d870e0e340724b57819e3e8a0c7c235031d2d1606880e104c92cee40085c10b46242a597c0bf0de1242e4858218965320042e085c70b4616842518b2900aa242a596d34709452ca644b84a2964f484425f4b0d848217b2232c2ef08ca0baa581d01f05d12ac61a1834702020e722e1c23d2489019e03385c28f93019c3e4484380ce210a40fc067103d20260338808902f019c40b452380ce148a427c067109d1b5603386d48d7f019c35f441580ce1052298c0670a611cb6033872c88a3019c2284aad80ce42c20eac06703a905b6033816c8487019c121412580ce0492138c06704e10936033824c953b019c95e416f80ce05ba540c06720b90cfe033833e94eb019c9d64a7380ce4ea22cbc0670b2d256e033895a94c3019c9374a4580ce47ca504c067248d27fe0338c80828f019c0a349ed80ce4b824f1c067216d273e03392689387019c90a49ad80ce45924d1c0671741264e03392509313019c7ed498180ce48da308c0670c211b7603386dc92ff019c739497780ce43ca4bac0671a5912c603384b084c3019c130496d80ce3aea4b3c0672245039603380e4806f019c01b495f80ce3dc2241c0bf09050d3e148834e808f011c310412d8eb204b217fc7c70df60bfc39b4953888a46c24a2c49110d71264041457d80ce1efc0f6874d0a0a15f47ec858110d605bc18b86ec9277019c3df81ef0e9a141421581d50dda3aec2c08935813e14ea498c311243a025a495c319085d021e0338087093239ba493c92708561efa494c569226d249e2828f470dd9246e3a68eb90eca141403f935f0c411f4e03388090fa600da041c06709461efc0f78082922f11b425140bf80ce02fa0bbc1770c9d243613490628c9f019c84c864f061a2022485d30b043507d621581f49213019c0568347094e0e241c88a830432210c2bd91c709fe158427e890314fa3fb4014490380620c34985490182160d841ce473f8e7e377c6f048ff8dee)) (q (ReplayFast.packedGroup 6 0x2f7445b85449bdb023c2818c309b874b5c4f69162965f16242ae8a8101ae2cba67fccff1a0a138c7674cff89d2136c67f4d5d8582341a667c0150dd50db61b6831a99971bac376808f017d319e7e183d282c7015c0b14c5f80ae1292629c0eb219530d661a8d05099e340261ac4d709d23b4a605cd6f08f92ede21e8c34975b38cc1e94ba989263eba5cec3d302a63ef40b68349068602c40678170971f0b6c16a82cd1cf1206e40d8da096f706845bd8cca91cb23946654b7b89be13347024b5b8d621aec6344b4d89a63d9a583d04502be0f4a1e7c491079d283650685f718a52c0624b858495a316141eb4ac38ece11f2553cb9d15dd2a8e5c782fb15a1297e17d8ad294a318bc3138a6294872b540b680da8b271dbc2458593204528f67d78a319e020f4a517c78d0306326250fc59713263a8a41ec49d02b61fba409cdc3102620f250ecc5f18112756314863114bd0ae615c841a91130984129483b907618c43148a1e907728743158ac28d73290c5d4862b147917ce51f862b176d16ce0a889d4880f18ac3148a5084870ec427c899283d31e746f6407d84862d6c121807d1075031623f80c480fb101c7078407048616cc2f992b500fa1ae406c841b057235740f48a2f0c5228c22d9c407048616cc4448e0f1ce63eb4444ce1d0b6617cc12184070d6a1e4433386b9111246e4313862f065e28b431f806d0f6a3094278834b0ada1c2c04c48899fd2106c51686310c564cc4633832e8d73090c35c4855969a18c451645b38b66090c41dc5f9169d16ce2038e0f1c3a090c203883b0b661ad436d847f08361ae241dcfe90d7317d45a845f38be6090c94145f3880e383c7e0407d954e01f42d9caf9088228b228dcc330c5a302a17fc4491939090e12182ff1f121ae21e8c89f111204b633f87590b750026096800885ff2c04121c243080e20ec17f83810b660f443da85f91c9621545bd43d19f7a0bfa121c4070a360bfc2f9816d9c8a05b40a981430486124c618416d87a205b43b3929482db39141e8816d0ece43da2f9c6b5080e0bfc41d83810b661ed42fc85f28ef718bc7cd45f38ef62f0458388f310623ef477145b3880e20ec17f838120050bfe28d883b0f2216cc17f8bad1f82333c3c884010696386c5518a230be618bc3158b09065e371e633841a999f03647c542ff9076146c17f80d913bd149e12e8dc685ff146c41d85b30ef6101c35a8791175a10041a58e1b12920bfc38588f30f56112457e8f8b0b3a170471285271d2d2eb641d84070f223fa47c54b079f1a2eea34bc791003116ce3da8fc08a4f16742df879118ce3df2012c06d0c7e0094612451b8a4e20ec203876d1dfe2c1c28d918d23763f5479b88b911de3ebc7c283cd07a63e4c250876308d61a5c2f1451b960e3bfc2938fc90ef6101c35a876d175a46348dd88b91196234446188ef114222d47de87b5079a3f2c1d08ccf0cce1b6c7c085b3174a146c5de4eff8a4e3f347e88fbd1dfd3f6e3fe8fbd100d3f563da8fc89fa33f342938fcf8bf2435a7e6c407231a2c1a7e5cbc117ca4e745d84f938bf22f02583c9df0a4f149c7e4883b0836101c7f483810d6a1e4415c87b5160e1544521c6310c52290a583cf370eda100445c8b07162e230c7c945279f9220ec20d847f080e3fa41c086b50f3e1e843f382b90f6a45247c98573118621fc29384f3065d3f267e087911f1245ea07fc0ff06913f063c88f7c9f7f3914258938901c93ece00c87b69f5b4634203407d82ae01f27d4c3cd0ece0ebc1d6868f0926126c01b4c5d985e189c62e493f91f624fa562c62d158935f63638d7c9f4b42a403c83489f4705448ca8e970a6120ee41d8f890c013e6e3138a429f33032406a839a9f271c2c42e4d399296125c87391f51a713e469928d329f1b0bfc5e04f8b8bf246e27c4ce0f080d01f6722807d07a23c5c24e89ce9d2f0edc1868e81886a25841154d4b871e352a41dc4011075275612f821b014e2a0c7f38e970b8d270e7408ab2879f270c1e74407880e17f44ea44078f0e101c95f890513c23dee20d84d1079a1d8c0348e7c9eeb1b443484f71894e24048f44f5ba1c60d1a7accfb300513d0e3ea87bd02b605242cb4549996227b48e34391819e0e442a483429e7b31043898bfa9c6b391471a807c8a5b15cc2964b7b955e2f045de825116f53cde37989c98dee2ec2206c9c9081a2a8a79ac6c7060110de1c78f18828f39140a3436386c60aea0b9c173086d3cce52093b1174d3c764af830d1e9d3c661a183490fee4cda68bc7bd1296345c3ea407d9cae090c347876700f92bce3328af2972b130423a85be93871da45ca4179877205e2327ce290c9d05de7148176868302341a04271805a09c244dc9c325b907d611e81f490db1bec44d425b8c8e096a40cc76d1031109e213886c9b9b16847cd40098ee600221e2c7730789076e0ed86ea896f00cc25b40c58c62031219fc089067d02663798098817b1bcc05e4271803e09c207bc0f71b99021e47d80869b574c446d5460d8c521832539d1f714e53c2e38090c69e0b3a145f642439c8a090a53ad1f714e929868fb8a609e03015c7194cb9955e10ec5bd4aa7945a110c5534b47968e10f451649bd937a10f44ec4b8599722df24e1c92f13852ae655c843b170927862fe89e09dff17e482b4efd814a4e2a77cc053009e) (q (ReplayFast.packedGroup 6 0x1e8c42c88df1106232c45080bb1a2a1f8c6c48d671e461b6c28e8c1890e336047a8876f13b50d8e179836305dd169e4fd8d8083ef00340fb824f87a60f340a987690ec61d9c12741f7801a275c22989fd004202dc3398033006a003432b85a709961ec456381af093e46f414783cd0ed21d8c27688710f3231740fb84f10d4a2d5c8a38a01185e33245324a018ede232c46f88a111061f8e3f18d151ace30222d3c7b10f12275c01a8033004219cc2d38c5d09da21c406f80e308e641c24fec1af237a195c265828f1b022e2c4fdc76f10fa3d444edcfb5121d275e1e983cd0286054c3b383ad276a00da4e7c07d17d9110e5cd8b71190a0e9c22149cb80661434404934c937b321c27c802b14890db6377836d0dd12576243848b182d2416244848b17fd195e0d7917a89db4d34047850d1861110e5cd8dbd15d509e64ae8ad284cb4b5c4f68870849f37b443841af9c1e00320ceca1313b628545a489ca82bf110c52740718eca4ed44af400d82be2da40388bad001a057c6338b69021219840688071019a03241e983cd1f7a395c3b48763186e273c2df93ab00d22c1c902865682bf3ef40af80d3019209944bd80e71209057e006815f033a0f341e984370ed21d8c1d787b31d8a06bc501915b25a248120d7ca3d0f6638cc02992e509da4cd412792ff0cc20d242b6837704f226f40d789d7141a1b044fe49d79032275c50a914f1421275e4fd914f13f909e62fe85fb178506761e9815f1d8a067426583cd146248643b4876304f2275c1548a02833b057c762800d18be1ecc00687b5033925766248dbd172106760af8279033a00341e6865922b6280a0cec4e1033a0032276c23509d9243e332867f0e26122c5d2415f801a0f341e987b5075a057c61b87b31a4d099e2b982be833b1ed4366411fa6a61624071831b165d003600680c90fe220845b4897b04ce243c0ce8df512b9003608f800d079a0f4c3b183ad0756280471980531b4a1e647748ef8960f48446ab400d94020f4c68c800d04f20f3471987690ec60ebc0108b0684f309e48b785ed819a17b268cc04f1c6517b606f85ec9403280408f8ce180fa4752664cda71b1128067de83d3079a395c0af87690ec60eb475a8a010b7e11ac90285f7178d30de3b48e270b7d280601e84530b7e27b4248846b1aae16144f892050c9a280479d49a3819e0aea0c6c0e31c29047e08f83cd07a61da43b183af086e0634719802113461d8c3b48b0793ae481429549d789824b448ad49a3a66a45bc15480e11f8906764d181b1033a33224d1cdd9034233820c6c11f079a0eac3b483ad07a6057c4d182dd0ec62ab422983af0ece099c505818d0c9a22dc073879914023c64171896513ad2ab65b481d9020e0d22505c2a908e612ec16449c18f120aa2472c6bb23e121f67a886ab1b0120ce3b78eb28b0f033c62e4509a4d61ba216ec0331381091e06f80cd0735047e123800d048e14ac1238a3107a638cc02780211f7a114c1e683ad0ece1d8c3b4811f04ce142406680d103124a5c16e85851f8a21f42c288e48a13114c133850905ba16142c380e7007a17b40718fc519a117b61cd93928b0f4b9412788328a1314240c492968a13037c070831b0e4e1baa123c3cd07a6047c7de83ad19ce34640fb815f0ece1d8c3b48c3710e214242818587266a19341238aad0bda033c38e8b070dd620d417445ed8576119436588b68b0f0f343b487670ec63ef44388f9d075a282c22983d3023e099c2f680cd24a62c1c2c3887d807a33422f6c1890ca617b22c3c3cd075a1da43b387631f7a21c450583d3023e2c1c2c388e5012a062439e80df10f930de1e683ad0ece30dc0678fbd18b930de1e683d3023e3ef41d68ce71a3207dc0af845304ce0af458380af1a5200f47bd93350c9a280471c8d8d1a463a646fb8e5f03fe30da694c3d3079a0eb46738d29160e0f4c133933501cd34a61e687670ec61da47de8d2908e621c2694c3cd0ec639f2693c6cd1c0a119268cc50d1aad321e27c8939006d31863868c708f2b1e544d84c5d8636333a4e0c50d269906be0d7862f0c4e2702586c7630ed20914586437d8efa0df260ac67319963eec3934ae98a061bba565d2730c3d2b1e56586ff0dfa1bec5634acb95962ba43828c1495971c043818aca972f1bfc3818c8687f3317456c83f918c12da6822804f07a52b765b48b9718d6384c56e4c2f985e121c6034abf8912122c55f4c139876121c6094d158912122c5fa4c2b98ba2b64630870b08a92e6663687cd17322b8c4748c7696f7106c8348d2691cb2dec4724b65883611ac6934a5795d61aec57b487796ca30ac52b81d110ed2d367ae8b4d1a85247e48f82d5059a39fa67ad2d11f8a24be49785e6923f33d41608d0489db20e448f818889c713b427184e91e1913b668c84db1a29138669584ed09c2139c6944cd19b8a133666884cd09be3caa6e2cf231a36134c78f44b3904a12cc3ae45259e120b2228fc51f0a4a371269fc7f3220134ae69584e309b634fa695cd2b09d23d2a70dc6d10d1524be070916e879f24bc0ae83ce9c0b0d8c179431f863e0a1227dc34d0b0a00cc28091dd09f6401486d4cd19a3a131c69045458ae61512505d2f5011e11b44d149f1941615cc4f84ccda67e4ccc9964a0d942a1aec50848e59f8e23940ce8cd1199922de83d8a0c8a8b) (ReplayFast.packedGroup 6 0x1a4c22992dd075a16141e6918d07421f8c34a8f271e463c8477589f10dae17ec619469393ee36047a8890f113a3ddc457869313ee270c438469589162dbc2448abf1b7a2fea349c51b03d2479233ec6950d263b0a2c3c00d0b0e226c265867c8b0f00342d385870dcb0f343b48ac28dc71b3444d867da31a369232bd18d155a0d8a2c3c587001a11b496e847906cd161e236858704ee01f490684530b0a03a47988f3f098e3c9a2c3c2770ce6161c3744607a00a242c97882168b0f19cc2368035001a2b448c68b69155a161a1b3c3d3231a27042954277801a09dc16c836707be39dc23586570c0e1d0c29b460788d6181c29b4367801a0d9c28ece7707bf255c8f74367801a09dc16c803508d611dc96e83df0cfa1ec401a8edf235a01f490680351dbe11ac010856708a6006405d8f211dd63c44394919701660d9c7918d891e0e14741958acc8cfb142421bd18d086d0f7e13b800d0e3e11dc16c856705910b6604784731ced09de006827707be0b6439e87430a76463437141198f3a19f408c46e383b2025216cc3df04ee00343db82d90e3d0db665c88b911de28143d742d98996195c97a83cf094a00d4019847106da152416c84a68caf20448d58e770be719cc23ec1a715d10f7e13b83df0f6200348c6800d011e39dc23692dd1b490f7e006808f1cee140c38f427787be1ec41ef84cb04ee003438f83cd08fa169e208849e89f3033c068872689db1c7c05f86e301aa305223ec7690ece11f21efc00d231a0f7a23ec47d276a39da266c6730a1113261b3839a87bf00342088da484ef00348c6827707990eb63b789da84ef00340478e770ec639f423692dd0a55098e5a8844916f9047e05b84cf09d234d205bcd4109ae3d5a034c07504c6071a025d22300963d2c2678f44801b3ef4006404b89b613247aa400d801a366c05b83cd0ed21d8c3b38e0f00964c9c7228faf099630c4236846b00d21d741648569023d01a66cd816d04f20f341d687630ed23b745ce404b801a02dc70783cd075a1d8c6cd804b0f621ecc2768efd13f626f47228c3104ee1e641e683d31c8a1a942f98cf1075a1d8c3b4845300d206ec17382e506860c8c06f92970cae0a5e2f78bc680d317cc229806917b6193448680e1069a130c26684f91abe1b9436d85ef170901a62f9812f075a1d8c3b4845300d2178c2f486331f1e0604266865301c60c8c15d8343186a0ddc1ef8c6b18d231b4379829687bf169c1ef86e50ef61bec1e8884591de1eb23bdcf730e5f1b6c63b46e58ede415c36d8c4122c2311a2f9c3ad0ec61da46c08ee3091617cc2d380690bd206ec372406980d2209425d92628dcb178c2f48f8f0302194c1ec80e3057630d22d3cb470db62db213bc00d1b3602dc2768e4518620f4c1e683ad00961ecc4de8cf11c1e27ec3b187b10ece1da42298ded15d23ca4185827705921fdc23f90d301c215a42f18c9f0be6451c32b87710bde313c2d38c4c8caf21dc5c645f39b023b8c7a8876f0bde451c2d3cb8522c113e66918f2d09a63cea276c00d016e012c3d983cd075a0f4c6cd84ed04f20c8c06780df01c6084c89344df9a4a3c9c26f8f3e89db00346cd80b704f20f343b187671c1e012c7228c3106161ec424f85850f3209dc374847307ae06b4173834884ef1d9c3b486e504ee1c9a025c4530cae1ed4025844380fa0a3e906822181d21c7c36681d31e81012e0068d9b016e195c1e6804b1c8a30c43da83ad0ece0f4c6f68f290d9a0b241b185690af206fc330411f8bc62102025c6570f6a012a076c6fb0e02308a025c00d1c1e127c025807d01761b340e980e90e3e3d32025c00d016e383c1e981af093e0f341d684531b36391408f8cf1064a064c36681d31c160d8c74d8e3b1e4a084c0df81bb0096363c730822101d909e69cf8342849f1b340e98872817724144ae8c3e816f02ec3da80b6823301f49068442816f003470784531b3602dc127807d0232132c5d480e9241a09e41e6871f1862329c1d089b912c636f44a0411981761ecc00680b7049e01f47078d9b1032483413c8119088509e613284f918622674317891c84cb2944616862b14b507de3bd85f28233383c40c8ae7051e232c44588a100fa483440c8ae707a60f3409783a104f2122c2dd87590cfe21144248dbd14ad02de0068e0f051e114c6cd80b70232132c1e983cd02861da43b18767075a099403e8a4306421cbc906871f01d2329c6c88ef11d3a234c1988f771b262bc208cc0bb0f66003408c8d811c1e281c563828f1032234c7bb8be5193a2f8208ccac7001a02ec707828f237604643d981f6875f1dbc46592991f6e22842458f3c83ef01f43b780e9241a234c7bb8d93139d047e4e58c30823302ec3d981d30d9a0034707849f158e366c05b828f08a60f4c1e68143075a07dc1b18cf100ea06fc0dd85a7023e3c9426d811883ef1da41d784ec835f48342fc8ee28177195c3d88657099607dc05d8c6d0e3e114c1e687690ec6308456e40bb801a366c0d78657017627ec26581f715ce0a3c3b787a310b2232c44588a107a60f3409787630f321a944eb848b025927ee89484f9127230c24edc77119362a8c61d49d79c962d3a05dc657099606bc24f81f7220646f41478453001a0f4c1e681530ed21d8c05b8c210f621e6438f86a510e202ec3f1cadd18d902ee35285850ede)))) (q (q (ReplayFast.packedGroup 6 0xdec55e46e58dca298c3148a548dcb18c43158c0485170a2c41942b7801a3b5c15b46e38eca1ba2365c48f11b11a7e2e087651c3513362668acd0dfa2bda34aca4f087a2e22349c3c917b11a464d6853a8d1b0c44740465795fe1bd4875422f8c5608ba303d1a30606085a2f6c573180d176e8258511253603840b5861e8b5f30a42578c448b4f1dbc8a2459b98ba038c29245878c6a4a922bbc2ad055e3172295c08d0fee02fc0d882e88a3b1d943398e0c89f70c3c13c44ed95ea1b6c57544df955628840e88ada899b1c1437f8c2289974e840298184897731b43808c0c891b41a42d7447d87ee06ec177447b82de1baa23bc0bf08fa00da239d1a3262a187a21bc4372769075601b850d03a911be665808d017e323c01b43c9879235a447e41218242362a1b6c8fb06d90036262800c88cb199434f44598ad20b2221bc76508f5104620886ff0e062f92208cabb0df62ad21fcc2f503960a7a1e7d21127090eb62f58a0282bf057c55e431b8fee0c6a1c3c76f1bfd0dd641284bf25a2176c651436d817e353a1b3c5bf1a5a438218ec0df063a2582190c66d050a370a18dc2ab04ef10bc4b0845884eb20942dc86e8849f038c15d410f821e0654956839a846b2e5c57b86fb15d5087e6b0871883d31c0c37d8ae283b308d41ba41598cea05620d8d2e907350056830801505560a120d7cf49141d069e03885c4834313c4426419d984e45b20c4c59b0a79056605f84ed011a332a032c0e301a2333c1cd827b05d1003603287b51f7a003403281591cee379c064818900fa2da43d9897b0e3e114c90680e9033a24420acc0650f6605620cecdfb034234920acc021006a062438f800d00fa114c90680e9049e226c8c68159034e0c840ce8ef10bf609d20d3ce9d07a646340fd8f19155a3bbc1718d25041e08447658e3d1cc6087c0d88e0683130f34006918d00ca1ecc0068411140600348c683d3001a1da43b18767276a282c73b415986c611944d18b6880cb3ef4032411981c62382032c00d00ca1472037cd870e22146a032c06500de0c04006806f0f62006413b8065023201f4906803508a60c840ac846d18de31d4355885b18f1056601a832100fa114c96e86910f624834637831b260e122c63a86ab1e490466180818880cb01bc13b8453001a1a9436586c702b210dc0c4807d035e069c23f83cf08da11ac237881918de04643a4853b01460d9c0ec8c751ace07a444e88a31eee2344032861d0c6615da1b3d18d203d069e03781af001a00d421b827703120c8403e81590d8e1b2c352845325ba31bc18d930709161d2429b92cb08e6019478f8cd1034e1a6c1728ec086373c9c778848b04e906be006806f086e09dc0c481590d8e1b2c35285a7035d07a63888ab883b33cc479f84d31a4906be03e898f08a64b7440c8ee518de241479381a71ace1c444518ab911a1069e55486db191506260108033006a3ca42668ccb0a1a0c6c06780df0166181a0acc6cb241a01f433986e908da4b740d7406f806a09dc229800d00de3ca403e8ee102b24bbc0c4847f079e11ac23781a706ce093a0d3cf511b021aac0f4418984ee01bc00681590312114c97780351e523b840d3836d18da07645c08ef086db4b7401a8f291dc2069c229836d0e4e122c7928eeb0d561aec5538c8886db114c4728f408313003496e827700de3ca40ac92ef1b023b8c245887d05b23d320acc06f001a06241e7815908ed0b663e6913518c10566371878908d600bc01a815884eb312452f8b9083130034037803504ee3ca477081a708a61b8c26581890fc507663858be283130fe400682d904ee01bc79480351dc20e1c0d3845303123c9c7758f210dae2f6a0c4c3f908ea003416c827700de3ca437184cb25ba0e1c01a8ee1034e0624651861d0916114c1d68ae70e4e0db456c8ef083130e1c1fc827700de003425d8f2925ba00d477084530916123439382d903f646340c48f6f03b214e20c4c033006a0af42f684df1a4a06248b68dfb04ea398a1fcc00d0dc613ec3c483f889f7003496e8477a31a14aa1fcc02f006a056400643878d4a003401a806f04ee3ca4770807d241a132c1c3847f079e11bc0f44387801a09dc0378f2900fa48342658d810d4a00d477092dd070e3b8c23a848b03d336047a88d7315ce359c44e88a31eee22bc5cc83f9185607a45ed43f98ede23448c18ab8870f003413b806f1e521b8c2658d811ea21a9496e8ee309161b943b78021006600d4278850109f615245738d67113a228c45783f91386234210ec76310bd01be2c3847708d601bc346800d25ba0b6401a8277043a0e1c32b845306421a4c34a8b5b18d91a5635d86ab18e51a4e7928f4110b6304c2459142870f463434a421d8b0e11dc00682d904ee1ba2037c00d04ee161c16c846b25ba114c23a803500de1b8c349918d0d2a087416c918d155a0f4c265858525ba3bbc107862313ee137c1c38c690bf627ca1c3cc390e1a30f210ec00d0b0e11ac96e827705b201bc349918d07a61a54556803503f63c64777838705c60e34108858508d6114c26f8cff0a5612ec005821d0e4e122c2fd8e951a36381c72d472798862efa34acee30bf600f2349c00d04ee161c16c846b25ba01bc37184cb0d4a11d4254803506421a4c34a86051b0e146c3348f6910f6327234ac00d04ee1b8c26592dd0d4a) (q (ReplayFast.packedGroup 6 0x165a0edc85d25161c1c975406584be4e8c24e849525f6054469989051026086a00ac8d9002a01c40ed83ad13c100563c888670f6e219c00a88d900e2076c1d686b500ca1db419a85f511863ccc5e64065905e15bc3f38cd7229215cc38886690bea24dc04c863309e213cc25f8bc4802b076c433807111b21e4424093a325ae19b424e8495132634cc3688031055a0e440f88321002a149407080650c1246141f884d50b8100560ed93a325ae125424e8d33006201c44c984810f22219c36882ad06420c5446c866d072207c41d692b10b3e20049c28473002a0fc409e84d520a219643508a4d0bea047c3868bca8d431a84289876d11a21f1c19a46a18bea1a82433c1db00e2257468f47ed9292102c4914793932a265a3b5c76b1ae21702373c05311c90eb66df893c866b17d419a4391855a1b9a19acbcf17962e9c350886683e30ab415241db8c020eb40ed88d900e21e444e081f1260a35f453e87ed0f260e4419a49c183b60eb403888d90f220ec43f681f18bf207c46d7482f905e27245f7482f8dfa1bcc5d747eda60a35f496a8c1e83b718043c887ed075a01c40ed87b68fdb4b5c1d687ed0cda4e8c03888d90f224c149388c1f04ea18046d192d5236249dc586860908f51fb643e92d68d432f3c37e8ba683e3175c347868b253e1794368882f26f206b477741dba5ae19b443e8dad03b607c422dc525168a1914330855d0d4107c603692ff0b4a209422d81f08f270ad43c680030086090496f8727a17a0d0a19ac3350d1d1a0e3cf856f1472378466b41db8cda4b5c0c1878d1932076c18582751be64c3c98a8112875b0eb43c343e38bf236ba1d6d00307c611141d688d90a261ed48dd85770f262b243b688ea8aef17e439343e380e20f8c1f4c6010bae1a3a1f1cfd7253e23642f280710c02060c08987e4875b0f8c1d689f887c70fa41d692d70cda12040388275253e15dc9388d990f1a060c1f1876907621fb49ac8f4726590f8e0c1878d16a63a8417182e50a4a309c1f145778cda4e8c6d18d990f1a060c5a9876907621fb49ac927712da4cb21f4c3ad0cda120403883e90f221b442bb83b10f72499a1f4c3ad0cda1e4493893051b46499c8d88070875b1e4434189c31382280c34189c3138227149388071089a0ec496b929f0cda09d49d187911d42205c292805101a219141cd83e90759271646c8a7893874b5c94f866d1efe1ed437793992659270696b88d90bca120403889c10c0220be92082e526f11a0e33692d711b21e444e18c1f24e220bc7eb929f18ba166c06f81f125fe1a0a417c79111b201c44e18c1f24e24b5c336879114060ec43c68ea10ed61494070882e938719b424080710f22270c3da86d10aef15dc8d88600938701c41d887b90c0127063c88481137b1ed436840038eca000a4dcc68f056a010a4d1c59d092a362c24e8495143d267695892430ad525762ce938127064b444abc4950b7d0fa61f482e88a57167c295478f8da21e3a485c01d02b6242a49ec7d909a216740938d8b02c10f8e0e082e907c616f23f2c183038a4c3c02892908f1f35dc34546afa18a4b7c1f945d7830635b22a7c76d0eee23aa295cdab159505f63c685d70fc901c60be807111b21e4495f92b51f1505f63c88fb300e102c618c89e280e323643c88603016201c403e866d24e214ac0238efd00fa19b496b8275092643dc24b93a311b21e440ed8873061600dc95f917b02fa17ac323864501c914ae03e92d7016211be24b8600808f141465d8097059215a4070804687770c440ed40b191b21e44301852b00e20eec03e92d710fa19b446c879124e24a7c7eb854f016216941a4846f004215348bd454f80fa21f451c87910a4a034419a834906ee46ec742834b26621c3437e86ae8a5723643c8860300fa19b40388ec725ae12549d183bb04f20c3c01b887d090223643c892710a5614940688335257e0d2417393b28777180446c87910c0601f496b84950cda01c476393a311b21e44938878f0a9e14944008d4f1d5e0eea2a7c0e3199e0c3c4af8fbb1d5e1702237c9ed08de0b244e980e103e21892058c055016213e423743bb8b3e21f41dd934d061e089c28584f91f3e153a43ed3a100aa06123dec46d0eb914ae2a687b680e301f424080710d8e0c6e46c825884cf260c08281c280e31e4418d80710ec6236403e92d70cda4e8c35a87910f7a125424e89890eee14ac3db88010a9a3abc43e803705024cb4383834b266224f4133452b8a4a166c0718281199d01c60388791063723647c540718f222364289807d09024b5c33687bd092a1274368807106363df2038c79106964cc437e8e850e1a1ddc03e876d0f1e353c038844710fa18a4475431b84ea1f6418d852501c603443228ccf0bd6135408d852a863716742a6806d25fe1b7418d82a4927b1bfc37e8ac09223141465d82c909f2157438c490f8e1a2172038c76b1a9e01c4292831901c6333a158cdc905622ac2486c6610ad60982482c30f0e81239613c8213019e0c8a1fdc13d07f605aa2ecc5d9043523860bf860891b3131444dc00d138a383c2fc887688a33e74228487d8bea098a43bca87080a2d3a439c30f03b51ca63948a948c1f0224064860e90e30384288485b938a4212394c72917e5212627f80e48fc730446d047cd97662fc42798bd48ef70034368893c8e53) (ReplayFast.packedGroup 6 0x248c0068dbf03a124a62d98600922f122c2448ba48b870544594452782a205fc2e183f08a3b054429342278a3a1cf411386e9122e019a493c7691a590c0e6ce817f07e20c0c0e345558cf21bec2aa49238f2219e468f86cc923702ac0aa849900b124362488f290a06302a472c95f1a89226e22b811290ef18b45dc44558ec21d7c2df828508fe0bd422a486b80620ecc15692da90ab1bec3808bb090a312442818536900f19d437540a9894a317c0544167815a2a0c0b382168ffb0c3c8f447cb83c610d222cc4590dd1032e0568f7123d2129c541821706160c3c8aa811d073a032c29d44698f961d94234463d8be21b9c31e47f9902246ac2818e768f7327d434f47778fa6278a3b6c8cb245a20ca373c1e302820852365c4ff0aba14da0b3c11d02cd1ae68ce8167144918f679486eb063200da2f8c14d015111a62828cbb1d72079c7558928865f1414164428b88d2282212cc5052709017644d87911efa017419792bf00161e443b782590802288c4a4862b0bf246e43da834b0df6214457e85f108361f64712847f1d2e144c145425984b217c62fa886684b31e4402e89df0f6a0d2c12c841b08fe2be4516844105172214782423d847a38ba12cc32f0c5628b2043c7030515017600586790be201f412c800d0c7a4afc47d859f081e1efc2bb845103de055402e808684b33ef412c463d8f2200347be800d0f2246e403e863d00151a6e16388fc8be3002c03e8505270a01f47ea800b0f221a6c00687fd0ff221dc403862f0df617c440787ff0b4a3594708874c8d3701f4005879123723df431ec7ff0be2219a309cf2f0d363b222eac76f0e060a4419d45779b9a167c3f7812b010515be1889033030a1f9c04480ab1312298408c833e8a9f1c3466b44e590d615f2234c31914c111462cf89451fb1108e0558348881f141404b89310eca18321e2c9130baa2272103c3b70549002e103801500160d7e2fa8bc8840f0d7c0068207001600543c883c51742200a1e2c01500160d7c0068a8f081e279a1c8c2ad16a50d7e00a800b040e0d7c4828e1c86bf005400590cc863700342628802840f0054710800b8636131400541698dce3d6a005c00b02d217d4103434f8c6a15ba103cb0b088229020b4c00b063628e43c683b1002a17e45bd90d6801705a400582070bea2e9a103c7910016277418d8015120a002c103423d877e20ca103c5f91749002e005920100163db4380831b040e002c11e93810c6641fc22291b1270612a43b68701117222a414d84e517b108f60059002840f0c6c262800b03a311a4587400b801605a6262831a8017002c0e881690d7218c415c8206845f1b6c6ff8be882d31c043b688cb11420c6c00581d1002a05a448285f51de62f320b4c7010eda232c4508ef301b9002e18d870103a246ec35a876d119622841178169001618041d887b9088a153c3da857682d31e4493a939d1521002e18d86b503a21c043b691bb1196228411791bb0c02060c09080690ed2456c31e930f0c6619140b4800a845f36bc9ce80dc83a30c6c3c881d10d7218c42c18a2f040f17d452041d1863607441d688e483a30c6c0e8823d0d6a46ec1e2885483a31144380831b0d6a1e440e886b90c6223ec2cf82dd0b0628dc51185c10a62102c09785230766285c52483910cca0d3c50d41d18e021db4469888f0f46216440688cb114222e4477831b0d6a11443bb80150d96064c1e78905091217d473d8fb716162df4520896f12d62f143ac83c703a20d7c11790b30846081c309823106ae314a482cb65270523961ac85f517951b2e1ac8bf688a30cd418d87870c0228bc0c1812100d21da43b3863d261e4ed42284169a0fe0abc4a9412183062d4c3dc86cb06de0ab40b48121262a0c0c2f581c700e63c52365c18316a61ee40e1836f06050f163b683c5155e1b2c55b43c58e021db4465884711ca0a441e2922b1065239658486cb16250f1609b83c517792156380876d1196228435a8a3f1446286c24789588fe701d4072423d876206149d087a508ce40cc19f801d047a07cc3f986410a16355218dc791063621540068fda90ab01f418d85131472132c7e7431b863600343c88551120a100442a800d11c924163c8800d0aa238fc3c8800d0aa223961ac8e8490cf2c2c2008b5090bb199445088ab22fe244a25dc6fb097520be14888328b1304242c442a58cea0a9216ec59f05b916a601985a88fcf19cc57447d38b424eaa354c76f20450f1635483c48d43375c6fc443d819234c21afc43d06bd1a7e71487d28c1b24ec493891a87d72a145d941f587d607d217bc6c705ed0cfe080833e8adf166430640098c5a0022265c311274221f4265801d00421fbc25087671fc61e92250c0970fe6143a004c701113e00221f4c311199d00262478008866b17e493a40658bea49f200ac01513c20fa4032841a81bb037458a40658f2201c41f4801511b2117c4d189e0802b0fa400a81510b8e15bc1f480151fd201c43c88f6d066a3fa403243e991b20f8c25083e900e1128646c83e3002a01c4300900304be128234bc9ed1bd5128694f818324ba070c02884a1005e377a2b7c69700290cd638f825f1fd24bec0a88fe71e2e168c2e384c10a2a127410d808910262ff47f5869f066a0ab478e42b185620ad219ad00501be4d4c11f890c864305346a84315814e))) (q (ReplayFast.packedGroup 6 0x27c11f88350dd61d1439e82f2847f46141f092350831089e06e810f000236fc006880102aa090c11f831f0e8e089c6a984910a0248f429e431f828a05546df8c87055a0a943af852b01be0c7a152c3f307f63fdc828423f8b3e148c0d84227801a289c3a380371aa60ab46ce82271e920f9c38c41b18e9a32ec03f87bf1aa608fc3e4410f81ba01940008dbf001a043c1ba815503621e2c3e98d4713260ab41f983f702fe45d40dd82e9242642f46db82a5256d06c633c81d303622b921bac065000203740878dbf001a144c8f683751c92171c2e08d470d4a11fc0f486db1f6e0ab43b4800d077e0a942e143758c9a144c3b7867918ca08d40e986cd11a23744451837512262fb21bac67903a60f1c0d88aa4821f36fc33c83d50b3e20040aa824306ea166c2088ae70f1639246a385bf1a9e36ec352826f055a11fc331924b0cfe05fc0dd889d0a560ba445784172426043c29d84f10cf22b9c00682bd0bfa1754150c71f186a047c1ae82a1104641e41828e8b09d233ba2fec67915ce170c2ead1350db1170e58a829115c1166e2918910882319e43668801001a25241568d46880f19e40e9833481bb19e4032840d0002003428984110f621e2c72485850d4a36fc20381550a1e07dc06e85bf0ed2257c02482ad07c206ec1eb40dd8ede19e423f919309461b6c83484710762166c58a8dff01ba2bb20fbc9d503ed143e2cf83cf10524d6c8fd44079c921a943d8878b0cf20194206800d0a261dbc40085c10b8e1d943b485a108fe128c03981c9184e143c164840708271b6c7db8dff162a0a445764407880e20ea208c00100ca19e4206800d08250cd601c84110669149e1c8859d0fba16a43f24413a406144c63a86ab08231dbc46888a30072244c2088489159900e63b780391bfe2bc2208c2910cf63b4459042278b3e2b2a000c0010cf2089c0a88fe71a8e2ca418692c0844f000428e81511fd219e411392391fce1ec43c588011652464c95887650b42257c2c2864d094205d428a80a70e3e0d241a3856b12ed089e0008fe90cf24bec32687b7071e3ac411392b912be3f9a113c38f06863ac40a88fe9044e170c18692c306121d24033873d133a3efa116cb2b11222cc2000c67900ca0004116840d958e1ec438b4001845a00043528e4900ca2af400086a51c92019497d8fe70ed21d942c886a502a23fa4006876f252648bc632840d004607c44af807305e61f141bb87450dd21bac27882f51f061754598440d9fce0efc4af86a500e60bcc33c81d30726054459d4001845a00021e4c95f077f0ab47a7918511c20f82116cfe71a8e1d943b482ad1e9e149c8c2860903e2009a0d8c64d0cf231943668ead05222cda01cc76f04590006006806500024bec55e92391fce1ec43c5847f0b221da401c8c91027f1dbc6ff8bd8807343e450e86650efa1aa41df83c88003054400680650ede171c400847f00021ec4949922f045900067f48151100219342e385c10b42168c3b487650ec207ec2d88193001a0af4032867907aa128c7bc83210072015412e930b004606c4203840d08261e9c42587eb027e00046d983391b81103621f80dc880f43e450e829107930f245ee433589123072116cdff04162d02032c4c500ca08b453c4065845a01943c8800d08bd08b603289691b7e15fa06ec29104163e5406e41f7880e300a06ec76f0ed90196262806501ba0cd449e878681bb01941f18335045a019420681f70d6a1e4426887d9083604bc0a4847f08221a0406e89dd0c52082c2fe89cc84171c0c10540dd845a019420687d30d7e17f406e8027139a27641d2908688231f6426882b900da12dc35f433580ca27820fbc1d100cb13140fb80651b7e0cd20fbc22d00ca36fc3b789970a2626a451781f70f6a104446888a30bf224a458449a9926e01924cbc0650cf236fc3c8900312e3060c034825f0f6a092c36691d30c8e039415791b1248233ca4a2d1e717710e461d9839080cb18045d080650c0124a65de92af155d019668f8065045a251449487910cf225be6a382ad12d71b3417582ef129201d42e081952309252617582ef09aa01d40ca83f0882319e420849459a3e0194116892923360da60a8825f1fce0da497d8d470b8e1d9403a8c4b0436004c01383190ddd24a63008f6d045a002c491c25f02a238641b447c585de0bcc157839b1f424e3a3dcc4890f891de62a487431e5108b6262822c871b0c3c3dc4353830626a492e422d924624a41c686b517ee1ed411683e30df61de420d847f0e1a359c07a889d099e229c1a94929871a2782491c38d03a1099e13381c4875b0c34946438d928a1ed41c68923075a3fa419a4923928a1ed44a2838d030601a449183ad04be379c12591d30c8e252407243ad928a0e3451786b5075a07dc494896b1f9e17e44428bc092d717e45de49298ede122c86b8bbd17821bec38684db1c050e364a287b5128a0e3433c8928871b01941c6857f8bea25c21c6c00b12d61802088c57f014a0e34088496b9236248c3e986b51a66264c156870f05d60bbc1bb896b08fe17d45e68e8d113e230c5e7870b22d125ae2df8dd30b8d25261578ed8928b3db449bcdbf2005242e053890a923701cc48d4923924624dc33c87b50f221b4a49bc4c5126d24ee066817f1e1d24de491879116cd248e49187b50cf21e443664923a006) (q (ReplayFast.packedGroup 6 0x166000891700d2000402c811700de04fc006817517b205e458e857301e905e621c894d02462dfa0bac6bb02ea2f6443685ef113e230c4878c0082eb1aec5de886d113a229c5798bb4827f00348a48bc1170e444c091d2411c920b8c172834926f2084492e41178cf212ea037c679000200343b7806f01ba1b6c0918fb911a2232c44288a311021f1c445867f0cc61d6408b85bb078e2cca08bc1171881048e3b78dff18e5045e0ed8bf880df18146c380f50ae62eaa034c6790002019405d849f0b0a087c36681d31e9501660328001001a016414d81170cf20374006829b00d2324403740dd8d4a39240e9406f8b0a19e424f840d001a101c72482e305ca138c3b788d11bfe3edc451888115be256419c8b1f0a5a2cfa034c6051b0e048c47e40598cf201a41c88183081a00343b791b116a649041f0924b22b6111493b819509b23dfc987896d0952209437882eb0d4a01bc1d788d101ba19ec45682991ed2016206ec76f045d01be6c3812300de0f12034cd150cf210340068c9100d2392477280dc80d319e424f800d0d4a01a409f86a50ede23446ff88a315be2564599413f8c0a361c09180f5099e3a7a034c4bd070a13046b78ca30dd211d430e91e500d1048e5918291158a2b3a08bc29900b22afc245848902462c6a087c4f9099101a61d786db0b85016633c87b8800300043da800100ca0164034891b0fa6264c6a3870f07220ab433c85b30f66003438f80e903a61b342608f5d05de04ac2e081f109aa115470b85d118b101a6032800100b21ecc076800d0ede19e42d9890503a61b348b5810f02aa051409f853112be045c2df847f08e227b417580690dca237c45c8dff0db6220c4618c1d191a076c6454069855e16fc1e78b2719860ec4320906901ca0fbc034413f806a464c95d81f0822f0ddc33c81d301da1dbc4af85bf08fe27b408b86e51bfe30749c38c8c822f0f3c5938cc30c822d72087c00d0cf2170440085c70b421b9423f92b10946043c6e5807309ae330202cc001022e19e402c87b31a8e0ab4006896a822f019400087b3022e016400692930cf208d40e986cd02ea167c1e79211164e04fc661864112920bcc15787f282eb1b9419a413f82aa00341e78829164e0ec4251864120d225241f782e1082a071a08bc0590f66003433c896f10021ecc2e3847f00b200349498679046a1b9406ec1d3007101661b48922800301640bc87b101ba04fc0ba8dbf028a0554000800d00ca045c6328a6d22d61dbc0d34117871e00341218227022e1d1c2488d791e924b2a113c59f001a321c15682a505d21d7c26a828507e20c1c23941f182aa00342988993055a0bbc26a83f682f3016406e813f02ea36fc28c815500020af41ea87b70f1639243e98d470d4a13044c9826f055a0fdc1f9817f037611141748b5d217a150474b830d0bfe20a46a784fd068e11fc33184bf020618cc0bc86f50df631da0bcc67f113a3ddc20b8179226a1eba0bcc2a10f5e30d41ae905b104641e443c830509ee3bec68784d31de905d66df852303e21684486413f800204fc032800d0f6205e209fc0650002016406e813f02aa19e40ba83b1044e1e2c2878e971f46257c83485be844f1c7c2c281d30d9a03a47b3821f9ed631ea0bac0650002016406e813f001a05d43c5821f006a05a210fc1550a620efc0fbcdbb04f105d651c8174827f05140aa852303e204fc1d884671a7e120a09fc5a1001a28e416e81f702ea392435285bf08fe215409f41f182aa14c44c9870e822f352c01b40dd80ca03743d881170a4e0004006916b0ede20045368c65034f2fb45f886f521d9045e0d38dcd00b2045c24c89930e1e23920d3c0dd0f62000403281a682eb31d49018174834f00340bcd20322d631d40bac359181d037602c80dd0b8e17046a3849902570ab478e83be822f17143b4891b0e1e069a087c76f1f6e37fc1e38b4081bb016400086790b0a149c06e871f1002170432685a10b8e128c4ce807300aa07140e4834916ae1cc206ec679100217043b285a10b8e14942518c2700e6072202cc0dd0002003428980650cf236fc08787b1044e19345368059025e045c38a812b0052055403184910a620ab400687b108fe00e435283b102ea1d7c23e417587621ec4006847f092200e429886a5055a0a141778d9d062601d410f412b94da144c3b786790e2a232c4238c65244e2c641e582a30eae2e7c952411780b2055406e8dbf0a46045c095853112be2432095c3b103e1045e02c814502aa089c06e810f0f620194000800d244e11dc1df814502aa11dc2f989930a4616fc1568cf10f6236fc23f811680b3019408787b10002089c00680590a261dbc53686790e2a23444518bf1244e393c69d4059821e037402c83b1025605d43b281f112bd05d606e810f00b204ac1d88dcd00ca1ec40008dbf044e3194536864d001a17140ba86630ebe02fc0bd86e107ea072c222822d02f236cc1e084b9157905e61488ae482eb11fc03287b114da003428983b10f62003403281f1006e05e411f807507260bcc35280390e062b92095c49902561d843b28175047e160404f853e847f11ec0b7831710921ba202cc10f01ba01641e485c0822f3194536864d001a144c711828505ea045c38184de822f00343b78abd00720cec352811680b301cc24c812b003e1d9428484ff00b2) (ReplayFast.packedGroup 6 0x6262800080cb43440e44001845e1ed403281e917e607a40328001044e2fb2000c00103d2019454a422f800207a45b3422d937e48a2113c6fb0d7a1df4386885d118a1cdc168869a84232a642f78a9a83e31ec436741e98f6200043c586790d9e1e620daca8d161e10244f2418983121612090c8ed19ed02ee05d8b8f11ce33b205dc2d105820b5467d4001801a000405d845f0f661ec400080bb0056003400d80d3019209ac6ed81610cf2035c0478089005e00b478a858d0242129447c85390a3e07c448341218176035c06988fb0242194c8c040bb81761ed403291d5017702ec006806503d245ac949820b17120ec41068bf104162e245f681b5044e0f0c58c420d8762119c3d2844d041a0fa2105c439163107a63d9800d04222c5c05d821103d2082c1e18bef17d60ec435582278e221e7c1e288f50fc5084605d820b04220034587421181760f0c1d8878b0d25082e00691a7161d07a60f480bb0f3e003410583b108ce1e941888445089a333c106914919ae153c3538c9d11e626d4819420d83c602fc05381848417003458791a7017507a605d800d1921076e0938dcc832b08341a2412d87661c3a091c15b112e171206ec0d109fe15e438c40bb81761ecc0f481f101761ec40918555025a06543b786790b3a03742df847f045d065605d8123025a1ecc0ed819503e106c633284dd1baa02620cac79d0f661e2c3d88001001a19e42ce841b01ba24f4696847f032a2f642518d6708d6227472e8f770c66455c5ee41959a5a1f4c02c8993055a36ec1f983f723d209040119277217a2c0a096c0bb0f6602ec09080bb025a1ec40ca8bb8825b02ec091859f0f16000443587b10cf220a4696812d09221ddc12186771a9d048e05d87b102461ecc00081e9036207c62fd8bb883d302ec0edc7b3000227920d8c59d0b5216fc3ec8d2d0d7e02fc25b846b08b23972091c0bb0f66048c05d87b1032b19e406e8bd917ba122c0ca412381761ecc05d8bb9024604863d88bd917a62f740908bc68247000405d87b10f1619e4091812d97b21aac5d58713113e230c4878bdc8247167c0d8874d0f7e1d9c6a992e71f4e0fd42288ff68177019405d81231786076c3da806517e604b45f8870b00ca2fc45f986fb0ede07c45ea862703d2232a0f8c6670df601b427886d9116607a64508e90825b0194006800117e61bec3b7848b0d7607a45ea8627025a17ec4e841e980da1ffc27889dd0c5a1f020edc0011406048e05d87b50246106c23f806517e62fb40da86650efa1c34436889d1eee229c64e91571ed21194222863306fd04fe38587ab0d760952091c06517a202ec5f681230f6a01945f88bed17a22fcc38f813f00ca003400081b517e62fb43888bd1017619e42cf81db13ba4e9c36684c310c5076e38886651e15048e03281230f6a2fca091c065024604fe5ea81218c6a0482091c001001a1c3433281231e162772091c59f0e9a18cc090c4af05a5044e28191aa822310944f140bb80ca2f7a02cc7d313c612640ad85c6800301640068001276e3914496405980b21ecc0008065131901a60c18f1511364c3a02cc00101ae035406980c900b2256c8e9405980024edc0008059133617bc4cf4059801a000402c87b1135e1bec00280d501a619e472484571bc624fc09a89ab0b7e19942c891851066253c03482e305221e0c1a04059800201944d8400180b21ed402c80bb0f660034032916b04be2fb40008bc30f421e7c5f986a70222060c12581c30246474c09783d10c661f82088c06500b21ecc0ed40bb80b21ed402c87b30cf2074c08981e9000200340328bc3027e02ec08881f102422c620f8c3b10622119c4b087e7089a35244d684ff06a214da09fcbc3027e18bc3168a4f1766097c05692f881db1c0c41740bb8cf202ec076413f83e22f0a090c6790cae122c096411380b21ed408940ed8cf2074c076820a822707a409f806500b21ecc33c81d3000200342459301030628bc0f8820b01da195c08b87690c2a044c09080ad0c0d082e3b78dff025a2d020f8c62717a904fe02c87b3000204fa096c76f1f6e232c1e388a1111604b20f4c0590f6a019402c87b30cf208d4000800d03a62f0c98081e9091600e20f4ca2f0f6625c413241db97a2019400080590f66069e2f78bc282f31f445828441147505d60ba8aa508762c120bac43f08722aaa02cc0590f6200048bd413f80ca2f0a091c48b1785016602c800109162ee2037c70d1c0501a6332823c80b3016400687b700d205e47248c9100de04fc5ec886d113a3ddc4578683015a048c2a98953193904fe006914902462e1a034c0010f6e016433c813f02ea05e406e806f034e01a436d888518e101a60ed886d113a3ddc03441db94ce31c405682cb0ada20720d3c67901ba1cbc1c88a6b015a048c777417982f21aec5ec819591922f1a0bccc51027d05d6006867902f203740ca8175110a2ccc1058ade82eb05d444e8f7717b201a68ab8069128906563b78195034e07a46ff41a7967e082c57741958c4e2b8c6398b3518c6256474485a50efa227431981171eee0b643d44179801a451c35d8175113a229c5ec86651ed212bc5e341758df621b43428b3305222b7a09fc001177101be0c183911c9201bc08b876907c2205c1718422822f060c037866b261e209422c406f8ce618da034c6331d11))))) (q (q (q (ReplayFast.packedGroup 6 0x5207dc23100cb002c106813100221ecc032811701f61f3a08bc18304be35b408b868a81f7002c106813100221ecc09689dd0dfa019407d86b1121e230c3e3887f053243c45e1862d090e2344945820b0256358c3e6412d802208343d9800b00ca04c407d870d025a129c8f48bf106ee0bd435886f30e6e461c0604131802204c41258015036e093606c83e2849704c4118c011000243341c886d51c4104c6008820d0f6601940db81310f9d06de1c881b6826304c4008820d0f6627743d985830c621bf407d916b127a43c417e413180160194008820d0f660af406c812d01d21c7c11881310f9d08c62d482d4826343c48b5858301f605940988bc317e21ac46da862f0efa1bcc33488d111d601bc9528def0f8e08c42b88575130e404439b406580ca0832096c12d0cda4b5c87b8cac841b1edc008823d0f1a492208bc391030649740e1807305ce0b94126834316a646c408b8426834f3bf40c4401180221ed40d38011047a48642378014834f00443da81a70022002c93887b1041a00646be420da432125c93341a7802204a63d882a4802300440d38129002a34e4300412984961ecc09490ba825745ac106820a82530044005824b0f66069c92b826724aa127424a834113264c7c186812b1fce17042ed86e5053604a43b98b2a8537002c0d3824b0022495495882670f6603a438f81290ee632ac2578b408253002c13387b324ae036c24e84950682264c98f830d041604a2133c12d0cda3b1c1a0420b84164684582424b8f6e08fc0d3c23d00021ecc5e485f505490196000831e8023004400580650f66069c00a824b01f61f3c4ee8bd118ae1c342b986b10dfa1cd42c788c50c6618d44558bd50bde44544fa8bc317e220f4096869e849701940d380110f6603ec3e789dd0ae61ac44ee85830c621f3c37e801522d603ec03781d18ee62c620d3c01100ca1ecc92b8a0281f72fdc5f64065802200043d9854a802308f411f88b680170004008879100ca069c0c1800b05ba175c00a92570b5203ec347801904cd002e0e887b503a2069c0328391030628bc14d800b04be49740e1824b00e601342c4824d23a6096c1a8930e80170a6c0058010853707440d380650b520a6c16ac5d705a90a6e0d380110bf20a6a0d3c01103a201940d383310c020d66926892286630044198800a868334cc4af89568663069c00892570c01069e000835f002101960088001219a01942fc82991b5d01964f0801180ca0cc400881d1034e1ecc9498c1f157a0064517818304be3fa45f9925d17aa070c8788bc30dfe013c2ca8627025e05042cb88df111a45ca0d3c06503a20d043d98bd106b2248c0d3435983a20d043d98bd10662019492681a6868300441a081d080cb0744008833106820194157c78d0306257400182ae84cf261413340fb83061e3a032c01103a20cc41a087b3149e2af428987b5072e1ca45f986ff01f615b41b4806507d6024c3188c930e7645e473440fb957a2fcc37f8729072e2f4428986d106b203ea1b4cbd10da20d6634481a681f70fac5f986d101f615cc78d43418f66307a19ac0af003a184207dca7b14322a7c5508a970ee61c3431880fa80230cd400841b78bae16a41a0401183a20cc400881b7072228bc0c185d70b520b541a0825f24ba092c039804d23a6207c323835190de045410b43418daa060c3fa937900e600dc19dc81f08d61a3a16ac3910daa0b549bc925d04be1fd216ac073252a00da0dbc1d106621ecc008929317e62af45f686ff0d6206dc4ee8573053243c45e1862d00dd0a664d1841a836f03645e185fb13dd004600881b703a1090e65184bd098211d430e41b78f6621020c5c4bd1d7a0b52008c1d10f6a07443d98b1903a21ecc94983310022495c491818b176618c4527418b899a1dcc094cbed17e60bf45d940fb8d6204a2008c1d10f664a4c19882bd07aa2f445f98abd17da1dfc12181d10f662fb41988bf30d622af437f870d17a21dfc19d8f43176618a42b9890f17aa0a641be88c50b3e06dc3198445115627d407d818b00210cee5f68bf30d621dfc2c1862b0c622f544ee82f917e2445416588a90c6622c493284be84871ac437f870d0ee6380c47592a511a215b42b982310c6a22b445a89dd04862f5424b8fd917e10cd63da81d0866300040e8831f8f662f9a17ec6b10e1a04a217cc66d122102d6358890e80cb427c05a806484a31c4437c92a484870bf4060824322563f72121c25101820be422541d18486074449b8f6d04850c163639217264235ea171c66d199d0b863888b1485bb2a3c2058b1085ab4ac429b42d18cd237ba165c77f23d621ec88a42af8b521a3c3fa8266854b00045f342a390a21afa150c6ff1579090e1218bde853700048668dbf17750a5e1988ee684d719b465d424396d609ac121829b05461e745dc8a8d17b22acc4a286c30e1a48c44608f7722ae18cc7448296853700045eb82430f160a8414d91ed249a1f6a151cbb90ee232445468bd915661b0c38686ff1b9e48c2150c00117ae090c3c5829b1b7e32445878bd9178e2acc5e987730efa1c3437f85868537167c4148d2d092a264c3b542998e1a4442135c23f047909563588be0848708f40da823f8d92392211ec00117ad048648f81210a8a2f72090c12111da3572117c773176d089e249849b132507a63b887731649) (ReplayFast.packedGroup 6 0x97414189a7028202b410c853b23d2129c48489771ee213f44818eef03c615220a0c239050638dc0a08611041a08e40dc825d015a0a0c29d8cb11c6e05048f489a70a920c1c0928257094e25dc2af849704be0c0c967428384720bf418a82830d8a3dc2141c23904be0c7c90b82830c210c7e9de874f1bc50a0e11c80ad05050c5605686c91c8a485c30882839eb6050414142fd8472097c00c8de31e8645ea159c493259908e60be8239001a3dc211cc2390f6605ea11cc17d0f6e05f46fe82fd05664bbc11c42fda38e043417e423982fa378c1818dfd0472145a181c61105671b247b8423993ea08e415984a6841b1b1400c41679506320408e80ad02ce1ae48fa81e704190bf62c691c685ef1f4c218892713010b9e2cf87d31a5a29d216ec30d0632009a16ac309068907560f781d4856b0004401424d8e3e0dc43fb8cce81f7093407d4183801a060a024c3ab00910ac600091b8855f000470e42a58002219c5e8429b855609f413b41e98ede07a214cc01f26cd099e46b8732849b13a426b8f2a849717fc326423f983a455c611422d845a26fc515423d8e1a1e047bb88a7193a0f642324231848a25d2117c66d06520c4496b83bb00fe21f2113c59d0f12084620d85c1092a33d41544203889209220fac6f7214506de0828982836b1ec40c3c0010c05060e000885a82bb05740a8817a82ff3b041668d1a82fb1ec400c417b80023bb20a6c0011e09011e023891082731e943b3809682631dcc22088d0825b18a45c1412b8ee24762094c66d00fe32ec2828047061606648e3412182a2097c10d40ff81be03fa08ac721102903fe066839c81f734742678d2080d3038c872404984ee0d9420f401b8566037c00d4043a60610c200dc10b07390046657813109a6080a001c76f0825000600180ff0022000441087e88003000c02187b3131a18040088003000203fc4be8e4527463fec3f888fb0035010e00180d701a61954008882101fe3fec1d4800d01aa0324047808b00023aa41f9918500861e2c31293b50f2a25f472287f10037345c48c401181fe004400180d501a600bc015801b005a4edc034401180221ed407f80110092000c3d986011319012600187b3000225f447d894b1bce000c000897d274603ec9db857f02290046001801100921ec4090404980061ec43ca8003000225f447d894b0006023400087b112fa46b44498019276e3db408a40118006004406480d5003601ec046860f009104863f6898c8023004411f80031eda26c208ac96312a2268448e822f134903fe262800308be03fc3d981b481ff000c008823f08bd03ee4ca87930dee26da024c0c901ae03540698ea9124a0e6405d4011800600044be4003898a000a005c8870b75000e0058001000601243d9801101fe048412f80fb145e060c2eb925d06a635648548107019a309410b8345022a07d40be41218002000c02487b3002203fc15780fb8022000c3d980fb036e17bc11840fb8002000c02487b3002203fc3da86d101f6047e90b8f9081ff0b745f340498022307c3d98003847a01247d980ff047a1ec43c6800b0092004409681830006061c0bd92d5029a0cec4c940ff847a01247d98e49047a0124008811f01fe04b4005823d009200443c587b1024204a41b2839d22aa1f0c06884c307ad04a6096878b002203fc005823d00921ec409091f5212a338c34783150691048634382b11f4a338c0908365073a0c0c22b851d04ba354c1d8848d0642193a090c4a706920d0c053836b1276115c1d8830d025204e207fc23d0092004407f811f80321b4207fc00b047a0044095823d0f621e2c096800b0092004434392b105623e946f8918507e60ecc113811f039205344f6878b0f62161415883f307660fc40bf91851fce245407f93390eba3d6c90f8acb0c9a048454640ff817603fa08fc5851fce0ac412e821101764ce41ce92e917b62f745ec8709023d012600880490f622d9a094c495093a04a2118d27d17a10126024800b047a004411881878f1a0ecc1588fb107ee0fcc1868307030e115a118c0490766002c11e92170ce20044368878b05623ec425683f707e60c341839318840314bc85a41b7a4ea2f0a024c12d001608f4008806500921e340c192d500060ed43fa817ba5aa0ec41da876926f242a43f2820c809301243db41318402387c1008d6b1b5103fe54385ef151101263c5800b002208f407f8799036e05ec48a844d009242a43e18348809304c407f878b02f60ec40248ad0841b4b5c7ad41b79b9240c41a1417b80221e2c07f823d02f6000c347417b8016004411e812d01fe0ad40bf878b0d1e4b5c3b380430d5e1c9a07fc1310f16002c008823d025a01942f287991f4a072446e80fe8263002c008823d025a1e2c098817b259a04a20bdc0ab02560d2429f836522a904a64c981288263124c113849b0251019603285c10b7e1254298412d802206d2095d1f5137104a601b817b19c642541fa4117824e3c5a07dc49d1ee901963b28ec712bd004603287b500ca1ec400880190479004607d800b00ca0e3c008823d264e48643638015069219bc08183052592045a07dc0650f6204a400c80fa8253002c032838f002203ec99392190d8e0d243378671223e02ac08192c9006e045e3a8912f0ad20bda07dc12900cb0044005820d0262019407d8117049a)) (q (ReplayFast.packedGroup 6 0x3424c80b9003a02a44c4847f0f6200e435287490a761c6404880cf000201f413b82f5166e2b9419e8c6e807300442cf87b51272124424b84e50932003405c89890e8e35e400e82d5006e1ec417e8d610626481c0f64011803a1ed40548939053e0044282819b02de0c641838317213e437c02a90290e3220246a9860d0f7e29cc21684711e523a8439e82f080231ec414f800d21e200743da80a90a2624e416a830500223aac1008039003e015429d930d0e92358494e920700fa031c38a81018ed205dc31981ee807300443da8939053e007416a83050f62003487880a90a26029c23f81010d4a1d2438c84a501a200d42d584710d2e069c3198039261201f201cc71509da00e45f68c850efa0942080c011053e00743da80a904e214ec38c810104b909c610080111d561ed449c829f003a0b5418287b1001a43c405485131ac21294903803500fa1a5c38a863302ed08060088eab0f6a24e414f801d05aa0c140548f8706160c3418a8201094a09c4216847106061a5a18ac53b0e32427c08082ec861b0c2c3a4871923c61292185cf87003e014402a8f630a761d241764011853e003400e87b501520b544c28939060a1ec48788513014e11fc27e8501197a14cc05c8029003e01441f391b3076201f438a830b0a0e10cc5ab8d9f0ca22fb43528dff002229ba185c8d31eee18cc22284b4860f1ed449c850503363aac29d83171ac10bf600e87b501521c6478882fc86073aac00e87b501521ec418187191b3e033c6a98ea104ed0c0e31988191e923a8403e815f0e2a05da16ac0311d0502e63da801d005224e428284fd0a020f9c16a80b885fb16048e7853a85ab169432585050a020f9c4c48db10f1a20b205cc0b9131210c20b7c7b5127214140cd88cf1d560c643a1843d02dd0a7e7de81b483df1d349c841ed80fa2f7a0eac6c5030d066e2828437053e066c37681d503da1c740b78d61126906a63e98d4c82ef029c4698f7717da47ac5f841639c4a076a00ecfbd003a0e3c0da401d868600743da893905aa02ac0b181ef1d5602943d8830d061200dc6b080e5259606a4248926682c7188c3b492f31011007627e8163011e1ec400e838f096209144b98186803b0074280808f06920d0c055830d006d00760b1850109fa18640478031003a0ee45398d79086a25d4258939682c738a420782fd005205dc0b142fd9c524274310861d0ed216ac16a80ab14ea4d7c17e8389000209da17ec6210c3a16ac71482d501560bf216aceab0a764c3416a8d6082c713f4280816303da12c421182fd94ea10ac1a14163881e00a41d58501223a10d430f9051061a1d843b2803714a602ac1e9834902c644b217dc0011e690b660008b5e8507064c0c140cb85f6032c6de425da13e0bca12bc7b30307060c0bd424980020d2a11cc053023a083c0b042198ede1c0c7c14213895e2972101c16d04f1006e3d9801a83f33ef422941e18df20bec1d38202834f34dc32640af803a0ee43d280ae834314cc1094197945219820a0c5ff1e1103fe3b786fb11a5029e053814102e20f5467040a78ba6029c192814100462dfc5ee8171074e174c05383250282008c5ed8d0b01fd05060a080a7064a174c0cb80a91289065e4a2817102822dfc0b3c5050f4211240b38707119e1bb431982f51fe642e49bd417180022d5207fc2fb01971c2c3ce87a10842092442c875311ee20c2053c141014e2acc2e9800117be01f47be87f925ea0f7c3db8e77006a00cc3bc40a7814e2aca054c4690045029e4a287b10ba6029c0a081710f6225142e98141014e02b403c80cb1ee247a42538f5b00d20d8407f8977006a4554054900082e3079c7b88c80828321dc5d540a7814e050430240a78ba602b405381708283029c2e98141015a05c60b88197069a3d240d380ad00f214bc84e861d0ec21da4255801f1ddd065e03c8cb1238e11b427e84a5015247a42538efd112e08cc4bb41718ba624e46ad8ecd16ba129a0a0c0a70e3e0b64000800d0a362d8c5918d870b0a1e041d186690d6205044308a5902e218cc0cb8d15034105066c386b104860504364915f1ea601445a641418d6229647858bf502823002053c0010aca00342e981e103f20d241a180a7071907e649c800d0ba60ddc0fc85910eca086428288cf065e15748e342198f3a1e6c52c860516c62c8c6c3878107461c3433286a710d107e630e92c50a162d720f0c5d30c6605c405685051cde471c22c855b22da19cc05441718f3a1e6c52c860516c62c8c6c387810746199435384dd22ae23bc44f88cd1ace16d42908ba482cf1e043d084490f5623bc429937b07f242920a0c79d0b25044e358834a80f347a40be81411506320408e81130116129c7a1861102ce4a3c2cb868f092601e401b830d03f1059e2538361028232040458a83023a18447a1821902fa044c0f381e1064605c48fa85a50c3601e48e39155001a059c0009062843305f40a08a8319020474045876123d2129c30883610f2e08640f0823909fa2d743684239a38e259c30e421982fa47a40a08c8101162a0c08e875f21ee1a3c2498037061a129c30880791e86044c0fcd00503f203fc00681c702cd044e089866d21ee4e8c3fe80368227124c0894141828205f410c87b6828305049d180ad0cbe1d0472c830b04c108660a0817d0aca3dc20a0c23904ae) (q (ReplayFast.packedGroup 6 0xaf4128821c839b0af4368406b82e201ac1ec82c1059e0a3c15e8e93039a3a6c1b287c280d707f403582de83fb094415e81fd043b271c0c341fd857205c4000826703fa0ae46848171080a0af400081bd197e3fb41538453241a3b220fec2b91a1205c42028403057a000471682d7268206f472a8fed1b72114c0fe8ec9007a48342a1821d0f310b5e15c81710002099e0fc826685730b7c147825105720b5c0b882bd00023ef47498453020e1cfc45e83d285731b0c58b428f8f620a3c36f82a982e210142018e0f13dd0a3e0b88251080a46620b8c1710f660af40c388d905b1094612883bd05070af413ac7b30259094615e8200845707c4153422786560ce47434225967214420d9c10b12ed068e5908a2b01262a920cfc1a3033e06cc66a420f89fe1b2c37440b9a2fa02e20acc1590002083c4aa8947080a0034490420f82b2000420089548313355c3ea415993161ecc4bc4139862224c409c87df0dd9052e3b285a30b3e168418384a1121600da093c127000201743c8918d0305049e3c8816e8107020c1ff89c70505020e14187b302e1015e02b8edb010614148254097811a023c06a80d70d65014e054841b0fb2134404b80d9092a1ed4029866d01a64e940a2854d08b5034e9d184fb006d014e04b87b5083612543ec80a90002167403e82b901a6014c33081971f8620e4943915b168a04642b38fa301d2483469284e91e7d014e000809701b2106c15c924300fa1ed424a84d10fb202a4112935304563e5c0c4871f01d2260490680531e71034e04b800101b2106c15c87b5092a13443ec80a90c66191c32c822b25a201f437280db01a606244c08695241a049c45c908111de1e043d7830b16ed049e65284cf1941034e03e8089035a1cb44c0920d01f5025e3da820f1b8e1f6420d859d012e0fb429780d305863f4c0cb40d38836083c04b852f011e02a46e384d10fb200042ce8825032e049c0c188731c49025e26887d90152000404b808901a619140ac82c9024f1d9c3af86750a46052c0934159800202a41078dc70fb2025c0698647045613443e980890e5a0bdc22140d3841e106c29a87d30152371c3ec80010b3a19840cb8333250e456c7d58b4502323e8c13a8442812f0004054820f1b8e13443ec841b0b3a14ec32c813301a641d404b807c81a7083c29d80a91b8e13443ec841b00021674099907522ea025c0ac808d01a603543eb897a82b3083c3e98001060a114c1474097812e05644bd86ef061e06a2107c7d90306055c107816e812f025c3b3868c841f1f640c18157009e432400080a9061a106c907806d0f6a07b412486290dfa22e446180b50299062608c92b3136625d4936834482b711ac76d4149855e094459e40a99fd202a40c140c7815a062465840a988363fa43ec80010b3a1e24154846b02923fbc06381230f6647bc17e83051b7647a411380a8818f3fa4000859d01164b943ec815b0292083c18b8789083617a423580c7006d0c5e7f48182862b01b431f8cbd2182065a186d16b00ba291a185c70b1746151c5bc4307806a19d41834303811a0c0a183c30f06050c1601b898925e50c0e375865b0ddd0bf601b91ef02c1052e339814b19ce05641b68fbb01a61ed4329423d875a008a043c6650d5a021a0b2c65701b601e456a40ed887e03b2028c5c700a22ff2093c23d024e05947e292d10b3a24ba11ec2ed02c9025604a92b109c100ae015934881ff425c1e1823d01fd093e26084c3006a093a138c00d04e10b3633c923904be04847f381510b6614d410a80270c2e3092163c2fd058e0b3466342fd998a0b6c6f242ed8b3a0aa20d1cceb03463772015c0310056351c89041e383c61f9c05f8a610fbe1baa076c66501d90b5635d8177193908361068146844f106c4d18226853f1ecc6b240b98172360a13bd3b508f506be31481ae84e30004407425d80024982128c001219d08e631393168403000494041ef927e029a0f6c001088d077602a88128163023405841af8dee47220d3c66911fd066e21484ea82ef199437d870d11de23c4479889f11561f1c4368f69098e1cd20b7c0011ef904b6546800126862d52080c773087e1bfc46f40c79b760d1a05cc0111eb102a69a38eda813f1bec3868af30b6e1cd2048c70b11d1018e737859f0fde08e43df405380fa1f32027c0010aa100a63b9812c803b17dc52e4011803a3ef4048805300c6007c1d891b30022186401440118122014c00f801d00c60ec418e87b51272004404f8fbd009e02a43d885370af635846a492071f0e02e40f79065035d02e62d292668123004400e87b5015224e4282816f0afa3aac2d281ae80c7013c3d88fbd21e200743da80a90a26004449c807d00a6027c03187191d5614f43a4874f1ac2427c19a871501223e1c1b78101085d0246176818680c71ed449c801100a6027c3d8801d05aa013c7de80a909fa018c0c387b5005200841f380910f6243c4053851300fa1c5445c88ef0c662fb43be838b0f5a11142198f8703ba060a04fc0cf019a027c432409192b609142834063860a061a029cfbd002200743da8062809f00443d887ef012200443f787b10172014c027853f0e921d3c179818681731ed449c80110b3e15f400e8063815202e4031409182ae060a008cfbd002100e61c08182802306d43da8939002212442cf849709ca) (ReplayFast.packedGroup 6 0xc74334872b0da206f427888250132133c7ae41e58b9a173c1ca40af8e060802055c3a50746079203fce871aea0cac747406780fe023c0558533006e019c08e80ae865b0ee43e541c180360702191c01b03a9051e3da82ae802b00540a3814e82c700d40b1405d98aa060a004c05d0011070602e81c083e701740f941a380ba068a035c05d00d50c8602e89ee82cb01740b2401d80ba0072109c05d04250c7e02e882a863b01745f6423f80ba08fa0e8c05d03a1082e02e820a863701742d7417580ba05d2186c05d178508b602e822c82f301740bc430b80ba1b920afc05d02bd087e02e821e860f0174266422180ba0882132c05d04c90c0e02e871481d30174074430180ba483217ec05d16850bde02e872281b7017406d42df80ba4a4a16dc05d131d0b6602e916a85af017432b42cf80ba2662166c05d12a10b1e02e891c858b01744c342c380ba2632160c05d18b50ae602e8b92856f017459542b580ba2e22157c05d17bd0aa602e8bf285430174566429d80ba2c82147c05d17650a0e02e8c2284e30174607426980ba29c2133c05d1441096e02e8b1884a30174582423780ba2bea11ac05d17e1086e02e8b5e8403017455e41fb80ba25020fcc05d1745079602e8b4a83bb017452741db80ba28ea0eac05d152d072602e8ad68387017455241b780ba29da0dac05d1455053602e8a948297017453f413f80ba2972095c05d1469048602e82a1049103de4fa81ec81eb06d40db40bf8b3e07b2019c03500661a7a02ec00100b902b62cf85a10eca0c0c0a540679022019a03ac4ff0e3615ec2b540638c3a07b202bd05103d901560ed859f00c6015c2bb40259fd2054433c825f25f648e40908055059a0772004c025077a05ec00485b305610026012807504020ef40bd8de704be00246408485015a077c0f380bf0af226b45ae8e50817f0b0c6124009877a00040bd802504021ed42d8824917ce379c192825f003607ec027848f017e309431980f50386191424f8b5d0d7615cc00480f711de2dd207ac25b038502fe1de8be7009e123c3da82490ada03d40a6407597ce0ef405f817b03f201d415840bf8df601ca03ac00116be000490691a117120ef43c08be70ede122c3da8249027e2fc401381f311d5009e313862d03da059c0274025804a08dc1de817b17ce0ef41009225000204ac01340738f6a0922013c25f0dce379c10d82150392077c03a8073009a009c0f180bf0c7a0b7464b87c903a904ae0a882b1025607b46b181c282570544158812f0ede0942012c3bd02f6097c0008be70ede05d43da920d08a608d40fc82b1004a04bc0f2812b03da094631388cb1116122c11c41e5877a05ec0fc82b1038717bc152412b85621ed411a8be70c7e01b433084f10ada070c027812b0c5a123c19641c38f6a1ffc110402584be1764625821523c2070c0e481e5032201343ff802483f34bec0fc42378f6a08d20a4c2b5001a052207bcf0d01ee399a0aed0691db5049e09387b3178d049e13882a480fb114c6b2814280e300d4017834080bb01c402e85f9020d017611b805d0f22057411b812700ba01f43c8818300ab3f9c090825f2472379c2d9876507da015486f82150dde2ff433083190c2d08de3c8831b055d08764958a7283db07b43d98bd2840705dc8ab41fd891603d20fcc151189507361d581cc83e71c345f641ed83da003400d8a8a80ff19d40188319076e05c403f8fe283ab1ed412f86610be215e41458f29058a1f9a0e6c85f030507060068a94837b1ac43608bec836b1c440da41b798fa1c2c63f41b58e1a320a0d5c773161d05fe0a886a082e30edc44c4143822a2f2c0a1869882db336c0ff8cb282d308dc936415985f6061a0a7c001002a0c040da4015802a39147d4814e82a72d5c613884304d2010c2278430829f1b1c0ea4015802a1b1c362801b1529050e33e8612820f006c543800d13d60ac207dc1590f7501ee0ac902e80d706ac0e089ee80d30dcc3a181988037000400d82b703f9006e00d800103f207f200dc171080a094400d82831631006e03d82bd051e01ac034801b207203ea034c069020e0714633807a820f01ac03d82bd051e20dc07d8107029e1ecc46e4107837a01ae15e806b051e1b4c0b88405057a100c4f7807b020e06dc7d7410780f601a414782bd01f607141cb8901029e054c101407b82da05c42028169149e0af40c3828f17e60aa45e1862f0ee21e0420189ef00d200040e181c71ab2054c0a190a900f645ec85d80cd020e19841a486330c7e2af40af81f30dfe4204833920c82d30a3c0b482bd0d9e01aa0b4c1fd051e1ecc5ee82bd051e06f40b480fb02e207340bf4169872e26ec99c82c102d21ef47d741cd82a60af485487b300f6041c27c834915660dec5ec829d0e1a3afa0bfc1bd00d2070a0b6c06902da05fc0dec7b302e2100c4f2417f80d205b412881c3029e271a0b6c28f02e2101420182bd13de061c0a781c12152176207dc06902e20b1c1ee83db057101a60e68171080601a43d989e480d307343d9821d03fa000415e81bd04ce0a3c0b6845d039a02ec0348725123e136c14f80fb0ca205fa0b6c2bd03fa099c147806b0d9e05a6707816d1f7a46341e9930502d10b066cd8c30857333f416d8eb684cf0af4147839703fa0f4c15e8001037a02ea0e6c06b051e073210ec3d303fb)))) (q (q (ReplayFast.packedGroup 6 0x1642ce842500ea1d0c0348851054600c40884075884a3ca408880b1100d016604787b7000e0054011824b031601d404787b7002a162c0118059003e19d40b8831903be078c9038277014605fc45b40598b160162091c01b0295028605080a681fb1fc416640a1802a008c0f081ef0141023e0e6808e804b00940c140f7802a07b418140998cda1a3c24d80371312026418c8fb0819f083c16440b38e221df4168907711d5028608b80bf0246045c101817119ba4a82034d1b510a2278c05881e302e1013600a8200802700340b74007822e162c00380f7002605c4101804d0ed203042188435006e0dac444404d840605c400a81c9036219740d38217042a094c026803702361b9c07383208027005400987650ece1d7c6d84013800e03dc00a8013037a06c43b48431086a46cc1188fe105ea11143da8069017e4702009c00701ee005400981c92466197410b825301fa10d40508989019e062405940fda1223f840c489751301004e00380f7002a1da408984352366144418982dd1fc209840a4821700261a3a07bc7b502c607240de876909e2068c218823502ca11148fe831c800f0054011800701ee068c0de81b10ad21b8a003c007086a10cc3b3939a81ef0054011820302e2084c10b821504a628244c48037086a03dc08d86e704620c8407e80e6842727fc0c142038226066c0d841f58f6a0aa209fce01117616640934015855e005409f83ab011d04fe00a82af079a023e004825a80d308d40a4831d01d21df423140159f7a05bc04780151f7a096c194823500f207b418e80e9051e19a43b9834f00d2049c0298106814310d42198245073d023e00a858b022e023c3db813f02c61974129821701420394184832d086a165c3b483b7036227b4347408f822e06f407b81c9011e1d9423c81f483f31ac439b41f5860a225c34741ed82ca005492c41bd822e06f20f5c1f32719056654e9362800b07ac00281e703da125c580815903ce11fc0fc828f03ea08020fcc1ed03a107d600c856d1cd207720f6c00d063a1adc0a641eb8f62001458081eb17d61aac5f241eb8e5600142c284970d76095208fc0bf0b8100163d981e704ae127400286a5023d079e18e86ab02910786314827083b71ec40a641d7817e018a0eac3870639074e2ff85148393187c0f641bd8c4207b20d8c62303d9069e28281ec8347142c0f6419b8a1a07b20c4c50103d905de0f581ec82c719040f6413f8c8607b2095c64903d904a631f81ec822f079c0f641138b5607b2060c5ad03d9026613d80988043008408b40bd8aae0892017c02f02c501c600d91408043008403840b5801a2a4a04cc2ad053502460008112810310ec0f0407f81c60b22036c4f30c6a066a034c6690efa069c279859511660f948ae91fc80bb3f9c0c140479246060a01fc77303463252019c3bd0561004627a88f51061003e01f82af00220c2c47d859f001e1f64268841b25fe01b431f831500661b743da80470ab220944c48319032e0874034932c801f0044007828e803b01fc00e8d7f064e361200ec227052d003e00882af00ba1ed405e803f061606f4121831d0e1a1df4007879d0c62099c09f82130ae602d42c782bf1186231431986390c7621fc43a88ab097e024435184f10cc60d6c347847f09de14a400e8081057a0dec1cb86d11e25024618e8213037a3da202ec2af0f6a011a02ac00d03a9011e18e81490cca0044185803f017a1c34785812a802300fc1578047055e1ed418e805502921aac04c801103da18ac18f82028023026401f831d00aa05243558011001e167c1218259046a03a402e84af03920ae40d884c70121026602a8011007e0c743ce879b03f209a41608bb7095e07b4121825900bb03a438f809880ab495c01f4011807e495c01f82af0022011e6e381ed0c560772008c03f063a0524355800f008e08d402a801100ba090c074871f013212bc16081c9056e080c148863319f2206a02ac1ed0c560c7c165813e808f052418e804703da18ac09f81ed0c561aac157863504060302023c03f11f600442bb805d00aa148c023400f801e00fc15787b504d218ac0f6805d0491026636681d31eb9003e094803f055e0264029831d001e06f40a482d50406111417381ed0c560c7a094c2af01321ed418e803f0f3a0c2c3be80bd0e1a04a40de8573016a163c4618633113e22c425f871309e205240fa8167845e08d2094c2af0f6a02f401f830b025204ae60d8149063a080c3198b2682530abc3da877b009d02f613486310505026604c8147017a1dec0ee8631009d02f618583cf007d026615780bd03da18ac0ed809901831ed4134409983da18ac18e800f117e05240bb82ff013102f615a82af0f6a00fc000845306020c743ce80bd046a08848fe84f1031102f60b3821a81330004095403f820e18bc0ee400f855e495c13286790e561e7418e8183032606f419582bd04d604a411a871f0cd2026417c818b0efa1a7445488ab116223140608e53017a1cdc17a84f10ada0ddc29d8ea5001e34d41a1909e801f00fc0eb832704e6003a17cc66900da13c43be921b1ca5026618e8669037a099415782f900da13c4267809885f30c6c18e412982520be2135c70704d603a2195d2570e561b4424080e90e561b440de831d055e099411a871f065601b40c58f5d06370c6c31782128657) (q (ReplayFast.packedGroup 6 0x8c0ab8d6d264e061a014c0d9002e0014020841b092a00a4099809b107e156c0cc81290b12238c3ae80e9033e071c1904029802e00a40118157009e15cc1244029802e060c00b8041000a106c24a802900a6057c1838e471ada11fc0078157007e016c25985eb007604a4471845880b70c7406d8047849202440e8806e8077005c3198569025615843ae88df117208d444188ef035e08fa017c11d050e21c40b54029802e0c5a002c017000a001c002811b000200bc0aa841b092a00a49d1866d006e081c18c8ccd05564c9c171402980020014017815501b2046c00b8235005219c42cb808b007500a60008005005e106c24a818102aa06ec0ab80d90236005c2ce80290116213c2ef85e1083a02e428880bd0ac603a40cb821f016d00a600b823500020014017841b092a05540dd8157001e036408d859d007600b475383050bbe17841168e4705b60c7402b81d3008e017c02d80290369017e14e87730165016e2798093196a135c6ca4047802e070c01482a08077106c24a80170b3a2d844f6808d059e0b1c0d884f3007609e40fd403b81fa1dcc062402f82364b948b8916f20ce037c14c8161093a4b5c40281728047005c0c14005800225ec08d841b093a125401b805b000a005c3689216800b005c01d841b092e12741e6802f1fd205e4007805b02361254002827904b6034c17a877301b6011a002c0170076106c24b849d079a00bc7f48179027a003c02d800112f6046c2cb8307000a03442de87750bbe0c7427c805702821d7411a80e90cd2008c3b9830111d5001602d841b092e127401d83cd005e06ec000897b0236165c24a8037000a0a1417483610735001600b8497060e12740178fe902f204f40078181000225ec08d8597092a00dc13d82ab063a0b8c072823501d21c7c33480230b7a1dcc2ef85e100ae074c2b5856d000a380c02c402f800220e408d92e522de0584066802e80b7005c20d800112f6046c24e8597264e00ec1e68186807700044bd811b0836125424e80370b2e125c13e803b22de06ec02d868b0e964c9c05d81da80b7167420d8497093a00044bd811b092a00dc3b18597007645bc7f481f7002e30dc0bc800f037609f4140830700820c04345831d137a1df4174810f265a074407488ea8083005c3db403b8ec6000441c859d019a08ec0c08159005f02a47384023846a08dc0e1825105c20202009c175002608b200bc7d900ea1e24000801705da106c0ad859d0b7e00043c4801705da008c2f3916f01c21942011c7d300021e2400b92d105d9005e3d987b101420c940a281550b3a3f9c04c80750f12000401d802f08364c4c6f18181037206ec0d4822b04de36ec77e8347068609fc0d0810316ba49b42a08a6102d606c401188570b72005c020829f19b1010602d84e900d238ac7188e431c9a4dbc07883550109005e02f805b09d201a407880170c163d9479d8f030dae010200bc017226a3d8202fc05f002e44d469e405f8c16344c68380711a45008e011805f099e135c6828d2100e2344202fc05f09d2340468e80711a19017e7958ed300e23bda01dc075045616140508325028a05542ce8fe70326026403a878900020af40fb841b13da056c0ae8b2d026a04e42f4871f030206e40dd8279014610b43fb842720522d742a0803b00be32cc2748d9680bf133c26b8cb68077008c01d8061099e135c6748d051a42350407581ff06ba03ea01dc03b1a5e340468e8d3519ca03e402f835d02da03ea01dc4e9007607fc7354023804639042748cda8047133c01140a3845209e2050c1550b3a3f9c04c80750f12000405087b10f661e64352841b08fe02c4067815b0946483c2f185e908e218cc0dd82e9049a1ba42898ae7014602d400180f5035617b470140cf8162167404c878901421ecc3d881451fce00bc6f19313035206ec13f82e88163106c23f87890f321a943d987b10b3a3f9c04c814502aa01d40008377048e3e64909926d021e02c401781a9027636ec2f18ccb14c203cc573853b09e2033c5ee80ed0e162f6a076c737109a230c44f886d18e1033e6c080f51e62133c79f40b18f121ec40878377083611fc3cc86a50f6616747f380990a26055403a800102b6128c90785e308e21ba431980a3016202d68ff8a6904da28ca058cac7000603d40d588c681472b1c28985dd00062f92050c2a700ea07c204cc0010f12383c3ec82ed0b3a106c23580990ca101d603a878900021674108409981c245bc98940759c1e218413a40699cea39b43058e1e808f0c74023823480b30ef412440558416005416f404d8dfa013a011c4d719bd006600d801900aa013a00cc01b0e021c1437e81490032003405a820d036d006638081490dfa1c140c3824905f60802003c059002601a400c8001000e008c18686270ee2162c02682a904361bfc465888b055e02640a6800d04b60ffc190825f0dce01d414784870ae608e48db8e648133000410d83fd011f3ef412d40758cda02642818493019d01a60038023061a189c3b880f700b2234c4578f77046a00042ca821b063a3d7c1d0878480b300540e682de80330064009404781d20b42011c013002a05f43db8047002649340c14013863a3ef4047801301420524026825b0d5603b2009c31d1f7a023c0118013014e0524026801505be021c0a64023811e1edc00a858b0046) (ReplayFast.packedGroup 6 0x17bc5dc403982863d4413181e51da900de0c8807c806700f4018c115024d00be771848b1b01001e15380068053392400340278d92001a012c799000d008e145823c803b001c0088001001a007400287b3054e029c352812d161e2f745aa8bd90d92008607f8bd6803b001c008800d024e17bc083801700420074004812d17ba2f6436486b11ea900860038127095e1ecc5ec401d800e049c2f78107002e0044000800d19521ecc00dcb0f17ba2f5c5aa8bd90d760b4c3c0870d074619942e583828033001c0d282a71c92093a009c0e101a2038c2ad8012802f00149588b948017002c125811708621da40d8401580620d8a009ca8103ad0036004800d00362a32008c7b1000d003e00d8a8d00131ecc003c0070012003c71a800f000e00440098015015a017200ac013000e002400780110cda3b1c16180210306019401880d2802300240039257046a003c00482af0f6a00440038005024e0aa4147806d017e005c01080150b81005e00382af0f6a0aa40028127046a0a3c03680bf00b9003e0e0800f00260a3a007c14705be080400b800f03b9005e15487050c6215cc023831c8027002492b8006801f0024003818306b205ba004c0090292001c1478701001e00440098029002e02fc1b34013800e003c15785b30305003e157802504020524007815f0026003400c814c802708040af825b02920a4400381dd001e002414787010ede030c17a80270292002414787010ede003c469888f000e00140938769017e292c31a80292396073a004c0070012001446d40098012001c002801d0022008c009802f03ae12f400b402f8f6a002400e80110292016437d80288047002400e8011000e001401191a5002f005c15a402982921dbc0038005024e07745db82b480471f4c003401d8382001c01480050fa60804011808d0112032406a80d71c120e6c89f801c80470524100800703061f4c004815f001e00146a38001054a380412d802301ba19d489f8017056a0c6437784f1034e166431a821880470a44381800702be003c3b78027046a001c00282a502be003c05f86350045002600480071d76096a012c007004a0522004c009055d00a60098007000a0ef415284af0639009e3b788cb108e17042df812f08fe00a41e54017800e00140e082a50002105c1808017104e077200bc001082e114c1808007000a0704152816f002e18cc02b813d0229005e0038001060200147008845000e02fc0c185c1028a005c0e082d9000a0004700800f02921dbc0138943009d009e3b781a7046a1bd4011d2a700e5002e0058124802b02fc00a400b81be3fd2003d2d9055200040038013020e07740058201043617bc01181268017004c000821b000e07743b9800f001600440f582b4800f00040038013077a0ac400592d900260ef402a80ab056a0c040178773077a0aa410d8201019608d40138781006500be18092d900260ef402a877300160aa410d8781005e0a3c316803383e623aa017c079001245ea00cc0870639002e8bd81f50e56002c00c81210de608d43958307000e17cc17b8e7680331bec0a480790031002e37f82010df60524379823505ee1bf4005825b001a0c8c33690f7056630c2005c02f00160972017c3bd0099002e37d814900721bcc11a82f70e561e74019802f0b2a00040ee830125ae04dc18e847f001500be33690f7034e01fc3ae86ef061e00bc01d8287022600da01dc0c102ee018c34880a50f9100be10181b1018200da00ac02f0029005e14381b0802b06c494d81c88023051c0008011206600fc01d8119002a004400b831100920cfc0b4926d077215bc1208991035a01aa01fc185002100ee008831123a224c42b18894802f0c4404b803b0ece0ee4377803f0866061400b80cd013a4d740cd8988807f0c4401d87670dde4acc0c28017802e132a01dc31108ce25849368342802f140c0334011800208d4154870b007e001401c81490cce0b5c3b78015001e380401d800d04b60b640ee813111a6232c02292a5116a3ddc27886330022005c3b4813f00c500ee01c81490cce1dbc00a800f0082234446988a3116a3ddc01d825b051a053201fc03f008300547de82d8807f00041548039029208d433382d70ede00540078325082e234446988cb0f46228c45a87c71eee211c445880d0e1613d402282f50076096c0ee828d020e005c09b83cb05260a2401f84450866072c1ab820508c2088c07582c51a0603bc39c403f8ede23ac3aa9166807700341d580110f02048a01cc08f00020ef40a7801505b2096c3b9800f007200ec3b388b91152230c124822f0d1608d418e86a50cd23da426788d48073059c01c825a807708bc11a801505b2096c3b9800f1172234c47788af1ebe0c7201cc6f3066d00a63ad85a680471bfc3b983bd045a003c46887c711a63ddc080880b1196211c395800507460ffc16282fd0796008c1bc8339063a08248ab807b008d008e18e870d03f1005e3ad83a10eae0042009c1c104b50016002801703ce00140118029002e05ec20d847f1fd2003c3ec8149002639147128039046a0b6436d40399c8a0c3c29183470a661bba009c029000a005c0bd8fe9083611fc0a480af002e003c002814900260752014c0170071008e00b80050292008c7f4841b0702003c23f831d05b20a3c3808386800b1f6400b80050052))) (q (ReplayFast.packedGroup 4 0x2c00e84cf00320086004801b961e1dcc00d40198d4a049c0028009014e00565878bdd16aa00845ec400b802200248b64003802200240018dfd22da00240018dfd000e02542618105203e012a001c00b000600943b08029000e00240138011002a02542c28ebd069a3d24086916d033a031c071855d1fce00ac49982bb006d005601280090ec206fc2e0803b000e049a005c009005200943b18003002a1d840038027002200342338431085e1c7c11987f705de041499e81bf02a617040058117003212a40f480238036049a00cc009000e2f6476a8635024d005622992b3023225fc0b48043032a054a001c0250ebe00a400480150006114c959811912fe22943fd4003802a00943b180290022000c21784310fee08cc175818d03650056012875f00520044087824d05d5000e0148007001200440018247031a042c7cc90ef1bd200542618022802b01dc00a81908007003401980250ebe1d840148009004e004417982eb020a01dc0df8019106a170437580a715ce000c01680311f4e0072001c4d91b0200bc7a886ab000500c60038030806700943b18029000e0024008800d031e44946fe8fa11bd20bc40828295108610c417582bb006a44fc0418032805b139c2678f2e804f009c94280248047114c01c401f806a00b400f80228077) (q (ReplayFast.packedGroup 3 0x172400080270022003400c400b801a004401380090002133c00d812680070004004800b014e0044013800d00061a9400a400b80120004012800b0232004c0108005000637f400b811f038a092c17281270b9a259200bcdfd02a2309a009c021002e001400580d700020464012801300523f0c028811f0012049c613824b095e045400f8f50802700040108005004e00442698127095e2f840098b72805300040128021000a004401484cf003a049c41f85cd19a500a601080050ba2049a010c005004e004400680010042049a009c00100160074009800516b2049c31a84dc804b00140ec400b8002000c0138011001a) (ReplayFast.packedGroup 2 0x3c0008007004e002c001800917b2001408381fd17ad000e0048bd9000e00740088009069a049c75e800b004e003435884af0e1a004c00181090b1a157465580228027049c0088007003a00241a69351193e170401d4003824e002c0038003004e418c07389e9013e279a005c00900222f72003c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37786 : (runProg 6 (evenMask 217) (s37786,get4 s37786 0) p37786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h48 h63 h64 h82 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z657,(R Z4869 u48 48),Z657,Z657⟩,⟨(R u28 Z1398 28),(R Z5718 u48 48),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2296,Z7267,Z2296,Z2296⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5102 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1715 36),(R Z5855 u115 115),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2582,(R Z7498 u82 82),Z2582,Z2582⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3998 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1047,Z5336,Z1047,Z1047⟩,⟨Z1902,Z6811,Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z7677,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z526,(R (R (R Z4452 u32 32) u96 96) u115 115),Z526,Z526⟩,⟨Z1205,(R (R Z5515 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2072,Z6976,Z2072,Z2072⟩,(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1469 u61 61),Z5748,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7314 u82 82),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,⟨Z938,Z5190,Z938,Z938⟩,⟨(R Z1760 u100 100),Z6573,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2637,(R Z7540 u82 82),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4139 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1074,Z5371,Z1074,Z1074⟩,⟨Z1935,Z6851,Z1935,Z1935⟩,⟨(R (R Z2873 u115 115) u127 127),Z7770,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u28 Z554 28),Z4616,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1235,Z5582,Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z7038,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z748 71),(R (R Z4982 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1519 62),(R Z5779 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2429,Z7378,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z314 7),Z3826,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z972 28),Z5259,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6746,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u36 Z2683 36),Z7597,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z467,Z4248,Z467,Z467⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5410 u115 115),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1977,Z6877,Z1977,Z1977⟩,⟨Z2911,Z7796,Z2911,Z2911⟩⟩,⟨⟨(R Z593 u92 92),Z4743,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1291 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7125,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,(R Z5031 u115 115),Z799,Z799⟩,⟨(R u1 Z1666 1),(R Z5819 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7459,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z331 71),Z3875,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1002,(R Z5294 u48 48),Z1002,Z1002⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6784,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2757,Z7630,Z2757,Z2757⟩⟩,⟨⟨Z487,Z4412,Z487,Z487⟩,⟨(R u71 Z1158 71),Z5456,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6900,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7836,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,(R (R Z4829 u32 32) u96 96),Z629,Z629⟩,⟨Z1358,(R (R (R Z5638 u32 32) u96 96) u115 115),Z1358,Z1358⟩,⟨Z2235,(R Z7206 u82 82),Z2235,Z2235⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3449,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z678,(R Z4878 u115 115),Z678,Z678⟩,⟨(R u28 Z1408 28),(R (R Z5733 u48 48) u115 115),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2308,Z7276,Z2308,Z2308⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3708,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z873,(R (R Z5118 u32 32) u96 96),Z873,Z873⟩,⟨(R u36 Z1724 36),(R Z5863 u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7506 u82 82),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1051,(R (R Z5342 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1909,Z6816,Z1909,Z1909⟩,⟨Z2826,Z7699,Z2826,Z2826⟩⟩,⟨⟨Z540,(R (R Z4462 u32 32) u96 96),Z540,Z540⟩,⟨Z1212,(R (R Z5519 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2079 u100 100),Z7001,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z719 7),Z4949,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5759,Z1485,Z1485⟩,⟨(R u62 Z2356 62),Z7326,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨Z291,Z3786,Z291,Z291⟩,⟨Z943,(R (R Z5222 u32 32) u96 96),Z943,Z943⟩,⟨Z1765,Z6633,Z1765,Z1765⟩,⟨Z2668,(R Z7555 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z4179,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1078,(R Z5383 u48 48),Z1078,Z1078⟩,⟨Z1947,Z6858,Z1947,Z1947⟩,⟨(R (R Z2877 u115 115) u127 127),Z7776,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4652 u48 48),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1265 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z7063,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z758,(R (R (R Z4986 u32 32) u96 96) u115 115),Z758,Z758⟩,⟨(R u63 Z1566 63),Z5784,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2438,Z7387,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z318 71),Z3830,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z976,Z5264,Z976,Z976⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6755,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2707,Z7603,Z2707,Z2707⟩⟩,⟨⟨Z473,(R (R Z4264 u32 32) u96 96),Z473,Z473⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5427,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2921 128),Z7807,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4771 u32 32) u96 96),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1305,(R (R Z5619 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2189,Z7152,Z2189,Z2189⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3627,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z808 u96 96),(R Z5038 u48 48),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1680,(R (R Z5838 u48 48) u115 115),Z1680,Z1680⟩,⟨(R u57 Z2518 57),Z7468,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3879,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5300,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6788,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7637,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z491,(R (R Z4432 u32 32) u96 96),Z491,Z491⟩,⟨(R u71 Z1167 71),(R Z5488 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6926,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,(R (R (R Z4833 u32 32) u96 96) u115 115),Z637,Z637⟩,⟨Z1384,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1384,Z1384⟩,⟨(R Z2239 u108 108),Z7221,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z689,Z4892,Z689,Z689⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5738 u115 115),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2320 u61 61),Z7281,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z882,(R (R Z5123 u32 32) u96 96),Z882,Z882⟩,⟨Z1743,Z6005,Z1743,Z1743⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7516 u82 82),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,⟨Z1058,(R (R Z5346 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1920,Z6824,Z1920,Z1920⟩,⟨(R u63 Z2836 63),Z7712,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z545,(R Z4528 u48 48),Z545,Z545⟩,⟨Z1224,Z5549,Z1224,Z1224⟩,⟨Z2083,Z7008,Z2083,Z2083⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z725 7),Z4958,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5769 u48 48) u115 115),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z7338,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z295,Z3803,Z295,Z295⟩,⟨Z954,(R (R Z5238 u32 32) u96 96),Z954,Z954⟩,⟨Z1776,Z6716,Z1776,Z1776⟩,⟨(R u36 Z2672 36),Z7571,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z452,(R (R Z4201 u32 32) u96 96),Z452,Z452⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨Z1954,Z6866,Z1954,Z1954⟩,⟨Z2888,Z7781,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z563 28),(R Z4668 u48 48),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1274 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z7089 u82 82),Z2136,Z2136⟩,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z5005 u48 48),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R Z1600 u96 96),(R Z5799 u48 48),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2450 u127 127),(R Z7405 u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3839,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z981 28),Z5271,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1824 36),Z6759,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2717 u100 100) u115 115),Z7612,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨Z479,Z4308,Z479,Z479⟩,⟨(R u7 Z1137 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u118 118),Z7822,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z609,Z4797,Z609,Z609⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5623 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u44 Z2198 44),Z7170,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3357⟩⟩,⟨⟨⟨Z179,Z3649,Z179,Z179⟩,⟨(R u1 Z814 1),Z5054,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5843 u48 48) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7477,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1021 u92 92),(R Z5305 u115 115),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1871,(R Z6795 u82 82),Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z7659,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z515,(R (R Z4436 u32 32) u96 96),Z515,Z515⟩,⟨(R u71 Z1174 71),Z5497,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2036 36),Z6941,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z646,(R Z4852 u48 48),Z646,Z646⟩,⟨(R Z1388 u92 92),(R (R Z5648 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u44 Z2245 44),Z7242,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z703 u94 94) u110 110),Z4919,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1450,(R Z5743 u115 115),Z1450,Z1450⟩,⟨Z2336,Z7298,Z2336,Z2336⟩⟩,⟨⟨Z270,Z3757,Z270,Z270⟩,⟨Z888,(R Z5150 u48 48),Z888,Z888⟩,⟨Z1756,(R Z6377 u82 82),Z1756,Z1756⟩,⟨Z2623,(R Z7536 u82 82),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4072 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1067,(R (R Z5350 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1924,Z6834,Z1924,Z1924⟩,⟨Z2848,Z7722,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z549 28),Z4548,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1231,(R Z5569 u48 48),Z1231,Z1231⟩,⟨(R u57 Z2095 57),Z7022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R u71 Z740 71),Z4975,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1507 62),(R Z5774 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2418 63),Z7367,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u7 Z302 7),Z3818,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z968 u115 115),(R (R Z5243 u32 32) u96 96),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1791,Z6731,Z1791,Z1791⟩,⟨Z2677,Z7581,Z2677,Z2677⟩⟩,⟨⟨Z461,(R Z4228 u48 48),Z461,Z461⟩,⟨Z1088,Z5404,Z1088,Z1088⟩,⟨(R Z1973 u118 118),Z6871,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2902 u64 64),Z7786,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z573,Z4716,Z573,Z573⟩,⟨(R u121 Z1280 121),(R (R (R Z5610 u32 32) u48 48) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2149 44),Z7105,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3317⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3596,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z788,Z5015,Z788,Z788⟩,⟨(R (R Z1604 u96 96) u127 127),Z5812,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u128 Z2488 128),Z7438,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u71 Z327 71),Z3866,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z986,(R Z5285 u48 48),Z986,Z986⟩,⟨(R u36 Z1828 36),Z6770,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2740 u61 61),Z7618,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z483,Z4334,Z483,Z483⟩,⟨(R u7 Z1145 7),(R (R (R Z5438 u32 32) u96 96) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z6895,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7830,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z623,(R (R Z4813 u32 32) u96 96),Z623,Z623⟩,⟨(R u28 Z1346 28),(R (R (R (R Z5633 u32 32) u48 48) u96 96) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2230,Z7193,Z2230,Z2230⟩,Z3376⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3663,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u1 Z827 1),(R (R Z5075 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5848 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z7490 u82 82),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z343 7),Z3976,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1027,(R (R Z5314 u32 32) u96 96),Z1027,Z1027⟩,⟨Z1897,(R Z6804 u82 82),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z7672,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z520,(R (R (R Z4443 u32 32) u48 48) u96 96),Z520,Z520⟩,⟨Z1186,Z5506,Z1186,Z1186⟩,⟨Z2058,Z6964,Z2058,Z2058⟩,(R u57 Z3020 57)⟩,⟨⟨Z651,(R Z4861 u48 48),Z651,Z651⟩,⟨(R Z1392 u92 92),(R Z5712 u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7263,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z663,Z4874,Z663,Z663⟩,⟨(R u28 Z1402 28),(R Z5725 u48 48),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2297,Z7272,Z2297,Z2297⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),Z5111,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1717,Z5857,Z1717,Z1717⟩,⟨Z2585,(R Z7499 u82 82),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3999 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1048,Z5337,Z1048,Z1048⟩,⟨Z1903,Z6812,Z1903,Z1903⟩,⟨(R u62 Z2790 62),Z7679,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z529,(R (R Z4456 u32 32) u96 96),Z529,Z529⟩,⟨(R Z1206 u32 32),(R (R (R Z5516 u32 32) u96 96) u115 115),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2076,Z6983,Z2076,Z2076⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z713 7),(R (R Z4939 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1470 u61 61),Z5750,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7317 u82 82),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,⟨Z940,(R (R Z5195 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1761 u100 100),Z6577,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2638,(R Z7546 u82 82),Z2638,Z2638⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4140 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1075,(R Z5375 u48 48),Z1075,Z1075⟩,⟨Z1936,Z6853,Z1936,Z1936⟩,⟨(R Z2874 u115 115),Z7771,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4624 u48 48),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u57 Z1239 57),Z5584,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z7047,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z749 71),(R (R Z4983 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1520 62),(R Z5780 u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2431,Z7383,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z315 7),Z3827,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z973,Z5260,Z973,Z973⟩,⟨(R (R Z1816 u100 100) u115 115),Z6749,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u36 Z2685 36),Z7598,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z469,Z4260,Z469,Z469⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5412,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z6883,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2912 128),Z7798,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4749,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1299 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7139,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3611,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z802,Z5034,Z802,Z802⟩,⟨(R u1 Z1672 1),(R Z5820 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z7460,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z332 71),Z3876,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1003,(R Z5295 u48 48),Z1003,Z1003⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6785,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2758,Z7631,Z2758,Z2758⟩⟩,⟨⟨Z488,Z4416,Z488,Z488⟩,⟨(R u71 Z1161 71),(R Z5457 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6911,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7841,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,(R (R Z4830 u32 32) u96 96),Z631,Z631⟩,⟨Z1378,(R (R Z5639 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2236 u108 108),(R Z7209 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z679,(R Z4886 u48 48),Z679,Z679⟩,⟨(R u28 Z1409 28),(R Z5734 u48 48),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2310,Z7277,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z877,(R (R Z5119 u32 32) u96 96),Z877,Z877⟩,⟨(R u36 Z1726 36),(R Z5864 u115 115),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7507 u82 82),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4021 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1053,(R (R Z5343 u32 32) u96 96),Z1053,Z1053⟩,⟨Z1911,Z6817,Z1911,Z1911⟩,⟨(R u63 Z2827 63),Z7706,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z541,(R (R Z4463 u32 32) u96 96),Z541,Z541⟩,⟨Z1215,Z5532,Z1215,Z1215⟩,⟨Z2080,Z7003,Z2080,Z2080⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z720 7),Z4950,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5761 u48 48),Z1487,Z1487⟩,⟨(R u62 Z2358 62),Z7327,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨Z292,Z3787,Z292,Z292⟩,⟨Z944,Z5233,Z944,Z944⟩,⟨(R u36 Z1768 36),Z6649,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u36 Z2669 36),(R Z7556 u82 82),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u65 Z431 65),Z4184,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1079,Z5388,Z1079,Z1079⟩,⟨Z1949,Z6861,Z1949,Z1949⟩,⟨Z2878,Z7777,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4656 u48 48) u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1268 121),(R (R (R Z5601 u32 32) u48 48) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z7075,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z769,(R (R Z4987 u32 32) u96 96),Z769,Z769⟩,⟨(R Z1574 u32 32),Z5792,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2440,Z7390,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z977,Z5265,Z977,Z977⟩,⟨(R u36 Z1821 36),Z6756,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2710,Z7604,Z2710,Z2710⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z6887 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z2922 128),Z7810,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z599,Z4782,Z599,Z599⟩,⟨Z1313,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1313,Z1313⟩,⟨(R u44 Z2190 44),Z7156,(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R Z809 u96 96),(R Z5039 u48 48),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1689 65),(R Z5839 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z7469,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3880,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1018 u82 82) u92 92),Z5301,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u36 Z1837 36),Z6792,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7652,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z492,(R (R Z4433 u32 32) u96 96),Z492,Z492⟩,⟨(R u71 Z1169 71),(R (R Z5489 u48 48) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z6927,Z2024,Z2024⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z638,(R (R Z4834 u32 32) u96 96),Z638,Z638⟩,⟨Z1385,(R (R (R Z5644 u32 32) u96 96) u115 115),Z1385,Z1385⟩,⟨(R Z2240 u108 108),Z7224,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z699 u94 94),Z4899,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1418 28),Z5739,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2321 u61 61),Z7282,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z267,Z3738,Z267,Z267⟩,⟨Z884,(R (R Z5124 u32 32) u96 96),Z884,Z884⟩,⟨Z1744,Z6057,Z1744,Z1744⟩,⟨Z2619,(R Z7520 u82 82),Z2619,Z2619⟩⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,⟨Z1060,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1060,Z1060⟩,⟨Z1921,Z6826,Z1921,Z1921⟩,⟨Z2837,Z7716,Z2837,Z2837⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨Z1227,Z5557,Z1227,Z1227⟩,⟨(R u57 Z2086 57),Z7010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u44 (R u28 Z3081 28) 44)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z733 71),(R Z4959 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5770 u48 48),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z7347,Z2401,Z2401⟩⟩,⟨⟨Z296,Z3805,Z296,Z296⟩,⟨Z964,(R (R (R Z5240 u32 32) u48 48) u96 96),Z964,Z964⟩,⟨Z1777,Z6724,Z1777,Z1777⟩,⟨Z2673,Z7572,Z2673,Z2673⟩⟩,⟨⟨Z453,(R (R Z4204 u32 32) u96 96),Z453,Z453⟩,⟨Z1084,(R (R Z5398 u48 48) u115 115),Z1084,Z1084⟩,⟨Z1957,Z6867,Z1957,Z1957⟩,⟨Z2897,Z7782,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z564 44),Z4688,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u121 Z1276 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2138 44),(R Z7092 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z782 u32 32) u48 48),Z5006,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5800 u48 48),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2451 u127 127),Z7417,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3841,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z982,Z5275,Z982,Z982⟩,⟨(R u36 Z1825 36),Z6761,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2718 u100 100),Z7613,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z480,(R (R Z4318 u32 32) u96 96),Z480,Z480⟩,⟨(R u7 Z1139 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6892,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7824,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,Z4799,Z615,Z615⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R Z5625 u32 32) u48 48) u96 96),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2207,Z7173,Z2207,Z2207⟩,Z3372⟩⟩,⟨⟨⟨Z181,Z3651,Z181,Z181⟩,⟨(R u1 Z817 1),Z5063,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R Z5844 u48 48) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z7478,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3884,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5307,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1879,(R Z6800 u82 82),Z1879,Z1879⟩,⟨(R u62 Z2774 62),Z7661,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z517,(R (R Z4440 u32 32) u96 96),Z517,Z517⟩,⟨(R u71 Z1175 71),(R Z5500 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2042 36),(R Z6950 u82 82),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z647,Z4853,Z647,Z647⟩,⟨(R Z1389 u92 92),(R (R Z5650 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u44 Z2246 44),Z7258,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4924 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1455,(R Z5744 u115 115),Z1455,Z1455⟩,⟨Z2339,Z7300,Z2339,Z2339⟩⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨Z917,(R Z5158 u48 48),Z917,Z917⟩,⟨Z1757,Z6457,Z1757,Z1757⟩,⟨Z2632,(R Z7537 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1070,Z5363,Z1070,Z1070⟩,⟨Z1925,Z6848,Z1925,Z1925⟩,⟨Z2854,Z7725,Z2854,Z2854⟩⟩,⟨⟨Z551,(R Z4564 u48 48),Z551,Z551⟩,⟨(R Z1232 u96 96),Z5575,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2100 57),Z7025,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z742 71),Z4977,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1509 62),Z5775,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2420 63),Z7368,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3823,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z969 u115 115),(R (R Z5244 u32 32) u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1802,Z6732,Z1802,Z1802⟩,⟨(R u36 Z2678 36),Z7582,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z462,Z4232,Z462,Z462⟩,⟨Z1098,Z5405,Z1098,Z1098⟩,⟨(R (R Z1974 u110 110) u118 118),Z6872,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2904 u64 64),Z7788,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z574,Z4724,Z574,Z574⟩,⟨Z1282,(R (R Z5611 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2161,Z7106,Z2161,Z2161⟩,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3606,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z791,Z5019,Z791,Z791⟩,⟨(R Z1605 u127 127),Z5814,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2489,Z7453,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z328 71),Z3868,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z987 28),Z5290,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6772,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R Z2741 u61 61),Z7620,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z484,(R (R Z4372 u32 32) u96 96),Z484,Z484⟩,⟨(R u7 Z1146 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z6896,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7831,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,Z4824,Z625,Z625⟩,⟨(R u28 Z1347 28),(R (R (R Z5634 u32 32) u48 48) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,Z7196,Z2232,Z2232⟩,Z3378⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3668,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u65 Z849 65),Z5086,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5850 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,(R Z7492 u82 82),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z344 7),Z3988,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1032,Z5325,Z1032,Z1032⟩,⟨Z1898,Z6807,Z1898,Z1898⟩,⟨(R u62 Z2783 62),Z7673,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z522,(R (R (R Z4444 u32 32) u48 48) u96 96),Z522,Z522⟩,⟨Z1195,(R (R Z5511 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2059,Z6965,Z2059,Z2059⟩,(R u57 Z3022 57)⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨Z1393,Z5713,Z1393,Z1393⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7264,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z675,(R Z4876 u48 48),Z675,Z675⟩,⟨(R u28 Z1403 28),Z5730,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2299,Z7273,Z2299,Z2299⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3696,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z859 u82 82),(R (R Z5116 u32 32) u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1720,Z5858,Z1720,Z1720⟩,⟨Z2586,(R Z7503 u82 82),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4000 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,Z5338,Z1049,Z1049⟩,⟨Z1905,Z6813,Z1905,Z1905⟩,⟨(R u62 Z2792 62),Z7681,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z535,(R (R Z4460 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1207 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2077 u100 100),Z6985,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z714 7),Z4946,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1472 u61 61),(R Z5754 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2347 u125 125),Z7323,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z289,Z3783,Z289,Z289⟩,⟨Z941,Z5206,Z941,Z941⟩,⟨(R Z1762 u100 100),Z6581,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2666,(R Z7551 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),(R Z4164 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1076,Z5376,Z1076,Z1076⟩,⟨Z1937,Z6855,Z1937,Z1937⟩,⟨(R Z2875 u127 127),Z7774,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z4644,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u57 Z1242 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z7061,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u63 Z3228 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z751 71),(R (R (R Z4984 u32 32) u48 48) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5781 u115 115),Z1553,Z1553⟩,⟨Z2432,Z7385,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z316 7),Z3828,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z974,(R Z5261 u48 48),Z974,Z974⟩,⟨(R Z1817 u115 115),Z6751,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2703,Z7599,Z2703,Z2703⟩⟩,⟨⟨Z470,(R (R Z4262 u32 32) u96 96),Z470,Z470⟩,⟨(R (R Z1126 u94 94) u118 118),Z5413,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2913 128),Z7801,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4755 u32 32) u96 96),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1300 28),(R (R Z5617 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7146,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3326⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z805 u96 96),(R Z5036 u48 48),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u1 Z1674 1),(R Z5821 u48 48),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z7462,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3877,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1006,(R Z5296 u48 48),Z1006,Z1006⟩,⟨(R u36 Z1834 36),Z6786,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2761,Z7634,Z2761,Z2761⟩⟩,⟨⟨Z489,(R (R Z4428 u32 32) u96 96),Z489,Z489⟩,⟨(R u71 Z1163 71),(R Z5466 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7847,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,(R (R (R Z4831 u32 32) u48 48) u96 96),Z632,Z632⟩,⟨Z1379,(R (R Z5640 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2237 u108 108),Z7216,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3458,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z680,(R Z4887 u48 48),Z680,Z680⟩,⟨(R u28 Z1410 28),(R Z5735 u48 48),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2316 u61 61),Z7278,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3713,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z879,(R (R (R Z5120 u32 32) u48 48) u96 96),Z879,Z879⟩,⟨(R u36 Z1728 36),(R Z5866 u115 115),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7513 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4023 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1054,(R (R Z5344 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1914,Z6822,Z1914,Z1914⟩,⟨(R u63 Z2830 63),Z7707,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z543,(R (R Z4464 u32 32) u96 96),Z543,Z543⟩,⟨Z1220,(R Z5544 u48 48),Z1220,Z1220⟩,⟨(R Z2081 u100 100),Z7006,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z722 7),(R (R Z4953 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R u62 Z2365 62),Z7330,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z293,Z3789,Z293,Z293⟩,⟨Z945,(R (R Z5236 u32 32) u96 96),Z945,Z945⟩,⟨(R u36 Z1771 36),Z6713,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2670,(R Z7564 u82 82),Z2670,Z2670⟩⟩,⟨⟨Z436,Z4192,Z436,Z436⟩,⟨Z1080,(R Z5390 u48 48),Z1080,Z1080⟩,⟨Z1950,Z6863,Z1950,Z1950⟩,⟨Z2884,Z7779,Z2884,Z2884⟩⟩,⟨⟨(R u44 Z561 44),(R Z4658 u48 48),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u121 Z1270 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z7076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z779 u32 32),(R (R Z4988 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1590,(R Z5796 u48 48),Z1590,Z1590⟩,⟨(R Z2448 u127 127),Z7391,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z978 28),Z5266,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1822 36),Z6757,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2713 u100 100) u115 115),Z7606,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩⟩,⟨⟨Z477,(R Z4286 u48 48),Z477,Z477⟩,⟨(R u7 Z1132 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2923,Z7817,Z2923,Z2923⟩⟩,⟨⟨Z602,(R (R Z4786 u32 32) u96 96),Z602,Z602⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5621 u32 32) u96 96),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u44 Z2194 44),Z7158,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3645,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z810 u96 96),(R Z5040 u48 48),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1692 65),(R Z5840 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7474,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3881,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1019 u82 82),(R Z5303 u115 115),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6793 u82 82),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7654,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z493,(R (R Z4434 u32 32) u96 96),Z493,Z493⟩,⟨(R u71 Z1171 71),(R Z5490 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6939,Z2030,Z2030⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z641,(R (R Z4835 u32 32) u96 96),Z641,Z641⟩,⟨Z1386,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1386,Z1386⟩,⟨Z2241,Z7225,Z2241,Z2241⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4901,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5740,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2332,Z7285,Z2332,Z2332⟩⟩,⟨⟨Z268,Z3739,Z268,Z268⟩,⟨Z885,(R (R Z5125 u32 32) u96 96),Z885,Z885⟩,⟨Z1746,Z6081,Z1746,Z1746⟩,⟨Z2620,(R Z7531 u82 82),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z389 1),Z4060,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1062,(R (R Z5348 u32 32) u96 96),Z1062,Z1062⟩,⟨Z1922,Z6831,Z1922,Z1922⟩,⟨Z2838,Z7718,Z2838,Z2838⟩⟩,⟨⟨Z547,Z4540,Z547,Z547⟩,⟨(R Z1229 u96 96),(R Z5559 u48 48),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2089 57),Z7016,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u44 (R u28 Z3091 28) 44)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z736 71),Z4964,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5771 u48 48),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z7362,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z297,Z3806,Z297,Z297⟩,⟨(R Z966 u115 115),(R (R Z5241 u32 32) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1779,Z6725,Z1779,Z1779⟩,⟨(R u36 Z2674 36),Z7577,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z456,Z4220,Z456,Z456⟩,⟨Z1086,(R Z5400 u48 48),Z1086,Z1086⟩,⟨Z1963,Z6868,Z1963,Z1963⟩,⟨(R Z2899 u64 64),Z7784,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R Z4704 u115 115),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u121 Z1277 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,(R Z7094 u82 82),Z2141,Z2141⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z5010,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5808 u115 115),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2452 u127 127),Z7421,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z984 28),(R Z5278 u48 48),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6763,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2719,Z7615,Z2719,Z2719⟩⟩,⟨⟨Z481,(R (R Z4319 u32 32) u96 96),Z481,Z481⟩,⟨(R u7 Z1141 7),(R (R (R Z5436 u32 32) u48 48) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6893,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z7825,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R (R Z4800 u32 32) u96 96),Z620,Z620⟩,⟨Z1341,(R (R Z5630 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2226,Z7179,Z2226,Z2226⟩,Z3373⟩⟩,⟨⟨⟨Z184,Z3654,Z184,Z184⟩,⟨(R u1 Z823 1),Z5064,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z5845 u48 48) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z7480,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3885,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,Z5308,Z1023,Z1023⟩,⟨Z1894,(R Z6801 u82 82),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z7667,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z518,(R (R (R Z4441 u32 32) u48 48) u96 96),Z518,Z518⟩,⟨Z1177,(R Z5501 u115 115),Z1177,Z1177⟩,⟨(R u36 Z2049 36),(R Z6952 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3018⟩,⟨⟨Z649,Z4859,Z649,Z649⟩,⟨(R Z1390 u92 92),(R Z5710 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7259,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,Z4926,Z705,Z705⟩,⟨Z1461,(R Z5745 u115 115),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7301,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z285,Z3775,Z285,Z285⟩,⟨Z926,Z5168,Z926,Z926⟩,⟨Z1758,Z6469,Z1758,Z1758⟩,⟨Z2634,(R Z7538 u82 82),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z418 65),Z4116,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1072,(R Z5366 u48 48),Z1072,Z1072⟩,⟨Z1928,Z6849,Z1928,Z1928⟩,⟨Z2855,Z7726,Z2855,Z2855⟩⟩,⟨⟨(R u28 Z552 28),Z4584,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1233 u96 96),(R Z5578 u115 115),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2112 121),Z7026,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z745 71),(R (R Z4980 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1510 62),Z5776,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2423 u48 48),Z7369,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 Z305 7),Z3824,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z970,(R (R Z5245 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1813 u100 100),Z6733,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2679,Z7586,Z2679,Z2679⟩⟩,⟨⟨Z464,Z4240,Z464,Z464⟩,⟨Z1101,Z5406,Z1101,Z1101⟩,⟨(R (R Z1975 u110 110) u118 118),Z6873,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u128 Z2909 128),Z7789,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z577,(R (R Z4738 u32 32) u96 96),Z577,Z577⟩,⟨Z1288,(R (R (R Z5612 u32 32) u96 96) u115 115),Z1288,Z1288⟩,⟨Z2171,Z7112,Z2171,Z2171⟩,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3608,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z795,Z5027,Z795,Z795⟩,⟨Z1659,(R Z5817 u48 48),Z1659,Z1659⟩,⟨(R u128 Z2490 128),Z7455,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3873,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z988 28),(R Z5292 u48 48),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1830 36),Z6773,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2743 u61 61),Z7621,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z485,(R Z4396 u48 48),Z485,Z485⟩,⟨(R u7 Z1148 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6898,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7832,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z626,(R (R Z4827 u32 32) u96 96),Z626,Z626⟩,⟨(R u28 Z1349 28),(R (R (R Z5635 u32 32) u48 48) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,Z7201,Z2233,Z2233⟩,Z3382⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3670,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u65 Z851 65),(R (R Z5089 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5853 u115 115),Z1706,Z1706⟩,⟨Z2576,(R Z7495 u82 82),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z361 71),Z3996,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,(R (R Z5327 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1899,Z6809,Z1899,Z1899⟩,⟨(R u62 Z2786 62),Z7675,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z523,(R (R Z4448 u32 32) u96 96),Z523,Z523⟩,⟨(R Z1203 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2070,Z6973,Z2070,Z2070⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z653,Z4865,Z653,Z653⟩,⟨(R u28 Z1396 28),Z5714,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7265,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z677,Z4877,Z677,Z677⟩,⟨(R u28 Z1404 28),(R Z5732 u48 48),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2304,Z7275,Z2304,Z2304⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z869,(R (R Z5117 u32 32) u96 96),Z869,Z869⟩,⟨(R u36 Z1723 36),Z5860,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2589,(R Z7505 u82 82),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z366 71),Z4008,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1050,(R (R Z5341 u32 32) u96 96),Z1050,Z1050⟩,⟨Z1908,Z6815,Z1908,Z1908⟩,⟨Z2825,Z7697,Z2825,Z2825⟩⟩,⟨⟨Z538,(R (R Z4461 u32 32) u96 96),Z538,Z538⟩,⟨Z1209,(R (R Z5518 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2078 u100 100),Z6986,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z716 7),Z4948,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5757,Z1484,Z1484⟩,⟨(R u62 Z2354 62),Z7325,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨Z290,Z3784,Z290,Z290⟩,⟨Z942,(R (R Z5209 u32 32) u96 96),Z942,Z942⟩,⟨(R Z1764 u100 100),Z6597,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2667,(R Z7552 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z4177,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨Z1945,Z6856,Z1945,Z1945⟩,⟨(R (R Z2876 u115 115) u127 127),Z7775,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z557,(R Z4650 u48 48),Z557,Z557⟩,⟨(R u57 Z1248 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z7062,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z754,(R (R Z4985 u32 32) u96 96),Z754,Z754⟩,⟨Z1565,Z5783,Z1565,Z1565⟩,⟨Z2434,Z7386,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z317 7),Z3829,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z975 28),Z5262,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1819 36),Z6753,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2705,Z7602,Z2705,Z2705⟩⟩,⟨⟨Z472,(R (R Z4263 u32 32) u96 96),Z472,Z472⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5418 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z7803,Z2914,Z2914⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4764,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1302 28),(R (R (R Z5618 u32 32) u48 48) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7147,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z807 u96 96),(R (R Z5037 u48 48) u115 115),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1675 1),Z5833,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),Z7463,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1015,Z5299,Z1015,Z1015⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6787,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2764,Z7636,Z2764,Z2764⟩⟩,⟨⟨Z490,(R (R Z4430 u32 32) u96 96),Z490,Z490⟩,⟨(R u71 Z1165 71),Z5479,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6925,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7848,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R (R Z4832 u32 32) u96 96),Z635,Z635⟩,⟨Z1381,(R (R Z5641 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z7220,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z683,Z4890,Z683,Z683⟩,⟨(R u28 Z1414 28),(R Z5736 u48 48),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2318 u61 61),Z7280,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z881,(R (R Z5121 u32 32) u96 96),Z881,Z881⟩,⟨Z1729,Z5869,Z1729,Z1729⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7515 u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4024 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1056,(R (R (R Z5345 u32 32) u48 48) u96 96),Z1056,Z1056⟩,⟨Z1919,Z6823,Z1919,Z1919⟩,⟨Z2831,Z7711,Z2831,Z2831⟩⟩,⟨⟨Z544,(R Z4526 u48 48),Z544,Z544⟩,⟨Z1221,Z5545,Z1221,Z1221⟩,⟨(R Z2082 u100 100),Z7007,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z723 7),Z4955,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5768 u48 48),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z7337,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z294,Z3801,Z294,Z294⟩,⟨Z948,(R (R Z5237 u32 32) u96 96),Z948,Z948⟩,⟨(R u36 Z1773 36),Z6715,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2671,(R Z7566 u82 82),Z2671,Z2671⟩⟩,⟨⟨Z440,Z4200,Z440,Z440⟩,⟨Z1081,Z5393,Z1081,Z1081⟩,⟨Z1951,Z6864,Z1951,Z1951⟩,⟨Z2885,Z7780,Z2885,Z2885⟩⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z4664 u48 48),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u121 Z1271 121),(R (R Z5604 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z7077,Z2131,Z2131⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z780 u48 48),(R (R Z4989 u32 32) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1591,(R (R Z5797 u48 48) u115 115),Z1591,Z1591⟩,⟨Z2449,Z7396,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z979 28),(R Z5270 u48 48),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6758,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R (R Z2715 u100 100) u115 115),Z7607,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩⟩,⟨⟨Z478,(R Z4288 u48 48),Z478,Z478⟩,⟨(R u7 Z1135 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z2924 128),Z7818,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z605,Z4795,Z605,Z605⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5622 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u44 Z2196 44),Z7162,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3355⟩⟩,⟨⟨⟨Z162,Z3647,Z162,Z162⟩,⟨Z811,Z5045,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5841 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7476,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3882,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5304 u115 115),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u36 Z1841 36),(R Z6794 u82 82),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7658,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z514,(R (R Z4435 u32 32) u96 96),Z514,Z514⟩,⟨(R u71 Z1172 71),(R Z5491 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2033,Z6940,Z2033,Z2033⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z644,(R (R Z4836 u32 32) u96 96),Z644,Z644⟩,⟨Z1387,(R (R Z5647 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7232,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4908 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2334,Z7292,Z2334,Z2334⟩⟩,⟨⟨Z269,Z3756,Z269,Z269⟩,⟨Z887,Z5146,Z887,Z887⟩,⟨Z1755,Z6269,Z1755,Z1755⟩,⟨Z2622,(R Z7533 u82 82),Z2622,Z2622⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4070 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1064,(R (R Z5349 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1923,Z6833,Z1923,Z1923⟩,⟨(R u63 Z2842 63),Z7720,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z548,Z4544,Z548,Z548⟩,⟨(R Z1230 u96 96),(R Z5566 u48 48),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2091 57),Z7017,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u128 Z3102 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z739 71),(R (R Z4966 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),(R Z5772 u48 48),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u63 Z2415 63),Z7364,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z298,Z3809,Z298,Z298⟩,⟨(R Z967 u115 115),(R (R (R Z5242 u32 32) u96 96) u115 115),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1782,Z6726,Z1782,Z1782⟩,⟨(R u36 Z2676 36),Z7579,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z459,(R Z4226 u48 48),Z459,Z459⟩,⟨Z1087,(R Z5401 u48 48),Z1087,Z1087⟩,⟨(R (R Z1971 u110 110) u118 118),Z6869,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2900 u64 64),Z7785,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z4712,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u121 Z1279 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2147 44),Z7101,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z785,(R Z5014 u48 48),Z785,Z785⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5809 u115 115),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2453 u127 127),Z7428,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3861,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z985 28),Z5283,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6764,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2735,Z7617,Z2735,Z2735⟩⟩,⟨⟨Z482,(R (R Z4320 u32 32) u96 96),Z482,Z482⟩,⟨(R u7 Z1143 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6894,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7826,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R Z4806 u48 48),Z621,Z621⟩,⟨(R u28 Z1343 28),(R (R (R Z5632 u32 32) u48 48) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2228,Z7182,Z2228,Z2228⟩,Z3375⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,⟨(R u1 Z825 1),Z5071,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z5847 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u115 115),Z7481,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u7 Z342 7),Z3886,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1025,Z5310,Z1025,Z1025⟩,⟨Z1895,(R Z6803 u82 82),Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z7668,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z519,(R (R (R Z4442 u32 32) u48 48) u96 96),Z519,Z519⟩,⟨Z1182,Z5504,Z1182,Z1182⟩,⟨(R Z2054 u48 48),(R Z6953 u82 82),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z650,Z4860,Z650,Z650⟩,⟨(R Z1391 u92 92),Z5711,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7262,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,Z5747,Z1464,Z1464⟩,⟨(R (R Z2344 u110 110) u125 125),Z7302,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z286,Z3776,Z286,Z286⟩,⟨Z932,(R Z5185 u115 115),Z932,Z932⟩,⟨(R Z1759 u100 100),Z6509,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2635,(R Z7539 u82 82),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4138 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1073,(R Z5368 u115 115),Z1073,Z1073⟩,⟨Z1931,Z6850,Z1931,Z1931⟩,⟨(R (R Z2872 u115 115) u127 127),Z7769,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4596 u48 48),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1234 u96 96),(R Z5579 u115 115),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2115 121),Z7029,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z746 71),(R (R Z4981 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1518 62),Z5777,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2428,Z7377,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z306 7),Z3825,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z971,Z5258,Z971,Z971⟩,⟨(R (R Z1814 u100 100) u115 115),Z6742,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u36 Z2680 36),Z7587,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z466,Z4244,Z466,Z466⟩,⟨Z1105,(R Z5409 u115 115),Z1105,Z1105⟩,⟨(R (R Z1976 u110 110) u118 118),Z6876,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2910,Z7790,Z2910,Z2910⟩⟩,⟨⟨Z583,Z4741,Z583,Z583⟩,⟨(R u28 Z1290 28),(R (R Z5613 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7122,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3609,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z797,(R Z5029 u48 48),Z797,Z797⟩,⟨(R u1 Z1663 1),(R (R Z5818 u48 48) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2500 128),Z7458,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3874,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z990 28),(R (R Z5293 u48 48) u115 115),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1831 36),Z6774,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2744 u61 61),Z7622,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z486,Z4408,Z486,Z486⟩,⟨(R u7 Z1149 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6899,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7834,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,(R (R Z4828 u32 32) u96 96),Z628,Z628⟩,⟨(R u28 Z1350 28),(R (R (R Z5636 u32 32) u48 48) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2234,(R Z7202 u82 82),Z2234,Z2234⟩,Z3384⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3672,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u65 Z853 65),Z5100,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5854 u115 115),Z1712,Z1712⟩,⟨Z2581,(R Z7496 u82 82),Z2581,Z2581⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3997 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z5334,Z1046,Z1046⟩,⟨Z1900,Z6810,Z1900,Z1900⟩,⟨(R u62 Z2787 62),Z7676,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z525,(R (R (R Z4451 u32 32) u96 96) u115 115),Z525,Z525⟩,⟨(R Z1204 u32 32),(R (R (R Z5514 u32 32) u48 48) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2071,Z6975,Z2071,Z2071⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z654,Z4866,Z654,Z654⟩,⟨(R u28 Z1397 28),Z5715,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2295,Z7266,Z2295,Z2295⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37786 ok37786)
