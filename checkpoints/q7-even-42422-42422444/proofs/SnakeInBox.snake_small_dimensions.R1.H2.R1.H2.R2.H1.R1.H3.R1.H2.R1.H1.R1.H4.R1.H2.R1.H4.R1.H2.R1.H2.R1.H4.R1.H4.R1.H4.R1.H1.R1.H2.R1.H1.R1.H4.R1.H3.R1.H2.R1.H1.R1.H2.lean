import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s42430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 7969786163542802956324) (lf 90117)) (node (lf 1286173) (lf 7527028270378879615000) (lf 1286173) (lf 1286173)) (node (lf 991273) (lf 8043600170231632674868) (lf 991273) (lf 991273)) (node (lf 122610245099679) (lf 7674521149379438624776) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 92919001391241) (lf 3424627) (lf 8781532989073698357310) (lf 92919001391241)) (node (lf 1351717) (lf 9150666008041444212760) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243881) (lf 6272568601973985820684) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940489) (lf 11274616839) (lf 9731940489) (lf 9731940489)) (node (lf 7046766629) (lf 8855464061865049227292) (lf 7046766629) (lf 7046766629)) (node (lf 114362968211596) (lf 8855464078357723643962) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792259289136) (lf 8191075026037589147668) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 118209782161559) (lf 14227767307) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 7822230229749414133804) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 8043744303011894837332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522835) (lf 6272613645666841002010) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597573) (lf 3490133) (lf 8560145025396877279270) (lf 1597573)) (node (lf 86321998758028) (lf 7822230218754297856024) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094124085) (lf 119858847760436) (lf 4094124085) (lf 4094124085)) (node (lf 1585318752055590944) (lf 8191093033839028895752) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 42334217707533) (lf 3441021) (lf 8781541999571487998020) (lf 42334217707533)) (node (lf 95119098552453) (lf 9150359765465805717532) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007486173379) (lf 7896161326730020814902) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803301) (lf 7674566187574735667212) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10109185061857406386195) (lf 963864887586111532) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 792726454291169416) (lf 7896017203845363302440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 125358553464916) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 7674737328758622568468) (lf 991351) (lf 991351))) (node (node (lf 48929945346057) (lf 16644137080) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030800529) (lf 8855256905078282829868) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973401625) (lf 9150621005030519259220) (lf 5973401625) (lf 5973401625)) (node (lf 3522847) (lf 8191210137324945391642) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8191210146121038413866) (lf 4630585349)) (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 8412670159695316156468) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 7969786148149640167432) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046280383705464964) (lf 756688302966505483) (lf 8781650096957661364312) (lf 7527046280383705464964)) (node (lf 56628003282983) (lf 7822239228152575868956) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 8855419040162426601526) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973834954) (lf 7674638245168773726220) (lf 15973834954) (lf 15973834954))) (node (node (lf 117108257235091) (lf 918833285130780679) (lf 117108257235091) (lf 117108257235091)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080978823360118928) (lf 128658162139236) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 25502122044) (lf 7231844335302459260950) (lf 25502122044) (lf 25502122044))) (node (node (lf 88520954912905) (lf 1080983766665396314) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 8412634126500250615852) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 9150639020528540401750) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 8191147090228696973344) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3391851) (lf 7674728336952530599984) (lf 7231862348606289805445)) (node (lf 88521223381137) (lf 8855392002071987912728) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 8486529193584326639668) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 5903624713299868942348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695883) (lf 810733704162213916) (lf 1695883) (lf 1695883)) (node (lf 1035927981061849222) (lf 7896161312436369653788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 126456320278586) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 7674521155976508391444) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309074) (lf 981884783385329718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11068316684945203691532) (lf 7896161319033439420456) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544182333624451366932) (lf 8855401037858544992332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 6198808653873847435288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282290327) (lf 8855419034664868462636) (lf 12282290327) (lf 12282290327)) (node (lf 761941) (lf 8855491124144743727206) (lf 761941) (lf 761941)) (node (lf 3506491) (lf 8781541979780278698016) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 7674728330355460833316) (lf 548871)) (node (lf 18143888187405) (lf 8855193843688383250456) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638710399003) (lf 8855256909476329340980) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610177917086) (lf 5903651732698609958920) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 756688309476966532) (lf 3252619) (lf 8781541996272953114686) (lf 756688309476966532)) (node (lf 55528894308389) (lf 7822176177757792567324) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839618) (lf 126456051843126) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500738601) (lf 6051225687487578062860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715081) (lf 1035920282332479528) (lf 10805715081) (lf 10805715081)) (node (lf 57727649128457) (lf 9150620974244193681436) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 9150639005135377612858) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 8781397857995132813332) (lf 16175194321) (lf 16175194321))) (node (node (lf 7895918115861830975622) (lf 14630871130) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449600047) (lf 8486313016404165951532) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 9150548947436481200212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293463) (lf 6272631660065350516762) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3490135) (lf 7674737338654227218470) (lf 1597575)) (node (lf 2214846487) (lf 8633886957998994522136) (lf 2214846487) (lf 2214846487)) (node (lf 499757) (lf 131953475846196) (lf 499757) (lf 499757)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 8781587035567761784900) (lf 81000833945388945089052676)) (node (lf 125905424130181) (lf 7527082315773431414812) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177349128326) (lf 8634031089679745056822) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 7010501415318493364236) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403111059) (lf 1080958477629521964) (lf 10403111059) (lf 10403111059)) (node (lf 1044931881915941000) (lf 8855247895680004816936) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714439) (lf 136353669906516) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 7969930269934786052116) (lf 974951) (lf 974951))) (node (node (lf 1677893641) (lf 1080976070084001868) (lf 1677893641) (lf 1677893641)) (node (lf 131953275011216) (lf 9150422824656682041388) (lf 131953275011216) (lf 131953275011216)) (node (lf 8120901657) (lf 8412697199984778100822) (lf 8120901657) (lf 8120901657)) (node (lf 3309861) (lf 8560262112390119358490) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 7674737340853250474026) (lf 2483200005)) (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (node (lf 12819284126) (lf 9150539922645040398388) (lf 12819284126) (lf 12819284126)) (node (lf 15369535652) (lf 7453340364479616499720) (lf 15369535652) (lf 15369535652))) (node (node (lf 385041) (lf 819738704393715736) (lf 385041) (lf 385041)) (node (lf 88859811084653856798556166) (lf 102265050841116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 8855464076158700388406) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 8781505939988143390732) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 86321931657349) (lf 963869285632622644) (lf 86321931657349) (lf 86321931657349)) (node (lf 8633913990596238000266) (lf 112161460944936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 131956831289446) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652350) (lf 8191075027137100775446) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 720660063086346376) (lf 1080989262411497483) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1387141674136010772) (lf 8412670155297269645356) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 12765570287955624935450) (lf 9150612001129799385178) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244337) (lf 7674701306558673305632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3162479) (lf 8781541988576371720240) (lf 581639)) (node (lf 88521290481808) (lf 8634040080386325397528) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 8634112153373526245428) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 6493920523659648335884) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927828394321723526) (lf 954848891969896476) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 22542605918217) (lf 8634031075386093895708) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458444) (lf 8412634134196832010298) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080995317913796814) (lf 7010456383720266088468) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 1080963975456096310) (lf 1237015) (lf 1237015)) (node (lf 95119232770189) (lf 9150539916047970631720) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497259716) (lf 8634058123372137234508) (lf 14497259716) (lf 14497259716)) (node (lf 3326217) (lf 7674701301061115166742) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 6862891440528599253016) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421721) (lf 9150611975841031946284) (lf 3691421721) (lf 3691421721)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 8560262115688654241824) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 7305676356389798494246) (lf 286739)) (node (lf 85837127663781805736230924) (lf 6862963498122637312024) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11584834534455803985946) (lf 8412553066105004310580) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376104017) (lf 6125039683181291503624) (lf 6376104017) (lf 6376104017))) (node (node (lf 221195) (lf 3449251) (lf 8560226103384309628990) (lf 221195)) (node (lf 88255274378863047984037892) (lf 8633832917002489233436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276964839556) (lf 7822338321638029361206) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13282196222757368004648) (lf 7231817308207136849932) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14027071633) (lf 1080956277062172683) (lf 14027071633) (lf 14027071633)) (node (lf 128104447402149) (lf 94569274638376) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731147) (lf 119860458373196) (lf 7449731147) (lf 7449731147)) (node (lf 16175145137) (lf 7674638249566820237332) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 15301959780) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 6863008545114027376684) (lf 62125695672361) (lf 62125695672361)) (node (lf 118761685827734) (lf 8855419056655101018196) (lf 118761685827734) (lf 118761685827734)) (node (lf 3244315) (lf 7305658335394219212826) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3473755) (lf 8191327237512327004198) (lf 1335443)) (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (node (lf 4094009373) (lf 8043699249423435006004) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3473791) (lf 8781587036667273412678) (lf 112710479126669)) (node (lf 125906229436549) (lf 8412526031313100505116) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 8412679167994082541622) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 6494019602851450667020) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801122323) (lf 819754091852234759) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831894059) (lf 7527091329569755938856) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965263) (lf 128657222615126) (lf 7583965263) (lf 7583965263)) (node (lf 7986798647) (lf 8781623037976501747732) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 1117009265149542484) (lf 5972959257) (lf 5972959257)) (node (lf 1482915) (lf 119858310889516) (lf 1482915) (lf 1482915)) (node (lf 136903762026649) (lf 9150566962934502342742) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260711) (lf 8191093047033168429088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 8781587021274110623786) (lf 11074084997)) (node (lf 8191210140627843104918) (lf 8412634115505134338072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516145) (lf 8634040095779488186420) (lf 516145) (lf 516145)) (node (lf 61029942616135) (lf 7453376393276635529224) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 954846692946640920) (lf 647199) (lf 647199)) (node (lf 100616656707747) (lf 119857237147676) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314768067) (lf 8855491097756464660534) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929839) (lf 8781541968785162420236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108257235077) (lf 1053941278180196404) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538393350187) (lf 125355600674856) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839151123) (lf 136355548954736) (lf 5839151123) (lf 5839151123)) (node (lf 2031856) (lf 8191093041535610290198) (lf 2031856) (lf 2031856))) (node (node (lf 972865490711134344) (lf 1080990363735162982) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309031) (lf 8043744281021662281772) (lf 4228309031) (lf 4228309031)) (node (lf 14899962010) (lf 8855491117547673960538) (lf 14899962010) (lf 14899962010)) (node (lf 3424565) (lf 8781505950983259668512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3342703) (lf 8560262124484747264048) (lf 1630343)) (node (lf 2885984291) (lf 8855419023669752184856) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 9150639001836842729524) (lf 1613893) (lf 1613893)) (node (lf 130857454854310) (lf 7453151215494289850380) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 3288473613) (lf 1080949681804935196) (lf 3288473613) (lf 3288473613)) (node (lf 57727649128487) (lf 8412679153700431380508) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 8412670162993851039802) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 6125039689778361270292) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 981886982677020730) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96768634470540) (lf 9150611973642008690728) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551593620) (lf 8855464088253328293964) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260685) (lf 7674728322658879438870) (lf 3260685) (lf 3260685))) (node (node (lf 120407194820755) (lf 8043483061248158040088) (lf 120407194820755) (lf 120407194820755)) (node (lf 991287) (lf 8855491092258906521644) (lf 991287) (lf 991287)) (node (lf 778331) (lf 5534689829625983565832) (lf 778331) (lf 778331)) (node (lf 3227973) (lf 7674593222366639472676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 8560081975002093977638) (lf 1106053)) (node (lf 88521223348365) (lf 9150359763266782461976) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241787937) (lf 8560009900915381501960) (lf 6241787937) (lf 6241787937))) (node (node (lf 1269899) (lf 3219847) (lf 8781623061066245931070) (lf 1269899)) (node (lf 125905424130211) (lf 94568469331996) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504384708614) (lf 8486421108292781178934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608659625) (lf 6493974566855176880140) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1543675923) (lf 810742500255236140) (lf 1543675923) (lf 1543675923)) (node (lf 97318121808009) (lf 6862999535715749363752) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448523) (lf 131955086458956) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7305793440084505690132) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 15704612970) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 7896026213243641315372) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401685) (lf 8855464092651374805076) (lf 5973401685) (lf 5973401685)) (node (lf 3440925) (lf 8781415875692177211418) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3375457) (lf 7305703380186586021930) (lf 1089541)) (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (node (lf 516155) (lf 8855355988668131672116) (lf 516155) (lf 516155)) (node (lf 1603338648727339044) (lf 7010528434717234380808) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552835717) (lf 136348770959367) (lf 8560262138778398425162) (lf 112711552835717)) (node (lf 8412526037914533249156) (lf 9150395794262824747036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 9150548930943806783542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 8781415867995595816972) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801187861) (lf 12080021511) (lf 46732801187861) (lf 46732801187861)) (node (lf 90068884532267570048622602) (lf 8486322021404397453352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178595533) (lf 128657491050586) (lf 132505178595533) (lf 132505178595533)) (node (lf 1693419988264484952) (lf 7010456384819777716246) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307280507029) (lf 1117010364661170262) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499283) (lf 131952938975276) (lf 1499283) (lf 1499283)) (node (lf 136354006220952) (lf 9150611998930776129622) (lf 136354006220952) (lf 136354006220952)) (node (lf 3195179) (lf 7010555469509138186272) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 7674701315354766327856) (lf 13221601413)) (node (lf 2214830105) (lf 7896161310237346398232) (lf 2214830105) (lf 2214830105)) (node (lf 499745) (lf 8486484157588052852788) (lf 499745) (lf 499745)) (node (lf 56631493189671) (lf 8781623031379431981064) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 1187975) (lf 1187975)) (node (lf 819747502366670982) (lf 136349911810076) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8634058123378647646346) (lf 116560715481146) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 8781623033578455236620) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136348821) (lf 837769595577647158) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538393350181) (lf 136350717116456) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972254741) (lf 8634031101774372962380) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 7010555464011580047382) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 1117021359509012586) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 9150548925446248644652) (lf 34638307581975) (lf 34638307581975)) (node (lf 761947) (lf 9150621013826612281444) (lf 761947) (lf 761947)) (node (lf 3359035) (lf 8191237162221244547104) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 7674728344649111994430) (lf 9740061023700435124228)) (node (lf 1351843) (lf 8634112137980363456536) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 8412553067204515938358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 810740300963545128) (lf 5435957257) (lf 5435957257)) (node (lf 3288670245) (lf 8634058096983858167836) (lf 3288670245) (lf 3288670245)) (node (lf 936861435992506508) (lf 8634058113476532584506) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 7231844334202947633172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615582834835) (lf 1116994971498381370) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 6715425585324827770924) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 8781587010278994346006) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 9150287705672744402968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 991285) (lf 100067638165556) (lf 991285) (lf 991285)) (node (lf 778271) (lf 7674512142180183867400) (lf 778271) (lf 778271)) (node (lf 3260743) (lf 7453250307880231714852) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 8191147092427720228900) (lf 155653)) (node (lf 18143888236565) (lf 7822176175558769311768) (lf 18143888236565) (lf 18143888236565)) (node (lf 991257) (lf 8412535051706494795828) (lf 991257) (lf 991257)) (node (lf 122610177982670) (lf 7969669054559328321544) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 6198790635083801870468) (lf 3473779) (lf 7674737351848366751806) (lf 6198790635083801870468)) (node (lf 55528894275619) (lf 6641584557038233780252) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 117659958689846) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 6493929530858903093260) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (node (lf 57727112224777) (lf 9150611967044938924060) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9150611983537613340730) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 8560009907512451268628) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 14228217940) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468971) (lf 7896017206044386557996) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 8412679184486756958292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 6493974574551758274586) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3539285) (lf 8781505954281794551846) (lf 1138823)) (node (lf 87971467526284) (lf 7896017195049270280216) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094124077) (lf 125356405981236) (lf 4094124077) (lf 4094124077)) (node (lf 1585318751787155488) (lf 6272640657369000624136) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 42333143932933) (lf 3473789) (lf 7969930296323065118788) (lf 42333143932933)) (node (lf 125905692598437) (lf 6715425576528734748700) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 8043735279319965663286) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388457) (lf 7969714092754625363980) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 1044931881915957412) (lf 8043591156435308150824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966972619) (lf 126458065109076) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 8191246162823429537812) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 981896878281670732) (lf 5972893719) (lf 5972893719)) (node (lf 97318323159184) (lf 9150404810258172526636) (lf 97318323159184) (lf 97318323159184)) (node (lf 8120901717) (lf 8855491114249139077204) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 7674728324857902694426) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 8781505956480817807402) (lf 1409392645)) (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192414) (lf 8486457135990288580660) (lf 105015844192414) (lf 105015844192414)) (node (lf 15571132612) (lf 8191147077034557440008) (lf 15571132612) (lf 15571132612))) (node (node (lf 7527046286980976582794) (lf 756688309610414104) (lf 8781695132953935151192) (lf 7527046286980976582794)) (node (lf 56628540153895) (lf 8043600157037493141532) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 9150566945342316298294) (lf 129206509478091) (lf 129206509478091)) (node (lf 15973834922) (lf 7969786150348663422988) (lf 15973834922) (lf 15973834922))) (node (node (lf 99516339626131) (lf 918833289358835764) (lf 99516339626131) (lf 99516339626131)) (node (lf 837764100167843978) (lf 7822257249148155150376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080978823360118928) (lf 131956697071716) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986864223) (lf 7305631311597431685142) (lf 7986864223) (lf 7986864223))) (node (node (lf 119307817394325) (lf 1117012563684425818) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074917) (lf 8855355984270085161004) (lf 4094074917) (lf 4094074917)) (node (lf 50033349713947) (lf 9150666042126304673878) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 8781442900588476366880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3441003) (lf 7969876242132420296752) (lf 73735)) (node (lf 725166411895472272) (lf 9150539907251877609496) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5033730115) (lf 8634103146174271488052) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 6051198665889813790732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302663) (lf 819740903416971292) (lf 1302663) (lf 1302663)) (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 128655343566906) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058063) (lf 8191029990041315360788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230218758660702340) (lf 1026920779927552054) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11068316686594672459788) (lf 8043735271623384268840) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544200348022960848916) (lf 9150548943038434689100) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3227913) (lf 8781442895090918227990) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 6346382606463792283672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 9150566939844758159404) (lf 105015642742935) (lf 105015642742935)) (node (lf 761933) (lf 9150639029324633423974) (lf 761933) (lf 761933)) (node (lf 3522875) (lf 7969930276531855818784) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 8191291207615796346916) (lf 155659)) (node (lf 85837127663781805736280084) (lf 9150341748868272947224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576050203) (lf 9150404814656219037748) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609909481630) (lf 7010456377123196321800) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 756688309946753158) (lf 3375481) (lf 8781560010671462629438) (lf 756688309946753158)) (node (lf 55528894341157) (lf 7895963154052764991516) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 128655075131446) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642281) (lf 6125012663782550487052) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456905) (lf 1035920282600914984) (lf 11879456905) (lf 11879456905)) (node (lf 7046766601) (lf 9150638988642703196188) (lf 7046766601) (lf 7046766601)) (node (lf 7449747535) (lf 9150666026733141884986) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 7010555462912068419604) (lf 16175194289) (lf 16175194289))) (node (node (lf 7896026202252887867526) (lf 15301640199) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1450033) (lf 8633886968994110799916) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 8412697198885266473044) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 6493992588950267789338) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3359067) (lf 8781541983078813581350) (lf 1204363)) (node (lf 4228128799) (lf 8855247886883911794712) (lf 4228128799) (lf 4228128799)) (node (lf 499741) (lf 136351522422836) (lf 499741) (lf 499741)) (node (lf 7181492323) (lf 7453232278088559411208) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 8191327254005001420868) (lf 81000834017446539126980612)) (node (lf 99517413499013) (lf 7822230220953321111580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 8855392018564662329398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 7453223273088327909388) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1237139) (lf 1080958477897957420) (lf 1237139) (lf 1237139)) (node (lf 1400875) (lf 9150395800859894513704) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 119861129461846) (lf 16040845519) (lf 16040845519)) (node (lf 974935) (lf 8191291198819703324692) (lf 974935) (lf 974935))) (node (node (lf 5972893717) (lf 963886877818667092) (lf 5972893717) (lf 5972893717)) (node (lf 131953274978448) (lf 112161729380396) (lf 131953274978448) (lf 131953274978448)) (node (lf 136903762043093) (lf 8486484176279750525014) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 8781623041275036631066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 8781541985277836836906) (lf 4630814725)) (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (node (lf 105015844192414) (lf 8043744285419708792884) (lf 105015844192414) (lf 105015844192414)) (node (lf 127558718357668) (lf 7969849198544423469064) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 647185) (lf 837753102903230488) (lf 647185) (lf 647185)) (node (lf 88859811120682653817520134) (lf 8043618171436002656284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439491) (lf 9150611981338590085174) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 7674728317161321299980) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 981883683873701940) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944578863022218) (lf 116559507521576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6107603027) (lf 136354877866086) (lf 6107603027) (lf 6107603027)) (node (lf 210014640521278) (lf 8560009908611962896406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7969714099905612644488) (lf 1117018060974129252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148056213) (lf 8486457131592242069548) (lf 12148056213) (lf 12148056213)) (node (lf 12765561280206010400794) (lf 8634112174264247173210) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3309873) (lf 7969849211738563002400) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3244399) (lf 7969930285327948841008) (lf 1122439)) (node (lf 88521156264080) (lf 8855401009271242670104) (lf 88521156264080) (lf 88521156264080)) (node (lf 13624713411) (lf 8855473082258443518004) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 954848892238331932) (lf 1187857) (lf 1187857)) (node (lf 57727112241189) (lf 8855392004271011168284) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052438445024641036) (lf 9150503897146556252218) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957436268750) (lf 7231817312605183361044) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318390243469) (lf 8043744278822639026216) (lf 97318390243469) (lf 97318390243469)) (node (lf 14497259668) (lf 8855419052257054507084) (lf 14497259668) (lf 14497259668)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 85772107743256) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623157) (lf 8634112148975479734316) (lf 8120623157) (lf 8120623157)) (node (lf 6241755165) (lf 5682227753418909384712) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 8781623044573571514400) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 8781415882289246978086) (lf 548883)) (node (lf 88521223397525) (lf 94568200896536) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414163272302936090) (lf 8486340042399976734772) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376071249) (lf 7010483398720960593928) (lf 6376071249) (lf 6376071249))) (node (node (lf 352267) (lf 3473785) (lf 8781587032269226901566) (lf 352267)) (node (lf 88255274414891845003001860) (lf 9150341751067296202780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 8781343810401557757964) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14027202705) (lf 1080956278874701864) (lf 14027202705) (lf 14027202705)) (node (lf 97318121824393) (lf 8043555127638289121320) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 125358016593996) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 8781442893991406600212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703085) (lf 100067101294636) (lf 7583703085) (lf 7583703085)) (node (lf 999917878962077846) (lf 9150566961834990714964) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277083) (lf 8781397861293667696666) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8560262118987189125158) (lf 1597587)) (node (lf 6375596059) (lf 8043600154838469885976) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 8412634130898297126964) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 8560036922513145774088) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552868493) (lf 3506559) (lf 8191327255104513048646) (lf 112711552868493)) (node (lf 6641602578041397330052) (lf 8486313007608072929308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829174317131) (lf 8486466144289054965814) (lf 58829174317131) (lf 58829174317131)) (node (lf 58830516477995) (lf 7010528436916257636364) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 29139004497941) (lf 819754097288069172) (lf 29139004497941) (lf 29139004497941)) (node (lf 58827831861283) (lf 7822239234749645635624) (lf 58827831861283) (lf 58827831861283)) (node (lf 7583965261) (lf 131955757547606) (lf 7583965261) (lf 7583965261)) (node (lf 7986667575) (lf 8560289130689348747284) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893705) (lf 981902375571374166) (lf 5972893705) (lf 5972893705)) (node (lf 1482899) (lf 125355869110316) (lf 1482899) (lf 1482899)) (node (lf 136354006221012) (lf 8486529212276024311894) (lf 136354006221012) (lf 136354006221012)) (node (lf 3309863) (lf 8781388857392947822624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 8191327239711350259754) (lf 13221568645)) (node (lf 1318945) (lf 8486421091800106762264) (lf 1318945) (lf 1318945)) (node (lf 516129) (lf 8855401024664405458996) (lf 516129) (lf 516129)) (node (lf 61029942616103) (lf 8191246156226359771144) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 954846693215076376) (lf 647215) (lf 647215)) (node (lf 127004935774371) (lf 125354795368476) (lf 127004935774371) (lf 127004935774371)) (node (lf 8043708269824413548682) (lf 9150639002936354357302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 8781587004781436207116) (lf 7584211047) (lf 7584211047))) (node (node (lf 117110136316053) (lf 1080962875944468532) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941055131661) (lf 126455112319016) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 8043735291414593568844) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 7010510428015306260502) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711117960) (lf 1117019160754192486) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309015) (lf 8412679162496524402732) (lf 4228309015) (lf 4228309015)) (node (lf 122060489179290) (lf 9150639022727563657306) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 7305793446681575456800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3375473) (lf 8781623053369664536624) (lf 1122313)) (node (lf 2886000675) (lf 8486529178191163850776) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 9150666023434607001652) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558852591782) (lf 7674512144379207122956) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 5435957261) (lf 5435957261)) (node (lf 2751782921) (lf 8634040082585348653084) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 8634031091878768312378) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 6272613642368306118676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 1053944576715079738) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 95119165653132) (lf 8855491090059883266088) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 8191237156723686408214) (lf 3293453) (lf 3293453))) (node (node (lf 120409073901723) (lf 8412417942723020161048) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623129) (lf 9150638997438796218412) (lf 8120623129) (lf 8120623129)) (node (lf 6376087583) (lf 5682263782215928414216) (lf 6376087583) (lf 6376087583)) (node (lf 3162439) (lf 8191102056431446442020) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 8781442903887011250214) (lf 1138821)) (node (lf 720662262378037388) (lf 6715425574329711493144) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550758555) (lf 112162266251316) (lf 12550758555) (lf 12550758555)) (node (lf 5973352481) (lf 6125057697579801018376) (lf 5973352481) (lf 5973352481))) (node (node (lf 1400971) (lf 3375485) (lf 8560289153779092930622) (lf 1400971)) (node (lf 125905692565667) (lf 8486276978811053899804) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 8633995060882726027318) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136905372803303) (lf 7010483400919983849484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 819749699509993516) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448519) (lf 136353133035596) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7453367392674450538516) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 16107233392) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 8043600165833586163756) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426882133) (lf 9150611997831264501844) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473693) (lf 8781442897289941483546) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3408225) (lf 7453277332776530870314) (lf 872488965)) (node (lf 86441664369572614550798358) (lf 9150422813661565763608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516151) (lf 9150503893848021368884) (lf 516151) (lf 516151)) (node (lf 13134550210374361710628) (lf 7305676339897124077576) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552966797) (lf 702645113813434392) (lf 8781650089261079969866) (lf 112711552966797)) (node (lf 8412526040113556504708) (lf 6863008536317934354460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385855918090) (lf 8412697182392592056374) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630361895557480490) (lf 7010555458514021908492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801122309) (lf 12080701492) (lf 46732801122309) (lf 46732801122309)) (node (lf 90068884532267569981440010) (lf 8633895973994342301736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178579089) (lf 131956025983066) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712016089) (lf 8191048005539336503318) (lf 16712016089) (lf 16712016089))) (node (node (lf 88520954929289) (lf 1026940571136852058) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532067) (lf 136350985551916) (lf 1532067) (lf 1532067)) (node (lf 136354006204568) (lf 8634112172065223917654) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244331) (lf 7231916398394055458848) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 7969849220534656024624) (lf 11074183301)) (node (lf 270365) (lf 8043735262827291246616) (lf 270365) (lf 270365)) (node (lf 401441) (lf 8634058110177997701172) (lf 401441) (lf 401441)) (node (lf 65428391780423) (lf 8781650052977196253192) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1302673) (lf 1116976279800709144) (lf 1302673) (lf 1302673)) (node (lf 1035920284480454790) (lf 7822338307344378200092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634058124478159274122) (lf 117660227125306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 8781650055176219508748) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283269) (lf 12214919222) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 8855392030659290234956) (lf 51132995510293) (lf 51132995510293)) (node (lf 3318163) (lf 7231916392896497319958) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503480342) (lf 8412697176895033917484) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 8855491123045232099428) (lf 6241869909) (lf 6241869909)) (node (lf 3391803) (lf 8781532972581023940640) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 7969876249829001691198) (lf 9740061028098481635332)) (node (lf 11476983971) (lf 9150620972045170425880) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 8486340043499488362550) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 810740301231980584) (lf 3288604689) (lf 3288604689)) (node (lf 26940786647049) (lf 8855419025868775440412) (lf 26940786647049) (lf 26940786647049)) (node (lf 936861435992506508) (lf 8855419042361449857082) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792662138960) (lf 7305631310497920057364) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118207768879251) (lf 13691347020) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 6862999537914772619308) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 8855491109851092566092) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 8191327228716233981974) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 6641584554839210524696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120606761) (lf 7527091336166825705524) (lf 8120606761) (lf 8120606761)) (node (lf 6376087639) (lf 7969660047360073564168) (lf 6376087639) (lf 6376087639)) (node (lf 3293511) (lf 8191120070829955956772) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 8191210142822503530532) (lf 286725)) (node (lf 18143888236557) (lf 8043537104443686584344) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511308763640348606488) (lf 8486322028001467220020) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1004422578034032798) (lf 8191029983444245594120) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 684626317392527492) (lf 3506547) (lf 7969885257028256448574) (lf 684626317392527492)) (node (lf 29140078370853) (lf 6715371533333206204444) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 119858981978166) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 7674521151578461880332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 11275427880) (lf 11879456909) (lf 11879456909)) (node (lf 3288670217) (lf 8634112140179386712092) (lf 3288670217) (lf 3288670217)) (node (lf 5436465227) (lf 8634112156672061128762) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074449) (lf 8781370836397368541204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782210711) (lf 14362402902) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243495) (lf 8043591158634331406380) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 8634040113371674230868) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227927) (lf 7010483408616565243930) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3359063) (lf 7674728331454972461094) (lf 1204359)) (node (lf 1302559) (lf 8043591147639215128600) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 126455917625396) (lf 4094124061) (lf 4094124061)) (node (lf 1585317652275527712) (lf 6494001586253917896712) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 42334217805837) (lf 3506557) (lf 8191291225207982391364) (lf 42334217805837)) (node (lf 99517145063557) (lf 6862999529118679597084) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 8412670160794827784246) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 8191075021639542636556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 1035922481624170540) (lf 10403094675) (lf 10403094675)) (node (lf 1044928033423917192) (lf 8412526037910170271784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714443) (lf 128657088397396) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 8781541973183208931348) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 1026932874555457612) (lf 18143619751945) (lf 18143619751945)) (node (lf 131953275011240) (lf 102266124582956) (lf 131953275011240) (lf 131953275011240)) (node (lf 5973385241) (lf 9150639019429028773972) (lf 5973385241) (lf 5973385241)) (node (lf 3195173) (lf 8781541976481743814682) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 7674728333653995716650) (lf 2483134469)) (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (node (lf 12819316918) (lf 8634031088580233429044) (lf 12819316918) (lf 12819316918)) (node (lf 15571132580) (lf 8560081958509419560968) (lf 15571132580) (lf 15571132580))) (node (node (lf 7527046286980775231620) (lf 810731504870522904) (lf 8781695136252470034526) (lf 7527046286980775231620)) (node (lf 56628540203047) (lf 8633895967397272535068) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 8486529194683838267446) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 8781442889593360089100) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117108525670547) (lf 954862086109429812) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053936882281627786) (lf 8855274917277769089064) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131955422773392) (lf 136354743648356) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449862207) (lf 7674566193072293806102) (lf 7449862207) (lf 7449862207))) (node (node (lf 119307280490633) (lf 1053967666459263076) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074901) (lf 9150503889449974857772) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287955625001034) (lf 8634103167064992415834) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178801) (lf 7231979448788838760480) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3457387) (lf 7674737344151785357360) (lf 188423)) (node (lf 88521290514584) (lf 8043744270026546003992) (lf 88521290514584) (lf 88521290514584)) (node (lf 5033746499) (lf 8855464075059188760628) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 6124985642184786214924) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695879) (lf 837755301926486044) (lf 1695879) (lf 1695879)) (node (lf 26940786663461) (lf 8412670146501176623132) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 131953878499386) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 6125012668180596998164) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822230220957683957892) (lf 1035927979182309430) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390292645) (lf 8412670153098246389800) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429617172) (lf 8412697194487219961932) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3260681) (lf 7305766419586253045782) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 6641530511643681980440) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465886920854) (lf 8634103141776224976940) (lf 104465886920854) (lf 104465886920854)) (node (lf 761885) (lf 9150666050922397696102) (lf 761885) (lf 761885)) (node (lf 3350935) (lf 8781587015776552484896) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 8191327236412815376420) (lf 286731)) (node (lf 85837127663781805736280076) (lf 6641602569237720039448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1414164371881812010) (lf 102266661453876) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 1004422578034032798) (lf 7305604282303086018568) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1138699) (lf 3408249) (lf 7969930293024530235454) (lf 1138699)) (node (lf 55528894275589) (lf 8043537106642709839900) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026932878448541828) (lf 131953610063926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860044900) (lf 6272586616372495335436) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14026940553) (lf 1053934681110429736) (lf 14026940553) (lf 14026940553)) (node (lf 97318121824421) (lf 6641602578033813061672) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302214727) (lf 116561923440716) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 7231916391796985692180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026205551489900678) (lf 15301927012) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7583703087) (lf 8855247897879028072492) (lf 7583703087) (lf 7583703087)) (node (lf 122060287959238) (lf 8486484175180238897236) (lf 122060287959238) (lf 122060287959238)) (node (lf 3162395) (lf 8191093043734633545754) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3391835) (lf 8781559997477323096102) (lf 1335435)) (node (lf 6375612447) (lf 9150395792063801491480) (lf 6375612447) (lf 6375612447)) (node (lf 4094074925) (lf 7822338320538517733428) (lf 4094074925) (lf 4094074925)) (node (lf 6913024067) (lf 7674593206973476683784) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017453136398098442) (lf 3408255) (lf 8781560015069509140550) (lf 81000834017453136398098442)) (node (lf 125906229502117) (lf 7896017197248293535772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 9150539923744552026166) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 7305658327697637818380) (lf 1925227) (lf 1925227))) (node (node (lf 1269907) (lf 1116987274648551468) (lf 1269907) (lf 1269907)) (node (lf 58827026571307) (lf 6863008542915004121128) (lf 58827026571307) (lf 58827026571307)) (node (lf 8781650092566125297862) (lf 125358687682646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974903) (lf 8781587009179482718228) (lf 974903) (lf 974903))) (node (node (lf 2214797321) (lf 981901276059746388) (lf 2214797321) (lf 2214797321)) (node (lf 1499317) (lf 116559775957036) (lf 1499317) (lf 1499317)) (node (lf 119311441764505) (lf 8634058128869695373398) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211559) (lf 6125057710773940551712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 8781559999676346351658) (lf 9463472261)) (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (node (lf 516157) (lf 8412679166894570913844) (lf 516157) (lf 516157)) (node (lf 1892455) (lf 8191210127429340741640) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 10201653272) (lf 253963) (lf 253963)) (node (lf 88859811120685952419553286) (lf 112160655638556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509461699) (lf 8634112154473037873206) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 8191237151226128269324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525703317) (lf 981883684142137396) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 131957099724906) (lf 6107619411) (lf 6107619411)) (node (lf 210014103650366) (lf 6272631657866327261206) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972865490711134356) (lf 1117018061242564708) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12148048020) (lf 8855392013067104190508) (lf 12148048020) (lf 12148048020)) (node (lf 122610245001371) (lf 8855473103149164445786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 8191210140623480274976) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1237127) (lf 3285391) (lf 8781587024572645507120) (lf 1237127)) (node (lf 1335331) (lf 8412697165899917639704) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 9150620987438333214772) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 981870490002604060) (lf 1140957193) (lf 1140957193)) (node (lf 3288670247) (lf 9150539909450900865052) (lf 3288670247) (lf 3288670247)) (node (lf 12249052440094493409292) (lf 7896161328929044070458) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 131957436235982) (lf 7674539170375017906196) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 47832447000599) (lf 1116992772475125814) (lf 47832447000599) (lf 47832447000599)) (node (lf 792728653582860428) (lf 8855419032465845207080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761551593620) (lf 9150566957436944203852) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195149) (lf 8560145016600784257046) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 7822122132363240767512) (lf 120407060603027) (lf 120407060603027)) (node (lf 450601) (lf 8855473077860397006892) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 5903588682303826657288) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 8781650066171335786528) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7305703377987562766374) (lf 548899)) (node (lf 88521223397517) (lf 8043555118842196099096) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325099) (lf 8633913994989921583156) (lf 12819325099) (lf 12819325099)) (node (lf 6376071201) (lf 7969714090555602108424) (lf 6376071201) (lf 6376071201))) (node (node (lf 614411) (lf 3506553) (lf 8191327250706466537534) (lf 614411)) (node (lf 95119098552483) (lf 6641602571436743295004) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 8043699250522946633782) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404901) (lf 6125039685380314759180) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7674638256168252833928) (lf 1116985075625295912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128104984289447) (lf 9150359772062875484200) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 126457528238156) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 8191210134026410508308) (lf 16174948529) (lf 16174948529))) (node (node (lf 13745439023113) (lf 15435874315) (lf 13745439023113) (lf 13745439023113)) (node (lf 7583703081) (lf 7527091331768779194412) (lf 7583703081) (lf 7583703081)) (node (lf 122060220711062) (lf 8486529211176512684116) (lf 122060220711062) (lf 122060220711062)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3539291) (lf 8781650069469870669862) (lf 1597603)) (node (lf 4228112407) (lf 8633895965198249279512) (lf 4228112407) (lf 4228112407)) (node (lf 4228341815) (lf 8486421107193269551156) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 8781397851398063046664) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293049477) (lf 3539327) (lf 8781623065464292442182) (lf 95118293049477)) (node (lf 8412526040113757855906) (lf 8633886960198017777692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829979623499) (lf 8634040096878999814198) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 7305676342096147333132) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46731190542357) (lf 819754091852234763) (lf 46731190542357) (lf 46731190542357)) (node (lf 90067113590792198824411146) (lf 8043600163634562908200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448785) (lf 136353804124246) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 8781650059574266019860) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 1053959969609433174) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532087) (lf 126455380754476) (lf 1532087) (lf 1532087)) (node (lf 119311374647448) (lf 8634103164865969160278) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326247) (lf 7969741125347505913888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 8560262121186212380714) (lf 10000375941)) (node (lf 270367) (lf 8855355973274968883224) (lf 270367) (lf 270367)) (node (lf 4228259873) (lf 9150548929844295155764) (lf 4228259873) (lf 4228259873)) (node (lf 65427989127239) (lf 8781541966586139164680) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81605370723245044590002182) (lf 981868290979348504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875314855) (lf 128653330300956) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634004080183119200394) (lf 9150666024534118629430) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 8191327223218675843084) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626117) (lf 1116991672695062580) (lf 99516339626117) (lf 99516339626117)) (node (lf 33538124898341) (lf 128654135607336) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995625029) (lf 8412670172889455689804) (lf 51132995625029) (lf 51132995625029)) (node (lf 3187075) (lf 7453232285785140805654) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1080992562758418538) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 8634040091381441675308) (lf 3691307031) (lf 3691307031)) (node (lf 14698496154) (lf 9150666044325327929434) (lf 14698496154) (lf 14698496154)) (node (lf 3424567) (lf 7674728328156437577760) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 8560289146082511536176) (lf 79790579942186610048679940)) (node (lf 11208532131) (lf 8855464059666025971736) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918561476612) (lf 102266795671606) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071984270166769830) (lf 7969660049559096819724) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 7046766631) (lf 9150548916650155622428) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 8855392020763685584954) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 6493974571253223391252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279848181766) (lf 1080966174479351866) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96768634421388) (lf 9150638995239772962856) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 8634112166567665778764) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 8781532967083465801750) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 8486204919017992585240) (lf 120409073868947) (lf 120409073868947)) (node (lf 434217) (lf 9150666019036560490540) (lf 434217) (lf 434217)) (node (lf 778327) (lf 5903624711100845686792) (lf 778327) (lf 778327)) (node (lf 3211591) (lf 7010528450110397169700) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 7453340380972290916390) (lf 1204357)) (node (lf 87971467575444) (lf 98966247473176) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 116560312827956) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585318752055656528) (lf 6493992579054663139336) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1663115) (lf 3391869) (lf 8781650082664010203198) (lf 1663115)) (node (lf 125906229436579) (lf 8633850931400998748188) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 8855355989767643299894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 7231844329804901122060) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5570224147) (lf 837764098019508268) (lf 5570224147) (lf 5570224147)) (node (lf 128104447385737) (lf 7527082322370501181480) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966989007) (lf 117661971955796) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 7674728321559367811092) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 16107266160) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 8412535047308448284716) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106603545) (lf 8634112170965712289876) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490077) (lf 7453340374375221149722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 8781442906086034505770) (lf 1409359877)) (node (lf 10805829787) (lf 112160387203096) (lf 10805829787) (lf 10805829787)) (node (lf 516127) (lf 7896161325630509187124) (lf 516127) (lf 516127)) (node (lf 1603336999258325028) (lf 7010555456314998652936) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 702645114081869848) (lf 8191327260602071187536) (lf 6346382602072256233604)) (node (lf 8412526040113757855876) (lf 100066027552796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291233317385788735498) (lf 8486484158687564480566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 7231916387398939181068) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 86321931657363) (lf 12080021515) (lf 86321931657363) (lf 86321931657363)) (node (lf 102815948431523) (lf 8855256902879259574312) (lf 102815948431523) (lf 102815948431523)) (node (lf 131955422773452) (lf 136354072559706) (lf 131955422773452) (lf 131955422773452)) (node (lf 16712007896) (lf 6493974572352735019030) (lf 16712007896) (lf 16712007896))) (node (node (lf 119307817394327) (lf 1035947770391609434) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532051) (lf 7822338316140471222316) (lf 1532051) (lf 1532051)) (node (lf 1794139) (lf 9150621006130030886998) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8191210149419573297200) (lf 13221666949)) (node (lf 270361) (lf 8412670144302153367576) (lf 270361) (lf 270361)) (node (lf 1441185969645944864) (lf 8855419039062914973748) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 61029808136231) (lf 5534689831825006821388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 774704907143184412) (lf 1695889) (lf 1695889)) (node (lf 8486322021408760414342) (lf 8043699236229295472668) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 119859250413626) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 5903633724897170210836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6641530511650192507012) (lf 12214951990) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11068316686594672508964) (lf 7896125290236420390952) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12544200349672429731908) (lf 9150539935839179931724) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3482023) (lf 7305703369191469744150) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 1117024657037197323) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292327) (lf 8486484153190006341676) (lf 12819292327) (lf 12819292327)) (node (lf 6241869901) (lf 9150639028225121796196) (lf 6241869901) (lf 6241869901)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098951421958) (lf 3359091) (lf 8191237178713918963774) (lf 9740061028098951421958)) (node (lf 1368227) (lf 8855491081263790243864) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 9150422830154240180278) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 5903633720499123699724) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 819747500218302504) (lf 5436088337) (lf 5436088337)) (node (lf 57727649128485) (lf 9150566931048665137180) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362968260748) (lf 9150566947541339553850) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792662138928) (lf 7674566191972782178324) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100615985504407) (lf 14227767303) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 98967589650476) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 9150639015030982262860) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293455) (lf 8781623039076013375510) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 6715371531134182948888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120606745) (lf 7822239241346715402292) (lf 8120606745) (lf 8120606745)) (node (lf 6376054815) (lf 5903633718300100444168) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 8781505953182282924068) (lf 548869)) (node (lf 15944730714125) (lf 8412471985918548705304) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8633895980591412068404) (lf 1531963) (lf 1531963)) (node (lf 122610177982622) (lf 8559964864919107715080) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 756683911430455428) (lf 3539315) (lf 8191246185913173721150) (lf 756683911430455428)) (node (lf 55528357437477) (lf 92369446043676) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 125356540198966) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227497) (lf 8781325796003048243212) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940557) (lf 1026913083346157608) (lf 14026940557) (lf 14026940557)) (node (lf 7046832169) (lf 8855473069064303984668) (lf 7046832169) (lf 7046832169)) (node (lf 5436465223) (lf 9150620990736868098106) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 6493992585651732906004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715326495144419672198) (lf 14630838362) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468967) (lf 8412526040109193527340) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 8855401042256591503444) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277079) (lf 7231844337501482516506) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7453376409769309945894) (lf 1335431)) (node (lf 2214846491) (lf 8412526029114077249560) (lf 2214846491) (lf 2214846491)) (node (lf 499765) (lf 128654940913716) (lf 499765) (lf 499765)) (node (lf 6913040483) (lf 7010510420318724866056) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 8560226106682844512324) (lf 80999653353768227677749252)) (node (lf 125906229469349) (lf 98966515908636) (lf 125906229469349) (lf 125906229469349)) (node (lf 963883583311200390) (lf 8486457137089800208438) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 8781370831999322030092) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220755) (lf 1053936880133685292) (lf 1220755) (lf 1220755)) (node (lf 1044931881915957384) (lf 8633886966795087544360) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972615) (lf 131955623329876) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7674755343157132083220) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 1035940073810214988) (lf 2214797333) (lf 2214797333)) (node (lf 1080961228892078224) (lf 8412553061706957799468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426865689) (lf 9150666041026793046100) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 8191327230915257237530) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 7453376411968333201450) (lf 4630618117)) (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (node (lf 12819316894) (lf 8855392017465150701620) (lf 12819316894) (lf 12819316894)) (node (lf 127558718357668) (lf 7305766411889671651336) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 253969) (lf 810731505138958360) (lf 253969) (lf 253969)) (node (lf 88858040197222780681601030) (lf 9150404801462079504412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 8634103147273783115830) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772237994) (lf 8191210129628363997196) (lf 15772237994) (lf 15772237994))) (node (node (lf 117110136283283) (lf 954862086377865268) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944578930204810) (lf 9150422822457658785832) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131955422757008) (lf 128658296356966) (lf 131955422757008) (lf 131955422757008)) (node (lf 210014640652382) (lf 7969714098252183502870) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119307817394313) (lf 1080989263955099748) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557072917) (lf 8043735273822407524396) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287955625000986) (lf 8855464095949909688410) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211569) (lf 7305766425083811184672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3506539) (lf 7969885249331675054128) (lf 319495)) (node (lf 88521290514576) (lf 8412679151501408124952) (lf 88521290514576) (lf 88521290514576)) (node (lf 6644359235) (lf 9150611980239078457396) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 6272559594774731063308) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695903) (lf 10470121500) (lf 1695903) (lf 1695903)) (node (lf 2751782949) (lf 8486457122796149047324) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094493458500) (lf 136351925076026) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957436268774) (lf 6272586620770541846548) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7822230220957885309060) (lf 1080963975187660854) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318390292621) (lf 8634031081983163662376) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 8486484170782192386124) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 7453340372176197894166) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 6715317487938654404632) (lf 102815008792731) (lf 102815008792731)) (node (lf 450613) (lf 8855464070661142249516) (lf 450613) (lf 450613)) (node (lf 6241820749) (lf 9150666053121420951658) (lf 6241820749) (lf 6241820749)) (node (lf 3408193) (lf 8191327234213792120864) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 8560289139485441769508) (lf 548875)) (node (lf 85837127663780156267462668) (lf 6715389545532692463640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1414164371881811994) (lf 7822257255745224917044) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6376104025) (lf 6051252706886319079432) (lf 6376104025) (lf 6376104025))) (node (node (lf 106507) (lf 3424633) (lf 8191291221909447508030) (lf 106507)) (node (lf 88253503491431971867082756) (lf 8412471988117571960860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 136351656640566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 7010456379322219577356) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11879587985) (lf 1080956278606266408) (lf 11879587985) (lf 11879587985)) (node (lf 92919941079177) (lf 6715389554328785485864) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989323) (lf 117661435084876) (lf 6375989323) (lf 6375989323)) (node (lf 16175145169) (lf 7305703368091958116372) (lf 16175145169) (lf 16175145169))) (node (node (lf 7896026205551422750854) (lf 15301640203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3288703017) (lf 9150395803058917769260) (lf 3288703017) (lf 3288703017)) (node (lf 122060287959190) (lf 8634058127770183745620) (lf 122060287959190) (lf 122060287959190)) (node (lf 3195163) (lf 7010510430214329516058) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3440987) (lf 8781587019075087368230) (lf 1597579)) (node (lf 2080595991) (lf 6863008534118911098904) (lf 2080595991) (lf 2080595991)) (node (lf 4094074909) (lf 7896125296833490157620) (lf 4094074909) (lf 4094074909)) (node (lf 6913024035) (lf 7969741112153366380552) (lf 6913024035) (lf 6913024035))) (node (node (lf 95118293082253) (lf 3441023) (lf 7969930297422576746566) (lf 95118293082253)) (node (lf 125905692565637) (lf 8043591149838238384156) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 8043744286519220420662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076801099) (lf 8781397853597086302220) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 58827831877675) (lf 100066832859176) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 126458199326806) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 8191327227616722354196) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 1117009264881107028) (lf 48930482233353) (lf 48930482233353)) (node (lf 1532085) (lf 117659287601196) (lf 1532085) (lf 1532085)) (node (lf 136903762043033) (lf 8855419057754612645974) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227943) (lf 7010501426313609642016) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 8191291210914331230250) (lf 10000343173)) (node (lf 14966841503) (lf 8043699234030272217112) (lf 14966841503) (lf 14966841503)) (node (lf 4228358193) (lf 8486466143189543338036) (lf 4228358193) (lf 4228358193)) (node (lf 57731273482311) (lf 8781505937789120135176) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385055) (lf 10201686040) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 116558702215196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 9150620988537844842550) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 7674737324360576057356) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516071190661) (lf 1026919680415924276) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941055131685) (lf 119858042454056) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 136355146301546) (lf 5839151171) (lf 5839151171)) (node (lf 2040049) (lf 6493992586751244533782) (lf 2040049) (lf 2040049))) (node (node (lf 972861642219094152) (lf 1053968765970890854) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 14899962058) (lf 9150621008329054142554) (lf 14899962058) (lf 14899962058)) (node (lf 3391797) (lf 8560145022098342395936) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3309935) (lf 8191327243009885143088) (lf 1368199)) (node (lf 2617548835) (lf 8634058094784834912280) (lf 2617548835) (lf 2617548835)) (node (lf 111063963566275) (lf 8855491096656953032756) (lf 111063963566275) (lf 111063963566275)) (node (lf 130857454854342) (lf 7305577262904345001996) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 2214731789) (lf 1053928084040663068) (lf 2214731789) (lf 2214731789)) (node (lf 26940786663433) (lf 8043744272225569259548) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 8043735281518988918842) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877774) (lf 8559982885914686996500) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84022336846697872777953286) (lf 12483387450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96768634470564) (lf 9150566937645734903848) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295793812) (lf 8634103159368411021388) (lf 14295793812) (lf 14295793812)) (node (lf 3244301) (lf 8781505945485701529622) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 7895909108658213191704) (lf 120409073885339) (lf 120409073885339)) (node (lf 450585) (lf 9150620983040286703660) (lf 450585) (lf 450585)) (node (lf 6376087639) (lf 7010393326728413020168) (lf 6376087639) (lf 6376087639)) (node (lf 3195205) (lf 6494001601647080685604) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 7969786164642314584102) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 8855211858086892765208) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325083) (lf 8855274923874838855732) (lf 12819325083) (lf 12819325083)) (node (lf 6376005665) (lf 8191075019440519381000) (lf 6376005665) (lf 6376005665))) (node (node (lf 1155211) (lf 3187075) (lf 8560262132181328658494) (lf 1155211)) (node (lf 99517145063587) (lf 6862963500321660567580) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106338197510) (lf 8412634131997808754742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835916005) (lf 6272613637970259607564) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 1116985075893731368) (lf 1204243) (lf 1204243)) (node (lf 128104447402121) (lf 6715425583125804515368) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 128656551526476) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367650955440) (lf 8781505944386189901844) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 15436177510) (lf 1677910037) (lf 1677910037)) (node (lf 7583703057) (lf 7822239236948668891180) (lf 7583703057) (lf 7583703057)) (node (lf 1777753) (lf 8634103163766457532500) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 7010528444612839030810) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7010555475006696325162) (lf 7158066364012550996100)) (node (lf 6375596055) (lf 9150404799263056248856) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 8633995059783214399540) (lf 4228341807) (lf 4228341807)) (node (lf 1603338648727339076) (lf 6494019600652427411464) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112710479093893) (lf 1105931) (lf 8781650087062056714310) (lf 112710479093893)) (node (lf 8412490009117514285188) (lf 8855247889082935050268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99739700883462732043010058) (lf 8855401025763917086774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 7453250294686092181516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801155093) (lf 837768496066019380) (lf 46732801155093) (lf 46732801155093)) (node (lf 90068884478223274941366282) (lf 8412535045109425029160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540220432) (lf 125358956118106) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121032793) (lf 8781695095570539806740) (lf 8121032793) (lf 8121032793))) (node (node (lf 84122774184073) (lf 1117010364392734806) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499299) (lf 128654404042796) (lf 1499299) (lf 1499299)) (node (lf 1117012018962530456) (lf 8855464093750886432854) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162411) (lf 8781415878990712094752) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 7305766433879904206896) (lf 11074117765)) (node (lf 2214830105) (lf 9150503878454858579992) (lf 2214830105) (lf 2214830105)) (node (lf 499761) (lf 8412697181293080428596) (lf 499761) (lf 499761)) (node (lf 57731273252903) (lf 8191327221019652587528) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 1026904287253135384) (lf 1187979) (lf 1187979)) (node (lf 127005875298467) (lf 131951865233436) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 112162668904506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960551) (lf 8560262104693537964044) (lf 7449960551) (lf 7449960551))) (node (node (lf 117108525670533) (lf 1116991672963498036) (lf 117108525670533) (lf 117108525670533)) (node (lf 24741897609229) (lf 131952670539816) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 8486457149184428113996) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 6494019608349008805910) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 1117021358502264839) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986405399) (lf 8855401020266358947884) (lf 7986405399) (lf 7986405399)) (node (lf 122060489179290) (lf 8855473108646722584676) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277113) (lf 7969876233336327274528) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 8781650074967428808752) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 9150611964845915668504) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 7822257256844736544822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130857387475110) (lf 8191020978444014092300) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 3288473609) (lf 774711504212951080) (lf 3288473609) (lf 3288473609)) (node (lf 57727112241161) (lf 8412697168098940895260) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362968260804) (lf 9150539925943575281722) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856716849) (lf 7010483405318030360596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279781031942) (lf 1116994971229945914) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719403) (lf 9150666016837537234984) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 8855473095452583051340) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 8781541974282720559126) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 8633778871607937433624) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 434201) (lf 6863008549512073887796) (lf 434201) (lf 434201)) (node (lf 6376054815) (lf 6493920521460625080328) (lf 6376054815) (lf 6376054815)) (node (lf 3227975) (lf 7305676355290286866468) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 8191210143922015158310) (lf 1335429)) (node (lf 87971467575436) (lf 7527082313574408159256) (lf 87971467575436) (lf 87971467575436)) (node (lf 499771) (lf 117659824472116) (lf 499771) (lf 499771)) (node (lf 1585318752055656480) (lf 7674584199774221926408) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 1155085) (lf 3416479) (lf 8781695118660283990078) (lf 1155085)) (node (lf 99517413531813) (lf 8855211860285916020764) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 9150503894947532996662) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915945) (lf 7305631306099873546252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570256915) (lf 11543863340) (lf 5570256915) (lf 5570256915)) (node (lf 128104984289417) (lf 7822230227550390878248) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040730831) (lf 119860995244116) (lf 16040730831) (lf 16040730831)) (node (lf 203417570787410) (lf 8191237155624174780436) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1677910025) (lf 16644104312) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833297) (lf 8633895976193365557292) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901719) (lf 8855473099850629562452) (lf 8120901719) (lf 8120901719)) (node (lf 3522845) (lf 7969849208440028119066) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 7453340383171314171946) (lf 2483101701)) (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (node (lf 4228341815) (lf 8043735278220454035508) (lf 4228341815) (lf 4228341815)) (node (lf 1603338648727093284) (lf 7674638242969750470664) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7526974222789667537028) (lf 756688309341978648) (lf 8781623070961850581072) (lf 7526974222789667537028)) (node (lf 1368103) (lf 7527091322972686172188) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 8634058111277509328950) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411765419) (lf 7305703363693911605260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516071190675) (lf 12080734260) (lf 99516071190675) (lf 99516071190675)) (node (lf 129204227498147) (lf 9150404808059149271080) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912791199888) (lf 126459138850916) (lf 114912791199888) (lf 114912791199888)) (node (lf 761917) (lf 7010483406417541988374) (lf 761917) (lf 761917))) (node (node (lf 119307280507017) (lf 1053962168901124186) (lf 119307280507017) (lf 119307280507017)) (node (lf 837769598329962642) (lf 8043699245025388494892) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 51133398212635) (lf 8855491115348650704982) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391789) (lf 7969786161343779700768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 8781505959779352690736) (lf 13221798021)) (node (lf 88521357631641) (lf 8634031073187070640152) (lf 88521357631641) (lf 88521357631641)) (node (lf 1597507) (lf 9150566944242804670516) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 5682263784414951669772) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 810733703893778460) (lf 1302667) (lf 1302667)) (node (lf 1035927981128999046) (lf 9150503880653881835548) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388921925) (lf 125356808634426) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 6493929535256949604372) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822122132367603810436) (lf 918834388870463542) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11068316686594672508940) (lf 8486421100596199784488) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12544200349672429731860) (lf 8043744298613848326220) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3178761) (lf 7674638250666331865110) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 1117024658312331376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292311) (lf 8634058105779951190060) (lf 12819292311) (lf 12819292311)) (node (lf 6241869853) (lf 9150666049822886068324) (lf 6241869853) (lf 6241869853)) (node (lf 3473723) (lf 7969885240535582031904) (lf 3473723) (lf 3473723)))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 8560172060188781084734) (lf 92919001325701)) (node (lf 1400995) (lf 9150638986443679940632) (lf 1400995) (lf 1400995)) (node (lf 125908377182403) (lf 112162400469046) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 6051207673089068548108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 837761898996252712) (lf 5436219409) (lf 5436219409)) (node (lf 2751766537) (lf 8486529180390187106332) (lf 2751766537) (lf 2751766537)) (node (lf 112713499443340) (lf 8486529196882861523002) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792661942320) (lf 7969714097152671875092) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118208171548823) (lf 14228185172) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 7527082324569524437036) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 9150666036628746534988) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 6125039693076896153626) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 92369177608216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 335897) (lf 7896026217641687826484) (lf 335897) (lf 335897)) (node (lf 122610245099727) (lf 7010438362724686807048) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162443) (lf 7453277329477995986980) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p42430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aea3bcc31f010d1dd603180d500c61dd43bc889711121d7c3c28075244605ba912c6f70a6d488e17183cf05b148863f9875ea3f311948fc5197a32e03528bac37f22e9487e2f5887ca43b044c90c521b8fea200644c8800a433026c07444d7813a135a90bc2f3242b018c06a8775112e1d7c03c80050579484e1cf80e8a423081445e519981aa46640b847f781aa1dd43bc889711121d7c3fb8077000e1252907c3e308954836082920a89b7027426d520b80de03a2903c2310122481a904c3d90f65481e08d83d922e5481606e83aaa3ef03dc28691f6a40714140318465092d48060318496a3fb47f406a51ff902214da8fec7790ec601e23bfc77f01a947ee031819902e147e635884bca3ef0c243acc0630eb147d63ba80d4857b0af416451f3833e1eca43fc89f10fe1c7a8f8c439165947be38983aaa3db018c174803f00e9468e0cc80f505de0de43d9517f80c6010403b47b380c6468c41b87b3058e0044002917ea347018c3b387892345465e8cb82cca3d71c4c1d35183869a0e8a3c8d19b0f211d5e00b80d523061d5a3dec8370f79461e04d9186a3d301b4126858703111fc644487f08ffb1f943fe51e78e0e0eaa8c9d19301a91dde3bb80d4a30b102c06a918503bd479613a82b28edf018c07680a700ee1d8c3b751e3823605ba19ac40b066947862ec854d0bde171a8efc0930669477611e8222a3b722b43edc89f0fb51dce3de88370ee54766082836b074546de04b810506d646da8ebd1d7026604dc57451d794be04e44fb51d58e82223444f889c8107036c0718082a3a722b4416c89f105947468cd87ba911f2244447477d8efa0352414c829108222ca40dc89f1035473e1fc8d08a39b1cac2fa874aa397091c22551c9887e103a454c8ab115245828e3c1bb0111471628f80e8a38714ac30447ab82021eaa8b7c0db01be45ba3dbc8970f6d4706139865d059d1ebe44487ae8ec722243b1517380ca03548cc81768fb322ac3ec47c7822209a23dcc7b90f8e0e623b6c8990ed943a68b9839890fb1c7c3a090e910f946fe8dd874aa37b45848ddc74121d222a28dcd0db108546de02b80bca36b22643dc5197a32e1eba8d5c0672355464e3ba88970ed51eae04b804d01791d6e54d8ab305162bfa3aac7ab0f661d543ad875f0ff6464a8d9c77901a91d6606a87750ef21d543ac875f0fee464e8c98078a363035424b8779235f22243fb51ad8f6620dc3fd51ab84e60b228d4c4650afe12728d3c19f22e1449e0279126a34b019407b8305033e03543ba87790eaa1d643af8785234701d4001816ea20f014488351a18eda1f1e44c87c68107013c041519f813a1464074519da33203528cad19501a9466e4448784a3331e148cbc8890ef146563bd912302dd1f2e3ad87caa327001c24b51918dae2e223c1c8970f05463e032803f01ea06648b8c07501aa45c43af479390da1e4a8bdd17b0f554636117816e810b01ac042518b912e1eaa8c4c06b01051e3e44c878ea30f09dc1a547f3912e1fca8c2c78f230722643bb41fb813207ea8c0c123030d1e1e3c3886d0f6145fe0b7807522fb1e0c8bdc8970ebd01261e38049051d45e63ad87b2a2ef22b4430c89f10c10af63d980d50eb61df215ac2b5003e0af28bac273058d45ce06a87c522e3225c3ba516f80aa02f28b6c06f04ea0b62044c06b011145ae45888798dfa1d763ae8878a2d31c843a490dda1ba1ce28b3c5f10c3943e602990f883ff02640ff5165816214028b1c1db04154586390874aa2bf098411147cf913e1f3a8aec24f088d45561db80368c431d0431091551139456e2d59156a2b31cb43a5515782b215aa8aac89f1075454e1309151829a08728a7c5ad223705342b547d18e82446c3e8488191021c7a8a6c799103b224440e514b906621043f05149903220ae455882aa28f20ac455888aa28b043c1d151438e3e20bc4488880904b22ac4125141883a0eec1a2513f91221f42399c7330b4205b42c1513d890213da89dc475002e1fb444b8752a273132427b51378e8e1bec89ac8a9115621ca899c61d0a8f223c448883c8a7b14f406e8546a2630074019848aa25f01ac0858319010544062369100a25b0274290846d09b544ae1cc87ab112e1f12894c0db01ba1822893c06b0212070404251258ff2448e4368786a24303840728036a23f18fc88ec741108e446e44888a0a23301c429084a6a21f01ac088910e9e4714ac0744ee39e5e3b8c2bc8f22a22f090c302511580660f2c0b25113821208fc0dd8262a2230424035910f838e0212886c1c30b7509ae06c80e304cd099613580db04c9442e28e8544a21301ac0858319010d441e035831d010d441608783a8a2071fcc44b8810a203027429084d2a1ff14742a280db0c1143ce04e846b21e543f628d860780e211a425446038c0e039c30150fb8a36151287cc06b021a021a87bc2430a3a182287ac06b021a0212879c4ef0a32134a878c51b094d43be158829d006d43b62ee84b50b8a43ae3a0882b21d322ac44d50e784f60d0a872c88d108b227c42250e386ba1d043e0887b1145438633690cea1bf17642e350dd9116436e45588a8a1b3167c2d18d86953f10a454f50d787261c0286ac43521a7107c20650d1a13a421c32e901ea19f09ec17050cd8bb217bc2a685c4a197178c27350c98b3e320a863c39306b9) (q (ReplayFast.packedGroup 6 0x4be604b810301d14bde33188550ea54bd602c80be9e773cec11792f49e773cec79c82371f413cee11a823104723cea97ac23304623daa979c76d0fe94bc623292ef892e4bb69108078a5d70df41c48ebaa5d3090c0889222a5cf01942bf8899224a05da971c04300ca03bc971819325cb1e0c3b552e38412029a970c04101ee0c2403c52df8082125c96ed22100ed4b6e02680be9ecf3d547b352d9825248da96bc5ff0b9d4b56122812903ed4b4e37986510db947ae18d91eaa5a30f4c0b752cf87460ea43838324a59b04b41d781f6a55f042c02992aea5974b142e752c9846a0f640b752c78c821232962c187031e161c0e952c381e6011c27280aaa5831cdc34941fb8b9e07ea3dcc34f04e21ee28cbc37f04e6102c1ec9196a57f14a423752bd8aee05da95dc7fd09294616049838123094ae68bd82c8a56f0f648f18787058d4ad61799174a567146c25452b18482111a957c31f010d465e8cb833aa55b09bc8f6917b058d4aae29484a8a3df044c8f747d18fa20f22954c06d049603a2953c24d030d4a961ea816ea547006c043524586fe09cc049806723661df43d787bd24894a8638383a6a45f01b4917529f8b7a078a94ec40b0462077a94dc44725330ed42245297849e3c8a94ac12702bd4a4e36386eaa523042c042528f88c21252946c6e101d14a2e420875f00f94a26091818ea50f017c2455285849601b48e2528380a2021a940c75f00f149fe00e8084a4fb005424b527b8a561bb293cc469094d49de1e782cca4eb0de432986f50db949ce3c382cca4e31474305526f87aa4632936c4e5015149ae28d853ea4d311a42c284a6a4cf11a42455265806a1232930c8410efe1d7c3fe9260a4c709e415b526180f2001c24a512b86f2194c37a912b059111e616487ad0f6a1fbc3fe885d08f212642cd8690a4bf15fc0bb51ff908247fa92ec2790565496e1e78442a4b31dcc0535245858e491419d525784f20aea8cbd1970f7549562308496a4a7048c0c352518fd21d02927c52901d11ee61bb87b9066d49361ea924ba2ea1e1c8c652498f064632923c101010d49161e79243880e110a915c10709ea0302903c469091d4806028877aa3f70f3c22451f98ec601e28fbc07522fa46323d3c28f0f4e1eea8fac89b107e18728e0c1110a7d46a6407889aa347014404251978f5e45d28c9c1992319463e0c8807ca22b0b34865d1ad092d1dd60378774a18f023c8c942bd80ce0af254fc067232d22ae02e9114914f013c04248a5812a47da3aac0690ea9228e114918e866b024c19a48a1812a47e244fc385240d227603491c09133143c8d4476f811e1dba44bc10f0755064e11481928ef301c43bc489180e248aa444c22923f5221e11491a29103141c900407980c601e203ac06300e901ee031807a80ef018c03b407d80c601f20efc09103bd0b1e03382c68157023c055433781260cda0f0c09103c1078e04881e2893301a424c449780d2125a053c08f014d12e604a84b8892b01a424a449d80d2127224dc06909350b2e03382ca859f019c16742c980ce0b22166c067059905de032817682e301940b8417380ca05ca0bac06502e905be032816e896f025425b44bb812a12ea054c08f015102b604780ac90f714cc865433b81260cea25ec09509790ce6049833890e310ac54f486f8852431a436c8911101214e4488852904f224441347d591221f52423c891108d21a644f88869017227c40547bf913e1efa3cbc89f0f2d216644488588f4f22243d34841912e47d200bc897002d1ffe44b88688fd7225c3ff423b8fd608ea090c7eb02411fa63f587e88fc71fac3f147d38fd61f4a3e1c7eb0f851e7e3f5879e907f210441f4833908220ca410c8411041203e420880e8f3b21043ce486590f6219242ac87b10a9203643d880c909321ec424485f9156217a427c8ab109d1f963f2887090bb1f9442e48178fca205a41bc83710dd216e41b885a8f5320dc3d447d790da1f5a3f7c8990fdd1e9644c87a48e83229c3a0489b914a1d02443c89d0e81221644d87409107228c3a047a191421d0238fc8870e3d1e06442871e8ea7220c38f423b8f4208ea090c7810241005e3a98016a2eb019c8ba518d823601948c650f180e243c2920c10d21f548fe088910a89a7027426940c5812e0312060c0970181438603790e085b301bc16c44d5813a135226cc09d09b10b8603782e085bb01bc16e42db80de0b6a16fc06f05bd0d2e04d834a8687026c1a1434581360d121a3c09b068d439e04d90e68693026c1a444a980e212a20c3c06d030d0636036818c831f01b40c7408b80d6022a05fc097017d02f604b80bc8187025c061418b80da062a0c4c06d031107e604c81f883ef02640fb41fd813207f2255c071095512b603884ac894f01c4253511988da446291ec10d220d48ee0299110a19f01bc8675239809a04040425181847e01b40da91808f8321ec3e0523780da08fc0dd8186a3c708c403383d923c512be03884aea3e70bbc8f952358baa18228f9c0f723e548ce1ea87b29eab0f441e98f54a46317d45e848078fca201a897c051225d1e3644b878c832704640c9816e810f01ac043510980a24422917c23f01d148b613a82b68b87170c2df887c8ef7042404240d58ef60352915c1132453146c07452278226488e28e80e8a327464c05547858876) (ReplayFast.packedGroup 6 0x1b40c4802b01d1514e03782db005a03a2a28c7230e71513e3148636a89b0604a25c5cf26a61652a24c24124314dfe2f8937f0e3a1c6ca23c6b5288b45dc3a3537f8be24dfca1f45578e3a155c31e53678bc24d9aa21c43128854d0e322864300be4d0aa21c0a509db220c40684eca883130c27e53518d9e18a49a886b4a87f17642f885c4a353178c8d4887aa87b02ec1b8543b87161bf2a1cc84710ed50de04b809b06e550d604b809b055a0dca95cd2b900f150ce4128582a8630f5481154038bc2500a161c2c325ed50be313887ca85b3dac1ea901ea8571a7c17054298a6647d2a13d39f0c3d509686d8748a847027404d86c6a83f10fc9bc47818f02503e410855ca80710fc9f0533382a64cca7fec869111a3e7e39087389f170a8c1b64f89825e08827c2c7410f3e083a75dc357069e3aea754cea906a63ff2142cf85050a0a2c4834f8591f60a1c4a74ee78c5218e274bc09b1dce3a5c10282071de53a5e77380970136399c1018e969d1319e432249478b4a23ae2a5855e91a723ac4a388c70272234a4a3c1350266251a475c8bd11c204dc47548238fa6208a476c097013602647448f8906a63e2a472d41f281e500c472802b01be061c0c7844311da23d47c285df2812270a7c2c8f5084a027404c8f850fc6103c0ed85d513853e16212874091db038406f80d7013a026c2d7874f2812182413392930d8a3e147cf88ed11e223bc2f894218d9e42727cfc1db28413e1604c8f9f1f4218547c25421938226fc367825b1fa1507e21c88e4a83b220c3ae86faa8370cbc20986b7283321943ef487990f2220a7c0c883109218da773c097013602647468f8104123b9a4afc43512bd4bc628692f0a82f4c4c35b5415a3761d229f0c42327c1504e441875d0dfd504614f83729d37025c04c8e8f9d363a3a9fac54b0be243b274dd3f51dee081c74d540f87e22572747ce8f1f0950362a284fca81717c42e35409813a02642ea540792da50161f38956a807025c04c93f3230208829f9c0970132087a472c09701324fcc47294032302087aa01d3f311ca500604b809904414ffe1f38936a7fb025c04c81b9037a086a9fdc86d115d4fe63ae8882a7ef4c5c3d04ee9a6821572747cee904123a3a9fac203040a39aa9f9c20112b2037c04e844301c2035c04c8267246a096c21d8fcd0ba64fc62f88970a7df09ec16d53eda2fe4fae8be816ea7d309d418682daa7cf016406053e5830215a42c785910a4e181a9f1c6d710d222b49df53e1865e4f7e44287d908194f76866859f0bde4f6e416883b0c3d4f6604983770ef94f5e13a831105b54f56033826f002d4f4e28884650cba12729e8c65d09354f3e08d9198a79b174426d53cb812a143c42053c9870a08e48d953c785d209bc14753c5829e0f320d0c1a102e94f0e9e186130c363f629e1d0ab0c2e3f5a9e0c247083207da9dfc7290e914ef6087824101d14eee08793b9848603a29dbc52909594ed6389851b0a8140661b28e4584ee0d0a719ce331c8a0bcc80c53b3821201448c44e33860e0bb41828e32a7631a146a453af8cfe19f46a148a99152222a9d2c06d27494eb6314863ca757138426f8e6ca5bb4b7424a53a99cea068472e53a7a3a6171a9d2c0710b254e8e08881031ce54e6628392ed09353c261bc837d1e111ee635887b88ee70d4c3b94195832a4e629d0c05b02c51dce053877323bd4bee33682e0a34301148d040098a221ac41c180f309c202a43b587b70fd612e425d8009002a4bec0ee833aa73f20fc44d539d8232046c72f539b825a07fa8ccc06523314e6608c8207045e077c3c88170a72f09c41ab91dea72b0374375539386ee09c41a78336a72314543288496a34313841ad80ab23420e629c7c0dd271b0b6c9c5c01f010d4e262c49387848a04a40c753858b0a4e0e29384aca6a714849a9519d845246740ba538188320d0a9bfc833116620c443286cf0d6a4df638c8746a6f704140605379865e1b3c82153778176088a9b6c45926d94dd686d8746a6e7013c04353718c4e18e29b7c5490b32157a427c663109e210a9b3c54926cd4db639f85990bea47349b5c61f26d320fc45953678b3247342af9365903a22ba9b1c43b22b14d86344873882cf04940fb416182ce00740b0535f8d9e1d223cbc79710754d76238855ca6b7219499353598b5615aa9abc41f08214d562148882a6a711b425453518c6e4d3e4238862a69b02ec1ba4491a6821592244c489004212429a5c88326931d743805347820e03029a2c05909e64d0e235848aa683208444d533f889a1d2299ec81b108a18dc38e855ca61f02ec987533b855a0f3299cc4810add4cde442885f0d714cd60c08594a6670a9c1e6533191064cbe43286baa65b07bc995c4c90ba94ca62408648a64f1b3c35c441188721042992c4c90b9d4c8e3ce889aa64320ec30e531f88e215a298ec1810b5a163a98dc1ef0ba117262f885c8a63320bc98bc81d0abd204e3f78812a62b055c2b7531390be2212988c5a30abe15740978471261f088c28082530a5e189297fc5db25fd4c363428738a6170d043615309910a1f642095307a3aa1ce2982c09501264c02981c1590799407629984e89ecf096c1064f559ece3d541ea901ca60318a435d52ff8a96172a8e5c41923954bf603387fb235e45e48d9800d05914bee04a85111081))) (q (ReplayFast.packedGroup 6 0x3e1621781391f093cae2cb8f2b0c26186c9e185591e013cae79590a50c2a3f52aa8c6bb0c52104c608441188223052aa7c5a30b323152aa6c95507e224ca552c42b083e2a92aa5c401164d55262d18c2aa6274c4c9934f2b8ab23cac30a8efca9932fe41f88c2a814f0dec05354438bd6510a963c05f258d4b1612692c4a30b08c48c2484f8cf6213aa40c729299148ce07c94809d770bcc919447588c611d2754cebb1d51506e211941aa793019c9e4539981f24e629f2c5ad27c94b9e11b92e6a5a7145496952b7870a4ada895c2f1225547ce1bc91f2914f04344535163884a458a4a3c5db128d4dfe367937ea8d308cca3454598806516295ec23725794f1e01f93c6a7a314549e853b18cfa4ec2936c0f324d94ed608993b4a5a3090c30551eb822647aa450c23525a117262ec85c8866b0e0419a489d8a1a228244cc38311391dbe0348898807700ec3b751e5861e4792a82c05f2a0953f628294fca9e3071ca7b40a9849253c2021c0430151518e11f9462a41f092c90755478cf64dc2aa2c24f08914dbe2f0936e832701940c9477982161de2a51c5ab2945491e0269246aa87015c15d554189aa11ac2b7553f8cba1d52a9ec71d0b9549a62939268aa771d043cf820caa7300c400e82b88fef1fdc000800f25b954de091801d006615ac247553584ea0b72a99c3d52a454bbe97782caaa630664a5c552f859a45ec03a552da2fa01da8f2c05123c954ae186916caa53118424c5527831a4a240e955258a4a1afc3744755a5de1d52a91c26f05ce0b1aa90c52b049e1822a8fc05b02c9547623993ac9bf710bc2188b8e9be33b7470181971bf506ae76e81a3035637c2a8dc6d30d9e351aa8cc10b0755545e1fc8403143954566118d2102722b4aa89c13926cd54462398b48aa1f19ec3428d4aa75f35149d78d3eaa1b034c06882c72a171e1c0ba55098cae0b2c3d887b522461ff40ba80d10935541e1378385058d4b6e08092daaa0b0c6c1b2864104ee0adaa81c24902cd458e2ef9162a1bb1c8486e8746aa0311a487854ff8b464c1aa7ec46309be12daa7dc667255553e613d8344a9ef042404554f5835a03d403a54f3809618d423b54f18a46173430454ef898e1b02a76c10f04d151ce010846b075a51caa75c24b089153a613a82e0a9cf0d041b7484f8c4e4dc4369884e8f231e440f154e580b202f2a71c0530109521e0859486a8eb1974a3a54e18bb6152c2ae54d7911a176c2a594d6a73f4e7c31254df85661922a6ed1df0f7a4f62a6dc3cf23955366892849ca9af206c2ae54d581ca036427a853ea9a708dca68c57f02e14e96277856b091502a610480ef015126de9d289b6a99f0f6444354cd81b2006410a84f3017d532e19790d4a9931b4c33054c78da610ec9df54c581ee0bbc1bc884123321d7c0018074a98709cc15e51ab86fe46aa956c2e925595306009849c91d7176c47554bf8ff246bc89191b3001605c2a5ec5730c1552ee3138636a9730e1490454b784523972a5ac00f093952ce3c1816ea9631a54a4454ab8e421d1aa54c4c90d81526e1ec838523394f3e05d85009c13119425b4ded845e4f3a6f5c165039126164c28df51bd208146f94985930a37b41038e08930b08241018dea92ff0a2c31f494581c603640c88269293523364c28597119a0644a5485ab291e256c4a2897f295a20e486d9362a9532334a54819f295552be40d883b295b178430f54ab81c60364466819104d2251407280e300da182c7a452ef802a001497754a981c60364466819104d2039403594a90c16385aa54c8cd03222512466c98501ca038c037806d291e11244ad88cd087616bc305942ca94f010403b84770fde1d82a4dc06d00d6526a818c5d9237d3dee3af87f3092926164c2806f00da527c7bd903107aa523c4ad54a58a9215724c2d4a500e201b4035949f03a2073c2c9898504d605344bf52df88c24b7a4c2c59913095296a5194a4a943039406c94a0a94b23342d08984a94701c40368590a9431a842a2549f81ca038c038806d0b22182a6fec1a31bf9526e76e949b034e52760cd8df0a93701b476e806b293337f40cb8df49dbb06b40d4819f1db9525e167878702ed52563a78544a18b195c32e90c4a9274dd441c5491887650b2a47c0e300de01b41f2948d876a111a4a2c25d119906960cc81a51dc122ee4a288baa9170ab432448bf917e0ffc1fb88f8917f23141fa88bea91301c40378672852709bc3fa87fb0f4a45e442d829305960fac3485487863e022aa42c3132312520e00f82d8a9031d943fc8495000e01daa3fc6bf0cdd51f61bc82bca467067c91947558eaa0b22a3dc12d024e0872a3cc3b5069551de1379475870e0b22a39c56902c547e68fc88148fe3014c04444758a0a137c25b84750fe2200aa38d121095151be33593d6a8db27e41fc89e4a8d70374377479589e61dce23584d28ee309f416c40a788160d4c05381df000600443b940a78f2a1e4c3de8771066a001405354698b82078a3b9c3770ee5519e117811b02ed519603282370ef9518e0da8188a8c31734880545f80ba1232a2ec23502ed516e26092d6a8b30ffc1fb8b2aa8af220c43286b491a32194418413791a2515c4f9813715c9515e099813914b923465138ab1026a310245dc8bb11a204e44624945928a237c09b88e8928b04d40998944a8ab) (q (ReplayFast.packedGroup 6 0x2bce1da90ce95231bac3378367184e109c5b98a9115e6349469895d50bea51b2161c32b0cf21cec2c683b5082a3cd4161869f216732e485942c385b219dc65c95ef2bee0b0a79acd4d1a4a34c4aea85f52c0642f437b90c09baf0c9c1b283249973109caab935b2626371c6eb8b010be21b5c09c8f3495e703a465c85950b1a05fc2cb91d715e6582422d86f7273d584e2139313167958462139312ac1f1b4c6ce4b3d87ea0f9c59e560d96524dfc5914a9187ea2a42562cac516cd5826b048f04ac171b3c36b8d48ac133cd430b8f2cac0f2abc9bf8ab6aad30e1475d4fab8d9e1b5c6cf4f7d8be217d46c04f318b4a55a20caced91e623df485a8fab218239642bf8194ac0b16541da8186aab31b3caac5603a0de41cc3a2905a95e75774789479995e61e62b00c59f1a3957fe1fa8b70abef18a4aab86bb0856219c55795cd9066451e2a5943e98a3152ca1f85a3228e3e7a579c525097e14e40728c51077a2bcaa89cc5b18e2152c2d1943f22921572579c3670a020e743a7833d013a12c401b8485294e558419e832b096251e457954a78656309c859d5872aae308a628c33d013a3144855c50101723f9e1de80369be337c472bc3f91a5137c6ab58e570be217d46d58df121a1395e85590b320de3f9c72b846101f60974a5350d195fa544c6d84f01ab9a568277bc1830b2937c636b91689b070fe46e94c5189e6565c1ba8a5980be123a3ccd59b14b21e62579c4272aae0f9c1fa8b36958b0fd45488ef716750b0e5928c5718c2300c2a5862b0e521b5c1614a5989b611ac52c4799ab36136c23587990c8619241b495f88f33566c26d874f08d600a4896809d0f320a041b48ac515e212c4195825318a2136c235833d0a0214bca3c8df1084e555c57984272b3a360a6f8c4272b4255ac6c1c62510761f3c1e483f907ce04e45634af195e232e6074823f0b292b161b484db00421d3c019816508d600a4896809d15e203a42808cb9158a12c419584272aae2c161fc8d44958b2b142208b0507ce32a2582d0a504b604e41fc8f010be2374a562c33d28f21c3c384866f05c22b146548d8f1b06367257cc5f121a12b16aba8af9158a2c146c1c5f10876434265cc74f184e12c419e832b28f232e2578c53b0a011e6619e959b09b61d3c014912d065602742588375013e02cc0748df104a608fca3c859518a21e64213955715e22bce6c58d9b27ba360a3ccd5a10f322bca6f8c4b12b36136c019802102ca1d3c20a8df0abeb17c4a36c25b284d37c619e832b28f257d46f884272aae51b45728d8b2bee32926f8cdf11952363cafb8ae8abeb2bdc65cd5bf2afa555a57bcc5b156a57dc6034af1884e555c3cc8af716064f745784799884e04e41088799103a4dbc1fc83e719712bce57c8b0b27ba2bca628cc512bea2abc55c93dd1559314662d8c7127ba3142afec0ff23fd55861fa83f916e951b6aba95529be355d48524a6388022a0a52cc3670e2a14020d5d46d039206ac6f889ed14c62964af88a5aa8db0724ab0957528d957ee32195f98e1e1402afbc5f104b610ec7e655f58856555c62b8c672be23132af9caab189230f4af8c25b27b93ed6ab089e493f7072412d8f2b2ac23ed470a8fbf05de27eaaf7d58b1dfd57b61fc8dc8a65f18a4997883096e70fd45b94d03aaaa340aaa5d54b18e157ae1fc83e712d54946928845cabd3016c1ba55e7aaaa33c2af2cc0f083e3bfa5b3c3f516cd578e1fc8d02ab37566c2e855afab5e1af26c1d5571b05342e1fc8d0a8d7b18ac36b86bcabc34c4c61455c5aaae571499b559589e656529efc43927bd577e41088951f3d5776a8d8d4cabb731bc63188690d0a564aaecc3f91a9d575eaab93131b6d57562cc8d30aba71cac8df55d187ce334aae7cb032a2636e2ae6c3f92b972c2ca898dc0ab9310ac55b530d98de314463187210b364c32ae3c6b92b8b1b3c63255c3a39a3142ae0c1c92ac228aaabec42b2af956fe63395bd87e2300aaddc4852b730abc32455b787f2369aadac699075556ceaab931307f2377aad8c3e719694c269848cf2ab5f21b443155ad8da64efaad5c23d01d156a62428500a33b01948ce55a78fc6104aad2c5970e79568e1fc8d9aab430fe46d255518e82220c3f188652aa125163878642918b01b40358945039223125b2cb6507f6366aacfd58b26b7555c441935b1b314d3e9a78638ab3b168caaa8d44938f555c441935b138d26de2cb85a30b3226daacdc41b2b215656aca9597203256663888644ab2f0dd43208716ab2b1c2c8c38374ab27223439c559184fe0d2aac7c12d006d56362158ab0ab17109c2158aaa9dff3104aab8c44917701b403581cb11763bfaac4c4272b0f10ac553558588562ad2ac1c25b04153bde09c825b08763bdaac0c4270856237aabfcc471556311461e86cf0bea096c7f6557d957255ee1f88aa2aaf3166460f557784f60d2aabac13904b655ce77a84511ded55c600f834aaadf036c1a5803103ed55b60928164aad7168c2cc8d34aad31664520556787e2301aab2cc0907e231ca0d5c1ab14c6167c52c5563839216daab0c5a51be1557e0f980e8aabb0fe45764f2fa782091c01280e89e5331045558c0f188a18a421293309dff3bfc79486171e5d556e51683f11435556636b8c6aaaaf18a499855558c52109c998555387f22c0a852c3f91615) (ReplayFast.packedGroup 6 0xfec60a8b650d72309c9889351188e31a4624535189624c3c9938c28a67f567c639531198be3174634d3270d9e1c844a5c86511624cfa35ccb652bee44b425890ab158a31a44a5930f2ab21ae24a5cb65017612c44a58c5d15fe4c9c36793cf28da2184297960d10ea0e5437f4c15865630549888c26a6331aec31495c6a62357dc89684b1158a4c2498786bb0c5256c4632530f8a9602ec04e84b110c6219c40e883325fe0754110812f0ac611c49e7851909b600a401980211a154c2662b8c5d0d9e4c9c4328861116221d48e78c01261219e433d868718b2338cb0653098d9e4d4437d84710a5e4f3a8e7c72d08761d2277fc3f117f9367e1f88c009a17088410f8163022233e612f80e8982b0cf4896832b09621f7460a8cf9188230fc31486bb10ca22c42f8936328f22ff267cc74f017612c467c87df265e319a67cc74f0962315c62f86290b461c8435d8863111e4d847cf83f1164619e433e8c0118b2338e16a8674982b149426d846b0e124f3a3eecc5b0fba31121fdc33d065612c41fd8b652b89172e2e590ab18d12d9605d8b0108fa2bfc583c0e509b52c0605d95fa8b97316c2e58c4495ff027423e848509b600dc06e80e703d6088410f813d04d12b964468895103620fc98843fb865612c41fd8efe9063100c51347df8a96451c417882d103a20ec98843fb89620cac85983fa8fbb12c43a785cb98e2544c2d19147263211c4416812f10764c3a1fdcc5b2aae315a0cac19507f610462138aa487f7566c0ca953d2aee44b419584b108220fec572883115fe576c2e5931315d6152cad78677160d172e98986790fbe342c0ed84130fba1f84447883325fe172c6d3854d1f3e57546c347dfa15633940ed84130fbe1f84432883325fe1af46cf4affaaae4c4c6cc8b01182a3402418d53d225a0cac258883126260fe46ea483195d242ac98988311b212ba6aab93131b8d2b960ca8ae515aa0cac2588ce303b6104c3f0883325fe4c22572d59b032a0cac547d3df19f10feea9e9577225a0cac258959515d2555c8e783fb19e22b940ed84130fbe219435e8d950cea1a7434d8b6487f7565457484b10656555c8e7953d2aee44b42a595a72b5e2bfc33a869d0d362a3c1fd8b02ab4f12c41959557182a1d3caf151cf8e9e57b2574c32b0962569c8e78cf315d2076c20987e1106617228e7d5a706561d3c85284b1182a473aaf7c8211095569e3a78d82aa7b1494ae64411832a566c19584b10822303c61f8aab188a076c4429331105654f2208d59b032a1044aca832b0962309cad38aa7110a20ac97f81db181956561a5803504ee136c32485392b29576e794834aab4f4c4c62e4f2984ee1912208c32b09623ca420895571822315c5588c1583b64bfcad388348823305462d8ab52bb6076c41a87e30821576e60a8c5b156a076c97f55cd869600d426d4195ab120652562cc3f158a3112ae4c54b0b46451cae6882eab6f10ac5594b7788562aba3ccc4272619113e21395c8832b1e640ca832b0962576c22795b707f24c4c6d2444fabb61e64acd8195089e0fe45bb55e18302164aad9c67f28a12ddeafb832b09622ddc9898d4e96ef44b42588de71baa23446f283f52b662ddaad7c62b0e5256baaedc4b106561e64ae2d5e1184d56ce34c866eaa4f0f242b1828108e21922548c1110a8928a61f88c04889f06543cc959b225a0cac2588a2915225844ae293270d9e219443088b110ea4c3439087490856113c55886850df94c362158ab895232a44a93842f2b6528a6aec95ef2b0a31c44348721111a576c98685970b4e0fc42c98a290302301a98bd331262e1e82afbc5250dd557562cb858cab9b20741e2855ea62f1c7498b55c1a166374a98cd1470a96168c98c55b1a6fe315aacfd37f18bd4cbe9979146aaa7555caa95527aaaa2c028e9c1d52b052a46ae4955718c906563cc959b032a039425f851915220cf404e91d30a0212147f351d386d213cc32450ab8d2e19ba548c33d0656027454890aa96e7096c1084a91896211c48e98b732b3e58445488b011b8e04e4a9351d3a3a634942138366aaff189c33d8f80aa4f451c2a591490ac551b635282a30c95511634b8642a6834d042b151d3ab0a57bc62d90b3a1d6451a79acfab1b3e364439486bd0be25112418cd3b228e20c443286bd1a913b8e43a86fa997318ac9984c6b98d64dfc6104c6b98ba23446354c6998de311462d8c690be2451c8e98afb8e521b4c3a34ac5a6fe311a468d14711a21af2548c6292aae1aec21788672b9a2bea1b3c89b1066451c69c42c3ac1e368a0cad59b0f320cf4203912d065612c426d86eb006600842358165058613c41b38a910c861924352873b247a15142c680db02220ed420d95272c2655fcabc95c10d9e0652548cee316e62a443378cb895231a7c65c436789b600cc010816508d60d9c32186a50a8a04441da8415158a2bda1b3c52f09b600cc01086eb067a44b41b38a910cde3b8c2a2810d076a0b846eb4ee385720dd408983aa9523059439d858d076a151406d8111021a063c0e991d72b6217d47714367ab0a316c55a85f104b61882161c4db006600840b2846b0dd60cf4896832b096214041b4836701661924161866f21662a425b9d5c50856581a548d12d0dd6136c258833d08d600cc010816506d20d9c32482c30cde02740148a910646)))) (q (q (ReplayFast.packedGroup 6 0x221441990db228e473486883f1195d2bde21383b5083a07547c2889b10664bfc56183f115f913c6135952701ce136c019802102ca11ac3a7819509622bdc12084412a6e3cacabe84f096ef10acabd44f1913613c441991471b3d2bde07384db08d61d3c258841d076a0754679953715ee140404f95bf0c5254ec9868b770e42152c8a19146aa771d0444d879f10664bfc7b38aaeaa4f0654a939299a5321072a93c26b077a07e29efc3f91b264c9c6c449b7abe630fa462c3f5152522ee2f891be89e32ae4afa8c5e84d7065404e84c509821d3c2e881f503e613c4474801904d655b446288bb07f226ba45dc09d098a13042e881f503e623a43a789b7117523a690993dd05360dba278c1950ba207cc0fa81d509821314278958b27be23a4a9e825b013e54ea9efc09d27bd13c60ca85d12a4e0064135956d2a7a13cc2788f2b117554f600c802706e20dcc1ce82b89177174400c956d00e201b43a78595117654de278871506e122ee135806d00d6558c45d5527813a065426085d103e607d426293dea8af18a4a0cd11d0c714f7e90993dd04f20dba9eed213006e02e41b8535b8c52515a676c0db19d94d462778568a62b1ae4ac84d0b990e0fc46a246b98d724c54583912d067a342c05d914b267e4f3c2b78519029a05149a8864316ca1cec2dc854501b658129a8c6b91a162c1c98a833d0176452c99f93cf0a3215bc0a6935126b61514088841b8836087a9adc74f0b714d4635c8d0b160e4c5419e914b0b562bc43a8514b813a15a42b5846b028a00da578c0bb067a02745839315225a452c99f93cf0a3214ec07481e715e2087a99fc09d08d6159c01b81eb04413ebe99887a10e32223c32186790e71342e7d78d0aa65f1a1461453278e5617ec8df4d0b9a161d426d4d3690c39342e685833d0d722c1c98a85b11b51342e19e809d0d722c1c98a8d0aa6431a7c39e53158042120c05c930f89b61464280514b813a15a42c9848308d654dc01b4faf88360cf435c874f1e6a4c3c7d785b9067a4c3c583809d1fce2c1c04e846b097e15bc0e181b9038a452c20a8250a61f2c1c04e8d0b9a1615a28a5c0e9242602cc29d81149f5f2c1c2d68da9877a36a279ac021090602e426d85390a0136a60ae8da89e5f039c2244da9813a15bc685c46b1fcd340e12d89f68a8f187c2a3873899f7109cac24cf3847a099c676c1f901ba00cc26d4c6b8bea36a2574c3f91bb92a9600e802103f2039c26d4a8f8d0a353a4e3c427083e30323f0c48326291ae62e886b92b21104e2e886b91a16174435c809d098255bc79781d5065612c40fb834b047a09dc994874f138e57641fc84272aae340c58184390826096c7d787e10f3a0f1cac149c78962309c55295508d731304262832b013a12c40f781f50832172c35c806f00da0f944dad5eb2a991ae600c94a30e9e233435c84810ad215bc2d8815c8d7356044e385f51369172e0fa833d2abe00dc05984830a0215bc08995e887f7039c0c34195ab3644b419584b1032a02ec1fd953d0d7231ac68581ff0442087c129914b038606d42c985cb151e2ba49878cf319f64c846764cf399e6584479a532188424c4a79acda721563cd2679ccf326b54c3eb088d9099db4f746764cfba7ba361a679c4212bcd2ba62588ac4951f0cac2588c4519e6363c2138d8515d243322e5d12d017631ac68581ff0442087c8a581b50386164c2e58a8f10ce02ec6358d0b03fe0884097953d225a0cac258930f19f658442a595af1aa242ac6a44cfbac2233ec9848daea6331e8489f881d2a4d4c3eb0884272aae575c680930988724d9a8a5d57102c5342e018834a98d7039cae64aff848e111a547c32b2aaa2a3a574c43915d12a3e2138a8e91a320b499045cb8b96219e39a87508b9754f4896832b0962219c2e5933f215631aa433d53d225a0cac2588c272632219c419914726111ae6acd83fb032a1ae468583f92a7a234419584b10e9e36946cd8aff19ed342e19584b12bca576c3a786a318921f762008b1e8d73566c0ca83fb0fba0fe4a9e86b911a3576c05d8b010e1e1c44acb46b989620cac35c87dd11a21d3c9ef4aff8842555a468c32b0962109c46895db0e9e1a5467e8dcf08721af4a0c840c91a30cac9a847dd817612c43ee87df18411f7635c832b09621f749978aff2bb61d3c34a88d118d92bfe3a78c668fbb1d3c62f46b98fba0fe435c832b09621d3c2138d090872451c574d14b08191ae63a78dd287f70654acd86b92ab20fec19584b115d2109c57f935a95d32bfcaac83fb225a0cac2588ae90a964c3c99384272aae17c48a3882f106620b440e88b3107631a49b185970b4a16646648a752bc2575a574c42715d12bfe19e80bb160e027457f93cf0a32136c01980210836342a583c029160d55661fd833d1a72555421385f110d222b49b19479195155562589513a28e20ac2138884a6c315942ae83c70aad1ae6acd819507f60cf41958b650d724d841fc874f0962544caaa8d9aaa271d3c25893df8a9617c48a3882f105a207441d959d18d14d8619e8b6506560fe49a8c74f09624c46aaa8dc88d73566c0ca874f07f61ae4ad0912d017612c43ef854b0e9e12c42f8943f105e20cc416881d116620ec9b18cd3182a31a630f855f04a604bc9bb4c158b2e16942cc8a7f2bc2370235cc74f1b060fee19e832b0962) (q (ReplayFast.packedGroup 6 0xa2c9ad94570d9619e4abe80a509d20d8c2978ab4aafb1d3c6ae55718e9e366aab7c74f179d558e3a78c48aabf0fe460e50a587d63242581c3eb172d2ad61c58716841f4c6c09b820f156a2c0c3a790a4960704dc98d820f156a3c042588b03182a135429290d10e9e0fe45508b09085a5542581c1372636083c55a83f9156a558c21684b12ada557c3a78b02aadb1d3c56f55638e9e2a8255acf0109622a5455a9563182a135429290d115664d564a0886526a9558e55a84b115522ac4214955f88e6226c3d09557101e211c27583572a39083e1078c2707f255763a78d4eaab325045f755559af25546441953d90ca25025cac3eb1729083e107842f0e821e7c09c91d3a3a61742196c28b0791083e09b832d041e1b643a0874f0f3e30ec5c787a78ba20294aa8420f9e021e9c218874111361e7c1074c15806a0084a9e420f901e10c425885d103aa305405284eb041e11c42ac8ffd2aa719e43214c158b460fc460a8bfa8f4f3c04215874111361e7c41f87a69f0b0fc45bc49418c561b5c35a47a7885617440ea85a304b6187cac183f10bea04d45bc8b83266a2832196c32d026e1b64258889b101e1d3c6338c3b171e11cc05284ea8db31d3c6fd432d826e12c47808f85080e554c196842b08e618a444d87a126b6203c423838309d6547431b80a5014609c49cb86890f4d0cb6aa984b11e023e140498b7f08620cb49ad86d90e821e7c4a086f10ba207542d1825b284e4e7c2fc8f6701e647faaa9c20118662e1cac680a50e821e7c2e8955183aa3d9a7c2c3f908563e145c58c63186e11cc052889b101e13aaa9ec46b2a77192432186a305653e161fc842b0b463e12593c48b0c9104de09b874f0ba207bc2f085e5164d549e036859495b717842f285e315b53bfe57685eb1ab904de3a7813699e73bfc6798c489dff0fe477f4b27aaba2aaa09bc13709e20fe4498c3b519e513c662483b51dfd04de2788931026e2c9c63883e7294f0ed46694b2787f24c6c5934137826e4c6c49894a7295e549c4628ab8aa4f52bc1fc8a62a94f04dc49884f1294d52be1ce82a306dd529e215825b262e529c215888521b60eec1da83bd1be2302c63686d7239d4c5e1fc83f1076a2fe260ac25b08561e7441f95830c3e04d42fa8a1f266a30ba498c4f11e024c6c258893119f624d46ee8c711afa2c2c09c847311362214407882121b6139c2b28c150c264d8c669493587f2309a498c13709e24c6c2588931126a2ae45818adf08e6109c44d8883101e212498b49358856096c49a94a78e8204e43f4879f2b0608440ea809f083a0dc4219935c926b319c61d889b110611cc407884909d624d49d6535d87161172498c4f126360fe449853418c6e43947cf533790421592498c931076a55ea98bd51d09d624d6140809f06e524c62d1834d0de212c4215825b076a0fc46018bfb126a24c4aab935b0e82509c9cf83830a1610043f485f90e8a14d4874845c8d7b0fc45fd413789e20cf409b874f0d7a0cac98d81f51be23494ac584b1262e0fe465c8da0a62f32e462146bd8d7a4c5c6a753198b2a16340c085baa62f13c409b86bd07f24c6c6388b2788022c9c15186a3073a475e19492db06e91af609b84f10d7a0cf4195931b096207d46f891b707f22c242138cb8a36f10bc09c93310e3a4c627d7c1d50ba137c634a86450c860abc235912109a9252e34a86448d7b04dc2788f0126360cac2588faf261a37c439086d712961af26f8cdf12b6d3ebe65c93370d963ebc868c6950cdd3ebe44d882126621c7463685a326ba3eba6f8c695268507d60fa85d093f7027c1ba4137865613c4780931b096237c49a08df1084e27ec6f8832b09e23c0498d84b1026e5754aab91b70b1a16bc8eb90d11a2d04de4fd8df1065613c4780931b09625754574858d0b5e04dc98b8d4095d32ba4998889b0e3a20842af81392aa527ee6f8832b09e23c0498d84b113f64d06ac593412aae4f7e1fc874f1b494d066cb8cb91b2a4cdc36595a30d3619ba4fdcdf1084e1d3c4fd52ff8bea52bc9b749fb9be20cac278931b096227ecaab91b725fe2c2c6be8dc1027211cc2a49340a5ff166c69851b7aaae429409c83f91afa4346239849093f737c419e931b096227ea7dac54927ed27ee19583f913f610eca3c8cca9f0b3e1433c8ffc9f0b4cdc99895570d9618ac3378c609e5717d4a134f0188da148426a4df189624c6ca5349fb884e27ec6cd95572b4127eeae595572b9d26de633930d2aae31c2278d31b035509ae1fc8cac835713c4318819504d644b425884dd0e9e54dc0d584332a4e036c07383b51e56092c26d8033004211ac0b290d10a02192432189fb054645b433c86950b664a0c4db8df11e0133ce1f38cac99430f9c5634b2b87ce330a552cb2b07da302a4fdc711236e192a0d5c4f1032a54dc3a7826b160e44b404e84b1083a0eec1de8aa503f233ccab6824521a200dc23586490a02190c15191b70d2a4f5c92385b3035626de0e489b713f63ed2278c74f032a09ac89684b12a4e0ed4278958b1f0a3284868d0d12287092c2ca50d1883a09142ca4ca1a7be434421d8ac1195a57c465050d18876328a7c2cc3f17fa31242f88af7887646f2278c1952a4e09ac07384db08d654dc89684b115ee13c2795c23d0482107257bc74f084e0ed4280809f15ee10cc12585951136) (ReplayFast.packedGroup 6 0x12c412d83b52b7a226c9ad879d0db2560c5bbc59716ed2ad609b85d103aa4c6c55a94851942544e2f285e315bd32861da8ca114ef109c44d883f0f3a1e84423825b2b0604bc099856b0ade165c238861f0bea29dc1e393ac94ef29dc2d68db8a95b2504584548587f22ad267dc5190a4a1c5a5bbc12f0ad52ad6780931b0962503c5bb8c67261a4d6c3658ab50776360a5bbd31b076a503cade8b771e0212c49ad86cb0dae0eec67d8a28a81f178c2f28aa8a7eb017c02d856ea2ef1b5c4a09177277d04de3a78136a7bf176465151338bb22f1a656c5d90bca2b8a278d0f3128906562f8935c826f06542788137195936268998f9e995b44b4258842707f2364c2f885d91136221441990db219a4d8c6c4931919593f9e04e84bf1fcd4e5e1ce837489e30654278535d928245dc5b2535587ce32fa9a0d40f10952a56215842915294c0635e8c3aa36f250455950b387d632526c1c3b519f719bc33b869d05b106563a7819499c711cc68b432daac2552a0cac137032a12c41968d83065a1784a89432d8bc2316c1968c70997311cc7744a59825e0f220cac74f032910c64568b64851b11ac52c4195826e0a340ca912d182a136c29290d10bc212c42188cb92a2631a46e74cb989620fe42184c69884e5542218c5e10862451c2f8832d106631b44598b6498a3114c30f4431970a4d5462c4195851a10c41fc8137225a12c42f0819509ae14948688d3d0a96451c2f8883311662d946bc842721d92d9636b87290e8d10c61468137225a12c42f0819509ae149486893430cf230ac2d18c511f3e3164218888c8357152c7744195835604dc5b2819501760a6c1b9482f87d62e6a40fc47326791d0e216935c851b0a3409b912d096220bc3a1881e9803176c8a395c921d51d0e2a585db084e0fe49ef862926b6221441585c50e8621f25b7c7a1108e155c43e481fa25a12c42f0842707f22f8c9ef828b26b6515c40f86cb0dae19e46e783e70cea0b54661482f8bc220bc1968b8f085242ca417c5e118ae317c5c285a308523ff49ad86790cfa1a241f886cb18b22c8c6718c008fbf10a444d432da28e17c441988b31972226a146c32d026e1f7c14683f9026e12c42f081ab032a50f41ce9513103f0fd45b7428d880e12c42f083f9069a207ca89828d1ad9207e6e48d73084e4fd2146c42705191f7e09b84b1103e17840d587df18be152c8a385f1105e20b440e883b2a9231a23efc137096206ac0ca80bb287a0e743ef84011645207e89684b109ae146429285e119f6319c61d8c5f0a96207c2cb858d2a9d33ee2d191b70c524e5c67d8c3108e64d0433c868926014e5e2d188851ffa20ac33c8689228e4c0638b839d164546de62b939719f7451c2f88833116632e62269160903f11cc2ae881f10922034432951d09d64c04140809f06560dca196c201065a33ec09b8c270e9e17a425883f92b812ba60ea841c865b17a41008ae9035632e42178137225a12c48db832d182a136c292874f21a22214415885f1282451c6e7432da36e17a41008ae9035632e409b84b1085e04e42f4874f27be1e84442913f10560cb48a38be2a7bf42cc6e4535d8516515a8dbc3f919712ba609b84d90066135c0738cb9040207e41958ae90bd212c43a791b7085e17a4aab8d7327ea3722574c20109ae136401980e703f20cac2f484b1236e1cd421785e90656555c10085a315d132e609b8cb90bd212c4215888510561d3c8a38c5e997317a409b8cb90c5210ac3d0872110da152c61041f983f24a6265cc5e9040204dc89684b1197206ac21588851056217c9ae8c1509b614948688941228e316265cc20109ae039c26c803303f217a4ac384d70a4a039c89684b1272e43441da8449083a0cac65c8c24a72f2214415935da28e315a99bcc331282434461a52598afe39da72bc10b29091b6e42d87fa89cf4cdc425428d88e6179c9ad88832aae1b6c424880d2a3a13ac273828d272e03cc92c4c058bea1d1a52fc3f9158d29761fb8a5e92670fdc52e41378e9e04dc72b8c1c8db31b2c44d883f0e821fa43128ffd284e14bc33c874526ba1c5a218c861128104de3a78136841f09749cf4137841e4c6c09b83f915b1083e09b931b154d04de1078933027204dc36c94ac841f04dc10789330db210c40fa93df0bd2131404e84b1110621944a0874f12aa31b434a894b0c8609e4242803692670fe4613842b0bd210c4258888310ca250410784c503ea02741f88401076a24cc58b8c05129609e41548036aadf027c1b14431aade10c498d874f15b155be1fc8431076a4c6cabd556d8302163a218c137086204e421794ad8bd2474e3a0879f23a510c62188c26a7bf1d3c6384431876a10c255ac6d718d910c63a7842b08611e9e1d080e8886317a425895bf2aae4d6c3a0889b0fd21e7c41f85d103aa1e9c6058b8f087610c23d3c7a70b46096c3a294ac8f4f3e142f4843184b63d9c1a9845c841f4c6c10784310f4e083c21885eb185a0fe4abe4431a636179c2f48aa9263617a42f383f92ad9083e98d820f08621e9e55583f90e9e2bb2218c20f08624f7c6224431841e3c0409b84b1156a305426a852521a210c4217956f0e82220c3cf886512821e9c6ab556faaa22f2a218cb81188610c4aa84ab5841e04dc55a556380ae031255ad55f2ac610bc258956f1136203c3a087c32ae2))) (q (ReplayFast.packedGroup 6 0x4bc6b481f90962109c2ec90ed0a9a34c26b4c5d917e63774216828b0fa113a627484811acb11ac26c44e9a25a12c46b284d709b2140c28c8525006a2c1c2748dd11ba62f7c8558d6897e322144ebc7290da6203e2fa937489d30d145f88427110a436c41590cd09d242ac0fc8dbb0aa717c457d44e99136203c442882b17e6275c6be85330be250fc2e484e9209e1c6c2a980a1014a46148df4bf197e2379c21681f921da15346df4d69885a372c44287290da6436c3a385f503f236b26b2cd650ade04bc5db842d0f4244fc1e48281265135962ec8d3899db1cec3214c6b832a1d425bbc1870b292c1e2f185d91ad12bc60a68570832b1d3c0ca4a9d8bca226c3ce8ab316ee2a7255cc5970ad52a762f2889b0f3a096c5599427025e04cc2fa856b26b216c4534442f885e10b454e4ab58e220dd2559c5e52b0506560ca95d9184d2a862cf8d3094ef179456a41958e9e06522e5c42d0516172a3cdc5f118d51e5e2f185d91ac91ae62d88568883710ec8e64211810e07420fcc5ab0b1907d62fa935c832b07d410884d9006a135c2929317225a12c40ca8c5f0be24d746c18c6c832b07d498b82110db213642358021006a135c292912d026e12c40ca81f90ade106c35c832b1b06109caab93310c56376235cc0e70d720e7415c8373042e4a6236cc5d90bc635b220dc0e701ba053413486430c921c4420d86b981ce4a6c35c441b86d2106a35cc371042e10720fcc1f50422135c26c803301ce4c5c25891b703f20cac21386b92aae4c446b98a770be21e6a35cd31703ea084421384d9236e11ac09b8649050215bc09787d0832b07d41089317026e136460a84d70a4a44b425886b9032a00d46c18427110621943d086292ab20a2c2094195806a360c0ca46b9876a459a278c42d1541084698b81f509e2317c2ec8137160e44b425885f1156a3cd435c9537042202eca1e93cf06e61c2c3888ab304ea4d7433a8c6c842354dc62f85f10bb24c3455c86d904b615a42b785010b2e04bc04f861f0f2e084255ad31709e207d45c7842918be17c42ec8869115a4d8c1da8c0a89e333b427880bb026e07d479a8b07266e04dc55a90f326a254dc2b78af1029a16e299bd3cf07762aca278cced026e4c5c0fa84f0a1a310ec66144f1884e0ed427890d10c52459c43487a1115a2cac209828b174645be2f89362a2cf176459550d19b923f9c66585f10e5a4342278c3bb09e106566e481951bb13f9e2ec8dc899db04dc98b81f5096246dc67686b9076a109c8db888510562cac2f8943f0b921c6c0ea89cb237d33b68db842710d220ec58383b519da120c23584db07763f9a676d1b7013a15a42b78b2b22ce140402a916f017a33b498ac4492281459e2cb852f22cd474e02a810501791b6624086d8a36f17642f28afc9437100c50d50eda1d650fa590c4011641434621d91be971310a45c4420f8852083a278cb07090213c460a850109b602dc7f34f678bb2315a6f8c3f117f132ee2ec85e5155d32862ec8cba98d3439439c4b0185162c4a55ac48116012ace99f914a94ef07e4195933094c707544e5c43308391e6e38e90ec8db311ac27984db06e20dcc073839d2a7207e22e5c7a1082744fc42383c9118a18f2106c3e9193d07d609b85d103aa07d498d820d08261e6ca8985cb14c62ae22e5c4b113961b642e58c691611172e21793230b95272e78084b1182a109c26a852521a2555444d88850f3a217caac94ad014a3d9a3cdc413041a04dc2e881d5263612c4240856f11d204bc53b930d157231b44e595832a7a1e6a53bc1370826083453b848111d24c6c2588427156655445844ab3890215bc09791d294ef120498d85e507ea29dc54949558d46192a209c955082529de351864291f30a643224413841a29dc1fc8137090215bc097931b0ba207542098a9511361e74ac18aa691d31a543214413826e4c6c2e884c1098a07cc0fa809d082652bc474840111f129de1068ab507f24c6c78084b114ee305454a84d5110a149442f90d1236d29de09b931b03ea3c0425886d915664d742fa8aad14ee163255ac3f9026e07d42e8820d03aa298a53bc5ad2a2d298e7808631096210ac44d88850f3a217c2e58c1509aa3d9c292933721a202944a08b888db3252c14d8df08b9710ac7b39583013e04bc2b79541090e11ac28c85252242565c14d9598841b4c6c36c8ad90bca4c6c36c8ad9026e4c6c2e885cb0db208342e881d514ed26de1f38ba2841b07542588b8f152a272c55c8c670f42226c4db825b108e1e74105820d025e0d5c2b7847127591b6636c895587f24c6c479c5e5154d1b661fc86d891bf15a42b5846b28bd1b6698d8aa70b9604dc98d8a9511361e742e881d50962096cac1812f0ad6165c61186d926b52316238812f0add172e09b85d103e607d498d809d156a131426088df12aa272c2f288f30b96484c9ee836f052a23124e5c5e51571255646f8ab50982131409b85d103e607d404e93152a6e2554213809d0962272c9ad86cb19420ed41f3896b2425272e4e5921327ba0dbc14a95fe92ab2554a4248df956a04dc2e881f52636298c1fc84c1098a07cc04e85e511be172ca42c3bb27b9298e55a81370ba207cc0ea81f526364c541fc8a62994352141b74a638982131404e8ca111be484c9ee836f052a298aa42c2810e2e19e4a2b4ca18856) (q (ReplayFast.packedGroup 6 0x2dfaa14c62b0d9a1ada9eeca2d07de302a9bfc42916f94dd6ab78500a6bb1bac337533f943a168460f4cc399864cfa9a8c5f50be2312a99fc7510ade05640ab9313877654ea988c42917154c3e61c8c5d18de43cc97fc4b50b9144f62148b0ca1ff473462950f388522e326eac2410439373e614868b1635372e2f886d7096a42ea6d4cd790b7215a26bcc14d0add30c62f185d9186106561d781949ad7107404d91a897db026404d841c950316a42cf8a4094fb035c06f826927e5185630a908f0c363f3230ac6150c263f224c3cfcb211a185c84a43fba25a135c1fd859492530fe41f383f7146d236610e8221020609a2399c3f5167d083698784fe83eb0f040fa81ef0baa4c6c29186210ade055ca048bdd0c1615a41dd953b076a05142cb90b3229e17b439988d9006e1314494820d0e7e10b468d8bf5174614cc367872d1b5108364c3820d14ef178ca14420d841a295a4c3ca8107d23352494cde71afa2fcc29985e3085a47d246cc96b07d22362399c3b507d60ff45184621890213b623584d483eb07d427689870e6629dcaec86211252346c69e84b50b924dfc2168bf49253121c23f8dcb1ad610b45d584b526fe24a449591a88c430fe43104a77890e11fc30185ed119a16ac2b58145077600dc89080df0c111cce0fa84ed130e180c2b990b30ad2161453e8bed0e66372c5f18dd5085a4bfa399ca770e6610b45e28bf51a2f12d49bf4a778ade055c0a28d6b085a2eac25a937f125224ac2378a7697db07d41fc84271af2373a53ec4ed0c0642cc0fa83f91ba62fcc2168732930f120489e8bed21fd13b653e848107f213b43108d17084e4c4c2f1888521b6261c2fa872b26221d1a4c3cd2b1a7a261c4c490f2a66f14cc69d5313890234428d4c3bd14ed345e2408d17085a2ee48c2d18526fd36a66d487469a2f17c42ec8883110a172443290db105612d48d484811a3118863a786d9084e221486d8d3d0be2172425a83b526c6327a276c3f914fa1204583955d1a7211c42f88427110a20ac68b931309da188404f8253043e07542e3871b262f114c8df53138a66353268bc4811a2d372e6888dcb085a2ec26e5c5e3110a436c6e594ab26231b3c69d4dcb8bea372c2fa85e3110a436c441875d0e420ff486886cf0a661bfc3a48455273d4346538914f1b5d35ae2f885d90e42172444d91bf096a20fc6b58c509b9716a4521914f1a5535ae2cf85a91a1e453c51e4aa18b522a848a78a4894fb109c53e83f903ea373c8688d6b1b961b3c97f85f50e561d1c45688690bc61b645df94450dce0e4c83b86430c920c6c1d252ff9b961b3c98890b31abe2f442f192fe9ad335a444153118db22f8c6b692ff910614cc6b4c75d1ad1372e6e98b07216622146d690db0bea2beca228dca9ad735ac6e88dd50bc642cc4428daf21b617d45b294451b9943460fa8dcf078213fc05b87512652190c13c86a50565373e474874f17da373c36c8dd327c60ed48684a7d87f207d421387339af217c42ec8883110a226c43290db105620fc97f87330b922d9425a8a7d23531b3c3a3874d0e3235fe38d84330d6e437c574c32b15d129f66bf94451aed1cce2ec889b107e221486d87a1104e17c43998afb14fa14cc8d4530d8d2e1cf253ecd7d288a35d2399c5f11bce42cc6df854d076a334439985690b6229f297fd13d0a5e46a630e85970ad135e62f885d911d21d3c5f68427110a436c8d485c916ca12d46bc51a98bb2221486d85f126c6529a527cd5f229e293a8c2c4b51755459e16a86990ce143ce243847f0b5615ac0a28a76a1db147c2a250b38b5615a2827d0db16c9377616b8d678ce619c4635c529094d2fb64a2913c83eb02740fa8523015218245eec24f228107d61e081f493970f9c6514367869e1bf20fac367032a12c498d912d139631ac0fc8ddd09ae14948558bed17a207d45ee4bed8be24dfc9ae8bec93974c6c8968367032a12c421683b5139607e46ee84d70a4a42ac2e48d670bc6220c442886521b625046e68cbd1b561b3c3968c049acf357c0fa8d669bbb1204661c6430e7615a22e4c5d90b91272e0ca8367076a4c6c21684b1209e220c3a0875d0fa617246ee86cf2626330c26c846b0ade04bc1e48281069e191c33c86fc8b932214415888310ca17c42e4943f03aa1c7438d86bb237e0cac4e5504f8bc617646ee8cc321661b62661d04f229e43b466183fd1465413e24086430cf21b3c82790ed87d634f2827ccc3195e3e262fa859f21b9377666083eb1ba92bc62d8873c95ab16c45784a9d8cf256921b0c7a1110644fc3e083c906c2027c7c444e98b5e4c82217c6790e790d9e6ee84e91a4a10bc25883670bc2226c3ce8a9d15a90d9e2f083669e6b1a9439e4ddd89d24c6c2138a8f1a4a12c41b34a9d82722a726ecc59925fd35a61c986fe953b17440ea8ab2951f17842ec8d8e94ef0eec01b44e989d24c6c2e881d5032a0fe46b48a7708e210bc56a85e5153a379c5f98ddd151e360e145911e9ae725fc422887521ad35a60ca84e9263610bc2588a7708e212046a691a91a2d29de274931b0ba229dc2b7812f085e075444d879d15662b52274cd6908e206541fc84e9225a12c46b981f9084e34e42ec90ed0f421c742a688471b6a2f54145863c9ae7379c5f98ddd1ba610b41458a8f0bb2447a6b4c19507f213a4896856f1a72) (ReplayFast.packedGroup 6 0x565e422842d051621a47738a8eab1b17842ec8d1eab0f17842ec8c3e994311ec8d44c0387ce328253ac3f714e9289e60183ef144d560ea1c870089f314bc27c4a6794ce0fbc658555d80e2493aaadcc1f05162ebaa9bcc5b07ee29ba9bfc42726fd549e1fb8c4a96ff109c5bf54df8b1e16442938608841b087410f805502c507d6321805f056504de09b820d03ea0ebc60e4c959a3a168451f46af81ba182a09bc6af041a0ebc09b874f29be4c6c2f688cd2aba19e434b8c94a9bf0ebc357813703de07d498d8bdd07760ef42ea852309aa182c010846b2afa058c2d7873d0d4a537aa58c0e70a7d083e2d2820ea8270e4c2149412905f176441744d78a46135aa53c2a70c8d528623e90ee976f12c423884f68d5f2edc1d786aea87f1c842148dcda62e509a6b4cd11176234ec99b84291ad12b166168c3f188a12d45624bb7976e1a8434b8679041a07d41d78dcca2df0e4c43c4dcd983a32562f08b7d185210a49fc9596976f2edc1d78c949ad31b3c6b44c958e9e083449d955c8b8f20ac2e34bb7976e325265ec25d284d325610683af18352ede10683af294d08361e0820c967b17d457d49ad8a66349a4b0d57d09eb0164110420d826e07d427a820d03de4c6c3a785ed119a55745db420d884e13d409b81f522de563410683b5167a1af44b08c95135932a642d8690992b1b3c43488ad10ea473c5cd8c9507264cdc37f49ad87ce33024b0c869115a17242f884b51952356ca1f8c90841b56348b7820d076a07d435e8869115a25844d68dcd197a527e36791ce935b1b5c8e78c8492c317242f884b516ca4d8c64c420dab1a45bc27a83b503ea08344d681d50132190ca4f847d23520f9c4b0549f8bb221a444d88ad106617642f8940b16ca3eac8e78ca6a2df13d409b81f5076a2a3c43488ad0aa64d54654d5830c852cf6a44955c935b561caae45539b1e45bc65444f5884e04dc35284f50aa607bc98d85d50a461354010846b24ba19222a9c1370d4213d42a986970d4a19e40fa86bd076a21a443a8b3d0d9e1bec2999597175513d609b86a10d4a459439d89ad03de4c6ca4f84f524ba54dc32444f5816e13d491f821e93671ca469749ada94226b42f0889b106626caa50c20d026e1a848b286a524ba192423e955523525284a584211848208424d9c9ad0bc2083409b873b0d42459434b86a503aa502c1dd82b30c9211f4aad91a92a4e23342fa89b2935b083409b86a122ca1a940fa83bb0566192423e91a9119a17c44d655978726546c37e4b6787261bf22a9c1370d4a07d45b38553263617b42f086970d4221a445683b526c656566688afb1999154e0fa81370d421a9434b8b670bc256540ea83b52aaa10cc43488ad0aa61cb4aee87488aa732fc6688553199956562f0889b10661784a058d38ab1b1d3c09b558781c61124aaa55858da61bf2aaec643090a4594aae558388e256940d555818bc61784616543f8d9e1cb43a351478d9e327e43488ad0e8d04de09b86af193e1d42852c8691aa722b43a64c9f83de4c6c2ea8c151803148c26a4bb7a68617525cac89310aa198a581cd1716fd234600b87ed08ed1af62f08d528d5f1abc61586af026e0ed4a5386bc905f2344a1f46af876a04dc0fa8b030bc21abc2168bbb085a20bc5ca842d180212d45db4b95885a2e52357c3f91a7a221486d889b1066502c35791471a9d1abe6be8c9f0b921cb42f885c30d5e1d1a581cb0319460fac6c94b03a14a10b45818bcea14b42946d292ff1ab9429685283eb25fe32a28a3c4b5228d55f610e822102060302abdc01f006a122a6a9c5e30bb2354aab8c71b1dd155be2f18d0caad717b45b2540b8a96502aab0c6a30552192aaaed5370c854c4e23e8648a3b3109c2148b8ea30316945264b1787e2100458b510d8e4e1c8c65350f78532192227ac0b72b51083601080b7090a083209bc13703ea1d44989847d090a4764aaa83b52aba121423e94b109ea088410f910d21ee46042c7555da63650242ea93450442087c886955ba93e46a2aaac41d07760d12a58c3bb077a448426d84fd012e46a4071929aa3b31d44989848508fa07bc0f381eb2aaa52c405486090a3a14ac890864509fa1c5c14c91d8a96304dc3a8931308fa121404c94b12a4d5526aa48c1caab3545c61583f714991cce1f38732aaab1d44989848508fa555404c81e703de182407291a8aaaf0fd450555558ea204dc9898695090a11f4a93554d9252556aa93c1eb01320eeca38952723514c4e32195f9016e4c4a09bc137263607bc5ee860b09821752a06c3f516b12f7606f8bdc915322a47cf53018a46182a8b2c097013a035c070940c826f0ed498081372a9a4592aa8c099004635aaaa7d56b2c0234a2aa5c5d91b2554f6242953788fa46a2980c3b5026e57ac8b2c48508fa46a404c80df089235aa85ec11122c904de30181370ea1330e0c483e4928b151427b413783ea04dc4a284f683eb0ebc661930108fe121c0fa90bd294624fc8d450bd99861204980874f0a7a54dc243847f03ea180c61493512a3a2334a9d933f217a159ca0091a8aa770534a9cc5b10ad54c061d78cc3260254de98d81ef0baa148c310551d8a66306a980c1f5198612041da94a7260152c6a5891a8a95b17c462d5153829a454c9f38220a94f2df46138c2108524bfaa42cc2b28bf167c60f4b7f8852))))) (q (q (q (ReplayFast.packedGroup 6 0x1864acf83af119a16bc8a78d8b126610bc5c38be51792109c3678552885f17c42d78429085e21a4456936314dd24ce5ed8dc5085f1b3c1c9842910d221d421786fc919b0ebc27c81372b3e188c4668c63084e2972466c1372b3e13e41d7861914fa2ecc09b86230bb21b3c2f888cd0852154c57486b792663102311c62314d9154e2f888690d6e22b49be44f98e9e1864acf84f90aa60ebc50b89cb18de0f9c52cc3b519a1272e8a785af0be217644e58a61171a109c43488ad26c60ed45d049cb988e272c5e64a178e9e13e46a6959f0e9e186427c8553075e29f42f888cd0bb229645308a17171a09742d28427284d298631485f10bb210a43ef88690b921adc41988ad0d62502c9b181d5076a0d846044a598e9e2ba462383f714c1154e2b98be11ba20ebc62e83f714e243442d78d91139513e61d784f90bb217c42a98a5914b72e2c2138869115a4d8c5cf4a5989f20ebc9bf87c38bb221a444288ad1056217c52d455389f217c42ec83af0c32567c214839310d21d0444288ad0f861f4c415885f26c6296c52e914f0aa6502c0ea83b5180e0a2c1b1809f14b1154e1da855294bb17c42ec8869115a4d8c3d0881d110a20ac466861914fa2ba452e940b03aa299c09783b5128e28d2574c5ab21662e0c2b54a5d94ba311252dc5f10c521b3c3a68d7f0e8d13e6acf8bb1075e1864acf839314b616bc8a78ae90bc213e462d83e717ad2ba661f8d8f0d9e1cf433c86fd2b2e21d252dc3af0c32567c53e8a5b0bc254dc27cc4290d9e4d6c27c828b1841296e52d85ab21662f4c2b54a5b94b60fdc61f4475808e11d235bc5f10bb221a444288ad1056217c3a6940b0d6e10cc57443598c521bf41a88359269e569a27cc4b1072610a43a087c306c6027c437888310924eb4358847109f2504a52cca5904412f4ea518b8382ae32824e5c42f0e8518664e581d50e9e567c09b86190f362e0c6e38db723c220cc4598b99a6c60ed46644b838c3204dcacf874f139607543cd83af17322e0c6578bd297072e6409b842917fe36d45c18c4c97ff176487591e0973304dc5ed8dc518ae10a45c1c3b517fd29be1da8cc68c470fdc62b4619939607543a7959f0c460ebc30c8a270bb229bc419889b084e43ca537c5d923c2502ca9d8d86944f0ebc62e83e7076a330230cc3af0c32354c5d885d9195e2e0c21391bb1731186621486190bb217c44348885115a20ac8f0940b21be1c6ca9d87470d9e361230cc39308520ebc53785e1196234e430c872b0e5a312c6c08a27180532c62fa8d2a94df10a443488ad14de4d8c601cc030e561d1c3678bd7876a32fa537c42911061f0442483930bea4d446d6828b0d9e0d8c9d6935b2826027c23884b109f1289e56a88ad051611c442293ac8c47272c0ea874f2b3e289c6a9862317ae2f8450b91e10bb209742d093da8c47354c537873f0bc2176450a8bd117be09742d0872b0c521b3c30c8747115a22cc4228861107e1ad431186f9289e18e4025847494df354c5378caf175d2e669b183b5173132be39591e1106622cc9b187470d9e2e7e1da8b9e94df354c50a8bd117be09742d0872b0d9e28cea49861e944f272c0ea959f0e9e289c2ec8a3314e20ebc1fb8c5c946717642148393146629bc6d686190e5a300e1da8cae94df28cc1c985d908521cac1d795370c3317643678747116222d43ae87e90dfe186422e843b076a3212513c42910d22214456882b144e29949b18a6f23c20ed465b4a6f94e236bc12e85a1284d29962f885f51b5d289e2148885105621a44568a3326c6289c8f090df0e361d1c36783b51969289e2148869115a289c12e9427075e1684a934a2794ca289c5374a33ab420ebc1fb9350944f1cac3678746939704dcacf874f13960ebc3cd8a27084e0ed45198c0317fe46fc21d8cc697ff1e6c5198c0310d246fc456843b0e8e1b3c6644a338e561cb46584a27970e31346328c631ece10a4395914693970ed4acf8a2714661d3c4e58433083a0caca9d842708762f1c441886506c22e7c5d086cf2b4d0d861458360978f17849ef49cbab3e180c5138a33026e109c5e389cb17fe0f9c9aa8cb50bb2574a5e3d59f1aa654ec5e385d9237e1cac3968b98978f354c5e88bc70e5617848df4ffb8bc244ca6a9c5f12461272e51984272b360ebc14583bb05762ffc80284151ff60f9c4e585d90b9221a43588d52939718a4657872b239a46fc45785e10826272a5ffc5f10bea0f9c6574a33876a28cc219955494670ebc5ff9351262228cc21491bf2a76561a5ffc72b0e5a2ffa519c629170a2de45c1872d26c615349fd4a27826e28ccacf83b5075e29f48a08a26946743fcacf83b52b520fdc1f3873d146a28cc50786790bb21d0aad4d0ff075e0ed453e83bb0e9e04dc2da87e105764c5406d83a9010a56a4a15c32128560ca2ad0c5f10bea299287fca7d21fe45062199140a1ff567c1d783b514fa1d3c98a93110c06036c07383a90dd62df49a884292b463174ad090feab471b3c1c9907694cf087446c82412281289e51384272b461e6c2ec8a66ab530fdc1f383f513f9569e31486b694cf574c53355a387ee29b2988cc5b2b864c44ad0c5d92375567e0f78bdd28124c6c30083b526292f760f7931b0baa2f74980559da23a513a426c7c31099566e0a480b7044136462f085d91b21362e2f085d91b15) (q (ReplayFast.packedGroup 6 0x8825c1d09708a241c2583c41d0d8e02742928b070c861914235805f05460ab414d8b830dbe0b6c3a78b8709a61c2c1b88b99015e00dc07481ed0ba2090ca3d4b9996d62a925c3c70b28792e0e583864505360a8c321805f0d8e11ac292809d17062e1c5bf4b8da1b61d325c3d489006e049ca3d812d0442174412192f896ff2dfc3634b8388d6149404e84d30f2a50f41d580d9021e00dc9bb8125043d2c1e363852517060dbc3838b06970719045c1944511d21d425c1c6c70a4a1c0c376482f8be220ba5bfc5250dd92dae03680e3162f111c1f24b0786e619141b780af2b6a1bb2552cb030e6510761a08aa503de174420e824f25352a9658b83410d861b1c29284d3160e11ac324864305460ab41da8aa50d421cca595d3371a212a961a086c30d8e149458b84d308d61d44a2286ec8e671ccc5524b1786821b1c04e86c3017656eca1e84c706e61c2c151829b07560364087803703d6087a583c3410d861b1c29284d308d6192415182ad076a2c0e1fc8b16960310b46c14af787f22df2574c3f91851169e5d685a714252a866158a9d87ce323a538c591254e1632537c73508065532533c7291b7928b6a2c8a2c94bb036c2244a1b88d212aa4dbc6290d6924a619391a3064522ee25a8d62909b15245b545ff87f22fe22e4c4731a35171e4228ee2871f0e3c80044d78b8e2212218c84d06c510be06e860c882710ec8dd95ac877b0ef42ed85dd1ab90ef66c985e71ad90eee2398d1086ab19ec366835486c321a4218413787760d8409b83bc87d317d4a1f43bd876a0ebc1fc95bc87770d84217813717d20ebc633842d076a332c396843b2b3e37247f388ba86c310bc209836107762a846a743bb89ae0fe426b836108260ed42178cd317e610b439683bb1ba617642f891bf0b961e841e983e90e3a209c53f85830b910eee209842f17e610b414589d913b60d841de83bb03de2f7498d85d50bfe299c09781570fa200dc2f184c51af9135e20983af085e31c45c584d718b652b42ec943e89af0d844db8bdc86c3135c1fc836089af0ed41b08413075e559a1fdc4d707f5104e5378413076a10bc52e914f1252453c1da83af07e2286a52eca5d08260ed41d78f852b3e0ebcac38413076a295450b85a317fa17c42148af694df29745ee8413076a0ebc53783af076a104c5ee8f8526a210bca42943e94df17646cf4a5d87f2104e1b08413229e0ed4217892914b929b637c90e894bb0d84209914f076a0ebc21793dc936f453c53e83b5263607bc52e45c58182087a209c42f0b8a0ed44db842f0b8a109c1b08629076a0a2c20987a10bb22f745954a678ade088427995408b8b0ebc21785c517ba317a531c2d30ce5298623d856e8fbf04bc3ef4a4fa29e287250bc5f1287d24c68de9161116620fc22cc4590c3d21f6a19888a905724a49ee47df88e215c22e2c5d9085e31c45c78c550c5210a43ef85ef0a9a20cc50b85c48b93453c6e04553852e0a9401b4361826e10bc1b08d9b17d217841d78c67085a21a445683b51996567c9b185f11b910d8649885e1075e10bcacf8361171e2f8c2f8842710d222b49b183b517450d86acf842f12620ebc1da8a4f0bc20d6421488851056502c0ea854b0c5221f42e485530e5a1ac41b08c0a94bb180498a4a5b8d9e1a1c1aa4931885e0ebc4988c4894b30fe46204a5587f2367a527d5d118e10d665958c5e86ab0d54434888528ae21d442f86fd069e569a1aac35910ea21144308ee706aa569a135c3f104d62ff251ac37729b9289e07f86f706fa43a24e5c73921ca3b9a499c4731a3121cea128872919b16ac39e47c38e5615342fd93a70e950836134820c8f2f0a245804475a6d61d2a217c1372b3e10bc23a8797119a34dc2f887c325fe2f94434883b10ea24cc3a78dda926714cc30e8a9d21ad1f0e2f88869115a4d8c3e148cd88522eca3e1c3b5192d1d0e2f7825d0f8518662148b8688eb10bcacf8475075e233430c8a270e864bfc3a785d910d222b42f8936314b11d0e3a1874f1af51d0e3a1874f17851d0e2ec874f18721d0c1fb867914aa1a6e2d7873c8c3317644e585f1144e4bfc43488ad26c618642ec8885105621a445685f10e5624cc866874729f2285c36583b50c4e3344666869b0ce1289e213874f261d272e2ec85f116fe21a445693630e9e272a50bc5d9110a20ac39585c323c1272e1da8c9c919b11d4acf874f144d1f0e2ec85a127b6433230cc74f1b7d11d621783af08ea176430c85f10f86296c2f885d90de210a443488ad26c623341da959507ee0fd451a84e9167523362f885d9085221a441d8393139630da30cc5d90be218643e18b8b17aa109c39591bf08762e7a3e1c7c3084e2c0a30cc5f10bb20e4c214861910d220ec4569363119a272e299861d153a4d2a499d1e114c64732466c3b5193511d6acf842f075e11d42b988cd0bc630c435e83f7149d233669c86f11ad111d6acf842f075e233439f85e30bc22c1c6188d5f177e18a4367828b0e5617d41c98747115a22c442287bf10c21d749d683630d6a11d437f48cd919a354c5e88b8517be1cac2139146919b10a443488ad119a1b3c62d8dad0bea0f9c60148cd885221a44569413239e14cc60185f51abd18663e1842d160513e6299939e885f567c09b874f09f210bc6e38be70be217642148869115a2e62217c4f9026e) (ReplayFast.packedGroup 6 0x149c2544b3f8afe37b259ac6c704ee32fa58accf9035623a4923803500660084324864305662cd438787031afa35fc06080db02060eb458a4b3b8bc24f8258acb39146e2f540a581c9259612c466983ed168e2c545b4940316e92ce620083f1161e2cb45998b39167610a459f4d7f898a13da669ccd322ee333a6bec4d10d812cd601a8cf9004206ac32482b30c8600cc01488e91afa2cd46bf8d810162491c04b83ad1b060fc445f4d85875a111259ac035006600846bf82b31b0202c433c8029248e025c1d68b351b0728dc0a580e904be087412281c8966b3e7c20083f111162ce459a904f1675360629c84bf09ed35fe15980c101b607fc1e5957c9afb00d467c81ab1af7190c1a187030d8534e601a84c7197d33e60d5948b187d2e660f68b9917af30042ea4b998b9e174426a81ed22412e3607481e98c0207a42e84b0d8dbe1b0245fcc810b46323a0d5c1ab10330ebc2d3c3b5154913ce0f3844104be05f412841ab83560d34279869500b2169c02c809729121f761d68c6f0ee211a433945a7a4ba252a0d5c5a703562c442008bba835713cc34a894b00b2025c14d81ab08fe522462b41ab89e61a544a5836b01760a6c156805908e24d14245913108d2271c3ee954f1942173c35e8cf9080234a40d58d3c8fbb164433983e1077d169e279894b00b2025c2d3848108fe1f749f380d904f231bc15947dd8b4e11fc279894b00b2025c1568b988b4f13cc34a94891296016404b85a7053a0eb416c86210ce5169e279894b00b24974279894b0b661a54a4485bb0b2e01642388097017602bc14d848b08d219bc33986cb0dc60b640748ccd0492097c2f68601043a1af409785a717ae339c2b28439171a20622d3c7dd29564d942b244f389e6169c1a68c3f0c8a0a7445f93451a721b1c586924705b62f0c2148b4b16aa2d0459f8b5299a310e463a48bf917e016404b848108fe05649f3957d01b2037408280370e2e07b4a3584d319a130fe622940d18552cfe2f08c3e89e7190459f84f29ad311a4a38462188d231ba279c5a70c4211ac2798aa5069a4f9c06c8059012e2daa310c6211549357e21d91f09a7332fc1a446218b4e0d3402c80970c42120423f93e701b22daa310c059012e18840378c5b16d51f761fc87dc98b700d416d46218b4e0d3402c80970c42330c62d80c09987036c223462180b2025c3108c5b88fa2e2a61fc43927c518862d386790c420d3402c8471248e4f9c245913101b60374081846918b647645168c3f03a634a409785e10921316e62487210e72223440d8c5b19860fe42c695811a0f17b4a1f4c5b980e074c305812f0b9e1af41fc8c5a8c4316cc60385ba8b4f18842d38b0d820a0e8a2d3c5a70c42491c5868645053a0b6c5e18b1099a31b1c7948cbe961b01649238645056609d45e18b0d07f22c5265fc3430d8d319e2d18bac8b4f188402c80970b4e4d1423584f327ce03645f98b6b1549169e32085a7167f0eb46018b3e97e711fc63745a78b4e11f404b805917332a945c5c79516d70edc65f479580de2daa2d3c7950cf2188402c9247012e4f9c06c80db01ba040c2238607154a169c23f8bf319a2319c5cc8b8a98cf4f9c06d80590ace16e4abe8c670b9e07fa668cef722a92fce304923503da45522d3caa5091600d416d85a7199a173c5c5cd5317b5169e55285ed0c16301c51685a707f243748c88b8a917f0164915478197e62fbc5e7862b0e523fec3c047958e061b022d3c5a718f918863ca83690c820dac45f9345160e33ec3104b07960e1b0a45fc79506d619041b4829b055a02bc05d8059248e025c3638aa519a2341c23f88bf1a721c5ca6a8cbe9a730b6c69c48bf8b7222fc62b4d398dde039c8908b1782f22c5a683c4712a9e32842e786bd05b62f0c67cc9c7169606ac5a74cd1954a016404b8cc7199a11fc8a788bf197d333624584692631331e65a87170a561bba65fc3b9006d32d628e853e995f1bbc38b45a98b4616a451f4ca18c0617540f4860b0a56147438b4215842a085c0e94c9d8e8e1d3439484391a0d326e03394c496430fe45904b998baa085c2b548d99732236264ac5f51b6131f68c08d288f2b1e54acc836e8f2b1e54ac84c718c06318c3054c6f87660ec401b4c5f9a121b5c683479580b2317c36086c308d64fbc19f879501ce44842238c6f177e51ea637c3b3154a05e41f24c67842a04a40e44795a68a02bc02c9247012e1e546338c6f260622fa637c0e300da4d143ca814d229e182c2e894cd0391319e074914b03d2159c5cc85d098c707a412f821c98bf1c0c32241e583ca04f412f821a98bb55e460e4c5b8aca307259ac5f11669315e01b81450ad531261fc9548988b10041fc8b1a9883088c110825f03fd30fea069548986f02ec27e4c0b88060fc45184c0783020f92601c14b07992ffe2dd93350b652fa6aa48a9d87f22a725f2c729199d2f8622884531f7d2f7e21c90d297bb3cc464a4bdb97b6114422d8fcc97b741742298fc08fef01a43fb4b3f93fa28da516ca2d28b2555a51bca3707da0fbc5054a37946e0ffc59f49fd88060fc420089fc97af2da41fa8c4897ab10ec21c8c7c97a3107c5e84bd383d217525e8c439081a476c3a64bc39c660c2c18382f51c492efe06e80e704d12e8e34b86729743098467c4b9f84422e1c9d04b99848608725c3c21f0386))) (q (ReplayFast.packedGroup 6 0x25ac5cc8b6a92d711fc321482b82861a8c321801902861a8c415814d1e6226d46ee88f919991b863518644841b444411141e7828600646ee86a30c8611fc0f39409041a134e1da8b8a841b00640a181e728121a8c321847f0c8a377447c89b5105646a401b814d229e2cd46c781ed099e4b44305821b01b603020f3c6a30c8611fc3228ddd1c8a134c04d91a900d601bc07283270ee61c2c360401982861a8c47c801911d237149a18b0d226204dc1df418597c2416c22d8fca8033050c3518ef70c8a23e45338019026e06146638a3703ce1e544b586e12a9e08324b5cc1519f632840c088fd0b220ef62348642841b079c0a186a30032061477b8cc7026e191451b8c1511f20d2453386e11942083432181372262122c6208977005e25ac1de497781b609846e8496b861e07040db83e515fe087a1dec13718821e5410083bd01ce111c0ff821f036a3cec4b580a79daa414c8378fa7212a03c4053496b87f24d42370d56d03022c9ca6f825f043d06160a186a3003204dc77b83a10182079c32187952262122c01786e113fa06146cd46e182861a8c5338019026e0e840f387950c863bdc245802f0c8a0c641de818582861a8c0f38019026e299c1d087950c8644c447c8ef716ea122c0178469030a1b842e785ed138e1f7471989af12ed1b86301870b0e2a14b21dec0e9174205f40e8420da3b224544d783bc830b32bc98c8591164e06040c2820c83cf050c3518019026e23e43219131077d006677b81430d4625ac32193430032122c36086c7005e1b846c583b503cd29be20c8bda83cf433c19381e7105729bc41541e78102030429f81e694cf050c351864315e6050c3518d7b1dee331c2dd85b30b2e122c2348dbf266a299c2f682610102045429781371ece47646ae91f49ecf0fe4ac08e33089a24c2719ce33237936fe0a186a322622bcc09b88f9077d35ee0a186a30c86050c57981371dee1a8c47c9131091611a4322830d1b7e0efa2ffc3f10bfd2bce2dd8ef702861a8c4b586432686006424586c10d8e00bc3708d8b15e62e84193802901024f9c6bd80e89def050c771c6a305521912719c3f9087230326eec4872ac133365cc958f22a5331e06093471c6500a60e2832680330064014848a945f10e45174a67998e333251bca3714cd25ae9a1896a9b8b1a8c4a582d50ce60aa49334dbf8b7616cc5ff915d180d366e07491dd044132be2e785d525ae092407447dd8bc255ba0f3cba1043e079c07481ab810204520a1c1ab028630fc15687dc992b0b6c1f24b99a802053453e4b398536191255ac23d03fd299e111821f024a4e8251bcbbf238232ba4fec05d02c524b61dc81fe922b17c464a48fda8122e6401b47dd956a19120f5c34b06e5050e0a181eb11d2252c34a847f090e1f740ac9401291231ba3eecaa5145a0acc8a78ddc83d7050c61f8159079a0eb47b3953500d6366c2b78641178624541f888fc828706ac0f588e9125a27f43ee847d028604dc1d68a67146d27f60d581eb125a23a459c847d028604dc1d68a6713f92ce60f5892d0fbb252c474805f0d2a122c01780290fb9299e474847d1296017c34a8fc129123bda0a1c6950dbe050c0378670925b252c34a81f483d706ac61f8b3903d6299c6df8137075a300c7e0892d05623f9c77b4a67967230fc5338dbf875a28da533c1eb167206ac61f813702960eb46e28c031dc65004631892d056231bc53385cf099603a2533cbd51aba17b45338bbb115a2066214886883d730fc0d58b3903d636fc1d68fc1146d07ae61f881912d64d0c38186c303d6192414e83429b270ac46374b39987e2ce46c981ab187e36fc7e083ad13f9364e61f8d93167304dc1d68b389b2706ac61f83af12d602749a18703075a0fc420089fd11fa300c6c98ee29fcf11f4afd4fc182963714601940125060ecc0e795fb00da52826dfc5bb18060ecc1d78b35099236fa5e7cb651a95050e4a59423179e050c8774db583aa36d21aec32f06b92dee20f8b7a9f0b17b43a54f6782b250042b78bf3890e2fca798c47f0add3ca636f86c29c8b39142694ef79dee50246374ef78b763b8e1d98dbe979f1a5436f86c321ce19c20f5c1eb091611ac4b5cb3512d507ae15881ea8f032f3c5f1854b0f0135762f085e31ab93aae7558fff06a63fe2759c14900c138cea3587169ba73aa481b8eb306b63fd26e8c1ff043d2dd604e8b749b9315246954dc58296457a6dfc14b1881364e6c98d7d21dd07ae02e83cc828707ac0a1822099f7173c60accfb182936d619593569b6310ec21c8b909b5f10e42074dad8bda17426cfc47d0c85366e06c83a29b27050c0f682209b1f07b42e84c15982a13526c5c7110e164d0c3604d8381b652c26c0c245031135ee0f3821a99f303741d14cd3808e49b20fac27903e92f961228129030d22ee6d888bb1b812dd62358036964f180c12481ff0252537a4b5ccbf003e00d459344d38d861b1c3708c1509a51036210840c8b4f1ac419b41ab8356169c4b58b1582b215ba4b5c5a7035635e4aac45a792d60ebc2d3896a94cf1d2c8ac8be4885f036c21749d98d961b0a1dec3bd12ef25dc8df49af8e56299a4bbc43919cd25ae67c81ab187e192414e8d7b19f230fc0d58649012e2c541d6805711d231bc59c892d935e27644bb896b280624b2516cc4514592da698085d4968f) (q (ReplayFast.packedGroup 6 0x4a4c91a85d31caa1b1472986b1137d38a672a86531c51549e16a839d0d3a0c8aa84c29f1805540e01992ff8baa4bfc2e74c6998d2513a576c5e115d953ce24395b8a9bb0d04a7394d586e6533608280bea98b0a7c1b754bf8cfe21e2a58c67722321b02a56c2810651528eaa3866305020afc19051178b9a445aa50c26f05d20b2aa4ec75f00e9526e910807a8fdb1fcc3f6549385c20c82a42c6271f0151ee1fc8c1ea8f3061c01882e0a8c704141115459894a164aa1fc72d087e1094a0a543987360dd2a19c0af06e931c61c58c70a84b19dc1ee8770a827161488c540d8ad64fee2ea95030b9d0d76211835ca7bf4cf4ac95265803e49929eec2ad0c8940a62408568a02b14ac9dd4eadab0618fa004d029205640540048eaca7b70e0c1bf8377203504060c08590809b013408053d580ba15a29d3c181039d3a2e38395249b7b19ec3698729226d29ee1e8937c93f327e41f889e6840708241018e8a8b3b36f453d859d1b414df61c282cca6d70b348d69528a22b195c1c29114a6af0c3c13a83e305b142b628a953e99bb0cbc66b84b519b940b628d84aca04f0b541914f879f0e409c328902c9f0f195c32990ac9d233a4410382031d393a4674882091f0d3b967728e649dd73bac1028ef89de314549ab4ee59dca081477853658a2a09bc9abc46115e54d563588998a69f03a401682d8a61f00fc9874e03861201f20d8c19b035a06c47014a6785de299a9a3c02f09194d1608d8170a66f09fc1a14e539ca6170472853158a461dca988c66905b54c3e17d807489db146427653018962173a95ac01d25694bfe12481f6a5cb09340c652dd834e094c76e949ca597142c28a8ecea56b00cc24651979cd6397472f8e65232e399a94dc10d01154a060288643057127d612e89f495a317c4568526d821a1514923853d24cf146427f49878c2a261a92fd23724bb00748e352338d2e1912918c27b05b136060948d80a4570f1c0d3820913c9058e0278162a44b042413452238a4211b425752058ca651dc3da885d0d1d0a4e32b8293092d47f697e849723e7003c00a82bc93df097412d89eea3e3481437646658cfa19928f0d23906414776091818aa3830fc41fc8bfaa32b06040e8519182a60f328c0d14b16d545de2828536a2bf017c15d515585ae0aca8a6c5e5284d452e2518672a28f15242cd95df0abd45063429133a60e1c64a0c50ff8df650e431b50f390aa22c2877c6990c8943aead691b92a8d366e8678322999f10944344c718c5221244328d9b0c71201602f8b748ed705348a78c708673333c1f38c6c815b11942868069012a08bc3bf8777100e46d43b684b723be076c05640ab81fe4892004c6b106fa1444270800906a6001c00284b9066e1ef4402400989c20d4c358837d01fe144400480ab0ed61edc3f5833903b612ea872c06323f9437e04d809706da23da869c66b0c0d434615990cd875e0d0a865c30f22d9425e26f94f2a0e30f5495a506f8a264a3a829c5070af24a3a827c10d00d6093c9114fff8a1a119424a4ff9846e497a021c04325ca064a7fac10d19693f9e35f86ea9f8303dc03c4fa7823215442c14f678a2a09bc5794f5383b6478208ec11d0232157a79dc421081d3bde35686e89dab15242c04e4580e201bc0368f6f1ea619747b24e338bd215926e8c03f27aa4a026dfc84510c24dc46cdd5a705020cac1b74d8b903652925d1c07100de2e8a6bdc27f28f133ee33682da999b0eb415c4ab388562aca427c729109d331e1ea91f2995b02ec27f4ca18bc232b254ac42715293056091946297c315e4a844b9f80ce526a149c30105252e2e0329194966b0194a5f4b2787a2541a579c65d219651d2533c7b10eca01d400282c8946f066491991231112004c00192dc942f02446f649fd8c3a4da43a549af8bc2107c2484781873a0a7c194426b822247120f6c2810c7d079e214839308b904d62ef854b026a157c8a6916283cb096c2f2861e835717c48ac418380b2017410d414381ce1baa00cc1430d460064053c2a70c8900660a18019014e02ec151939682f7025c04e84fe827b060c2c88b470b1d029eaac801902861a8c4da89af03ce050c3518643003226bc0a186a311f206ac1a48645027a025c04e84fd01c2037c04c809d0baa18242238097005608045cf8c41043e1c540da8f3b014e553cab68be8814f038406f8609088e025c04c80a70bea05ecab6894907f226e20bdc26b13b625e44b689b1280624ba09ec1430032079435188f908fa00dc09e81ed028600640f286a311f211f401b813d0c8a0a040d589af13fa088410e809f02f616ccaa78b6b0c061114135891517aa42520bdc25f04a600dc238817b29be2dac2cb923b0f022e843dfc4a50dc619ba3c0c26b23b21e045ea87bf07160b8419347bf88ba1f9c3df836284d709ac2f083f907e2295450b8b7893fb050c00c81e50d4623e423e958e83db07b42ea9345044106ae00c81430d4606ac4dac4810c85079624295608357050c00c89af0d4623e43218645090a2cd49a284ef0986079c04e8b7503ca03a45d083a1035526be00c81430d46190c242847d135e54f41da89b4935f037c94d95508033050c351801912ef0a8c32248db91b60fdc4ab48c788060fe4463482b85aa359a080c1010181079e3ca89b48033050c351801903ce04dc41587951bba) (ReplayFast.packedGroup 6 0x1cf416a95510b120f92056c0ad0e9e037c01581870036057c06b826701c2151407983af03b2239a079c01b0056057c06b8085012e0264469825701e639cc7768efd034a4842079c93f133a233c47386f901e5095e04b80991be637d46f48df71bf2081437c88f0815b1d3c00d867901ae021401180ad01c21514a11809d012e026427e85d5128502b606b874f2a6a0a7c1d44023815a19e4a11874f01c2037c01180d70dd619c41d6934e815b006c015815f01ae025c04d802d11a6095c3a783ab015a0dc415940ad812e026c1b6891f015a270212bc0df01ae099c04d8e971de6097445e41d981be111c04b809903b23a3a056c35706a63c1a004c009015a54f44d080e101be027404d80990cf2029c3a786ed246a1b142e989a481e30b541934009801202b407889a083b310e471540f1927e037c33c80f103b2111c03980e1013a026c04c840b0e9e1cf47298257252616c491a81bd27fa06e436291650ba6254c19888e72aea260a205c67903b2239412bc0df01ae025c015801b01321cf42d88b8704ce37aa0ecc0df0136026494c40f1919e0fdc49f40ad801203c405641d787560dc2099ce99040e3e0a079c25702663bd2078c0f32aa203c2079c0df089203c607080df0046035c04e8097005e006c04d80990e9e4a4c6b5923507561b142e983710616035c1d588ff11ee406c48940ad80120c2c48b40a383ae07643ab400981c2026c01689512846028c05680f105b600241da874f13b6274c4bc8333286a24bc19786ef1249002605680f10e664a8c07094230dd2459401682db01c2035c2a18009121627444d383950a6638fa004c00912ae38d2078c733015a028c4a8942301c2037c04e809912b21d3c91a85d3076a45944de94231f16026404e85d322ca248c07080d70a86037c223896d0dd219e405382e3012e026c2e1840b12ca03c432883891c76412481c8eb5208e0c3c37980f323423fda078c09d012e023404d8099207a3e6475c904b209a41441bd823101e201a428686f909c247fa205c099013a174ca118975123e1ca4369840a8b8719e4327864523ca3942205c0970132170c2058e9306a63e6a2e1c971065e26fa205c0df088e027420589730be2568a205c4230816170c8454923924e24ac8c2892292db026404e85d301c21ba417180d7012e023404d91650a8626f47c3892527b600246e5896d00d2195c2868f931d5e40d481780f106a608cc536496d812e023404c902b1f4a3b4485b90b100ce03c41a982330a1e29b2004c09b124a02747c380970132194c32880091f21249649286530ca240424acc9510e663e2c497942313b602b44e980a301c20ed44bc832f0dde25624b2c09b1c720c3c4ea495992f2037c04d84470dae10e48214925a096195c809473392a2249439949578cae3952492c9a10663035c04b809b0e9e0cc41d447338e661d3c4a8891701ae0e8ca1a89569173081c74a473381ae0eaa056c0a312a2035c33c866f0ce60b5405683ab12a2028c33c866f0ce61c2c056c0ad05aa025c04d954d12960dc4a11801b013600b4159874f075e276c48b8979125e0cbc1838e368667255c48b40ad85aa4a8a051c9510cf2028c05680e101be008c06b833312ee4d3c339433381ae0ea41d1894b054e2be4a0340ad92a2035c19980a3075202b44e2874f12c90cce1998951286a028c06b83ab0e9e1cca199c951012e026c19840ad812e026c05692a306630a8c1b940ad81ae006c0438679014e035c1d4874f280d028e4e289512846027404b808d013602644928959117225b44ed89cf11ca25e44ef84351c1638e46f78e491c7a37fc198832f066603c42868465045e046c05680d50eae12d43c980a303c1273e4e7896c92cb25b401689d305c225944bc89cf875e50124b2c9df086a195c713495992a22494a118af912b21d3c4b24959a8460384377802d05c22564714496581c21bbc4e88965139e1b3c21d8e4e95f3508c07090ab0e9e1baa4efc09b013238ec7238e0c92b3195c711492593be2fb4492895893ab025c04d8dd2924b508c07080df013a025c04d802d01321d3c1b892350dd6174c85582e10872275480d892515f2248a4eac09b12ea2744aaa89d4a03710e404d839326f241742f889be92b319e45f689592546029c9ff49df92da277c1f6891693bf508c4ed896d004600bc00d809b005a02647c5892f20360b84187894b13be35ac1c98979086a0cbc81b501b92da19e419182a728093e2e04b809b1f15372e80d865720d1345e06f844292a325444d049c581be11224a8c74f12a1270604b809b1cce398c1a78e689377398c31a8e6c934b45944a9c6e71349254607080df013a026c04c92930d8a48d48b285d3134a19e4070809d013654da4a1c9bb12a625444a68d17128526ee1f383f7119126964de89bb134a19ec4d449bb813a26ec4ea8dcb138126ee33d89c51a2e26ea4dec9d1139e26f468b89a6aaab1b5c821555181be52324abc3f512ad4a8e06b92a29c47038471194230ddd38ae21d89589c4700b4170809d1c56026c7118e350ca21b144e74e239c461ac471a554d81c2027404d9292aa7f193424b553d9342038404e809b0cf21d3ca9bd2930cdd54d606b809701360ca41b983a89ca70b5433949759256275419789749c8f102c7234e518132383404d8e3b013a394407080df0e9e)))) (q (q (ReplayFast.packedGroup 6 0x300600492750a2a142c28b8e6f1ce639dc03892e9139d2be62018e0294e71bd432982f106f229b40498091001a399c72f912b059210641a687b5068e1f9435686dc94db0de403382bd21d209b4139834d1cce10541a14a358dba137435684d493bf39cc326837910b20024039838b242a141c28585091cde39ec73b80710f9a398408a92971cd6533c72e858b22312166000800d25711f3632682430a4e01c433686671cca39e41bc82f100124ba40748e73021237a440487cd1ce1202604a850524291f36293824300e2199c73c800901d204246f4866d1cca44642c587c5998e39723c9c4511cd51aee72e93a9241113ae0548e5f046208bc7358e5d07c653aa233d4bd27a10d462328e7108c239b40098007001e117c12a8e7906fa1bdc07f850700d21dfc06a877d23fe1f943c987bd09ba0d4436e864d0cba39942338e77262a02a42de8e5f258e078c73184072726399c87393ef069a0b8c513446781fe0df430986171cea398491d8de927ae439417d8e6286a3178c232846108ce005407f850700d213ac404880d10be220c35d8351083e28d212ac3070f8a19441be86f701fe141c03483990852095424b87fb235e216c41b88150d1e1a4c96980ab0bc621a444288ad10be4c148d9843d0bf2458212ac6f706fa03fc3e28399085219442838069001e095424d87fb235e216c40a91b30d2602ac21e85f90bc646f212ac00f0dee0df407f87c5073210a4283806904aa20548d980ab0bc617dc395843d237d09562308e6d002a001c00786f706fa03fc3e2839908520d34328850700d21d8c3d7885900f20b2434786931bd2399431880530f9a398c1a78e6729f21ab496987e50ffe1dfc40880ab0bc609542fb859f284d1f36187922c8f8b19441be85070f921f143e691af0ffe205c9c8849b25a602ac22f84650bea1ab426e8e71180239da4edce6906fa1bdc28382e301fe196c73c89db14ae1f2c1cc834d08a2116c7358e610482277a52bc7fb0ece4e44003807893bf42b473282750ca2216c34786930c62100c96f84471cda0ebc8af49db9cd2196c03983288cb70df407f82e3215a399437b85070622398c01f80790ebe1d9c3b487ff0f96205c1cc80ab069a10a41a784510bc6399c735827b270253e472f86ad01221b74872865b0bf246fa4eac2e3062e0c747328f671cc5274e22d8e6893a30b9c73149cf88b639824e2ce63137648124e0c1090376021400e92370b1639dc3a289bf87be39aa4dec65d08c2145424e49b38e8a39da057c0af044516a62d48c7c9357186c3098fb0935331841fb8a7292d325a41fb84031875269e1ce94c4934b10e45a149a3887233c24cbc43b087231e24bac43b087231ea4b8c97105bd25ce4b98e15033e3d1a4b9c1b31bf919963138664866b0cd48e8946686a70d4c1ab834f1d050d4e73f83531e9d25c6a74832892db19b49db496994ae0fe450f4965a7563c724b1c95f1e4e138c739495f89ca137c738495986f643924abc0f923f224624a9c19902e92546230939092874dcc0e6493f8a5233ec3368035095d24be114857902e924ae08c8b8a924f06042d9492580aa059244cc3cf1131246e02e81649233137c8bb402380460dca48bc053010d23fe9f793e906e523de28b88a291bb1b7c33848cfa3322cd43abc01309291a2e0fa82b48d13097412d89e08d071824a0480e88b7f04b40fb454388763342270c42b083e2b2225acbad0bd22a62259c72b136510de214842b1531076676e92dd293102b62d78602811b4d0c244400980120764259808d0802242a046c437011a02b40ec834d096a002400d802d12960acc1d7840111fd12d60ec84370012245c2008423080e037c04e809b013213841978447087240fc7cb85bf0b8246f221bc009015a076425a843711ed12d620080088967002434181d9120910dea1a825787f223ea0ecc0ad0cf2029c2a140ad8a860ebc0ec808d122e026c056891f0bb225bc79484231332221419787d921aa0eb44ae41d98012095c34481d9120a1b1449f443582b2500212bc00904ae0fe44a7425780120eb41f88962811b023446741a584ae24dc2118918811b508c4cc899d122e023421a81a5123e19e41c984290a86220c3ab87c106ba0a0432244358bb6260a0d2c0090cf22674345897712090236004891d0816245c0d2819101be035c04e8099075e50d40a983ad0752110c47284370eae50040468bab1236237425a843503b63e72046c09d01360cbc04689a912d212d421a903e8143052ca00408d865e027404b808d013602641c980a112be40da21bd42313310286197903b1f2a3d5c7589037096608bc08d80a1086e10d45c54923854e43ba48ec3f9127d02b60568990922f50244c444f98bc613e2489c5a30b3e26aa467c009133a1a144c848cd8a6618922cdc5490b36157a3abc3af12dd1cce19793308b870cbc2e146c5812e026ca0845c3813a025c04d8099014a3adc74684b503b625ca2a1c1d9127d1386a11890c881712040bd43318bc617644d14257884210b448e4023803600b401182b883b30fe400441a58012100c46740f3883e4942056c0090cfa265a011c39d057500264d08009005e00ac00d802d28e20024070802f0cf2129c011869b14f9008e070802f0012129c33c869b01c200bc00484a70cf22334070802f0012129c33c8023015a) (q (ReplayFast.packedGroup 6 0xc3c16d44eb85f213aa3abc513138239da275c7571cca068c6e58d6b01a60ddc1be8e671cf63ffc24d8e710c9a13aa6e5c06f0ff21ff4891876928ce24bc0b981751cbe398400180c7046a08dc04c80751cd639dc6f48109164a413c94b8e790b3a39ca6b5c7571cca068c6b58de901ee4c3c3af878302e605d400980d1092935ae0d18d6b0a0e03fc24a800f233a398459285931cf135ae7398d6b0a2639dc4e087929ad7165c9478e6d00a63ffc24a8e7108be4e923abc1a306f20f5413795232a1a1ec43da91230ffa1d5c0b94ca9964a399408494f1122e39d4736837903460bb41ea8ca91cc648f473990530ff21fec891917902e600441634ca987aa068c13795232a1a1ed43fe928e964b196c73d8669062e257e16d83b705bd196e3658b25195239746b58e690cb606446e58e65062e2c943658ca91cba35ac734865b0322372c73285150212245c736928f0ff246bc891881512be0f3c63d495f80d605cc0ba939d044a08d411b80991cd639dc82780e91ce6148c4af80aa9b970df428a8c7d0cba0f5416687b10f6a448c3fe94c102e535ae5928515255e39b494787f90ff646bc8919179102a35ac0c88dcb1cca0e1c32e83d5059e00440b94dcba55e39b418f81091b960f3c6634dcb8212519c0ba8e5f044a031c11b8099241639dc291851d2a3239c473986f1123135ae18f94f68cb70424a718e6d08c235ac87a91890cb639ca6b5c10929c639b459280511cc635ac7328317011535ae17289bd0cba1fec8bc9476995339ec59281090376538c7368ca91ce648f487a8e630116007418f8317246e39a47328f09079e26f48d69522995306ec6548cf9a90e39a2654ce7b0a2a2c9408481bb29c639b42308495235e2054297823f19f202ac73a89630c26098c73b80a904412c960848573164a39740dd8ca929c611847364ca9821208fc0dd8189003a43d48c48e730cb60c7c7344a0788ca14347ff84970ae6204c73d865d1cca0c5ca788e750af2397411f81bb24ba0622409c57310262c9472e823f140d2c962b985791cea071c91d856f0b69281e0848d6a902715cc073852b1cee15d42bf8e751cba071c0c4801d222117de2308507001216741498e6901fe1be42fb8495140e149473889191026425a503c10900d648bc0748e5d048649622fbc635009611843fa87ef212e39c43fe87690ff6216c3468de90b3a0a4c2928e690df217dc347468d81f201e22fbc6571cca01bc3fe8769235e0024283806901fe4b842fb8de9021203a4112824123660dec73542938b2639d491d8e6d08c2071c33c81090a0e44bc73189bb00960c041498e650626395c8c483ad003e0b6c3268647092e2c9450387fb07fa32a22cec5931cea48ec7368461038e39ec12a86f31cd244bc6e58e628b270424035859d1cda11846e9868d1cd2014473185931cf61bcc6e5c30119a1164e4dd8e631cda118424985970cf2002428390151cee15d424a87f50fde425c7388525245e191c2c98d2c8b3b0024084806b00a61a342328e710b3a14946e5459d80a6165c33c8507092639ec12a86511cd21cdc6f7849b0ae615e472e81bb238e1cf4189856b0cea16726f7c2551cd21bcc328868d002604243fc87fb2246216c96082e305ea0c048c491c71cca398c0c88e5d2a5615e41e781728d1b37bc73d82550ca24e443798e690ff6216c960873705c60bd4180868d1cca398c318952b04ea33326f7c009021201ac6e5852b1bd7184c73b4dd384aa39ec37c80ff1ba614ac2928e771ce215d448c91031ffd374e004810900d6372e30993b91ced35ae0dd945499f348ec736846104aa39e432d94f093ab39d491d8e6c8cb7275432d8de88bef193404a8e710126399c12a8e7b09d7149435f86ee86a31454440920309360d4473885f709d639da668c65113764e4436d868e998f0c4c63dd483010d3186185807a953f066c8c6446790d6399c04d84671bd2116c734810b18c2397c0488a9f057a0f541378e5d1cc64aa418c836519f131864358e6708322bfa435c0932985119e03381ad10d6119c0498091079e399c8e58e5e90d7210415e875f000a53d23e4c093012a399c73885192431119e1668a9f23160004a4e443da47a39e437a805118fa197428a843d01f639848878e750e6e1a4c42b87f32316318221ed23d1cf21bd41c385150cba31f463d886b0dba1ab4086806b071647f4112843d1cd61f241a28e7715e61474232921908ce39c263ec2f105ca0bbc73c8e631bd229cc91e8e7298f7197428a91af0f5e318624b801528e929ce12a8e7914da37a48838109139d29b607f838705de42b2233ce691cce0dfc2338de901ee42b2513ce6d09db13bc27644678a3239a4733837f04e6197416487b5013a01ac0868051247a39e42338e6b08aa1d140748e61048639da233c7fd0cba14542338e77144e39848878e750aea126a513c0fb045a29ca4e0c50d0a0e39c4739809d209d119e1bb82730cae0bc416487b50ffa093c12a8e730a3a119a3e4c37905e2194c60086ad068a0b243da87fd0a2e29cc1198237045a17f472f8e5d1cc2126c0dd8e6f138236021a2c6f50ca60bc4004837900ce09b40068015000a09cc733834506960d3420c83991cbe1f248d78763272201e47378de9144e39dc28b823314d9289e0388527049e413c90c8e730212142c51382271cc1) (ReplayFast.packedGroup 6 0x3fde11a946702ea397c0cd819f1cc237a47138e77033e37a40cd8e61021208f404c80710e8a3fda809c579034605d27d2c2410f253c1e294810900d6026ca248e6b01d248bc1c28243047a397473b8e5f07b24e74783878922f2548c7318d1706320d948a24f07a8ce4af42b98e75222200846354edd863e345e2288e68924304248838e6304de0afc03582412892399c1bf8edd05c60c7c734836d1f4a0d3c16387ad0f6246d489191df080e404c737865b1cf603a440980990036345c4908e5f010a0604783501380d60424a248e67220e398c76e831f1cd20dfc13782e3057e09047d282c70f5a46d49c990131cf61ac471b4edd80d60424a248e67220e398c043801b277a0b9c734836d069e2c422f9c5f31cca0c5c335938e8be71484738851b1ce6149c281806b021209048098e7b0be639a43bc92af063e3abc76e45f3870e04248838e6304de0afc0338e71012a39dc73982ed01fe406c7368fa5058e1eb43d78801236617cca7e501b9cc609bc15f810929c606ec7d28e5d058e45e4a325013a9f614a401780e8a023002432b86531cde3fde9278e7a9f4b0f3c0848e6507aa3e7672e9237037649fa21ec0fb1cc20bb407f8e73019203ac03591ab059a0b24733826f0136398c1e883d51cd63974a2492850a3639ec21e8e6e9f371154730400d846a01941ec800d236645cc3d78011059d0036005800d292d3e66167878728cd3bd637b95fc9c2b39741f18e6a8d1f024c3368e6f00d219a473c80eb01ba036c06b868f1bd204340848e931ce6398473485070df20ddc1a782fd21d208b473b81291c291a3e13882810cda39bc3348e790c9a03ac06e803f060601e4978875f0ec21d9c73887b70d1e1e943e58e6906ee0d3c9c9829107321ab44dd86f908d639cc27784d48d1f044c739868f0a0e142c737866d1cf51a3e0878e61022639cc07580db0f061fcc01f864d01261a3c7379399110215cc0098ef5019e0e047358f991cba06642bf816f1cee0f3caa24f9987c604ac0c74ef580c6228c4208e5d044e08ac72f8e6b07c64e1a347c10f1cc2044c73980eb01ba00fc03180930cda39ec1c188a310821a3472e822d1dea1934140875f0ece462c42d8f971cca19b43358e7b1cf20c0c379868f24f226ea7cbc27106fe0ba41644f95a2f601e27c9c10b1bd200fc0878e61022639cc075822903323e4c7328f950a0a141c13e8e711cde0b6c170922305c60f3c2b9807522fa254a7cac0eb021637a40878e611f2639940498f971cde3e5416d82e105c6228c1c083dd1cd53e5e0878e61021637a40898e7301d6037406d8a370afe391e2b98e469f2b00d406e84a89f2708a41bf8eba9f2306440cc8f8b830e39727c3c377069e490c8ef4df38ae615fc6f94f83846e08cc1168e5d1cbe398496c89591bd13d3e3f987831e4e0f3c1f18e5d1e8f067c0ba4f27a1c2433c7378f098c9a126a783d4671cb9282e39b8a0a9deb162c73b480780e2201a779cebb1cc9201e20c824f100e39c42e6939a900f1064293824f243203ac03280950a0a1dfc403861b1cea49a42c28e6d2756129c23184b9006a3bb6356834a9dbb13ec9d58b489d6f15cc1c38eb91d6e194c73c923d2a66398a75cc7b122460f540ba4eb7870e0f541664eb5802600540b8878705913ac63fc87fb224645e40b8801105912746171810d25062742757c05113a13a5e335938f09513a5632686570dda1c1c73c4e9380d6042c0744a9f879e0f8c54f8e5c9d1b185c7394e7f9cee39fc73086171ce6044c4e94e7fa746395e0de8e558c2639d2728c30b092e488403e4e4981260e048d94e3f8196034428385050a12142c7378e711cee39ec04e9223202a1f3473449bf937e37a406580d30a0606040c883cf1c7e39cc28385050a1639bc7388e7b24f2488c736864d0cda45fc732875f05e6462c1664e3f937e37a406580d30a0606040be81911c7e39bc2898e478c1639da71fc3cf24f240b4736864d00820f8473282f32a5d38f61bc837f1cd248747334e3b8a3e182a4dfc1bb1c6a26fa71cd1191ce138de738809d01d138d62298e609c5706f48f44e29892e193432b8e6506260b6c00f91889c4f071c12192248253089411482271cba397c0df858702520622368c6d113a5388e73a81bf23d11b46a4386d1045239740df8e158c3639d2705c3e31cc91b4630b8e77255e4eac73680fd08ca01a428280951c16125c3fa91af100220548d984b912321ab437886d11cf6383629586ea9c1714bc25892af09f64eac085831f0c9a441c0438b491cc6007c17382db1cc9281e1bb837906fa399c7328e7b04f60c5c98842e585ca09bc1bc80ff0a56149473b8e71140e273a6fbce5d037e39d2503c0950a0e01a450387fb235e45e48d982c7046e08cc1e78e5d25b2397a503c465140e125c32b8e7892b301a473480ff05f600fc03c875f0fe6462c4ac8e6506f209bc53682c71cf60f3c29585251cee39c49e58fff046e08cc2b98e5d270e397a4acce6901fe0bec01f80790ece1f2c3af87f30a0637dc3268dfd1cf614ac2928e771ce202547ff85730afe15d472e8e75037a51e46c083e31cbe39ac11889589bfb39a417d80ff06fa276c37b93ef07320d3c7334df7a40639c429283511cf537d6181803f25e137ce0c78e5c9bdf021c6e9c1090216372e4e98e609ad74a5c92c49c184ea))) (q (ReplayFast.packedGroup 6 0x1ff483792e91ced11e61e783351cde17cc73c843d29e239d40d1859d1cd6014413a91c7199a3974318823520261e2442d84790c9a0b6a21ec2e30be639e408483012506398a19ac1a30be639e40048109066a39dc121852724150cd60d1859d1cd60cd41a2c7451cf50cd60d1833504fa33ea19ac1a30b3a39ac149c3131a2d068e2f98e790212399419a82e3068a068c73a81c72476389c73b82931cde3c1c88891a31cce008401c8e63137609cc9558c6b0c9a16248d58e5d0f5a1e94148834f1cd20f547fb4293834639d47138e77247639b41a28e650be639e4004810900d6195c2308513092e46bc40a843d1cba08fc917826b0a4a39cc73882931cd203fc37c8918887b399419a82e30be639e432b81a31cea48ec73684611c4e39dc28984970ff645e43fc912307aa0b2c0088ff883470d1419a82e31cca17cc73c8009021201ac21e8e6d0ffe39cc28f81a31cde118432d8e67289239ac974922f1cee397428983d92229196e2f98e79068a1ffc739833505c60024084806b1cca09cc1bf832b0a3e09ac974922f0cb51ffe1a2833505c639942f98e790012042403585931cde14a47838e6706fe09cc074922f0486196e120823d1cba39dc7358e5f232e15dc1ec8f990d5a193437741a3868a14a42f98e79001204240d1922f1cb9068e2f98e79087a042432d91a31376191c0d18a448cb739941a28f071cce14a419a82e30be639e400481910cb639a49268e5f047a3a4a21ec597068a0cd473285f31cf21dec0dd8e5d07aa1cdc21e8e730b2639bc2948469255631ac32d93211cd2323c8088c06887b17cc73c87371cca0d14084851f292a10f473786570ce6352a21ec3450a3e1dec0dd8e5d066a06441718e650be639e40048f0721fa5404733864d0ae6196c8d58eb91cd2089444843458be639e421e923b1cea1dec39b8e65037639741ea8335032239ec32982e3068a398c13794770f6a21745f086931cde1bc437992411ce51dee029877a868b10f491d8e750be639e47328e7b0ca60e1c19a82e3063239a437a8344887b17cc73c8e651cf6194c1c3833505c6204c45d8e75138a0c6473483458e6e1a4c42b918b0ffe29ec164843d1cd60d143568c00917739ec40985f31cf2399419a82e3138a071c90048139cda17cc73c8e650ca60cd417181090de21bcc37a8e731cd20c6473189bb28ee1ed43fe885d08f239d40e38e271cee490428b8e6f08c238a223cc7370d210cd67328109066a39ec04584791cd217cc73c8653070e071c0dd8e751cba0bd439b83d5059a1ed442e881321f240bc73948138ca61a4488489ba88f317cc73c8653070e0bc437a94f11cea53dc0dd8e5d0e6e0f5416687b510ba1a4a19ace65066a39a423c8e6f0a52196e2f98e79001204240358fa501d111e62f98e7905e253c473a83790b26195c73990f91cda11e40dd8e5d0af20f549b544798be639e417894f11cea164c73990f91cda118432b8379021246249d980391cc626ec1378478866b042419a81c701150cd6732865b079e39d403585f31cf2002480a8e7702120eac8a2870d069a39cc1498e6f0a523c1c9de8e93245e399c735823d1cba09cc72f85770669196e73a806b0be639e400490151cee042492f8e5d0aee0eac8a2870d069a39cc1498e6f0a523c1c9de8e931cce39ac11e827307b20cd472f45f3821217cc737865b124239ec73588131cd20c7c95792a129e239b473a88bb1cca0f444ea925f1cba15e411a90130f161ff4a94928f0a063a524eac06b07ca08fc0dd91c70036007480a858d031122ee33488fe8be704242f98e65062e3a5c01080868be717cc7358edd0be639ac15f81090116021c0dd8eaf1cba0f941ec8b2e9027196c73d8edd1026144c2838e771ce61c1491f48138212245c7368b251cca196c73d8a0710264a3c65487fb1cba45e445d49218cb639ec2ce8e6513aa0c7418f8e631cd2248428f82e51ce5275632d8e7b0eae204c2ce8e650212245c736928f0ff645e48f38e6906f232a472e88bba4be06ec1e793b30db7548c731459d821240f4043903d0482042403582e3061e0c4c18b8e631cd239e400488bb01d239bc2ce851f1ce617de2fb859313a91676004806b1cf6167432886f51ce64ba488785191cee39d473887370aea3ffc36d8692a07b0904035801b00a2014c7318e6d207a0b8c18983171cd239e445d8e6f08c217dc739903f84d639ec37a8cd0a07b007c16d903d1cf219ac3348e6f0cb639ea81ec05300a2398c33c903b93760c043238b50917701ac0848241001203a428d8e730a5239ec37985211ce2149c73b867911761c5c3098e75247613ec9d58d18917701ac0848241001203a42908e710a4e39dc294851b06265464a769145038e06ec3a788ff1cea397427e82672562516436087370aee4c6c45d50118482042c03594ed032206ec72e85f31cf2002417a9011277a149c2948e771cf608dc2bb8387206f49cc0ba45f38be62482817c6f325813fde0e3923b225e521c3238ff71cd609049124ff7a476071c89794871cf226ec73183011cda042c0b48433205e39bc7fb9111011615cc0108313223243c41f284fb12c6325a817c1c7290e39e491d8e6d0a2611841498e73222a4a6c1898e649fef521c73c912f1cc60c040858ff701161e2418991792a0e3992815d3531ce1406e25484691cd9) (q (ReplayFast.packedGroup 6 0x93412782431cba046c7304f079cf20b640be8e5d1e0e15fc73b824f0486398408d88bb13a53c1e16c817d1cba0f3c16d864d044a05d43c591230ffa1d9476e8de900f6001c24c4edd837622ec6e54def9cf237bc7344a0b941605f43b84a0b9cea036c8c4801f00a20b6c73186691cf21cf41808a0a835f39d49d481af047e39826b5c1ad1cc208fc668c19f1cb926ee72e823f035a39824d9c5150a2e14447378e77282639c23bac57f09350a4e1718293048239843ba819910af192c6f442939cd60a4c42b48f78ebe1e0c45048579bd2067c73588571cc2090c4d948579cd6046c73c831519a11dd61238e5f0122192c6f488570eea23dc6b54775849e39dc28b82471cbe02449ce822501ce37a407a8857167e1dd4737485786fa26ec42b4b25879e036c16c923105be09d47338e6301260e0c75c88f7164a37a275cc3d31cd538ee1718de912da08c26f7c0db0cd24a849f783729bdb08941c485151a2e15fc73b82491cbe4e740488b8a9a2f2cd48ce8093001e399c24e864d27dd25b608d8e791bd203d413a8d1728de4f5c737864d0cd239ec28a92df1cda017c4a9c6411999046e6f4830b1cd60f4c08d8e7b1bd203d41128ded1cc600fc8fb80751cbe1d7c12487831cee254c2b9857f12da39ba6f6c11b1cf637a407a8e6b1bde39bc6f6807d1cee1d7c12487831c53464c72f4e2788aa39aa08dcde901ea046c72f82491beb26cc7354def9cd619b49f48cd09bdb03d411280db0afe144c3fb8a3707120dec1c08e731cf639a4733870d061a32a61b283a6823739ac4dd811b1cde14546544d6b84ea398a08dc11b1cd626ec6f48ca90a2239c46b58e63007e0c0c1e991f69ad711b411280e3001237a468b83cf27da39b402f8b6a9a2f39aca958cd188aa39a2654c11b012208941e98b8a9377039c06d80e30cf237a4064838307120df47338e6b1cd251241258247049e398472e939d1cee06646358e63007e0c0c03a875f0f062224a6985731cde072493c864713762912635d52b088240623bac091142e1dd42b98041180349e473645f9870e0bdc293851b0a4239dc7398e7101f217e44044be18ca2526c24d48f78482093c73088f71ced2c96169938a93ab09ec73382751cc600b401389d50cda1a3c6b58e6e93ab09ec73382751cc615cc01a802d004e2754737857f1cee14ac94b824f1f264b4471d811493ab14a425749c5870639ec1bb8e690d1e3e4a490c0d3019201bc00484651242193416f90cf05c253a41718e670062398c1bb803f1cd201e43af87f3092a15cc4e28e5d0afe3e4c94b8e76938b092c0c7492181922484734952b1bea398a490c46501a6125c3fe876901920ddc7018e67033e397420a920e92330bdc32b92ee9177042c18980871cf20144029864700a601444dd8e6306260c045a8485d83761956730864f87c612de2298e6a88134fa4118c2ff1cc5078601f868d0ebe1fcc0f08e7b0ca24e649018e710a4617d473b41e18a0e00fc346875f0fe614942958e711cee11949018fff0aea15fc2bd86550c9e15cc73a8e5d0c9a039c01f868d0ebe1fac3c681e1037a185c73041e1831251e46c0811707c6397ca348e6b0462170420481e1243e12da409c2e3062e0c5418886691bd239a473188131cde1bb40738959139d204e01f86690a5e14a430388131cda1ab4346875f0f6e1fac9c98e672a4a39c44b1850508c612e242bce79062a39a2409c5290dd11ffe18b8e968fdf39b42308cd08ef70c4c18b8e6904aa39e23a2c65b1cd20c4c16d801f1bdd196e0dd89ce88cf06ec73080fd033601ac233864d0cba195c73d8e790da239c432d810b13a5196e292809d252e03a473b82470afe397c048924b1bda399c1bc8e8b1cd1119e13781bb1cc203f40cd822900d60b2c3d8912302ea05bc233845b0afe4e741c38e691cee026473d810b252d192e18989d28be704340dd8e6104524a8c87c8087209e39b400f8e7708c20b6c2bf864d0be517de21e8e6b037639840cd822905c60c0417382f9254639e47328e69255e042c66380871cda1d5c1e7801f08c20b6c326859d1ce6413c73b857f0be753640ba459da55e39b423083cf0eae042c0dd8e612546066c114806b0da239c424b87f9224605d40b7857f273a54641d18e770492148c909453f87a609bc1738385058e13ae3d887af224646cc23cc00b02dd10f60dd8e34866b0c5c8f741bb8be639e40d1859d1cd60cd4737843d08f20c3c73185f71ce614fc0dd89bb09d639d4887801d0c9648dc643859387a63972275c1a308f20c3c73181bb1cda0cd4737853f087a17cc73c85f71ce616747358009021201ac7ce83d30cb506ee0d18479062639a41878e63066a39bc2ce8e6b24761dec73a81bb1cba0f4c2bc84ea8a7f0cd4737843d0be639e40d18479061e398c2fb8e73001201ac9748e770a7e48ec3bd8e750e7a55b439b85751a6914fe0d18479066a39bc21e85f31cf20c3c73185f71ce60c4c734800900d639b4230853f1cba08fc81f453f834611e41878e631cda012c19a8e6f08c217cc73c89bb00d610f42fb8e7300124ba473b85130b3a39ac084857f092a1fd43f7847709ba1d1429f851f1cf511e621e81a30b3a39ac23c925f1cba0f4c59744798be639e421e94f11cea1cdc19a8e6f0b2639cc87c847913761cf43238b708cb708d42bc90130f16) (ReplayFast.packedGroup 6 0x398408d8e650f62448c36d8e5d033649bc72f8247096d1b6e1258e6b035e14fe21e8de889b706bc15ec65b1bd103ee0d78de90376398408d8e6509b639a41bc80fb0579136e18f91ee857b06bc6f4923d1cc606ec730811b1cca0af40cd8e5d04960914126853f1cd6397c73b87af01221c349e442bd823639943c38e770e1a136c048800b1cbe09141238e5d1cd60af41ec86da8f0f1e1c1268e5c8f0f092472f824f1cd6046c73283d923c61b6e3c386da8e1b144c3868e6e8db7046c73281af1bd248f436d44db835e37a491e8e6302363994033822501aa1df489191790a7e136c72e453f823639941258e6b07a2548a26dc1af1bd248f4731811b1cca019c11282bd273a091c29f8e6a857b046c7328225254906be08d8e6509b639ac12582470526397472f81af224649ba0d7c1af1cf2136c735824f1cee0a4c12382411cc203d43c68e6f0e1a397c048811b1cca019c112876523da398c15e80d48e1b145c2878e7b0e1a39c215ec11b1cca0dfc1bc82bc8f1b136c73582471cbe02441208e6101ea093c73b824b1cba4e7414981af1cf2046c73282250a2615fca698c9b167e448c734837f0eca399c8f682311cc5136e26d8e5d047e38d2386c46d29f5136e6b5811b1cca0f641c2822509b625b473080f51d75136e08d8e650f1245e4179811b1cca0f640d78e79044a52e4a83917501ee398c15ece671cd208c61b291ea835f046c73282f7035e03d4730823f047a090472e8e5f1cd60f646b5896d256e448c002876500f507ce3868544835f06bc08d8e6505ee08940f98e6f0cae47f41c28e6b0526282c11841f39ad607ca149c241049639840cc8e5c83e707cc73880950236399417b84db1cee06bc11280e301be0a4c8bf91ed00ea39b47318039000a11a487e864d057a51f48d4837f1cd240647334293812a046c732875f0ec61e0c9e48e6b0496091c72e926f1cbd07ce236811b1cca0bdc26d867901ce4d4c326878d1cda010403c875f231646ac7338293225a4f340f9959085271afc33841af8236399417b82931cf6032c26d8e770a2639bc0d7875f0a1e39c403c80411cda1e362778d8289b7046c7328225049a093c1218e5d10ae39aa149c0cb01a6046c73282250a2e26cc73b824d049e1aec73541afa3161e343c180d3023639940d7864d23560b241668e6704da00441498e5d07b239ac120824f1cc239dc444850f0ae638e2149c22501ce09141268e5f1cee143c738846d0d7e0d2c26d8407253d06be3c180cb0236399411282931cd606bc73b824d0486397442bd5311cc10a4e120824b048e093c7308e5d273a39dc444850f0ae6488c73841af8a1e40aa08dc1af023639840dd823f19a237a208dc11b10ae06b40d7c11b035e1e0c49f8e6906260a4c7358b251c6931ae07380db0a892c9611f859312d9275607d80f70be739840dd8de8852706bc3c185f3023608941258247046239749ce8e6f052605c473d89d525f524fe22d84511cc209047354345868a39da118c2250496091c1278e5d273a534473b41af82361d7c11881af1bd108c608d82311cf20c541888e691cc603dc9874231823608c449f8e69061a398c01f807a927f03dc70145f3823617cc6f48b25061a0c447348e7901ee24fc3af8e02927f17cc08d8b251bd20c3473483cf127d2c962f98de9079e08c4731803f00f61d7c3c1885d1cd60f3c3c18e3512db08fc11e8e5d231a397a49fc7830f262176120824b048e39847148e5c8c9706ec6e545f3823606be0dd864b1cc1046e08d823f1cc2092c25b411b846239744b68e7b035e2c9408d41af81b63b746f6885d12da39ec72e80db034239bc2f9864d2719068613e866b05b5046e72e8231044a37a46b5893f01ea046c73a81af0342282e891876500f925b672e823104fa33ec4b689bb833e37a24b6ce5d0376066c730493f9cc2090473582431cee08c413e8cfb0689046e6f4823101ea066449f8e7b19f609d4731803f00ea1d7c3c1896d1cd6046c22a8dee92db089412389d5273a05c249fcde9033203d4118822513662c9449f8001000600fc5c58e6306fa0e0c4b68e6918d6399a49fc19904622c9407a8225127e01d400593ea927f35ac0318231044a03d459291f722e2397c1c482471cd506be6f48573046239d40d785770af239dc737824904863e6449f8e5f1cc239e473d80f528de2c948fb803f1cc5217606d8c7a8463036c1718df51cba092c1268e6b1cee26ec118885d05b2007c8c481bf14160d1242ec2e3137608c46fa885d1cb926ee17180db032226ec6f4918900a2398c18082f919f239e24ddc9bb1beb0b8c71d8df51bd2067c1184f078f161ff424d4e3b85c6036c16c801f1c7606448c48d6b1bd138ee17182d9003e036c04382309beb37d432682e301b638ec334866b1cf639bc2f98ded8322022a2f9c51501b6245c73683cf037639846f68e730be610f47354ded8a2a118407e8ded092e39ac3fc8247049e448c9ce8ff91ced38ee73c88bb060e39a26fac2e301b64e32118cde91e0e39e46fa93d7046137d67838e790cd239ec71d8e5d049609346fa4e3b9e0e39e43348e7b0cd639bc28a8ff71f4a39dc12782431c753fde6f482d904ea08c271dce3b1cc13e96737857f0c9a08941e781750f161ff43ba4f07861637a267dc2db0cd233ec7378f0713fd3e7689281749f33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ac73b85291cde22ec08b803101f60d2c73383811cd6112c90783cf0d1f4b9c72e43a1917600cc00e8025005600c407d80e90ef20d2c73383771cd20e843478e6316d654aa1d0c6e907420b6a45dce65070a204673580fb088e1de60128033003a00ac8d445f9870e39ec07d851f1c7909e632985f8804f19343658031003e03ec14980271cba061c0c8827f04f209f43388e671cc639943bc8de9146e3e5a013c50b0526193401a80651176009c732827b0cd6399c73c809307061bcc3be8841106e204436e86ad0d6239c429084d509ba14da013c8bb052609b4016802701f60e1c4e88093012a399c73882770a42398c74980e91bd2043c1748e610592066451bd18b0ebe47b24e8c38700ca142c149826d23661ebc1ea82ce917700b40138237045208d473b8e611cd6149c9de489980ca019c7058e5c896f142c28a85111ce639bc738809d1121004e01f82e3052603ec18a8e79001222ec03c920b0ebe043c1d087f30f0639840d684b71cba25b400988990dd912de73089d1096d282e1c08e6693a30f8c52e496d9cc208a4450816f1cd60f3c52e485d846a1d8c03282931c92399c04d875f0fe603ec005801310820e141bd8e651cd221746f4889927de4fa417183151cc639e445d920b127f114c0878e60917714a40f08e6e9133193433688811cdd217618993ef0cd222ea42bc29300ed201e11a8065052600040038003007e05bc731878b23364fa43fe864d110239bc3368e7b0f8f142c1c491b28f1b0bbc7e047878a5203ec749801b00121de473c470d801239e223cce6504de39bca3a87b50ffa4f4423c8e770aea15fc6fb44799cca39bc13794750f62448c3d78515070e064403381bb1cc2091473982930db639d40df81291cba46cc1ea84788db706ec30d8e60866b044c18f80fb00d64a8c8e28e7b255e39b491e8e63066a399413786db112239ba36dc9d11de117ce3da918b0ffa1d7c24b800700f5169e0de87c688130c7c1898674831b063411b822d1cba398407d8e5729d90636149851500d20e0c04988410ebe169c0c6865d1cca4fa4731803f081201e20c6c093070614542d3806905261df48bc877f0ffa21043af80fb0eb222043ba849b000e39742b980770812064473288990319169e03482930efe1ff4420875f01f6193444087750936001c72e857300ee064429fc1890772063226dd3ef05b6399c13683378706169a175c29301f619341758de909b6399418a93e927de514c16d83a71cc6399c295852304da0d3401f8e7b1ce20e0c35883370f761d8c17f807889b7193432e8307a4f639ea175c0fb03760c7c73092a30da239c42918e928497024c1a790e8848b14741228e7900d6043407d81ae848b043428e806b01f6196c734831f254603a2112cb350929003600682251cf200843bc864a844b003423684691cda00bc29380fb044a13ec4b18a3d1d2639cc33c806b1cd21be418384511a322d24735871701024a5a112c00d08d211b427f8ff4801b149c0dd8e61168e129c2c28e75001a3994335861b1ce639e400480fb021a482a006c527094e162c72e8573168e19340dd8e6100d603ec1128e7305d60a4c1228e790cce39ec1c38a17001a092c72f8e6b1d5e026420b8b6b0895091617582251ce6149c0dd8e6101f60024122824b06f23a4c734424b968e193429384a70ae6162c72e8229049639ac149886b142e399c4038e5e85d7089473981bb1cc2149c253858b1cba08a42b98b470c9a034c2858e7b29f639e412283d5206d092e1ec950b26f9091617582f11cc6442473442258a4e129c2c5806b01f604340d18e7b29f639e40d7c00901d1068e0dd8e611cba08a44e88eb6823753ec73c40fb81f639cc08d85091cee093c73582431c69046e07d8e73052606bc0d18e61044a37a41228e6b049639740cd82471cbe046c73283d524de1e2422d91791cd24424731826f05ce0b2a122c1a31c6908960d18e6101f639cc149811b1cca089404880010016397c12282471cba39ac0cc952d25910b0603e875f0f0649ba112c1a31cc203ec739811b1cca08941c28e6b049e0bd2112c0fb1ce60a4c0d7811b1cca089490b41a381f639cc149811b1cca08940d1823f048237a472e95691cd50a4e07c80fd0be506be32682931bd206ec73081af1cde03ec739811b1cca039c06d84a9095a4d4c01084690ae639c427d8085012a4eac0c8817f1cba2e7c7358247049e397c2eb8e770b823442149c64d035e39bc08d8e65044a039c14984a926a611a47388e6d012a010417990e48527046c7328385058a0b04735829314162172233c2f30ea906be07d8e73035e397411f8e61049a0bd630b8e76835f03ec7398507023639940338225035e398407e82f50afe39dc12782491cd6397c9ce838507b202448d98b8b0f5e06440cc8de90236399406d91a30116398c171950685eb03ec73981af1cc203f428382f51cd6091c72f84670336285a233c11b1cca0de473482f51cd603ec73981af1cc2141c07e8a371bd2046c73291091cc60b9c1ea846685eb03ec73981af1cc2141c07e8a370a7d06be07d8e730a0e046c73281a3047a090c1208de91cbe39dc73580f90afe227a07dc11b1cca03ec73c82f50db6136c73481af1bd2046c73280e701b644247318b2704de39ac1258e5d07aa0b1c1c381f31cf51b6e0d78de90376) (q (ReplayFast.packedGroup 6 0x1bb473a81cb0ad61d3c2d443a181f64e7472f83a1080e0f742254409819603440698eba87430344281860b2a4215cc2de879111110b3e0cf807c84d714ac96841718a46445a006c00d1a31045e32694b481ab1afc1a540258cba31f4009d2fd23e61272006c02501aa39ec0098e650256397411783a1005603ec59f800d1d263aec6f4400d81aa39ec0958e5d045e02440068e6f00ca0e8428185250a561dfc7388e770ffa11942bf8494804b04ac72e80131cca0f5473480131cca0034737812b1cba009401580fb02e239ac08b85030a0e1d5c07493a31bd2221c73041179cd2275406a8e7b025639741178091001a39bc1d0811701f645cc2b9857f1cee077e295860a82e3275406a8e7b002639940958e5d045e02440068e6f00ca0e84012802b006203ec0b88777113e282c0ef878f100215cc2bf8e67080e39dc3bc834b01d21ab435f8e7108ca12f42de842e82e30034737812b1cba009401580fb0a06141c0748e73021a4e8c6f494cf1cc103560068e6f0026399432e812b1cba05c41ea80d482e304ac72e80131cca0f540068e6f0a2a04ac72e822f07420244032877f0ffa1df48bc80131cca197493e82ce81ab0034737812b1cba045c012802b01f603ac14980e91ce6147428c8e7725ce39c2009c01300620ee417040138062285c0098e69137604ac72e822f0122003473780650742035473d866f081214541888de91082398c3af819f261d035606a8e73137604ac72e822f001a39bc08b8025005603ec334851f04d639e40748e61164a04343af8de90f0606640b840d585aa164c4dd864d025639741178091001a39bc03283a10a0e1dfc3fe87752a8a39da009c9bb025639741178091001a39bc1d0803114ce39cc06a82d92a5620441898e631cf6004c6f440d5812204ac72e822f0742164c4dd8065001a39bc5338e730a0e0354891811701f60f3c54f8b8b1cc20644a764a67801a009401580fb02264714337831523dd26ee326800d1cde04ac72e8117004a00ac01880fb01d60a4c4ea8b3f01d239cc734866f0a3a146418a82d91cee39c41e792e68b2700c44dd8e790b2627545334593937639e4018859314cf39a418a8a1787720b622c9ce6b137639e43348e7b0b26003473785150872077e0958e5d012208bc08b83a11716064403287770f1e11540ef8e6104020992505c12b1cba0244117811707422e2c0c880650eee1e3c94e820108aa099473049bb9cd600347378025005603ec4dd85030a0e03a473993a3022639847138e68937704ac00686790cde2cfc72e822f012239bc03283a1022e035489185931ff239dc2958b26801b00344dd85931cd526ee00683cf00660074012802b01f646a422547898a3639ca25bc2f31cc90c1e37886f7060d05de020829312ae14dc73884dd28c105ce20c8e66801b00342938e770256397428182370a3639cc14981170742148473880951716064406e801d010a26ea006c0fb001a39cc0b98a0b1bd105ce25b8e690066129c2b984a90256397408b81730b0a39dc11b81772246067c4ea864d025639741d08a671cca19b40968e7b1cbe145c50b4173896e39a44ea803309521934253812b0742163c9d4817322461d945338e650cd6380c73c44b7801a39cc01580fb1121003601984a90c9a129c0958e5d07420a4c6f68e770b0a39d40068de91bde05cc9d48e690f12448c25b91790eca399403b8005059d00360dd800d033a39826f7c033094e37b473b858502560e840b9878922464ea48bc8765146e35ec7324ded852600cc2538573025639741d08117046e14248b980911a3128de4ea917f1c0639b48698e78896f03ec25b8a369ad735ac03c4d7b85de1e346b5c005058d05ce0958e5d022e15cc2c293a902e528de0958e5d0742045c012802b01f603a474980eb021e37a47308199045205bc5c5912300021d9403b44b7896e28dc73d45938256164a68cc12d1cbd344629385211cee17047384cfb85c212bc1e7857328cd33e690a90e50c9a010480d4c9b85e637a263dc465092d1de62818117006214a429585251cde39dc73885c128d211943bc4b9f81f60bc417b8e691d2637a259fc025005603ec075829301d2147c73948bba746044c6e548118a2a0b8c3bd8de913b60c543ac86511cf11de625e84071dd9102624981bb0812372a2e6c3111cc50e861d0812b1cb90e86015802501f60e844088e7b006222ec1dc82e10dca03a43348e790dbe0b643bc8e6f019e045c2e68b3f1bd2067c0b8c0fb29a6391c0b84b3f83760c4c08680811cc239a4739819b0df2292a593c0fb1ff2391c0bb45cd81f60e844088e7b006222ec1dc82e10dca19a416c82e30c9a1de473780d3019200cc00e878b22461ff43b284970eea126c003846508c239dc2b980791ce239b43068de90b9a4cac24690cb0c892c9673993a3022604347308e691bd206647014811871220423bcc8bb146e39ec1c487791cd528de01883b925f51de6015802501f61de4738852101d20ee452e477987721de2505c02500560434914477989620e8445d803125f61b021d0c8bb074239ec1c18e670ef255da4e8ca3702ed0e8645d811700620e84294852b0a4a39bc73b8e7113a20b841e78a0b1cba15fc7fc8a37a24a3ffa505c0311176274417083e31cd635ec50549d180660074012802b23520e8432685251ce2) (ReplayFast.packedGroup 6 0x1b6c73a41a39cf2399432986cb012a265473885210ce902ae2c48188811706ec730808b063e274a007c507045206742bc80ab001e233a055c19d0449022e32581bb1cc24a8c0d18e73052610f472e822900ca042c1228e7b0a164424043808b0336398c01081cd015639bc74b8e6507aa0e1c27595228157068c739843d1cba124c05585f708f109160d18e730376398407d8787092e39bc3688e7083470cd433c80f51cf610f472e81bb1cc204341228e770a2e48f4731822900ca01ac07d89d5140e12740d183171cca0f54a9187af0f9246ca0d1c67901ea39ec21e8e5d03763984086819b010e00848788e970345127650389d50cf203d473d843d1cba06ec730819b048a39dc28b82291cde12bc2bf801f00a62cd473689bd08c2399424e83170c9a345c1e782dc887b06ec7308307087912be33c80f51cf648f4731810d010a021c171831708f1125e2928e92887b39cc22d8335866a39a2183c1bb1cc2003430b861b1c4639da112c2290af20892172c50724a902ae05581bf1cba1dec0dd8e610da239c404e80fb0cb639a4749810b198e4e3c326843d0b3a39aa055c77b037639843688e710a0e521c045808905ca39a406e801f00421fec8d7837d0dee0b6c41b88150156193451a42e58a0e1fc40448e6d003e1184a9f82da857b39bc73283071cc60b9473d8a6d05790c1e1bc80690526140c06e800d01f629cc73d85250a5639c473b809508ca0c1c8fe877d108246cc32b91790ebe46bc73c84951be60f3c6b591071bd10c1e00680fb045a08dc7308e5d03760b346f48fff0ff61ff48bc876900fa35ac0c8877e85cb0de41c585251ce214ac73b80950526140c07d82e51bd200fc4ac90e5045a3982125c38b1cf61494738852b1cee119404a80690526140c15f827504f6398c7338377060e092c3be91b30df21ef48d79393092a125c359857d0af64bda183c0fb03663e0a17ece690df2275429485211cf639c4183827504f6398c73382fd0f710c1e2908e710a4e39dc2948e7b13aa003417082db05c606cc0d082bc836708dc11c8e148343018c04a837d0a063bd487293ab007211a489040cb82ee39dc14993e91cc600fc06585290a4239ec73881a11cf20c0c379807912ae1d7c736878308d2184c73a84ab0ae6162472e827d046e0b841e78f4683430c540d040cb80e603ec065417781f6149c0bb807301971f0c065870c82ef4e1473a85271cd21c1425785730b1609f472e93a9146e1d7c3b48783102e0b6c17182e119f60f3c72f817501a206cc1838e7902ee434c7364705806a1c1417182da8e0b11a4736804108da39c429382930e0a01e23e1c0fb00e6482a225c30b05fe39e4731866927d101ce0878e61035a4fa4731810f1cc2044c7398073001a112c8678e671f26397430b8737a58a39da225c737089639e239bc10f1cc21cdc3278e5c8e6f03ac9f48e63060601f43af8783021e39841e78f93231a399c72f845327de09ec735839b270109b61368f871ccd06ce734867900e6165c0d9873712e2114473583e3039e1cf4526479185de0de44ea800d01f61d8c3d7807d1af606449d4877f879e061a3bcc52f05de0de44ea80630c9a202442c8e711082277c2858e790cce39ea3abce6d00820bbc183895720551aee72e82350d751c163b488170ebe1fac28286071cda4eac020895708c602ac25c86f11dee39ea0d1c1a31cc91a4601f837d13aa42b403c8e650ebe01bc3db80fb272617ce90c8e668b2719a4a2940f581ea39e42c9852f2746372a2eec6690dd9169e0d9807c8b271c1487644db8f8a37a207ace790e0a147c089854481970c54a2940c980da03d473089d51cd20a4c73980cb019203ac07d8009238a224491383a31cf639bc73b87fb0ca245e442d82cd09b639d4185873717c21a4401c8005007e18c41648e631cca09d41868ccd2a55136e07a8e61052639cc07d85a6859b003407d85730aea06240de8e74818f00244ea8e69052639cc07d88911cde032c0648e5d19a2031c2bf8e77244e01bc1858e650cae0f542f982cc818f334472e800913aa39a41498e7301f6224473780cb018e032426d8e77244e14740378e65173e195c75a8eb1092d136e6688e5d0012275473482931ce603ec4488e6f0196136c1d1877500de195c73244db8ff21ff4891876929a6000c6304345868a399400482931ce603ac17180fb00da471473d865314f61ed43fe83a381f603ac1498e730012275473491c51cf622440748e6f0a324e442328e70868b00244ea8e69052639cc07580fb00de471491383448703018c86794e91cce398c0498381007e45c216fc7b70746399c35882df1cde19aca378e63272639a4225c31512bd0e8e288844b1cd20c541d193ee889709ec04a838b13aa0e8c9eb90cf07c6226472e8841045e397c1ba938087471fcc326866b18f639ba16fc43308ca01a43f587f30f6e144404a889d0d6212e42ee82df13aa4e4c4208e6327ae0c448b6864d07c6127472e822f0f850b7e28884650fe639a4a9f83150f6e4f5c16f84db1cc60f8c1a68e5d1f260e8a217c1ff1cbd0e8608991c4839737a406580d101a60e8420480fb244e072a204c00d005a006c017809d001239c473c850d1cde199ca3843a180de3bca0e5ce611cd2389c7308de90812399428180fb02d2182c1d080a91ce21434737866d0b0a))) (q (ReplayFast.packedGroup 6 0x31c07d81bb1cc608c473391ab0f5a46d413c8e370376398c1188e671cd2031c8d587ad236a09e40f0808b00e2009c73c80fb096203a448586670d9239ec358890c84f309cc0f08e69011614842948e711cf6460c19b423183c204847398e69011601c40138e7900ce37a407d92191952541429086f11cda39c40208956837704847398e69011601c406380671bd203ec0dd41e1824239cc734808b00e2031c0138e7900ce37a407d82e306360c547318e65037706ec3af918b1f2e51dc7338e7b0a5248620ddc0671bd200fc34641219cd2022c0138e790e2643ea045c0271cf2022c38981211cca0c541d541219cde009c73c812101161c4c0f08e71044a39b423080f51cf606340dd422589de15020f0ce6f004e022c07a8e7b1cf21c4c23281bb05c60eaa0ddc51515e63d9c1398e630462399a045c1211cde031c0138e7900ce37a407d8e730526141c0f08e71240646bc40a82251cce026c9058e6501161bc438385371cf64eac1c381bb2a0a0ba47314225865607847388e6f1ce604840138e7901f6089473283150b26482c36493551cf5089606380671bd2480c3fd917905e646aa0f0ce7303c20892045c0c700ce37a407d921907520eac036836505c6397473183d50115089609080fb013a482c7328e6f018e089473d82791fce399a13cc50700ce37a4149837f08cd078609080fb013a482c7328e731cde009c73c80671bd21c1c0f08e7a844b019c6f481e1870e0bcc0ddc0671bd20a4c856418d80ce326a090ce6f018e009c0dd80e501c239e40338de901f60b8c18d83151cc6399401f81211cf651dc3da918b0ffa1d7ca7a8e610d1a39cc91385191cee39c43b793d3059a3972090c0671bd200fc00680fb01ea14ac7398e7705264e646f983cf0115031e0138e7900ce37a400680fb018e39940f082e30636398c01f82791cde197432f86591cf603d438392cf1ce60d34149850705d606343468e770ebe1fcc8c587eb05221494738809508ca3ffc6e8857b0afe37cc3a9871f079e2194090917504490a4632e8e951cf509e60138e790c9a09e473993b521fa4d4c27f427980ce37a40138e7903c20c6c731803f05c6031c732864d04f2140c29385210a5239dc7388e7b070e0a44736846909564b5c04a829300ce37a400680fb21ca08cc11c8e5f1cd6105c0ff42918a5e258c4ab84630d1a1b343af87eb097109e632680fb02510896ad385c1097902ae0c880ab1cb9078601381bb9cf21c441d541a39f2239820c6c2e904de00fc34682910f521d9a094c07101d200bc25440c78c9a009c73c831527d24fbc0638e730e260dcc1d340c78c9a009c73c831527de399c07d80c71cf6514c0d18e6f00ce37a40c68e770a461b1c73886b100ce37a49f48e63062a0bfc5aa40c7862a23fc950402780ce37a407d8009004e193409480c71cca01bc3e193e91cc6068c73786511cf60e840f041a380ce37a40658788818f009c00480fb0ca6195c73d955d1cdd009e0138993004e01c403786790ce5022ea50803f1f29009e0338de90616022c73d800901f6009c0d18e64804f031c0458e7b001219e407d920b004e19ba064c7fd0ed21a32013c5030012003407d88910a4e148425084a51ce639dc73880c90072448416b8026819302540338de9001203ec4488e730de60a4c031868d0ece1d8c42d86930c2e1cd473086131cea16e40de8e5d046e43943e383831cd6399c1ee84150885031e00480671bd203ec0dd8e650f864fa473180c7044a39bc44880cb1ce5031e0338de901f6031c064819128f20f8c735834512bd08960338de9007e4bc4738851903c3078473941bb811639ec00480fb034703a41c380671bd2140c0d1875504f239ba0d1c0671bd2003407d80c7074603243fd819122f249dc0c3408b801203ec04580e88253019c6f482f7060639949f48e62811703ec00483a11ce6019c6f485251ce214a473792030ffa1da43fd9179235e02542958e770a060a4c0458e650252112c03c412980ce37a4001803f1cc654ac1e783e10d1d022e0338de901f64f2448c91fb1cd5019e07d806b011639e400482251cf604a46e9865b1cd2019c37180e88253068c737808b1cf200240dd8e610e8a399432b812901ba03ac085810d173e39a473983790a0e0c1ca5b91fc8253022c73c8745044a39ec00481bb1cc201ac07d82f11cd20e84739812901d10bc673281a3044a39ec0458e79001201ac07d82f101d2147c15e8e7280cf019c1d54245869e0e62112c2251ce6019c87c810d011639e4941903b1cc508960d18e6f011639e412a8e6902161bcc0339109122e398c18087ee8347068c0dd8e610a4e39dc28d8e8c8347192c0458e79001203ec7494067811639e400480fb0cb639a403382931ce6224432d8e6901f6022c73c80091d2639bc171865b1cd20c6473183131cca03ec0458e79001201ac03382931ce60e8473d865328ee1ed43fe800d0a3214747388e7727a61dbc2b98e5d08f20622033c65b1cd20c4c732808b1cf200240dd8e6100d603ec74980670bf20e1c7398e7b025314ac17a4067811639e400480fb0cb639a474985030626399417181bb1cc2019c73d87870a5639bc73b8657045a47f2033c08b1cf2002407d865b1cd23a4c28183131cca019c18c8e6305c606ec730865328ee1ebc0d191b3045a39dc28e81291ce6) (q (ReplayFast.packedGroup 6 0x3ec90c8e67018e19348d5918b0ebe05ac2c4816d8b4e39d20b5c0fb000a39bc03880111cba08bc72f809901d1031e00880ab1ce6001473780671bd2009c0458e65004a397411b8e770c0e1d5a012c0ab1ce6001473785890b1637ac73a401182d6399c04d8025000a39bc0388027011639941bc80671bd2275403180fb002246cc04a8e710a4203a2008c16b1cce026c0028e6f00e203ec07487af00ce37a4031802713aa00940458e6506f2001473785211ce202543bb878f05de05ac73380fb018e39ac2248447079e101c20c82c71cbe004468881e282d702ac7398025000a39bc013808b1cca0de40338de905de275403180fb012609cc43593d9236619343de8763019639b42349353255639c473d86b1067610e49228e6a8197010434640ab800a39bc03880fb0a3602ac0d780f481570014737851b00e2019c6f480270116399417789d501f6032c90c8e6702da193487e8e6d008202ac40187630f5e01d40b5917481570014737851b02da1934254845f015639c473d80fb00e2486473386b1004a12e426e926a834308a4730416d815639c473d80051cde146c07d80710196486473386b1011639941398025004e0de40338de905de00348d587ad0f6a46d440087e506761b7420386f10a82137425d85bd03ba10ba065c027011639941bc89d5015639c404a80671bd200940028e6f0a360bbc67c40ab800a39bc28d807100ce37a4013808b1cca0bbc07d92191cce4d4c32680ab235639b48c580410ebe1e32012c0cb004a39ca065c0cb1cee009c0458e6506f227540338de905de06840b686bb1cd6001473780710a16141473d8e71013a4a5a012c0fb000a39bc03881b31cf6144401241b3819639dc013808b1cca0de44ea80671bd20bbc0d0816d0d7639ac0028e6f00e2102494b40cb800a39bc03880fb019505b60028e6f00e203ec0b689b31cf6068472e80d1000a39bc01389d500ce49a42c28e6d036639cc0e587cd276d06ce0338de9008203440028e6f004e022c73282ef0a0a1a34738875f0ef2488a0d0c0051cde01c400680fb036606840c441b3800a39bc038800d01f626fc0c781a18b1605b673b80cb8a12143c7398025a33e39c2002c00d01f6001406880cb004a15cc0c489bf031d00160458e65000a39cc090802706f2019c6f482ef13aa1d520b5c3cf001a03ec0c8816b1f1504a60de8188824319740944025819601b4012850d024239c2012c0051ce6009c0458e6506f2019c6f482ef13aa004c01281298cae03d473d4121800a39cc07d919e8197009c0458e6500ce136a002c493004e022c732837900ce37a417789d501f629b415e85071cf61d5432686571cf2032c733809b01d201b472e8129116e018c42091b321ca49843af87af000a01f40b682c68197022c73280671bd2009c17783790a0e27543aa86571cf219345368e7b09260af40068273019639ac09081291cba4aa404c809d1cbe39c4119822708ca39dc7308e2b0dde1e4435687bb10060cec0ee84bc825308dc73b870324f504860458e6504e6024c28380671bd2009c1bc82ef13aa018c00680fb108246cc930875f0f5e15cc03e82c7032205b409040cb8116399413980930a0e019c6f4802706f20bbc4ea8063001a03ec0658841236649843af87af0ae601f4163819107b204860c48e5c8197141c0338de9004e022c732837905de275400680fb046a397406582c70f6a462c3af878d00fa001c0c881890ae64aea065c08b07a23992063c451004d02ae1128f2909d9022e037802700ce37a407d808b1ce6467c73880c71cde0c1405540c7811639cc03780fb0a3603a401780091cf219ac95940ab811639cc03780fb015639dc28e921901d2399c00480f51cf61ac400480f51cf639e428e802700ce37a434885cd120902ae2868095011639cc037802713aa019c6f480ab1cf203d473d837d018e1d64872864d007e4f5c73140c780ce37a400680fb036608e411b8e6b1cba0b7c0c3875f231d02ae232802713aa019c6f480fb001203a428f8e7b0ca21bd452b939110b61ff4349876915f1022e03780270716019c6f480fb011639e4004830901d202ac17e8e6f04aa39ec125852b0a4a0b8473b8e71079e06cc0638e5d01930f8c3c940c78afe27447ff8003019102ae0338de91cf2009c37c83090a5e27541c5800d01f602ac737866d0a4e14842528e7b0e2e39dc7388b5705aa0b4c0c781bb034102ae32680671bd2009c4ea80fb04aa39ec29585251cee39c490187fd0ed2185c7018e61032209a2045c0270716019c6f4808b1cde02ac32686691cf6276c1be86f7018e0c144ea80671bd21a3401c8007008200fc4408e6d1cc61fec32082750f960adc1a68398818f019c6f4875f0fe60d42055c08b1cde009c1c580671bd203ec9eb8e63007e0bec34687670f9637f405582db0496514a055c08b1cde009c1c593d71cc6019c6f482fb007e1a343b387cb1bfa39ec4ea88130de2031c0558e66818f0ddc12240ab80de009c1c580671bd203ec90c89d312b23982045c02713aa019c6f48063001a03ec335946f02ee398c73b803f05f614240458e7b04fa0df41708613079e06cc73a93531ce202548d280ab22e1022e33580fb0a5204a2013c0671bd239a40138e790116048473980c71cca19ac06541bb846e3972063c0671bd20bcc734808b00e2) (ReplayFast.packedGroup 6 0x1da000c0071cba001407580671bd203ec0498091019a00040058e671cbe01d420c875f0f06496c0b7401380ce37a40038e5d033e063400880071cba03ec0128013045e08dc72f8e77004e1d7c8c59545079e111c8ba8172804f0014075806700fa37a2009c18d00260012012c0071cba001407580671bd2024c04880cd1cce397ca6d87b2802b001c72e8005021e3984114801381d6019c6f48063251500460038e5d000a03ac0338de900c639ac11a80151cd2043c7308199002239941ec94b905ee4ab473c80131cc500460038e5d00ce37a400280151cd2043c7308199002239ac075952b1cc600fc01288a300ea002c47b402580ce37a4a958e63007e00140038e5d021e39840cc81131ce608d4075806305c648c47338e490ec6215a00ac01100ce37a400a82fb05de009c73182751cc9005600280eb00ce37a403180071cba39ac11a801523661ebc420875f004a39941ec8d7a804b00440038e5d1cd608d40338de900c60014075801510821d7c0128e6d00e600e401f8e6300ef09d400280d901ae019c6f4800d05c20b64326803716ea11a473883111cde229473c4073800e3974735823500ce37a4031800501d600548d3402580ce37a40208024802b004473580071cba001406c80671bd2003404980950002002c7338e71002a398c13b88051cda009c012875f0f06067c450402780ce37a417182ef05b23992012c00501d6019c6f4800d01f6032c03a93a30345005673580671bd2001c72e819f00ce37a400580071cba08d400280eb07a601ca008c0071cba39ac11a800501d603640338de9001a0f3c0088e65002a024c04a800b1cce39c413d80251cda201473180271ce64e8c0898e611cd206640394027801a024c733827b012a39c400280d9100a398c0488e5f001600041e780071cba0374033852f004e39a408a80770ebe1e0ca2e857324f239bc7fc81711ced01de0338de905f60014075807880e705bc8be930e804f001c72e800500ce37a408780731cc20b540cc81c905fe2302012c015001600041e780071cba08d400280eb00ce37a40128e69021e39840cc93eb00ed009600a800b000e397411a8005004a4e8c7cd4025879e001c72e80671bd200943c1819f02dd00960338de90ebe0c140654015800e397411a80671bd20f3c01291a51cd1004e009884117161d7c0018076802700140038e5d01d6019c6f480930016399c0b79505224639b43b2917e8023001c15f83e4800f00140338de9000e043c73081ad002a004417183b5015500460458e6500ce37a4179808b1cca009c00a8181079e004c8c58005000e043c73081131ce603ac0338de900c6004446091750ec6399c05580c71cd608ac9be83850f8e19344208e7b28d6141435f8e70818f009c0c08005000e043c730841904361a22055c08b1cca004c8c58015079e45d47338005000e40647319507198639aa045c015000a001c0878654802b00540458e64802b03ec0068187000a001c087802700ce005400987f3000a001c0878e61022639cc013857301d6019c6f4800d0a0e4f447ff849b1cf639c432686571cf23a2c733837f0fee08b439b408b81f600340c3800700ce37a4a958e63007e1dc400280671bd2001c039864d022639cc08780270ae60b8c9cc801583a616247374013800a001c0878e6101d6019c6f4800d01f61d7c0098e6504fa005416c8f91015500560028007021e3984009864f1cc9004e3af80671bd20bcc008c005000e043c73080eb00ce37a40d6807c800f009c0038e6f0b1639dc2c48e750022184c73940119cd2001408889ce800f39a40088e6506f2019c6f482ef004e15cc003875f0fe6462c00981210592005424c4013802639d40138573000e1d7c3f98e69002239941bc80671bd20bbc8c58e730a0e125400a82c7079e0f4473595451bd5004e003875f23161fcc73480111cca0de40338de905de009c2b98005001a03ec2c38e770a26031c24a8121002a045416381bd0efd001e0338de91cd2004473282ef000a03ac00680fb000e463c0c3400780ce37a473480111cca0bbc0138573000a03ac1e780071cee161c0b6400786f2019c6f482ef000a144c009822d1cc24e8c3468d7b000e4aec3da4013800a03ac0338de900c6004c0908e7324c2000434640119cd2004407d800d0192061a008c027000a019c0458e6f0b12162c73a8e770c260042045c02703020644734800501d6019c6f4808b0ebe4c3c731827505b202ae171807c81171fcc0138181032239a42b9808b1cee144c055837d06ee39ec7938e668157019c6f48e69060a1edc07d80ab1cd6031c326897127ae433c170826d1cc5031e28987f3093502ae28987f3000a03ac0338de900c608e442081170701022e0138573000a019c00692c504fa4e8c17085071e11009e00680fb0312001406e860b1cfd009649f800480234e8c0e94005801a03ec0028e6f015639cc00880270a4e39dc11682371cc2397401281291ca9009600880051cde009c2938e77046e009472e4027800a39bc0338de9011639940138e5d01f601c490c8e6702d61d7c8c59070804f031c0028e6f00e2009c0458e6500ce37a4177800d01f6063c1e7816b0ebe462c8ba85f282d7031c0558e73000a39bc0338de9004e022c73282ef01963002063c0051cde01c40338de9004e022c73282ef13aa)))) (q (q (ReplayFast.packedGroup 6 0x1b4c13542d78ffa0b92169c87d0e710b3e2ef81db09ad0b3688c84f68593179c40f42c78e9244d437f42c19b8a23a215ec1391c650adeab283e707f23352149c2931bca1b5c6f342938d9e1b4c6f14291898a11f427f41f38a3e07ca116c22d045622a213eccaf099e2e3213dc6a312ed09e626493fa84ef1b3c2e3944e84db1bb4360426b90e61bea045c6d3011506c60d883531d01082e2c8812314e105ce1058b9302e60f9c5be42458da656b48798662847310841e4420b82e62df4136817326fe082c5be812f04721d3c5dc8245029a2a642f2826b0d3e2ed49f288850e521b4c4078bae848b1d3c1228bb8847304bc2d885af175a2ebc1da8238841705cc097937f04161cf42cb85b10b5e2eb45d785e11f6909b61fb8a1284d70fd45884245975a08cc2f093f70e3615245d782551b99082e509817307ee2df20b9c74f02e62ee4122820b1426300c2d783af153212d421b873d0466096c1d68543088a3f2c0da858f049717b4a134245975e05cc5d6812f075e08e69848ba484170eb411c41738e9e2ee40a98a1302b22a64097824516220ebc5d2842504b2179444d8ccf02e61e744568bb1041607542e885ed284e2bec2cb9321176909160a983ad035d08e61f78b92846719e41258bad0bc21694135869f0d4a284c5da8bb3047208cc1228b9284d72c4413583f516f909ae1d683ed172509562f6956c8497319c5dd42318c4e08c2119c6d30bc221a4a0e88ad046509161d6937e847310ec20990eb086e4dfc1408c028467184c57d4231915a22bc42288532945089e14587cf079108962cc8072843710e48e641ed9266349a0f1d16b0e9907862c392e483bb458445687db081d072e214841f152d06ee0388620836707dc0fe82490b9d06c604f83531e9a0d6c7ab41af87fe0fb4518401f803e00c40af41a989ca18d468941a396a254445a541a18d1a141c7bd4199843e015410e419780b6015c110418fa5da3ffa0c6c0d701be099a0bbc32f285105ce212932322c505c616a8c0703020ed42c785911986149c12780e882db17c4519416b96a619ec5a84129806a0d0a044c05101110486218863882370d041b941178a661bea08ac2a1272d041e239863681f7120c2b740f58e3617a49fb40d9894619ba068c05b00a2073a066c42b083e2b2a065c03300420572064cbf50a662f12063c0c71dc206a470040c7832e067c6fc40ab8bea36aa04ac3b51259024e0498f49033e385a049c1ad03363812045c67b0c4e43fa03ec1b112e501e62d6856a80ef11c40f640758d860dbc365943a80e7152423985e70ab9019e1a086c680c7132436340278bca2bb2012ca61006d005606c90bd0222201427e40138bc2552a008c4f709fe041c05e400d854643ba005c43b145d001e9d793b12a1e3542002c05916e9000e5bf86e68003001c72e80251d7200941e780131cca000c0038e5d00ce37a40088e610332000400280eb001a002ca958e63007e271403a8e670ebe09ec3c18015273a25b2005c025079e004c73280071cba019c6f480111cc2066400080d3000a03ac734811506fa0ddc0058e7b1cce39bc07a90cf124219e43268e7125be51fc5134025802639940038e5d00ce37a40088e610332000400280eb001a0094734811506fa0ddc1bd8e7b1cce39ac07a827b1c0600543af92491cbd00960098e650002001c72e8005004a39ac0138e67138a398c1ee952a804f009473580131cca000c0038e5d00ce37a40088e6103320014075800d04f6005472f91f7007200fc731830d06ca4342012c005022639cc0098e650006001c72e80671bd2004473081990002034c06780eb0712201c73d80750ebe2174a594015a78202bc9c0401380220004006838506fe39ac73380131cbe088c9e04013800e3974002800300ce37a40088e61033203ac160400380ce37a425b800100ce37a40018e6b06f60e24734844b1cf500460008005021e39a41bc837b1cca39ac0018001000a043c734837b1cd60ddc733837d1cf60de473280d3019e001c72e80671bd2002c73780110ebe3d3c2b9857f04d639da008c00500ce37a40038e5d01d60b3a005c00106f639ac1bb8e6706fa39ec1bc8e6507ba4382000c0071cba001407580671bd20004068800b00224e8a005ce61002639a4005800508aa29747354013800203440038e5d000a03ac0338de9022639cc008c0111de5002e000800b1cde03440038e5d000a03ac06e80d700ce37a41e780131cca005428585051cf639c42368025021e39840cc87b3173e046a012c001079e004c73280150a1239dc297800b1cde03440038e5d000a03ac06c80671bd239a408a82ef1c7e1ecc2c293a8802b001c72e800500ce37a473993a3022639844438e688027001400888bb1ce500460058e6f00ce37a4284850b1cee39ec33681768017001c72e800500ce141c28a85131ce64e8c73d81cb1ced000600880131cca0004001c3dd05c61dc2000c0071cba019c6f4819f000e397400181a10022004c73283dd000a4e8c1298003004e1da440b876710b61d7c3db80071cba08bc72f82370022004c7328001002a39a407580fb2396399c0058e6322da53a4188864d1cf21be4960853708ae178ca13400b84e23e1a001c0110026399400080151cd2001c72e800501d6019c6f4806322e200e40018041007e2e2c7368e63079e) (q (ReplayFast.packedGroup 6 0xc3c02880871382022413a82d90cde12e488480eb021a0f3c06781b702ea064c16b8191011e0b9477e8fe5023214545c583dd0c710b96047830f0112064413a805105b20f3c043810d01d64424114845b20da3c4428a892a85af0714835845b1fc506de13a8952832705d40678051061e021c4e0808904ea0b64337864d03220f3c07591090972491c0db82d706f60b9407e87f92246064c0e2845b1d45064e33c8191079e3334000869711d204640c9816f1d4e08d437b88a91aa10dee16b8275061e491c02882d9011212e4884808701d6270432680cf02ea06dc22d8e9c85af09d4187924700a20b6404484b92212021c07589c10c9a033c0ba81b70a0e06441e7808f04120b5c0e2845b1df204645c5823507ba3f1216bc45b1fad0826172837d0fea18c43b6922d069a4b0a0dbc051036e07148398fbf1d86418c114808f0be506de0c883cf199a18c40db80011d323af416b8192836f141c047837d1f763c34114892a82eb014418780871382022413a82d90cde193408691090972491c0db817506f63cf47418f5f1ec207146668edf0c8208247ad8cd325e60b921bdc051061e021c4e0827505b219bc0db81750c9a04349238ccd0c6219041bd8f791d0e3dd41bec4e5008e118417287ed08ed0dee028830f010e05d408684b906f6116c7a2437b861e01444e0827505b219bc666864111d21a5c37b8237875a164a0dbd109061e02240db8f5d037e419a0dbc30f097205d422d8f4282eb0c3c044910909724d5c0df8184819f0c3c044827505b20f3c88484b9248e033c069834d02ea08dc0db9357037e42141bd9066846f08dc1be8ed1216a3f8497181c51e4908de8338fbd1d7e07142d04175a212033c11b830f00a2021c03580d704ea0b64069810d01ba036c923859702ea05a42c883b52aee171c0918b6b09a218341c1838906fa415a1c1d0b10c2642da0dbcf7706fa3d720bac0cf061e09d416c812307c23ddc1c48f64824709d418783dd05b1034e13a830f01a60b62067c275061e0b6406780d3875a4792067c0d3019e014418780871382022413a82d90cde19340c883cf021a442425c9247069a15fc0db812302ea0e0c22d8feb038a3334782864102323f6c0b782d785ae1e2a1c1d0bf1fca3b4c0e292e31e5905d606980cf032205d2091cfc302460e0a0dbc57f061e2704044827505b2033c3268191079e192c2bc81b68c9715fc187808904ea0b641a683cf221212e492383dd06fa0e249758fb920b64b8c0e28f0a8aff0c3c04491090afe0e241be864b0c9e4d5c0df905a8c9f0c3c13a82d92212193a325c57f06fa0e24187827505b24424325864f87ba3d62325c37d07120c3c0288087021a442425c935720b2186c7dc457f861e442425c857f1ec63f0c9ab845320bd15fe18784b906f615fc9ab845b1fa115fe187827505b20f747b74383a0e63b147e181c525c63c4a1bbc30f04ea0f8416c4175879e15e47838174846f08dc8348383207108de1bb837d209506de0db817481fb08dc2bf8f9d01f918e611482351f9118be85084e51da1171e36085c68c43417c2298fc28c0f23bc36788f08bf3037c1d784468bef42c4a9490a88be71184034c0690a2a46c22e6c45308b63d622e3d57706e116f62de8ccb08022cda2dec3f107da2dc22d3c5a707da100456345a7950a0fc454945a1a5c63c3a0dbc5151e0d048e0ce85791e0d020e0db8123010606222ced51f12361922206c4390819164e5748d508b1743646e185991b4d16162fa8db68afb29d4632457b867e1b0a2bbc34106e115d614f83cc8267114c2198451026655ca2a0c3170ffe19ac62d453781363c8a20bc247082e16fa290c4df0d6914761ea8f6c8a330ebc6c245179dfe17a42f38ade8a2716fc09680e3070e31ba288c57315021684526437f86fe486c7ff44e79566179499141078bce11cc27381068a1f2a0469a450d8aea15dc7b2450989fa539427b45058e5217c43a5413584b2169409a44ef943a169460e44ed87ee27c2275c5330e01136e03c85ad06b60e6426bc4690ad112f639a9548897743e493644b982124a0a25bc01b268d07762f881dc896b20d43f18352895f025c1b644a59d3623d224ec32b0d85126e019802102c907760ed81dc893344042c8449794be2a8a23cc4390f09119e14a82a1006d1196898891a88c7476c1a9444b910a1f641a94443a65e30aa21ed0db277d10de12d914c88630fe4619442f885e28241fb8b28885f0fd41ff8a2a8837330c64a42ef85de4d8a20cc6a512ed10268e485ed1f5d0c5618a957706d9101e1cd868287c709744f543d990460f221e9c58725aa17421e8c3f910610e8e5828c22874310e479d412d825a07f21ccc14102a200da07ec5130ee9003e07e800e833b0674497438d8e5630121c3c4c52a050e163918664870316bc9d3437f8a1a38220f9c11303e50de604b920c86270c4ca8c435b8b5a0402053c6a5014d0d66a558c9c86a7107c6d74351918e236a1a2c5e320390cee2ed940a866f11a42b74335a232540427e431982064bd2185ca5506b108be11793448613097468143078bc611cc2d193de8607054c03c43018bc255c4a7f42fd871a1b5437e42fb8bc6233217bc38b0a5e1c02112c627044a19ecaf7810685eb17d44fe42f18bea106c177d36903c90bae313862f11a10ba633e930685bf) (ReplayFast.packedGroup 6 0x339c64789a1033a0fb40db8c0316b20a9428880f30bc6178468d8a611a5103ce20f843f0e5a1a4c44291bf081234f2012c3f1033a342c22a802509c2150c2228c75157a19942008b2f01e6054c2ba8079172643241f48c8281e70774642825b0e42320445f84750bda0ba42448c7f01e611cc83d42e9a64a17442e781d509620ba4273812f0ae90ba664586290e662e4a079cc81091231fc1be8473197219e444180f3135e3f14424838b0aae071ca5641dd884a0772012c7510a861154685819d036e300c1d983b105d22e6458a914f2236017c2cb802507e2320c63f85f50bc624c2174c3f1033a115460183b30a86257463a8c81117e1c8420f84010bc22cbca84850f17264f8417486931916322464286df1af91ab62f88cb08d432b64212868f1a7a1a842f288848d4310fc86d87d922b217b47d7840e8d2717c4818468f83b6177c34744098fb21022348c6cf05d51a3e44287d923911a3620083f1165d1a2637280e88d0b0ffc1fa8a1c86ef0ddc58d83ff14391a0e1fa8c228ccf178c68d453f8a7e0f92332c5e51579197e07d80368cbb0e6c074445588aa2a820cac1950441196632c8b1a86db0eac1b642f785ee4f3a32dc65b07ce0fdc518465b97f20fbc50e465985162c4232bc7e1004919565da828b1849194e19b86728ca3178c60d464f81763102325c32525220c8a31cc36f06e618be08283aa8c5b0c9419180532521184e20f84291749091e1238dd487770eec69b40c3820a030a29bc28126e101ae035853689b701ac26d446780d6119a203c06b080d0e66035839884fb01ac13e460d80d61e9a0b8c06b02e117de03591808be701ac94645d380d6467a002c06b000917260358804804b01ac01245c780d61a0a2d0c06b2029164e03588fc8aff01ac5d0457980d632ba2a9c06b16e915060358d928a3b01ac62b451580d62fca288c06b18dd143e035855289eb01ac8d444e580d64862261c06b277513060359212893b01ac97c447780d64a5a074c06b01d100de035803688ab0fe4a64444988e628f21ecc42718550e7e1d6822883f707ec2e9438387ee3072183c6850e7e0c1a17dc45b05f50df62f3830788e60c1c38c871b268218da1bdc2c92b250dde1fb83f513fd0cf63e0849d10dd0c3e05d837285d71d7463886fc85cb10cc60342d987f2309216bc3f918350af669483f1190109d62e08d2a846b34a42e48d44846311ac246422987f2308a107c3f7184d0826288850e832b2ad4111404788f615a2018c06b01760dcc9a6839f26ee08840238539186e130c29184c1006206540f5403180620cf455a41b7953a53240a5819d981629341f78c8e81cb381c0d68f4a81c7067c0cd8e1880e30bfc1798ff280df1784107406d883e4722035c06d00d60ebc3ca406b80d6267c1f8895a80db01ac4cf83f9127501aea47874f01c6256c036867900d61cb44cd898d00de473c458875d0dfa0e2c1ca89030d3e08c44c9406f80e201bc36586d30cee264a071c95b01c6112403680e50d4a1a845d1819d0dda10ec03783ed12121b4ca188e44833b259c1f6890e80db038c224806d12b626341f383ed1276029c481406d80da1d3c4cd406da912256c4c9843b0cf601b20c9c2ed1c3905d63138b9480db01bc036851d2041048e31682ea8233189c33d86368213017427a40fd9f1e0f5479c40eb8526427a069c5f11655033e99b86c6811f335c2998ce4811316bc79a40518212071c48b8570808f0264ad540439d9a3dcc7ec92e31e3d003e035805104ea0c3c04382d901ae003c2a0804308d22daa021c3ad2501003e13a830f05b20eb4884830f00a2021c06e800f138219a4365827501b612e404492470566010c3a7873d0dd607142d780af06e20d04a3f860b03f60cac22385d3008d01a615e813907b1011e023806582663a3a023cac915a22f42021c30f187d003e13a8051061e0b6404389c10c9a02240c8810d01ba036c25c92470cde033c0db80430b2e0ddc2c8804700ca003c034861b1e8101a6104861b1cf9003e1e7800f01fa165c3058ea504124f0a032c64d01d601947a28fd51d423f94230808f00d2509431c40658c9a06441e780eb00ca15e40ce878b0ffa17dc28a94b5233901963268f791d0a3dc404785f3045650947b44047861e0144043810d008e12e47ee910920ca048c22a9082808f0c3c02192470972011c30d8e9e808f0c3c02183770972011c30d8f42808f023c028830f04ea0b648848087138219bc0db80cf01d612e403280d31fc23ef47e9850b0dee139402391fe81a7186c021c30f0112442425c819300860714833845b1fbd010e16b819302ea0144187924704ea0b640449109010e270433781b7019e06441e7810d01d612e4666869711d2010c74f8ed11d7e000411492cb0dee04645c589dd08022442021c2d7032605d4067830f00a2021c044827505b206441e780eb0972023c0218efb1fc204642858b8b008f08d41ee8fc680870b5c0c9817500ca0144187924704ea0b640448087138219bc0db80cf03220f3c075822900863c9478c850b09ca011c06990c6808708a4047811900862e2c285862e85af064c0ba830f00a2021c044827505b20f3c08684b9248e3b3c8578fdd038a3c8497180d3869a034a0c9c30f00a2021c4e0827505b219bc92384b9221204340db819305ae3b0422d8ea085af))) (q (ReplayFast.packedGroup 6 0x4cea3fbcbd70ba11fd62dd8a708fe34f3c2a98c3685ef0bdc9a647ef972e23ac5cd4505994e141465147ed9b46531c6ce47eb8bc63562366c6cd022d19861ce87ce86ff0dfc33047e58856107c55d47cf86de0dd486791e08f2f176456e45158f2e2a521bec5a306f9089e2168226882b145458a40a3882a5642048c09101451f362f08ae48603168c1804015816200523e5c03328e505b62ec816c86731ccc19c454197da13d20aac54102a91f262f18c928f8f096c12e89f28f8b017494a47c38d32191a2afc71b0e4e157c5604515886a14522f4c0b32871148e2f4851089ab0d2c1874167a7f6135407381670a451eee49187ba8f7f298407d40b7816e01823dec5ed21b91e363c68caa8f770eb40ee45e9894619da2efc0251ff9176e2ef85e90bb62b0a2efcca30bbe2b023dcc5e119491ede332850f07991ed625187628f67178c64b40fb8762199407d85108f5f3fec2f08a8f065e176467747a9897e4d723d3c5e511c51e76213913c8f2f04dc3ac4619884e18623cac41f084e305a3c9c1431c1a2dda3c8c4931da91e3e2f085e316b51e366d18bcd299633d22b0c5610ac917ee1b5937a8ac315842f385491ac10b3e2a685fb059d1e2e15293c48f13168c5fe47878bc2179457347858f0a2aac2f38aa88f0b17a42f58c2c8f0717842f28aea8eff109cadb477d888a0994128477b816a04523bcc971064d080e772820311723dfa3bbc3f116591dd63ba8cf08ee31c6c3938723221a1dc464c4775994a365ca658bc88ee332e466240ab8be202aa3a2c3f10e89108e2158429153510863b8842308422de23b8cb91085a2fda3b7c155054a14423b6c5e30bc232423b4c5e119e51d9e0f48d8f16ed1d966018763876629c20aac3cd02aa14423afc429083e2e423acc42708522dea3a9c5e50ea51d5e2f085e515811d5623994428ea7178c55f47458e8a32442f58ac08e8b17a42f38abe8e6f0fc464c473387f228a238fc2a718051c4e23f83b10cc91bd62d68047073201e2300c5cf0baa18042df40258dea00940788713054e1a32389ce890049077639a81dc8e23107c2148ba68e0b0dd491c8328804b1bd40788735075e009237ac0f10bfd19fe1cd808106510ef62bf8222846f19cc2348d6683eb17842f28aaa82df178c8dd838c81e30fe4078867f02de08da078c1f501e219e416a86730dea0ef441546b596ca1c144a0467f8cfe1ad2386c5e10bc6356a383c6790c8a190c1dc897711f217241da80ce8deb07d407886f5054e05bc3838ae90cfe0b62383c67905aa452c1dc870685330aa414c80368e0f002433c90ef11f20aa401b47058bda4c0237dcee9158907d633c80f103ea05bc9ee83f91b9d07d61d686f501e219e40fa46f59d1203c2378d39521d903361fc86f080d31574a7080cd00d11bce2f987168de3100c510444182fa11041f246e5a5620f92034c54b0a92312c2a5854900d22bba0b7c3ad02de545a29dc25b13e905be33c80f10dca00240b782c192d63774269416f81e20eb439a82c10cf21bcc29d954f02dd14eeab68101077a2d1a0b7c0f10dca14ec39a8019075a56243908191079e0fe460e86f102de307a378c3ad0de11bce39a80f10a761b9400c87350b66165c378c0f10cf22b6c39a83f90c8625dc3788b7d08d2341c98c46f18c864a1c32246e5875a3112371c1cf097207320f2c5f503c919b62d690288a7703c4004853b0b4311f424284d28a77554c07845398a7614e407442c181e2002433c88e91296017c37185a10e6a03c400c88e9129619b437282c1075a28b2372c05f001219e4371805f0cf2122c2d984690ce6003c45583e1039d19b637280f08c1b037407382668b431cd407888e91296017c00486790dca1684371866c8b4319e407888e91296017c00486e30302183439a80f10dca19e43df88e91296017c00c80092af602342458b0d2296036425183b5230e003c2c88bff075a119415981c9048612742d083708dcb23a44a5805f001211f426946e392d6134a336c48b0b76452c33680d88dbb10e499346db883e109c60846d5884e2e22368c5e10bc6355a35dc39d29cd0e7e235839881e303c41cf467d87f2313a078c0f10cfa0fe435ac3ad18491abe6d9936f1b29148e2e8852327f5166e3cb8b228b07036c357458180b2088a115cd8b115905be2f085f5110a226c8df942721b62094410822b071a166c2a494a51f4e16042c1816f224a2542359c41f181d03c61d680f08ccb056c33246a18ad615a423d8398839710ac0e540f181e23112347c401080627fa336c66d07c2164232bd3d50ad503c607884430c1b0b5400486790302016e2fb8c07076a01fc19292b100b60722078c0f108870eb4a8b40f187f2183422180f1075a10cc60e8c1f077217d42cf91cd116620fc0f28aa7001224c432883b70cad10de21584368caf053432b460d875a0b5433c83f90d1e307a078c2d5001219e472983e50ce214a40be80e90c1a020407842378e6a08da221c3f9073e1cd41d68442824b04940fe468f8a9217d42cf87210ce619c424986cb0b0220a4a554665828e00da273d3f524ad11d62f185e11aa911561fc8c4c887f0fe4558428da69a30dc14693ce881334542398d2287d317842f28ace85d326b468641dd87e203cc1fc83af17f106de212868e81e7009464780f30d42339a079c455004a) (q (ReplayFast.packedGroup 6 0x994104818481db0ebc1a1815b0a7a11141328665117e18242dc856706260b8437686c901da12c474983d70a86173637b819b0b991bde7dc8fd10dee3f221ebca65292233043a18cb686270ebc132869f0c9603b418983d70d5a3d440cd8fb087af14f4222826507ae150c3af889f0f8e18d4356907c913f3ee437c8fc88ebf3db40cd8fce87af11145328bda81db1ab404940e38b2a11b425186ed0d9101161e68127075e0ec433288bf03fa056c0e5844504ca0b8c3af80bd01c6002c44f91dd0c0656847d08ec71c9a40147b58fcd008a081407691f707ae1a4c4f8489f879a056c09387510b5629c40dd90b281c70f341d88665119e1d7c1e68127075e0ec433288bf03fa09948ee860300fa024c3be85b914ca1efc44f873b01c51eee1a187ba919f0ebc46788d188da033a467c763119b16ac3a848c78d4e0b8432548c18c7e4dc42398d76917f13449fd48bb9142144245cc387281200da45bc89f14c922ce48989b10b3226e2455c3430005229626892fe9147093c8a142df8e520b7a450c4c70d8d208e5b485d08a0b36644758dc6835714140d58d8c8af307a44118578913f02ac33d879a913b51fc2374899897e132c1fd4891941e278c50881b7142902168d18085009e0f32447cd411a8e43ac6a6488999d2325c6b794031781221e6408d25283e3362063c2e9018e28fa440cbe71102332239bc7371a9922066cc8ddb2806340243ec0711c2d04d66408135190919ae194866b06410a7614e84fc90ef1bc49ca850890d721ac17f82f31fe110966468abd18ea21bc212934a90df32342998c7e90c321842ca4203930a0bcc101486b9c3e0b9c71648618372163242ec3b3030d0fee1fd803309b11ac685c86b120a91dce3b9826c886b258c4b28f1a81f710d407d8b1490b710d407d4859a2ae122228dc53d2232146c27f80b10a89215e6a885331a3520de5258533147920d63b4809d08d61442418d019000520a633483208f7744643dd4825a2324edc3604823899603a21aaca49149627ac5228a47142617941aa47ff81ae0e9a3fcd60b2bb9181e10286068fef027426385108fcb1514070851f29de14423e4c48f08d6433436341dd83ba29322e9cc6b03e6174c36047c59496291c36987b28f7f1a2436084cd01d11eee9db86c88f7314f40f994ee8f6728e4518943f13d51e9e1738e308007000c361405d80ba123a2e1c99912f625bc48f88e70b8626223c4c78905da0bcc72047899c5e0c1480b4777815a1ab4a4840e5a76e11ba071c0e301c90b3e21282ce8d631ac4861429d8b9211ac14e848e8ee30c1417f82f31fdd1d4e3a98ad68ed3017402f83cc8ebf468c042815b079909ae367826a81f711ec07d425994962b5c6998ce504b217d4212914c8eaf322433d8c868ea7339464681b71a751cde6938c8d19ca500c5dc46cd9a621664692466d9a624d9c69245dfa916159c3ff45bda9160ab42d1c7c50799079668781e51599157e4228861289e2edc4db44978fee11ac2ea435f876a0e1c269430fab220c3a1aecdb3043633fa07ac0f507e2322a181c4510df90ac6430817685472b0463b8ca303b60d4a07ac3f118161cd407a82a306060d743ab8769178e052c601940100320ac4288847d052213146bf80b12216173a1aec8230cda12042f28da9092d0c0e1f88c0b0e6a17fc1ae8303117d0d762ff82a307e2302c012835d0eae1ee460182811396178420085a286bb17fc15180f507e2302c0a98a610f7e1e9c07d430386064322151c0f507e2302c39a85ff03ba208c45f8c0b0bfe07741f8855f0bbd03d61f880f505461db43a984150bc64702151c3f10e6a0d7445f82a286031cd445f42a3804a0fc407a82a30bfe0c04983872308020d7c59887bb0e6d0d7e1f88025260e10041d7872311061f042de86cd0eee2c3c542832f27c20294228835e8d9b0fc43dd8c888b470fc42d145bd87e2302c38f8b2e860303d41ae82a30bfe522c238840107e2009498383010b472ccc3dd910c854703d41f88c0b0546157e3f287f90ebd0a8e1ae80f507e2009439a85150abe2a948e0800d05461ccc43b888f28a1157e213878886bb03d460585ff26661a32151c735154a0a8c00682b70d9a1cca07ac3f11816009407a876d0ea6453c0a687c90e4a15ac2b7859708e231a43d940f58bfe0fc41ae87e50f42223c41280f507e2009439a85bd0b461eeca288cc481eb17fc01283f1104a10041ae87e50e6a515c14083cd025e22fc44d882107e20094983855f0ee203d43dd8b32904b0fc40128c0b0bfe0d743f287a1111e1cd40a988250b7a1eec6628ab928a12096a2b828123211f961d787e486bb17fc1f88c0b004a052c41288830f82100460183af0502515c63c8b370aea2e749f0845106b9209660583f10bfe107c3af950908020ebc3bb475f826e1d7a2d1c5a31949208e0a993388fd717843f5481f8c6e1c742b147cd8a921f3240bc70f1afd20561569313286a56ec28847fb88e21fea057c261015d204e2d6856890231cd400c42a3954a0034151839d295e1a8c6cd40238136025c0118370901f10ac2d3431986320dd2260d437098250cc074480980321d42198d40906611efe21a81530f7d201e2f08b80900b491c95783749007168c2cf8c3c9003178460747ffa86a522c79884870a211ff623585ce8ff70a0417b47f98296) (ReplayFast.packedGroup 6 0x6145ee8763037611b497f81b3002203140f0407d888a099403e92c5030e31ac027c543130d007e02780f5003e002e3a785a901c6002c05e40e3888a09945ea8e4b035a3f2a00fc01f028d02f60138132803f007c8ee925307961d8c06d80ec80df032402285b50b76031c05380e3079a0a941d98511017a021491c831d272a043406c806f053a1402037c1cb15b621a445683550ff2473c03740bd854a14441d98297018e16ec05382090a2622e409a80bd01b6061c0a3413584ca078409a81d883c31114132800b11223a3c4f689f713d2500c4f34135818e16ec2da844503c2061c0a1825906aa150c09a42598d3e0362104c5bb014e031c2da8489093e051a071c0c901c6013e027929481c703242dd80c7008a038c0a3c44504ca150c1f4819f0f66292c3678a4881db09e433588ce81c7007c92983cb01b609e4194869f119d03261d780ed0ad6051c06480ed0e9e01141328209114e038c287804706260962071c8a701c50c4e6c1818700f908260ad80c901da1d3c022844504121444042810b01b60c4c0a381870ec6537c23693fa84b303d4a89819a8413056c0a3844501ea0994288874f008e544c0cd8bd500fa4a9c4c3419b81ea002c099ca1914764f8453f40ed8266032415380ec826703241e6856712aa03b2071c70f0e2a0ca2064c3af01920a9c071831d02661cf4079413381c6021406d92cd01920a942888033030e01149ca800f063a442491c82a7088a09941e5867101e616ac2c18823080604cc3af88b70a31038e06480e3079615aa071c0c9054e0a941788511006623340c540c9888a011413283cd0766056c1d887b7019206c40cd80e3010a043408580db01ba4e540c392cd0ad2154c23d8469092e48d453885430a45038e071807c83631c4c2b4419b81e64c841aa40e3a3ba494c10580db0946233a064c045068e0ec41d987b7079a056c22280f50ace038c0429239021a042c06d9395030e066c99486470f861a941498bd52126410c75480c8833748e41a380db259a11141329395021604342cb83b1033612a412c85831046150c37b825b0411066e2228265272a037406d82e10c961a9c2d58583095a208c23784b10336148c44895a11d5241020cdc44504ca002c6d8897507ae06c40cd86d30c423edc1a78fb28a47173453285199ed6066c7e644a98a460c5c06c40e3879a159c32480e2893f0f4c2c483fb08dd038e1e680e305e3165c222826501e6150c2d5819f148228c417889ea87c71a7c3a840e3a3ba16ac079404584ca011414f8575075e057c09580e3252a168c2de802100aa0dcc1ba839b07c6127c03e80f307d24c843e2449fa3ba494c10580e709524c8407943e384ca0f8c21285d30a01109629e84450a86067c51e8a3f106e29142399078833f067c0d6819b1bfd067e79f819f1c250f8e1c5925318d6140456d83e3219e0c9433c87c515b60fbc21243e395b616d42c4858717ca16ec222869f0cde51fc36585d70a861ecc09ac135041309941f1413587de04d463a412b853e198434e878081c701141d7857502b6144423c829f02be11141d9826501c604ac0c58603041201f4990800b0f9e1d0c3dc861482bf021491c810b06e904ae105846d093e128c13640e3808a0ecc1d7857502b6144423c81fd053e1d442d5873b0316180c325877d0e0a0ec41cd87bf05c1031e3a785ba808b011415280c7075e144409488ba818f06743a780e3008a0a9409588bf018e2f7428880c504ca00cc0af83af0a32227c4528402818f011415280e3025622fc063412b808a0a9c15280c501c60a5c3e485b50256031e063851080df01bc5c940c7854a0a9c14b82650066057c1d780c7063a003c8a588aa818f14f40ec80c7106e284c5228a3d0eaa27aa095c5b504ca2f9409585870b120ebc1e58511030e228c23784d10a863a3c1f1cad107c63f3245fc12b075e14440c588d10ec5227e0ec91090309038e071874f0339177615380f281c70114152851101c60ebc2ee41dd8066062c2dc807d03b9177615282970bba0c7400788ab0ce6180688c80ce8bbb11e4019818b04ca0f2c53081d9018a100a23cc0331149082622282090b7201f4005874281c7011414b82a5075e038a13cc0db0751038e288803304ca0f2c53080c504f211e420181d9010a036c06e83430c12038a23cc4d10c01100e005844504ca07f474789ea84f3144453080c50066061c5f292a701b60ea413c81bb0b1215b213cc44504ca07e40998e8f13f2100c1f78ac6826704cc23c4045875e01142d1864901da01141e69295009e0ebc22282650bba47742da8bdd00fa002c3a182790a7a20dc84647438c06568484a45dd808a168c1e69295009e0ebc0e583b1024e177406d80dd06864b340c3874304f22b6c1d786c30ba21b2c2f6854321491d0ea6f86090d8616ec2ca86ed25f61a7c19245dd8c9209942ee827915b6227c3a180f3117e1f123a1c74300f901be437806f1901233e1d49492917f1a7c1d48328913f2f9495385d08bbb17740c394df0e8716ec1d4942a8bbb039c1a183a90d860ca42ee8320808b0f3402287130c91011602283af01db1d3c0794045879a049c1d783b10cca22fc0ad8445008a036c06e8343030e182445d80c501c603b4ad0889100163b1c8208357200903b61d78343088a0994076807d1d260c4c99080028627))))) (q (q (q (ReplayFast.packedGroup 6 0x3b62a184e1092245a469440bd8f160a7c40a80eb07620d2a027c0ed0d8100fe0058079053e15d41a6844503220f0417180f30e9e013c05e86e701f21cf42a187f9200e00fc72781c1063e056a07cc07901e602f4083800a817b013c005878b00f205fc362851108be15d41d8829f01e604d40929191028e1d3c09784450322193434f932109d2044cac881c3038a06e4056836f06e60c9412883790a061284337846f0de211c42a1866d09c202f4356959d1c9a421c84780f91ca1013e005878b00f205fc36285110aea0ec414f80f3026a04948c881470bd21d3c22287f711421f94a77819f033609b48678471240e039c306852b10c24a24027844509c21ddc3a980bd2afe32220cfd3210f7e070c0dc80ad04a105fe0058079053e0ec43c5817f03170d2c075417f80161e2c03c829f01d615d48c880f30d8a14440c590cf0e9e11142448543020e1cf40cd86c109a211b4266817f25b60c7c1ba417f85c60c841cd84e502fe180c3569005210e41f484e9365203d05fe0bf849883371afc95f86ec820f0ec42ba829f038a041a0c5c69f264213a40e28489064a227488c90e10d81056e7e8845b20bd04ce414832881d753541b7407b8d4e001c075403f807e01ec3b087a5051e4f1c1389023219e410a076c26d01ce14ac96685d68193515c44740c5a8ae447c6718d2481271d1428b407981da1d3c005878b00f203b406281470126029c0e580c9264204cc04980ed00161e2c03c80c5028e032499086e7014e072c22287a11106211c3ae85430ff2056c140888f275a4d6c23884b10021056e1e68173200e04fc1d888b9068e1cf43a990430cf20d9a0a3cca1070e50242884133932e34fc9f18d408193024c005807901da031406486e70b5e11140998297054a04d430185430d5a1fe484e413381da024c0e5888521b61d043f187a1103a002c03c80c5019216bc2cb83cd025e04fc0a783b1117204cc9fb88eb1b9104ce3c682a3293e1fb2064c0a70d3e45940648297054a144409a81130022481c43b866e822744b43d440c9879a053c0e2832923a60ea406e811326ba06ec28040c581da029c049807915b6072c22280c50502558c064874f264214f43738543026622043a087e30eea222429987f9212504ce373848915b6220c43287f9111e3b2484089b728ae138c0f6867b1a290326076874f01da002c2d785970126031414080a700f22b6c0e58543019204cc440888521b656b41ae41338dce072c56d85430a7a1224222889b11061fe4447883f10ca424c84086290a420792064c1cb00f203b4053809315b603243a087e31a82321c66f94cb17650326076869f039601e4053809315b603141408543001616bc1528489088a221486d80c900121444019813325fe3c04265935c826714f430186ad211e456443740c98a7a41fc848945719c60ba2062c0ed0126111400583cd029e03141a3874f01924c842a1812b8dce1fe40b9900720860d5c76440c981da0ec41e6800b038a0324083c73b01c70b8419240c9879a002c0e280ed0b5e165c3a78093025e029c03c81cb088a1a7c1948279259a208c1d493950a8602f43018adb0f421d0440e87e3019219b4356942081931e340f685608127002c049812b079a053c07140938016024c06440bd817a34b42cc8d20812700d407680930e9e4c8445540938016024c064c147054a508c288409381da002c2d78543014e01e42448adb006a1d3c29e80c9020e1eec04984d108dd024e1408597012602f63568c8705de2b4a049c1cb01261c6405e4107888a1a7c23c86030ea61ab4300909b211e19cc37c830d20b903262a1802101da029c03c874f0066002c2d7859703960f3409781c5026603240838adb0f42221440e90db0d5e56b42824107814e122456d81cb27f2056a064c603088a029c2448adb0396220c3ae815b019222dc0c590048193032444290db0f42211c083418b8c0618d445b907c820f18dc0f695ad0356041c68a415b8c06029c01080c5006a111434f832907160d0c36186cb0ea61ab437f86fd200a3b1c0d4907c828f0f3409f814f0762508c01b40ed8bba03b209ac8b9070e00ac288412b854a0a5c3fb8cbe81db0ec400583cd029e04fc03c812b01e603b46478d2919ce2eeca018d4e82674bfc04e84d10a2104ae07a80f301db19242a980ce81c71fdc067407983961114005815323220a5c1d980e32a722f5407687b714c204acab19513025a01e448a86031f423c54763820715ea4c9c57e412b94c211e497f84cb2a8103b60c684a481c7002c0a99191052e03d465f88350add02f605e91bf0126189c05540c98e3a189c43493f7115a06aa05ec87121d6108a049d41910d222dc45691bf22b21cac3948cb280fb09e43bc406f8bc227b2022c6272831007e11f885c8017002c06b83af0bf20214a0488e501c2037c1328609003e067c049843927e1007e46488cb117a06dc46a400b801615d400f929500aa01141d783b1053e07aa00fc00b053e0ebc0af812b076215d4022826502b6199400f81b1008e01bc99087cf299a07aa037c3b1118e1ed40ee401f80160a7c1d7815f02560ecc2ef87510b56062c178400b875e032402280f504ca1114037801f079a0ecc0058085063a036c39e81870b52009c44f819a801703d400582a50a220ecc153844504ca03cc39e831b00fa) (q (ReplayFast.packedGroup 6 0x1784ace40b18b6a2f7484c403d888a11aca7781070ae611a4171908b211202c418d831d0796417c7278f17007a03dc0c740b188d21cec3b240a780162c542a1803f006a007ca778079025201042228107014e02c4027c711110203242f0804e819333c46cb9379179102c600f803f29de01042a1844501621fe484040b1888a150c00f803f29de002c01a80790082041c0538b150cf204a43fc861300fa02c414083cb0192156c78b40b1888a002c03c83cd180604ac0589239119d01f603e8d2681b33eac16140938bc2348203ec887175901e614f84d48083007c1f180d9007e248c00580f30266031c234851b09ed00fe03e804108d201e4a53800b162a031c01a801f0126150c071853d088a0d243ee87f90c2600fc3a090930baa1f8c0ea840f011d024e020800b018e007c360407d808211a403c94a70016007c07984a1094611a458a8021005e4c8433885b52a12052c601857f2afa003c9c481c880f3002c020801f018e01e4360807d2a1215d42a18445053e057c29e803503d608643fc90931c9e3f440d6883680fb002c00f8041018e11a458a80790d8219e424980350692150c03e870d0da21fac315948121e656b203ec00b003e041c0538b150cf2150c03e82810c260314027407d962a0f34222803f0256085c2ea40798d3e044a020c4450016010407a801f024a01e420a80a70e3e2f5414980fa80f3002c00f8079012601f40928021006612240ac93030aea25843a8915b2a7603b4111804d0bf61de2092c1330ea1024e020801f0016024c08380a700fa1cec42c407d80f211ba01fc4450d7a14f43fc807d0c26424c8409043007e013c67184df19ba2eaa083c0f5088a2f543538293082a1c7c07dc5bb0b524262049c69f024a1a64244867706224c0a03cc01f00f204cc053800b08d62c540208035012603ec071c29f2a12057c07140fb896201f2049c01f00f204cc053800b08d62c54020844501260a7c2ba950902be03ec5ee85b50a861fe484c40fb88d60fec44c81e90ece494c2038321062a08642124093803e01e409980a7001611ac58a84b1008201f62a184450fba184c3fc803f009e4d6c671908080f311ac020801f01ea2f54222853d024a0a4c42b90928083007c3608041020e5694020801f020e04cc005846b162a134435e807900fa0a7ca84815e80fb03ec35e8033009a184c049812f032901e607d8b15004200cc01a80e3053e184c03e809303fe04bcabe4041803e041c099846b01f6134422f8035001619e409a8041063a300c0af88aa808314f40058b150d7a111417185430082051c140829f0c2601e20a3c3cd1806082c5ee4041a11a392c842907b008206842b986030d5a425209ac73b020d024e01f889b1042024a099c69f0cdd041e2358106824b044ca5380f282271a64079401f8016007c050c76f014229f200fc00b003e02163a78084803f007c005852902261bac063852904da11a458a80c709464c842da9509019d044e00f8469020f03cc07dc2a70c91031e04e846d0edd007e005801f018e03ec3a787030e1213f404b876f1b3e03ca07ec88309223ba4424855681f7031c00f800b0ea2029c07e86e70d3e03ec0898769091e002c00f80c70ea203f4373869f02261da4531932101f61934222803308be4d7433986f10a0614ac3f881070b9e04940c88c0309d2003c2a186ad211e3934843909b20ba03fc72841258f2616d2089c6e709ee147c9ae40fd814e03f43b4885b091e00d40198cbf053e1fc40f9934c81fb05ec6568d390edd031e00f80c70e9e002c00f8085018f002c04e876f098e131437387510d3e044a00fc0c70e9e031c053801f001603f43c5814b2a76122423794010a21041e0679395075103f606380a7003e002c07e876909124ad40ac915b0aea55f4076822327ce033c9ca40fd94fa11bc3b740f981ba1bb2076cbbf156a4b442e740c78016031c0ce40d5809a071c1114085803203ca00fc52501aa1d3c042800b003e03543a78c030296542404e876f004214942d780ed2afa4e1c376803326ba19cc268800f156a0722076c0d50e9e149434f86ec81ab002c00f80c78e3e03ca00fc00b013a1dbc2358b15018e1d8c5ee801e818f165c00fc01f001602743b7803501aa269c29286ed003e002c04e876f006a03544d3829f02be031c2ba812f08d6522c58a852509621b2c34f935d0ce60dcc26882bf043210940b480ed0e361cb4437882f190903b62a18749115e03b43ea83db146103b645688af10361f541ed8c81128e3212063c01f001602743b7846b291603ca00fc01f0a4a06743a78085a6421bb200fc00b013a1dbc2358b15003e021429285b70c16180c3a784d102850216005809d0ede11ac58a80330a4a1fd406386ed015202743b785250d3e4d7426888d9238644a41e58279010a04ca00fc00b013a1dbc2358b150b6a002c04e876f004200cc2ca8be5003e061c06d85c4817b0fc42ed4079807e013c88e807881271244475846f09a20eea005c3af001501e631f88c12a8e11cc68a404f9a7e350c2098c86807f348c69384131901002e005878b00f20a7c2ba9191025e00fc4bb827b001a50d4a4580a7102a19e4075851108e211ac23490cf017a1b04136804f0d96039c295812510c24a240498543088a03b415e80f901fa50b47aa850d04e903e664791471905) (ReplayFast.packedGroup 6 0x3d41d682f480ab01540f542f5ab1206b416b85e301ea0eb417a43018e6a553c7fe42f581ea03c417a82571ff90bd617a80f508020fe4078823f06b64c7424985ed163646f443484330872214460383b5057e0b541c28c1285eb110c07a41ad875a03d639a80f5035a002c40741adab1203d620082f5035a0bd458183af0e6a357c2d380f50bd6039c44286cb0fb20fc459686c306562f7a17ac3f9001637c2178c07f02c90bbe017857885c3178c3cb413d806604f216ec41f08950b4ea0083bc8387070c92b4051a24e0142161c31106290af639582f4804b009461c42b788e215ba012c37d188d003602b802500060034622400380ae000c012810b18890796390937f260d042e4a5869903ca0b54192810b0751009639a8024854f154c2e742a5a60e0a8e1fc9580804b009400c88668307006c2bf8182842f330c1d4420d816a3aca0fdc1490b01009602b9517042e000c02b802503f60834132c29f0822095c132429f87f2503a12bc3f928bd062e200825680ab01540c5429da8460824324429783aa0e8213ac5690ade0e642dc41fb8b5a07ea138c411260d09b612c9306842f015c10b8025041a104411f4265849a4c1a12cc3b50821093639287230cf908fe7fe82198e6a312210bc3f90f0908361da80028413121c103c47f09a507fe50d8d650a5907ee98e835b168e11fc2b441ef83a6249c0e441e58d32409a0e7c037094616520cbc5ad0302537a093c56b0cae032c09e815c81ab071406a40538302073c08080531ad1039e3909414803f311c59e8c3c8007015c01287350006007c1f880e7003203d458191c1056e1924006847103de049a073c01f0006015c0cb87351606003419c872323820adc67985e701ea10743698543138e505200fc0f50006015c01287350c9211c4073801f03de2c0c8e086e103c907be5fc90c907fa453c518401f81ce0c0400f41e5856e43bc093c12728a20ce200fc02500ae039c3b68721003e10847fe401f804a015c39a80030032039c3b6864908e2079439c888d1116206c86d8ffd003e0f1421687ee83cb30240f78f9e81cf1924238800300ae009439a872707e60fac07381e5160647043708739024e0ada0f2ca4f28bd039e1f587270c9211c40018057004a1cd400c80e70e722234449880b0eba07920f7c12717f5007e32481ef003e04242a084331f0a4c6a0cbc8110005049e449875d111a202c0cb40e780ae12f205ec5bf1045000e02b8735154a000c05e86490902049a05ec0f521de1b843248003090202f42388057040e1324a54806704da14ac07381fa8007000c0ff812780ae1cd45f4411b87f2200a001c0570e6a2a9407a864908fe02f4a7981ff0b2e015c37090ef00061dcc2b581270235000e2cb8003067e4484093856a8237046c1df92ff0af6133c37641ff8e6a015c5528057004a1b8487781fe8237537402c811a817b191402b8735017a1a6455240bd8c8a02f4351868c817b015c54a80f50c92508c39a82170e42083423e8485041213d42a18733056e02f43699414841b1cd4390820d042f03d4324942308fe121c27a88ab04fe000a106c057152a00943a28733056e1b4ca0a845110f1082e1c98b1284131324a54826d01f2147c28442078e6a1ccc15b8cf30616535cad941ff8e6a3e7c44590db11261d7439982b703d31b4c18193be83cb03d439a82b72382065e43d81170962065a0f0d3ef0c71065e36586c080af0eb4005868c809b065c0ca80570099077639282d283af025c06b81d68397026c04b80d706d9070e0059262829f16b42b6413f827e053c01b41c187da323a0aacd9f02a9065e0cb957c8377178c2f08bbc836f015c2fd41b185d6220a0d6c3f11661067e0cf8ae10a9a2b8a0d5c54b109906a600583b105b906862a8913a833f152c2a48aee833b11cca42419b8bb22a320c7c88521b60d620c3c4c50baa173c5e9821724e213f20bfc8ad2b5905ee57f92b1043d05a62598c9e82bf086c6e0415b9136220c41088490c7a1c7431385631b4105667488eeb0001052e31e93ad0c4e378a0a3c739111a21144e593711a8d04d639c888d103621144e593711b7635d40398d9c82671c0ca77412b886645a2094caff22ba1742092c6c3013635f401b400b875a002a089c6270cc5041e295826c8023131400840fb8da62d9a07bc52f0abd03ce56d886881db1b2ca7740e391be5032064cb650dae36fc45640c7a8b6132413640b1885245ba050c5e71971021620f8d0880fb00d465f407b947e11245224079a89e52ec53c404f849a1742026c1950182036c0ff400b875e002a00fc1ef09a21752005c00b003e0282020c6d10dae1faa00fc00b010a007a01fc04d041900f6ace8de2803f00d400f800b007e53bc0208079025200f46cf807b10b6150c3fc8445213e013c222807d0e6e19ec6a38ce116762ed203dc01f007e002c01e80410a8611146cf803529de01e458a812900f6013a053c45b0dfd01eea7787f9088a367ca7780f500f62c5401a8079213e029c39e85af0162031c81684f68163420431a8129208653bc23784b1098a184c44787af26b5029e39b867b0eae0fbc523403d807e002c01a801f29de01e40948041088a150c053885b08fa013c00f803f29de002c01a8079014e11f4020885b08e2150c33c8129088a1fe401e80b118060a04447861300fa))) (q (ReplayFast.packedGroup 6 0x4ac6034175800a07bc36592b1180e0afc07882d90e4205d47cf41f18936134a0f7d4ef09a5073e00293e50431009600293e501e2003414082190e421ce44468845067d00160788631049a0014016809b003600ac04b81cf1732008c08d80250e721fc4a1e889306aa14bc1c59348839f073c00286310045073e002824d01e2095c39c888d108a45940924005800a3112092c00d0502073a002c24d00ba03c4002811b024a07bc1ce81f1269a0a0410689cb126908361ce80bb02361cd42bb817b0b662e0a0f8c005023603c47cf82c9111907be0928005023609340788739111a224c3ae802501760d541a781ef267a11c49e782f70a5e0a043808457228107be449875d111a21141fc82fa804b0fe40124125800a0eca030c34904d90016030827100c2219c1ce80af029a0174002937704be14e4379400580c2219c3bd80af029a18c4002856f18c6499495a8124800b18c400283b503290016078824d04ae1ce444590db112621541ce805d0c620c8c1ba82bf05a215bc95a80050d821b2c08980ab0e8d065614a856f256a17240ca83690d8d018602e80f104ae219c1ce8f9f111a211403089351dce513c140847106da0ca20d9c86907f232ea030c0f106b2219c1ce805d00c24cac2649325062606cc0f8858324e21bca030c0f106b2219c1ce805d03de018419182d106f907be30180f104ae3e7c44590db111a21141ac8867073a093402e8281052a0d9c1cc856f08e218ec31380ab20ea11443a5406180fe01820e7c29f06ad04ce1fc8c3480bb0eb402e40ed81b605f4108405d80ba3112066c02d00360ae202ec00b0e6a55641da886700ba03341ce831106de0dd40058631004655dc05c813309a5017639a805d019a219c318800b00460e740e7821903de0dd41b780b901d907be1db83b9076a0a840f7870f0fe103b60788c070866134c05180ed22d107be0058311063a301c1dc81ee839f033402e800b0e6a556440993e508f6120c34e916509a5033600580f10e6a0eec066800b077603c40e7869d041a0b5c0a3c00b04321c841bd82a5028e0f0c60e414780160ef435d8146841b002c10c80f105020ed41de41cf80ba06041dd863109120a3439a86a705aa0ed460383b9076e09ac18d831f041a111c8ae80df039d09ae31887350d4e0b5402e8181076e0ee460383b519860efc190826b00fe134c0e784a308ee19da1dfc3b500160eec10c80f105020ef63ee89c722650eee146805d00161cd48a79558851b01740058735001a0a54188831d2a2e0ed460383b9051a07bea8f92b103dd0a360c085ad03a2063426d405d80161cd402e9558826b061c01b405d826a017439a863105190ec67738934851b00c43a8839d0e1e0a321cdc31f063a4d321c2c44102fa05ec1f24031829a2e649bb8a6104be1d443bd80310622119c27a8b168593046c16b82c92abd04d639a813506771a743a8430785aa01fc1da8301173205342b581bf038e0f948a884d322ba35e43fe8094860305340be824707c902be0a680ae826b002c18380f1070a046c126833b05ae0c041bd8d25026a0f0c22691690dae30921c2c735060e002c08d86310d4e0934078833b05ae0dec1cd83010d760e121cdc307001609340788281076a0e6a19dc73f06750e6e08d82d707620dec1c2c4270d650c1e02e86310e6a1a9c3bd814d02f209c60058257049a03c449a8c69046311c46bc41798e061b04118856e82cb508c34494b080bb002c39a955904e20b541dc869d001605e407887350c6216cc183916502ca0e6c18f82410cba099c0f7849b00ba24949338500848311040be83e5256207420b2c1790016046c13887350b6603c434e8307070a0b541dc832100fe059412082d50642020413383b5088e06121c2c69d22ca0ee407883b507090c1e08d835d05ae562c183844e8767046c1a483b284e30ed413843b3849a03c4136427180160934078817902360d24138424182fa073412083e48763046c899417982f21a744334387870e0edc1cc865e870b002c208828108ce0e1c1fc8cbb22650de625b856886bb0034140829f04ae44ca0bcc35d0c621cd4353800b049a03c412b83f90e722234416837902f20c4418b82d1070a09646138c69260e11c465d881704e90de61da83a082f30e740bc832100fe0de21b6c569038a15ba0bcc00b01e20a0418e89cb184e0d9c1b68178874350244a488e1126e3d4c4a6438586fa018605c8151090601821bec3b9006e039623d94ef098e03921bcc3b70d42071453083b9006d0db6381930a82f30a54233839902f21b940e44367914211ec263836909fd0d7600580f106b3095c14f800d0502093439c888d108a0d5e89993710efd0d561fc8c530f9a311a1a7c24d02361ce44468893108a1d741fc85e105f50cee08d82a481cf1b4c07342fb988e310c9b887fb2975009612680f102361ce444a883f11261d74012837b185e30d42a4862710fe2232012c025185a0bec19d40e7a97e1144073434987f207d219fd3710efe1e1c89940cd819a0df44b4426b813612ba083c1070d8103de367935f04d603dc456433b804a13ac616433983b60cea18ac28b21c50c4e2648066833717940cd41258be60492186c5f515dd0c2e9b8843d10850c0e932915e85eb17d46c441ad8856109c558400d835a003207ac6cb193d00361fc800d1846) (q (ReplayFast.packedGroup 6 0x4994ace83b51156309ca42822717d5051e1da80e28193220c42493710fa231b2052c031000a544c0058751019203a49f280a4820b04146a540e982a2002c31882d5015e1a744158673006a0ed488c82bb27f603a2064c751000a00c400580c9014a046e1db85ad029e04f402940a5aa262a5444290db11061f0469a8c2b1a362b645dd91cd014a0a2c2288362820b220c4249371056e2eea074c9150c06002c54a888521b60b541dc819105c60f3c192832301020e2c33886730a520ed407481fd05a202140be828b062a3d447f9924b1f19032616a869d001618c427383230e1619c2060c27d290a2fba05bc9ab201502be2d68170810b315410d8c18806302dc042953b004705349bb825f017629840188751073a1deca1e802309ea0b4c1a585392881021605b80c1052a0a8488d8597029a15bc31892b50b9254ec2388281015e453c00281050ea20e74064811b0b9e1b6448a808500ce052c4258849107e11644414085922a1b64318856f08e20a040ca814b1086212486d8883179e021208dccb504221daa064c56f08e20014318867902f2052c421884b21b620fc06486d9122a116488f40c98c624ad415383b50bda352c064815e820b54ec08240c1aa7602dc0a6914f000a18c40608603122a04143a8839d06de046c194911b038e08740a3839d14dd051e57f8bda82370e741b7877b029a453c0bc811b09e61c3c2b7870303fe130208dc14d0ad655dc1808321088e0a8a082c33b039d030605b80af029a18c42b5856f18c64ad493283b50182041409482e10ea20e743bd836f054e154cabb806b0d8104162b792650d4e0e743bd836f02f20d2a060d5270ea102de05b800b04a102de0a680b7000a002c318828d04e2046c0028147029a453c005911b0ade54ec8ec86d9122a165c33c942704a6035411181fb018204141944147829a18c42b792b524ca051c0c18496828f00140a341838baa133c0c18552828f05342b585b1229e0ed4005863103aa0b5c13985cb0c4e352c0a3826a85c30a8c19242738bc609cc2318cea85af30ec60c85e305b90b465ec8be31752176436e40b794c2134c0a6807f090602da164c6030c622454353900f056f0a2c615411b829a046c152ca610ade120c269415f82be3422151c1bf07c909f6580948518d9046e002827d02360a360a6856b0b622eea13ec00b0c6209c60a683030add046e002811b04e108fe22991cc82371d3c00591d9029a453c2b78471076a046ca428b01028e31b208dc23f023622b4139c5e31ac6086c6754271801605342b5856f0b6211c48ec8667160231cc1c98857269508fe2f18c3a800b001411f83ad031508fe002800b1239089e1458b010fbe1f42006c5e505c10016002823f0019046e4228227118a25fa006d517000b0eb408d8631000a003410c800501e209cc7cf400d801a0edc37a400d8b5a453c0c0800d01a2070a092c6cb0679046e1d68c45024a09c407880050236093439c8273911a0fe457b8c1d0bc22062138c7350b66046c171800501e20b54433869d206623747cf8515111a21a4078811b1f3e223442287350b6600141e78349026e0d1c82a827322ea1eb43d283f9184e20041978ee7289e012c1474133876e1a82092c133024a0ee40f28257000a2a5407883f919764c1c392947a84630edc1cc41e5876a0e1a099c125000a03c4433813304ae2c843928739111a21140a6840103ca08c415b863e84631c94118879d0e6a31a4983832d0bb21b7ca54859a82670494433800501e204cc0f2c3f904ae09341188739111a1f6c4228c692976309c36a93070bb23164996932b00c636d46094133829a298434e882a824b0eb4092813301e2001408d81e482670a8c092c3ad000a0494078825704e2093413e828126fe04cc14f913282670534099427d84e2093412b800501e200340a6937f02671ce415b813284e3001431884e7000a00346228147829a1a7416a832501aa15aa099c88d108a52ec8ea85e30265049600280f10c6204940a38271188a09ae16a83b9060209ac1908d7904fa44140fd427da4ca454c0a6848d066e0ed49cd8677054e0ea4295810505a509c600282518c62139a0a3ca9506b9049639a80050c6203c412686a704ae1ce44468845024a051c1408c45029a0944135c0d52235094619483a9220a518a0a3c739111a21140a3423f80161a3a108c52b0e2d00161d68004841b12fc1b884fd0696147ca7741f18302250c8ca410da48e4a0c086850080bb0b542fb402385a20a541914005aa2e3114002805d0c620b54433839d06460a840f880230bed07c602e800505aa219c1ce83230502237407882571f3e223442283b083df0b549498670839f0b541dc8b99029a05d4183832482eb194c233414795d2551c16c4025808e134a002cc45004a18c44338023000a04ae1da839d269a0a54a1e877b06960ee40f787090fe100160028025229e219c078812a825b09f4177859282571c8410c8739111a211416b82d90a6e051a012cc45000a03c4012802d003600ac01783b5082251c41ad8349047d00961da80f100ba001401281cf10ce0e740c0812b0cfe0ca4191836f00fe55dc0f786cb0be605d41ee835f025a1ef412841758486071cab6412b882203c400293e506920a04a2b8935000a06049f2802501e2073c15081f103de1b2c0ba81c9001e) (ReplayFast.packedGroup 6 0x109c62140438016109c614403d80160102014c0390c620034014800b00861f7401e85af014a016488f88830f4255fc424881d0c6e1c746918563078e309202cd4851a9100f6318804900b2447c052859700790166005863111061e84abf8849103a016405285971a464d8461240598f42207444188492afe18dc38e80591a46158c1e38c5c80b318dc38e855d1a450126005863111061e84424881d1a9252ec052859700ed010e318848909d24c8434f85970fba010c14083b5110a03f486d8cd904363472021c2d5069a0f3c33f82e1064a01fc0e281c7037e19c41da8477088e04a412380bf0d5a010a01cc00b007201061da89c6807318c40068005046a122429e88571aba010404280390b2e03f469440418d4e001c8534039800a18c40068235091214f442b8d5d110a1f64014834d03220b8c1e7864d05aa021481285970b6609bc2b98181180e0ed41658f7108661eb43d887a522461f5c024822f080a124479d8cf68053001400680390c62002c042802900820afc03980a500b208d40f684090e7a0c5c188937f0702220c0b9875d01f5016631880a500164dfc02c40a58cf21cf4003405980160162039c70d0da201cc42740418c62021401483b70302002c60383b50b1e10cc66183a90eb20d0c0808b4708ee093c293849326a6008436481c3064619e491a81d50082031444180a50c6621540f6948108110296ace948505ba3412020c6d100e601041854029801600a40f684090cf61f749bf88830eba56141c98baf175a08945d540298c62002c9bf80a50e7a357401440a5801619e402c40858a7a12240b8932100d708d4aa78857214500e6006806b007101ceac0828b037501ae16a8005001601ac2d78d5d23b20412035c2d5001601cc03581ed0812189c33d87dd26fe220ca0c875d050256141c5832901aa1144042406b8b2e4dfc03587dd007a220c3d08849103a195433d80779a4e4d84614407385aa165c005867900d6102431387dd26fe50643d08885103a436c039828b003e067460d4073975e2eb40398baa80d74dfc02cc7dd290a2ed45808c24808b25fc5e540398c620014006805900d6011403b80a500162a541718327064a0ed401c403d9106212407e863d0c4e348a01cc281007a09e406183b915b618c480c81f7088e0f940de81c310461b0c01080390c0612ac26c80c5116e1fe485b8edb217640d47f68e5b218a03bc978407780ee029603f80810752070c191407787720c9c192827907520ed406e901903ee07bc7298823220101ae29e848903220b8c1e78181076e301c2d783b50686105c11a88571ee240947d1924b2089011633c800d00b22b6c0058a950c6212242d9869f008a07143d581c7037e0f942198417010a01aa022c00d0b661a7c33c805915b6002c54a807706420a0488f8045081101de00685b30d3e19e402c83b500ed021620481ed01e605fa03bc27901860e2c1dc8adb0016111c0fb83e5037206f403b81ed081202143ae958480ef2b6c0058a950c621224035c15900d652143ad405981aa0164193832504f206dc1da8067888e0f940dc81bd04450166002800d001619e402c83210502019c34f807708124dc442487dd076a02163ac888280ef4dfc035c7dd223d019e31882351aba476488f4059801a09e4018873b0b6500f607c83a8806352346034029800e0302006c06b0e9e00f4014800d00ce4f940a88031001600141af8915236e1e6402c406b807a00340a881e50ea1019e9f280e504610036014803d00d600c4002800d00ee4f94002874f076a544c0058799110a436c3d0913f028204bc042806725fe059c25880351a9e4d6c62f82390502015203bc74f04624f941da847900cd003601493e5076a18c4002803100d600f401480a50282002c20880ab0b622bc40718679001a220c42480af006a015403b8568815f05040a8839908ce09fc07540ab8822544c033829325fe12c49ad8d4e814b05040a8823127ca0ed401a800b082211e400680670b622bc433c856908e2154c36086cb1106521442480ab0c6e1c6464f402980d600f40a782d502f20e7434e882b0ce600a426b40599a960d846a7403d854a01ac07480a50e9e00c400580050f3201642b79513110621241ce847102960a048eb8679290a00f202cc06b01d2029408d874f0062001402c856e80cf34d456c8d3d059e339a02cd51300161e6431892b524ca016401b855300ce1b0423c86cb122a063a02cc059022902961ce82d50d3a0ee40ba832280d70294018800b000a02bc9f280c90e9e060c035812f076a46dc54a888521b61e8489f8195079202120cad1b7152a221416890db051602120c1c0a50062060c035c2a50149018e99294a900c64cac2c1824900d503260528005006202bc9f2800b152a06540e7812f02a203240f2c5b10049032631891b7000e0324442828121b60b245fa8bd9167a2fba0e7c005006202940ca80af27ca002c0e795390c062a543188915000e1a9c06088831e6611c442485710b2e07949b8843716110796318800705020f1c1648b8e839f54e48db419581d2060e0a8835e81d315ac2d88750815f02bc1dc81e502be46dc0bc869d01d2298441541798ea2057e2d89320829f0edc1ad84a307310416318800702090296318803100162a5405285b10e9e2bc49908679028e00342b4863108e2)))) (q (q (ReplayFast.packedGroup 6 0x178412e8471283a05b4297913902090286060803d0e9e016c003800b05aa4c8434f85970b5619cc8a583b90b12134c1da83e5088e330c57f92b1025231ac49481990752058423381d90c5a48e428080e900d604142a580a0818300f43a7805b000e002c07c8107148e03a4525867b0181041e2d5856926b2195c26987cb08d2041c2c640f98e9e001c005863105aa4c8434f85ab0ce6452c1dc858909a60ed41f2844719862bfc9588c6b125206641d4816108ce18b419292390a0220dc03d8fd51e3a3b2c915900881cb0fdc0558c4e81b3001c00580d901f2038e1fb8c2881b303e452540cb87ee561a02dc007007a016c3a7800b01ca032c08480e30016001c3a780cb01b2042607e85d9020b0fdc61040fd8bb2290a077c007001603a61c18a3e81cb001c01e805b0e9e002c031807f01960364071c3f7183e2fc461440d994822fc4525406b80d6306a065ca4701930fdc612407f8ca2178c035c3f71479019e2f18c3507ee294a02dc74f26421a7c16a8671076a19cc2949279001616d441591190ade008406580cf2526192c6eb8369234605ec06d853e808f179c0ce4045876e011c28e848302ae15c201ec00b2ab2001e01e800701c2037c06b805b008a16bc2e3956c808b001c02d874f000a01144ce806701f2260a033c00700b61d3c31885b122ca0de202dc007000a2682022c0e1013a00bc04d82d513421d3c274869f094e4a4c33a4035817603243394029a23e1e841e38847103a207a013c87316cd003629e84890b6601aa003c00500160034003874f07b1007e115838c801b001c00f874f001a002c0028631008a0e740138c2b005208d40958ad902721d043cf87d316e6027c1ba8281079100a600280070e9e00a401a8d4b0e52002c615800d008a009c1ce801f00b604ac56c81390e82056c3cf828113f62dca02dc627000a0edc68d819d110619e4424863d050219fc19491d7285e01fc2a5812d1a790116003874f005200d400f800b000a17846a5862718562eec394828b0e821f4c5b783c8806b060416a869d00b5009e3a78d5d0256009a014c0070e9e0034002954f008a007e00680070e9e019a003c03d003e00a4006800b0c6200d400380e30b5e029407280d901d2030ca8d80c11a8e17840d840e988e2178444188850eba436c0f4875d0f822ed432a90d7072614bc9ba40d98b5e18c40528471001603bc06185af01b2348c074888305d63492074c0e90a5e4f3c1f440ef88e2348c31380e90a5e140460e8bad013e0a2c1c9812081d309546de40e5800e038c2d78631006a02942b9802909ba03bc6a486270bc21ca40618d4d0ff2220ca17935b10aa152c1bf40e3806a007c014800d001603a407280e301f3178407980779106221433d807681c711c426e80f91a4634744c08c1d12fa038a07dc6d3283903e66918d1d07d217d49e7852f1b79039607280ef801a349a074c00d006a03a400580ef0bc2220c42480f32a8e556c2f08bf081e717846978599015503be006803501d2002c6918d1d183a2eb4145954713ae210a074cd2701cb34cc2cc8042800f00d4006800681c719ec313872f2832012c141942f0a9e0682003c0050c62354400380671a9603062f0808480cf00146944035803e11c4014800b0c620b541dc875109d24c8434f80b3076a019c6b38673006a550c06440b3818a119c3399119094202cc06440599b0e2f3467a8da304360cbc45687db17bd012686d80d4808b34d4021c5e10155007e014800b0ea2011400f85af09d21cf49bf80c30086016408c884321b6096405d83b505860b94ad6404380160ed43ca401f808a00343a880290016010c024801f00b204644258821001603042138c5c81831cfca528565078a307a02cc00b00b1012600582d50d3e0ee402480c508ce19cc88c84a124f20ed465684108093002c1da8758808b1d440148631008a030402485af014a030c07185e12b3a55fc6a340e38b5e18c405285e12b3a52146f0404980521d4402280c100921784abf889b1042038c2a48d2e81c717842ae85991a5d01260068751008a00a4060804881ab17d462891cc8093178402440c185aa13a434f83b9018203142338673223212840649279016702cc4a240c9a2320cd427f40c5864619c46b3867303e611a416640c18d3e4c842cb82d5076a019c14085e101f9019e191821705c101163a88029001a019c0228d268117210c42290db10ea07a2022c045011655fc691408b818a0edc2d7813d011614bc1f4958d279e30dc3f8944d01520422045c0c1011609dc0578d9c818b34746918b3d23720462061c5af015f55b40809353020d01160058d27183a03040228849110602bc060c67b1a4502be022884321b602bc3088afb1a4502be0458d731795011608c804480cf003401487512642165c27480af01820ed41f4932105aa02ec1c28066815f4c842cb84e9076a02bc060c0ab1a3902be0058c1d1a3a1764057884321b6086c66c40af9a3e2eb414593ad00c63492055c72b0bea4c5c795407389220f1c07e40398da605ba014c00d001600e401481ed00e6010405540738016010403940ab881219ec3ee80859106221403bc75d21b607a2039c4e92642165c3ee888521b601cc2398d0f047e3caa039cd0d1a3a17d453b4029807a00a202cc4271849007e02c81191086436c213801e80b3) (q (ReplayFast.packedGroup 6 0x32ea014c74f0051011603c80d0805300a42f0804501ca00a400380ca808b001c014804500ea54ec01483f5018232ea03ac5e50bb254ec0608a8c80a30fd4ac34045805217842f285e3000e014403a807b0172011406a407987ea01e203dc0e9008a01ea05cc3f501f9014601485e1000e014405c40d587ea03ba028c007085e00a42ec85e30b56014407183f501aa01e41db80eb01fb0ffc50f40eb80c6041c613407987fe2892028c0070052179403a85d90bc6014431880d1076a0edc074806300f103a650083f71639034650283f7164502e6342807b81fa2c7a03cc30f0fc20ae203ac07913c20fdc5414029875a00a202ad36708a63762020c599021100a63a783b700f603ac2d7873d00aa014401480d900a201ec02a80eb0b5e1cf4014867900ea0fd41ca80410e824d2c05c87e90c36117421c83b5181902e644180e926961a44238852f2a3a309c28084f70172131c269407580a201ec02a80eb0b5e1cf40728029800e19e45ab8181000e18c45a58b1b084e00a43a0888303461f8c3ae869116aa0ee403a832b068210345a04075914201d4068803681d70154075810f01f2042408cc3f5183d043e07280eb800e03ac08781158b322d32087c109169903ae0038b4a80ab01ec064805100f616c431880072a721d3c39e86a9018205341db8151076a1a8415c80550ad22014269846b0d8219a412081650a7a180c0758035021e111c4c383f508a64d4443e40eb80f618c43a780070b621cf435480c100a254e40a8814d0c0619e435084d3057214f41da856901d6201402a807708d60cac3a088830d821f8c3ae86cb0cd2090422383e5036a261c22886fd17be2d12084c0ab089a4db2082c427010903f61fb8a0281df0ffc51040e99dd21c747c040d587fe288a03bc41f084e2c62028c3ad00f601dc028874f016f001c05b85af0e7a035407480ca81ab001c33c80d507ea2df42148c2928ae220c0588125184d03563ce83a50c620ad406a8b4b1636447c2ac87d081ab4004588839316ad02de1d28631056a03bc39e80b701960fd462e838f100d02de05b80d501f30fd462e40b78cf21e744349457016e21d4366888316ae08cc0928b6681df165c05b80d501d31784072c3f51839038e34380d987ea30a206ac3f516fa10a4434883b115a035460f40b78f3a02dc065c5e1169502de0558b4c80a301ec064807b0c6216c4003874f0182180c1d28077056a02dc2ec80cb0c1e400c028820b16d9032e30183a52002403453283931aa502de03d86310b621cf4003874f0182180c1d2867900ee0ad406580b707ea4d4402840b78f3a4c7c88f405180b612ec02880b68197180c3188007056a1ab48064077800e01da064c3b709b503062d885690ad6446c1db83b5073e4fea037c5e500dd01ee1d6807a814f0cac4ec40a187fe0fd4506407b8d0a001c4ff83f7163501e61ff83f513c901de32c828705122df2033c28705f20bfc1448b850be2390a02dd003060a388201ec0711c4100d601a803c809f3eb41798e0e807b1dc40c98e1a806b0be417382ff1c49001e0058007007a0d4401e803500160ed40038a7d082100d63a7803d01be001c02d83b5006a111c02740358e9e001c01e802b0016006c06f80d704d24fcc0ae863101c2027404b802f005a51c42a28035091e234c27d843500d500d602d803d01c2037ca0480350c1207e202dd4230079013e16a93210d3e0f941dc8e530ce216240a18188807b0ed400589c70079011e16a800b07724e840b18324807b00f4023804f00b6019c3a7800b00ee038c08d8085019101de01e804f0e9e011c02d8067000e291c03b8a4a80e721d445681e880cf1d3c003800b2642165c2d5806700e603a410786cf26b612c444d883f00f2327c30f871b034e4fda03cc5ed0be2173c08240738016038a033c631149628fc5248a1d10d21b3c039887526b611c403d84b109ee14bc053939e80b700f4023804f0182001c005805b00ce178407440678e9e001c00586310b5642cc052865708e20094033848d297611a4421858d21b617b457d85e30141009632b802480b7030403c800700b501e63a780070c6216ac85980a508e201e442190db10be03f452486b5148d0306003800b26421a7c2d5805b019604542c48e5280b7178451f404f808e00f4027805b006b1d3c003800b006a042435687f902d100d600383b7001618c416a93210d3e165c060803507ee4d4465e403587ee002c6188cbb0fc2192c01a82ba8183001c07e80072b424c842cb874f10d222b4a13811908a602ac3a686cf14d5013e01e804f00b501fe1fb81f480b71d3c00385b526420364077404f807a001c027811501f21d3c023800b00b601fc1fb933e80ff01fc08d8869115a21d40f480e480ff02ac060405b8016001c3a783b700b6013c08a811b00fe0fdc6138107183d046e33d80c8809f36040278822820f1b3c1c688ad108a23cca278471020d016e2f185e50142016c3f0810708f6134a08ac2d5076a04a41f240f9807a1d3c023811501f104660558a68822b001c0058a491482287431486cf0e5617d41c69447115a0ed425887db14720a5c2ea41078ade1f840a2813481f3001c52540c187ee314a050c3f71871016e1fb8ab6808f00f43a7805b000e002c06080a1020e03a407180c90cf6011c03586d30e520fdc04584ef0232) (ReplayFast.packedGroup 6 0x12444540398006003413d800d0e9e017a006c75100061064006401d8e520912006c039003a064400283cf009a11d402d800d1b6e27246b88ddf0b16366407887210e7215242c28f89115222346c4854703ba0e24285881b0a6a08b408e8b8a801b016c0268039000a553c00680f11a5a11d402a82f480b700146a180051a5a013401c80610d3e4c842cb805a80c317d4002803900aa013423a8d3f1a421664037405b8e56001423a85f500aa0af430e883d076a394c4138791134501562998d12809b00141d18039003a057c57885b10cf254ec00281471a8634fc3cd86d315f622c43ae81171a2500e60028d43007200141d14039800a34b40018039003a54ec02684dd000a1cac611898f131634fc69086d3167a17842cc854900aa007c45681310276024a01fc4551b7100e63a88039007d013616a869f077202cc06282a1240e19ca01fc0051a5a3484a8a8054807300742d88132803b1d4400184190105004e04a821e80234e0c91185ce8007000c01f8c3e80070044009801d0006016c078803f0032556416c80c90e460864030401d8026004400183f9003a178401f80c12ab24f9460e401d8006004c00883f901822ba49bf80e71849000e009801101e200fc12b955926fe3e7c44688690bc2000caaf40138022001411440118022004c033805b007e30ac00c8ad92ab21794064801c802300fc6158013007e00145dd8d45002200146a2842d1a6a02ac026954e802700fc615803f0072017c060803f1aa22eec216803900be352c0318d4f00260ed467340138c561ca4369842d02ee0cbca0d886310ca505c0ea913f1162004c6d6874680c71c1c03e85d90bc234f40318d2880fb352c3948d510da6327c07d85f110ae031c69e40118bb217842f18010807300fc8ec80672ab234d46a885f50e5600e46a59167019603d201ccd3517e200e42ec85e10023346c69e80111a51019e01f805f800a351202dc6a300fe252a022c8e90d2a03344748695129608dc02f9154806f04e419c914911d5007600c804500fa22143d090db227e007400c8ee30d4623e437080370502190c23483c9266a016cab5806680fb1a8c47c86e10772190c15484d30b920ed403e40cd85aa08da031c29d07720ed406784d10531004681484810b7243dc2b78d7904ea0544008404d8d460b02001c25701e23e7c446873f007e0134001829f0552018a065c699021620ac1548d9f1aba018ca8940c18d32042c03fc2d5055217da031c14d1e62134a026d029090216e487b9329055215bc6d48399002206ca009c5e30bb2004c6b69339090204bc32483b5050208e467e403f809a00fc3a7805981b22d5a01fc04d007e01fc03185e10182016407240c180b22d2a031c03f009a01fc031937f01820fd46128681010903069bf8b5301822fc433c869b169901662d8805881832d4c0828b1a80ff013400280798d062d42028c05100f1018e34b868b0c8901662b48657040d013601f804d0d4a2bc406680890e9e01fc2f0805907d21f74ac68d1d175a348c0318b3d1a4a04dc45682b119b101662f087830e1a3644031813700b101fe02686a50e7a165c01f8af101121d3c03f8d27021234ca049c12310fd01fe01f804d0d4a2bc49bf80cd0112024c259807e812703cc691407f8da62fc4a0a8439076a336a037c61d26d22bea026c03f009a13a49f280050126001401f804d0b5e13a43a780a51846350c0828d3e809b01340028093000a34840208d2c809b00fc002804d0bca54ec569404d807e057c00286190e9e350c69f8bf11a5900fe1bb874f00de020c352873d11f2165c060807f0196145409b801d0c8a190c15493a10b4200fc02682a70bda161c3ee942723ea4b7441b401d803a00cc26940d194a20fdc619406f810601bc34b86450d16033634b94450c8a0b5433983b908d20a62065c3b501a101be1bb83b501061a9439e807f0b5601bc54a80cb0199034635288f90c8a0ee432185c9019d032e065830910d222b429d87290dae114c3a440cd81061a9439e807f0b5601bc2cb8a95019a0f4c125944a819b020c352873d00fe16ac0378597152a4e7ca1386430b42034a065c6a511f222aa03fc0830d4a1cf406085b480df01fc037406b80d632ec2ec85e509d901ae03580ab13dd01aea13806b14c9030635282090c8501ae27c89b500d5020e0028083184502e62d28a4481070fdc52240718b56049a027c7f90d5a41dc176903480531ab4014403d809e0b9c17f8e10805300f403887a6800b0eb4002400781060f92002c029000a30ac1fa8007005200145ac40b78bc20102050c33903b612d2033cb0b0272369202dcda102722c22022cdfb09e100a61d6874f00ce00a402280750c62001c06681cb2812016a03ac0e101be027404c85af246a55b2033c74f00ea18c40038029019a011406b83ab0396437c14280b680b7037c07086050c62006c06b8087019a1ffc03386ad00b501d631880070052033402280df01ae50242d8874f286e065c1da8b99075606940508075113620cc1fa83a08143502431880cd001223ec86f819b044d01161d680b90052038406f80070c625024022874f0c12033406b809d012e026c0e5842f0756028414288ed07223aac2e09002817300a400388fb07ee230a03dcb6315122d841678b4280f317642f08b6280530eb4014407587ea))) (q (q (ReplayFast.packedGroup 6 0xb41a8874f00021bac919916703ae0aca000c3770006001ca1183510e9e0384374802b00361a9453e873d28120ed40ae84110002165c9ac806a801b035c07080df28a6006c0168905074e0acc01a40018012037c06b80970132098c4698f0300023cdc3038eee800f000c00288d707ee0ffc4a7800b120d000e1d6801500422024001800d000e1cf42d78376800f000c00a8021001a1a5c01c85af03020edc0128149076a134c2c8935308d2192400385d50426465401b81f0800f06042c794df2252097c0f84003801a30fc00a80070072000c010800d2466511434b930d05360abc2d8800f2686122c8988469215600441538bd303bd00463a785b100b20ed42cb801100a2271c35691f4802314cca8e83f51691003e6cf84d2800f005401080070c862024006874f0022003c1d583b51985003e008800f0006003400a8007167200e43a780490e7a16c489884710b2e191415783b51986457494182a71786014400f4011801e000c0068015000e00e43a780490e7a16c4238859700420f9432281bf037a06e4111836b0fba2f0c00f400f8006003400a800716720b6a003c015004200340078039001a001c00180150e9e1cec009800d0072000c00a8649055e0042009c64103c22014120948c802303b4a464007802a00840068007001f0064355400780720644001801500420804006834d0e9e00a456a8649055e134c011873b000e00448f8836506d62c1c01d4007a48e003c00382228023003401c802115aa1d3c01f801327064edc4128011009e1fe435680532181004e00680150072008456a80030c920abc01f84d303a607440be8013076a00f43a7853d08de1f7401988230152114c4c340338c92180c04a821f013e0da45838032807f00e41f081d0802702ec0c3801280671b9c02c846f0962271c02780468047192456a874f032208041a6825309721cec01183e5076a3054019803d23e20dac418803b8ff200fc72c803b1db100f601e803f81f2014a01ec78900ee1e3c7958b4c806700cc05d82910c9d008e01182da805300543a780390006008400684710c82078440283b907ca0ed4a9d83b70b4214f401f873b03a605242a9802900a600f430d886a80531d3c0f083b707ca05f4a9d83b5030a47c436081eb042a208c02886030052007e5ab8b5316962d34369801e807f54ec0f08261037a00fc02983ab0069014e08a8b4a807f0984129953b03c200fc1d58788807f01dc3c7805909f200fc3698b5e807f016427c8b5b003e2d7201bc00f1986301a010c00d00421d3c61f4021876e0054010800d007e003401b80390b5e30fa01bc00d002a008401b803fa61a30fa01bc03f002a008401c8003001a165c2d994450d2e48cc238823705020abc007805308ca44c4046848b076a0f8497f8469039242ac12986cb006e036402a403795b600dc312883b1072206c86d80691efa1d341c68119134900de299951d1656023c17480371599014e2d985a12889013637590aa807f005401f8038804300e400a800d007e00841dc859d187e00961dc81810b5e014c02d40218ea20ed401c800d002a008401283b9007e1674026805b8dc61922026c015001a00e401f802500421cf416d83b90b3a05f496a805b248e444c32491072212160c661882300ca01345ed405b83a64b540be88971046015407c878880ab2a1c5a08b4b01422d3a023c883101a0d145a44025804233b400a4021808e000c0068015007200fc23280210e7a190440281d3112e0c62010c3b5001a005401c803f008e119402a80210392106c48b4021807200840be80bc80434b5401c81bf001a01542088597002a00fc023846508e22b6c056805d0042009402d805f00c2533416d80290c822f0a030c3e10405017e56d819f07ea1bea02dc47100b5009602e846b002a008496a800d007200fc02384650ee61b041ef80dd23e202fc032802480bb1044001800d002a00e401f804708e22b6c26982af05b600a402dc07b03563ba202ac1bd05b61b92023c003001a005401c80470e760122026c04d07ea2ab42f78aae809b2a2c2f78a8c809316846cf95b909a5011e2d0803f2b72134c24d86490dc604340be81d304ce04440818500804b00945ed403f8ea216c4a9c856908fe0e6201cc00d06ed00962f8830c80470a6c3244015800a01e4006c003001a09ec002800d0e9e0e8a006c8670ea2000c20c801500be000c00680230b5e13a439e80250072097c13081012ada149c2e34039a32a0c7c18e831706de301c05780a2804b13a49f285af027a0094306956d0986090c133849d01020dd4a8f83808047003400280030afa034402a802300721adc05c8047007e26a2023c69f00ba011c15080b50442088c1ba823d29d900fe2f186d30e5201bc2f685f10c464c6c36d84f908a6505201cc0050afa16ac85986572642123423480a51352163436987290bda44da011c0050f8e06b427c859701724c8403886b6802b1d44001800d0046020c1db85af09d21cf409e80c3007202ec1da839b03d64654150831b08ce00543f8820d0a8900e609e83b7004a1834548956d0486130c24e837509fa172428040258302465417881cc804716ac012400d8006003413d8039001a1d3c0018005007e0f442f085e30bca29642188023087d00fe01c8005001a1d3c01f80f10e4a167c39c8895107e) (ReplayFast.packedGroup 5 0x1a346478b2f035e00640048395000a321c0098c810bc2004400a8b928033107c1d78c74802b00040058b2f0d0e25749a588830a661d743488c7f0dfa322c365857b29de144409f82ab079900463438395050e10a452d80b121c6029c645400d800216c42d78010800b0004001800b165e06bc004868d191e003400286790d023224986869b0b62004600380b719010036000800b165e0024a458815055a4f74402853d18fe48cc0d4800c800b0004001800900162cbc0d7868d191e2e4c214800519124c342cb85b10b5e32040218006800b00043698729004e0ebc2a1400387da002c0028b530e622414004843b0da6531c45888b50eba1fa400180110cf24f74588839303ce0b1c12d8533150e05545a440118016009c08b8b11102a2d22001c3ed001600145a98009298e22c43ae88af10a622b43ed88450da610ec398890107de27fc0008b51000605ac31394bb05020b7c08986fd05fa5204230804b075e300c29880ff04de2d04543809106a5001600580010d1a0fb45ac83ef13fe0044986873d0cf2004c5a585e10009004e0a99538800b0fb4004843b0e5a004c5888001000a115ca0a86930e8246fc36586cf169e1f8c2f68b550ba24c2c0ea806d168100160048b51002a2d2429e81a3091214cc756907920c20a047978a5d0c5e001200ac013162203dc5aa8015237e078c20f86cb26162d0200ac5ed0be24c945a74013872610a440c91bf26961f9c30b845c8023002c2d885af1696003e05b8006801b14cc43540098002323400483e7185100260058b5700020fb46464007800e307c00083e71905001e000800b169a0fb46414005874a00142728372800b036c1d5400396a22d5c5978b53087643aa000c3ad000200140018075002a037c00382d50061001e001801b005600bc01694710302000c07080df01ae171c2ca400580060034002874f00290016001809b000a1d3c00994af008a000c3a78007000a004ca1186a301c21bbc45994230012027404b809b013216cc00c86b11f523b5c0c688ef040a3fa2003c003000a1d3c00994090816000c002874f0026002400c83b504ca001a006c001000603840178005001e0044a118015094e01340018001001e035c00d80870136075c006401583160cca008c94f07ea241a007c0110006003c00a891d134100560019423012e00bc00d80990d4a1cf48b29409076a2e1c245946d0b850046001802f000a004416a815f00261a646b34013929e0fe44e640118006003c205801100060cc400489a104ae09345cc826c80231a94578400f800600144c8400792f226e447a82cf138500061d68003000e508c070801b0136)) (q (ReplayFast.packedGroup 3 0x3e0008a9c800f001433c80010cb6109c1f383f5165e1a9434f8c8719121ca4313808b00e652ec042847110fe155435c8c80800b000449c893d17f20fb41f88b1b185610ec39680051846001c33c869f184a1b4ca63862721d60b7c04594bb004e22bc45888b5003a012c429875d07aa09bc162828f29021bf443687a308c2141c22d83970fe6210400b84950bfa047c11d400780022fe41f88c2b0cb61cf42d885af001e3072002c00117f20fc461583ed16361a9400285e10ca226d460e400580022fe41f88c2b07da2c6c32d8089000e0014ac480412a763072002c43b0112001c2fa872d237d000e00080030016) (ReplayFast.packedGroup 1 0x3000200142ff8057000b001c0058004800f003c61540038e9e000a002cb5900020702001c0090006000400283e7001e001c32d800d0e79)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42430 : (runProg 6 (evenMask 217) (s42430,get4 s42430 0) p42430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h48 h54 h58 h63 h64 h87 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7518,(R u1 Z4 1)⟩,⟨Z652,Z4757,Z652,Z652⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5319,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2440,Z6759,Z2440,Z2440⟩⟩,⟨⟨Z184,Z3837,Z7775,Z184⟩,⟨Z864,Z4901,Z864,Z864⟩,⟨Z1755,(R (R Z5444 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2673,Z6905,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4141 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z985 28),Z5044,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5574,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7079,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4475 u36 36) u100 100),Z529,Z529⟩,⟨(R u7 Z1143 7),Z5198,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z5753,Z2210,Z2210⟩,⟨Z3410,Z7295,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,Z7603,(R u65 Z23 65)⟩,⟨(R (R Z703 u94 94) u110 110),Z4789,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1507 62),(R (R Z5355 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6803,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩⟩,⟨⟨Z263,Z3876,Z7802,Z263⟩,⟨Z902,Z4935,Z902,Z902⟩,⟨Z1803,Z5464,Z1803,Z1803⟩,⟨Z2703,Z6941,Z2703,Z2703⟩⟩,⟨⟨(R Z410 u25 25),Z4220,(R Z410 u25 25),(R Z410 u25 25)⟩,⟨(R Z1017 u92 92),Z5079,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2016 71),(R (R Z5666 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7153,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z555,(R (R Z4508 u36 36) u100 100),Z555,Z555⟩,⟨Z1227,Z5219,Z1227,Z1227⟩,⟨(R u48 Z2249 48),Z5781,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3467,Z7367,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7657,(R u1 Z39 1)⟩,⟨(R u71 Z739 71),(R (R Z4840 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z5376,Z1591,Z1591⟩,⟨Z2602,Z6835,Z2602,Z2602⟩⟩,⟨⟨Z296,Z3979,Z7850,Z296⟩,⟨Z924,Z4956,Z924,Z924⟩,⟨Z1899,Z5485,Z1899,Z1899⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z6987,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z470,Z4269,Z470,Z470⟩,⟨Z1058,(R (R Z5103 u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z2079 u100 100),(R (R Z5694 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u62 (R (R (R Z3194 u54 54) u58 58) u61 61) 62) u64 64),Z7194,(R (R u62 (R (R (R Z3194 u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z583,Z4640,Z583,Z583⟩,⟨Z1288,Z5262,Z1288,Z1288⟩,⟨Z2310,Z5812,Z2310,Z2310⟩,⟨Z3531,Z7441,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3803,Z7707,Z87⟩,⟨Z795,Z4865,Z795,Z795⟩,⟨(R u1 Z1663 1),Z5403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6886,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z326 71),Z4060,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z969 u87 87),Z5012,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1928,(R (R Z5527 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2854,Z7048,Z2854,Z2854⟩⟩,⟨⟨Z489,Z4338,Z489,Z489⟩,⟨(R Z1101 u54 54),Z5148,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2160 u58 58),Z5722,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨Z621,Z4733,Z621,Z621⟩,⟨(R u89 Z1381 89),Z5289,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z5863,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3595,Z7473,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,Z7541,(R u1 Z11 1)⟩,⟨Z663,Z4765,Z663,Z663⟩,⟨Z1450,Z5324,Z1450,Z1450⟩,⟨(R (R Z2451 u112 112) u127 127),Z6764,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R Z191 u100 100),Z3854,Z7781,(R Z191 u100 100)⟩,⟨Z879,Z4911,Z879,Z879⟩,⟨(R Z1759 u100 100),(R (R Z5449 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2681,Z6918,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z365 71),Z4170,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z989,Z5049,Z989,Z989⟩,⟨(R u7 Z1986 7),Z5582,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 Z2912 128),Z7106,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z541,(R (R Z4484 u36 36) u100 100),Z541,Z541⟩,⟨(R u7 Z1149 7),Z5203,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨Z3428,Z7308,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7613,(R u65 Z27 65)⟩,⟨(R u7 Z710 7),Z4795,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5360 u36 36) u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z3880,Z7811,Z269⟩,⟨Z906,Z4941,Z906,Z906⟩,⟨(R Z1814 u100 100),Z5469,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2715 u100 100),Z6950,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u65 Z424 65),Z4242,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1022 u92 92),Z5085,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2022 71),(R (R Z5670 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7163,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 Z560 28),Z4544,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5233,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u48 Z2261 48),Z5790,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3495,Z7393,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7668,(R u1 Z43 1)⟩,⟨(R u71 Z746 71),(R (R Z4845 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5380,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z6850,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3992,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z940,(R (R Z4967 u36 36) u100 100),Z940,Z940⟩,⟨Z1905,Z5496,Z1905,Z1905⟩,⟨(R (R Z2771 u113 113) u125 125),Z7008,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨Z477,Z4280,Z477,Z477⟩,⟨Z1074,(R (R Z5127 u36 36) u100 100),Z1074,Z1074⟩,⟨(R u57 Z2086 57),(R (R Z5699 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7199,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z593 u92 92),Z4683,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1313 u25 25) u58 58),Z5271,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R Z2319 u61 61),Z5826,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3547,Z7456,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z7717,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z809 u96 96) u112 112),Z4872,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1689 65),Z5408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6890,Z2646,Z2646⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4082,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z973,Z5017,Z973,Z973⟩,⟨(R Z1948 u54 54),Z5536,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2874 u87 87),Z7059,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z493,Z4360,Z493,Z493⟩,⟨Z1108,Z5155,Z1108,Z1108⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z5728,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3359,Z7260,Z3359,Z3359⟩⟩,⟨⟨Z629,Z4737,Z629,Z629⟩,⟨(R u28 Z1397 28),Z5301,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2367 62),Z6713,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3619,Z7484,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7571,(R u1 Z15 1)⟩,⟨Z678,Z4770,Z678,Z678⟩,⟨(R Z1471 u61 61),Z5334,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u48 Z2456 48),Z6780,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,Z7789,(R u7 (R u1 Z205 1) 7)⟩,⟨Z887,Z4917,Z887,Z887⟩,⟨(R Z1764 u100 100),Z5454,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2690 u36 36),Z6924,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z369 71),Z4179,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1000,(R (R Z5061 u36 36) u100 100),Z1000,Z1000⟩,⟨(R u7 Z1993 7),(R (R Z5655 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z2922 128),Z7123,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z546,(R (R Z4492 u36 36) u100 100),Z546,Z546⟩,⟨Z1195,Z5208,Z1195,Z1195⟩,⟨(R (R Z2239 u105 105) u123 123),Z5765,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3445,Z7325,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7627,(R u65 Z31 65)⟩,⟨(R u7 Z719 7),(R (R Z4801 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1520 62),Z5365,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2560,Z6815,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3884,Z7826,Z288⟩,⟨Z910,Z4946,Z910,Z910⟩,⟨Z1871,Z5475,Z1871,Z1871⟩,⟨Z2735,Z6971,Z2735,Z2735⟩⟩,⟨⟨Z450,Z4253,Z450,Z450⟩,⟨Z1038,Z5091,Z1038,Z1038⟩,⟨(R u48 Z2038 48),(R (R Z5676 u36 36) u100 100),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3033 57),Z7169,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4584,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 (R u89 Z1270 89) 121),(R (R Z5250 u36 36) u100 100),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2284,Z5794,Z2284,Z2284⟩,⟨Z3503,Z7408,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,Z7681,(R u65 Z64 65)⟩,⟨Z754,Z4853,Z754,Z754⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5386,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2619,Z6863,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z4010,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z945,(R (R Z4994 u36 36) u100 100),Z945,Z945⟩,⟨Z1914,Z5503,Z1914,Z1914⟩,⟨Z2829,Z7021,Z2829,Z2829⟩⟩,⟨⟨Z481,Z4300,Z481,Z481⟩,⟨Z1078,(R (R Z5132 u36 36) u100 100),Z1078,Z1078⟩,⟨(R u57 Z2099 57),(R (R Z5705 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),Z7212,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨(R Z597 u92 92),Z4700,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1346 28),Z5277,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z5832,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3566,Z7460,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,Z7728,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z817 1),Z4880,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨(R (R Z2661 u113 113) u123 123),Z6895,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),Z4112,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z977,Z5023,Z977,Z977⟩,⟨Z1954,Z5545,Z1954,Z1954⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨Z515,Z4392,Z515,Z515⟩,⟨(R (R Z1126 u94 94) u118 118),Z5181,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5740,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3376,Z7267,Z3376,Z3376⟩⟩,⟨⟨Z638,Z4743,Z638,Z638⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5307,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6731,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3635,Z7496,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7586,(R u65 Z19 65)⟩,⟨Z689,Z4782,Z689,Z689⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨(R u48 Z2469 48),Z6791,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,Z7793,(R u71 (R u65 Z231 65) 71)⟩,⟨Z894,(R (R Z4925 u36 36) u100 100),Z894,Z894⟩,⟨(R Z1789 u36 36),Z5459,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2696,Z6935,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z389 1),Z4192,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1008,Z5074,Z1008,Z1008⟩,⟨(R u71 Z2007 71),(R (R Z5660 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7145,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R (R Z4500 u36 36) u100 100),Z551,Z551⟩,⟨Z1205,Z5213,Z1205,Z1205⟩,⟨(R u48 Z2243 48),Z5776,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3454,Z7342,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7636,Z35⟩,⟨(R u7 Z725 7),(R (R Z4814 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5370,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6820,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3966,Z7838,Z292⟩,⟨Z914,Z4950,Z914,Z914⟩,⟨Z1894,Z5479,Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),Z6981,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R (R Z4265 u36 36) u100 100),Z459,Z459⟩,⟨Z1047,Z5097,Z1047,Z1047⟩,⟨Z2059,(R (R Z5683 u36 36) u100 100),Z2059,Z2059⟩,⟨(R (R Z3092 u58 58) u64 64),Z7179,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z576,Z4616,Z576,Z576⟩,⟨(R u121 (R u89 Z1277 89) 121),(R (R Z5255 u36 36) u100 100),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R (R Z2293 u100 100) u112 112),Z5805,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3519,Z7435,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,Z7700,(R u65 Z68 65)⟩,⟨(R u48 Z771 48),Z4859,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5392,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2629,Z6880,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z964 u87 87),(R (R Z5000 u36 36) u100 100),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1922,(R (R Z5522 u36 36) u100 100),Z1922,Z1922⟩,⟨(R u63 Z2839 63),Z7033,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z485,Z4316,Z485,Z485⟩,⟨Z1087,(R (R Z5136 u36 36) u100 100),Z1087,Z1087⟩,⟨Z2151,Z5713,Z2151,Z2151⟩,⟨Z3322,Z7239,Z3322,Z3322⟩⟩,⟨⟨Z605,Z4714,Z605,Z605⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨(R u62 (R u48 Z2351 48) 62),Z5855,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3589,Z7465,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,Z7771,(R Z164 u36 36)⟩,⟨(R u89 (R u65 Z845 65) 89),Z4894,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R Z1736 u36 36),Z5425,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z341 7),Z4126,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z981 28),Z5032,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1972 u110 110),Z5562,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2897,Z7074,Z2897,Z2897⟩⟩,⟨⟨Z522,Z4416,Z522,Z522⟩,⟨(R u7 Z1135 7),Z5193,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨Z3385,Z7286,Z3385,Z3385⟩⟩,⟨⟨Z647,Z4749,Z647,Z647⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5315 u36 36) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6743,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3647,Z7506,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7519,(R u1 Z5 1)⟩,⟨Z653,Z4758,Z653,Z653⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5321,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6760,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨Z188,Z3839,Z7777,Z188⟩,⟨Z873,Z4905,Z873,Z873⟩,⟨Z1756,(R (R Z5445 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2675,Z6906,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4142 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z986,Z5045,Z986,Z986⟩,⟨Z1977,Z5575,Z1977,Z1977⟩,⟨(R u128 Z2909 128),Z7080,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z535,(R (R Z4476 u36 36) u100 100),Z535,Z535⟩,⟨(R u7 Z1145 7),Z5199,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z5755,Z2212,Z2212⟩,⟨Z3422,Z7296,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3715,Z7604,(R u65 Z24 65)⟩,⟨(R (R Z704 u94 94) u110 110),Z4790,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1509 62),(R (R Z5357 u36 36) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6806,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨Z265,Z3877,Z7808,Z265⟩,⟨Z903,Z4937,Z903,Z903⟩,⟨Z1805,Z5465,Z1805,Z1805⟩,⟨Z2705,Z6942,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1018 u92 92),Z5080,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2018 71),(R (R Z5667 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7155,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4524,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5220,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u48 Z2254 48),Z5783,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3488,Z7372,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7659,(R u1 Z40 1)⟩,⟨(R u71 Z740 71),(R (R Z4841 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5377,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z6836,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩⟩,⟨⟨Z297,Z3980,Z7851,Z297⟩,⟨Z926,Z4958,Z926,Z926⟩,⟨Z1900,Z5486,Z1900,Z1900⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z6988,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z472,Z4272,Z472,Z472⟩,⟨(R Z1070 u87 87),Z5105,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2080 u112 112),(R (R Z5695 u36 36) u100 100),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u63 Z3228 63),Z7195,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z585,Z4644,Z585,Z585⟩,⟨(R u28 Z1299 28),Z5265,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2313,Z5814,Z2313,Z2313⟩,⟨Z3534,Z7443,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z806 u112 112),Z4866,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u1 Z1666 1),Z5404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6887,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z327 71),Z4064,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z970,Z5013,Z970,Z970⟩,⟨Z1931,(R (R Z5528 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2857,Z7050,Z2857,Z2857⟩⟩,⟨⟨Z490,Z4348,Z490,Z490⟩,⟨(R Z1102 u54 54),Z5149,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2161 u58 58),Z5723,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3353,Z7247,Z3353,Z3353⟩⟩,⟨⟨Z625,Z4734,Z625,Z625⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,⟨(R u62 (R u48 Z2362 48) 62),Z5864,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3596,Z7479,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7558,(R u1 Z12 1)⟩,⟨Z675,Z4766,Z675,Z675⟩,⟨Z1461,Z5325,Z1461,Z1461⟩,⟨(R (R Z2452 u112 112) u127 127),Z6770,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨(R Z192 u100 100),Z3858,Z7786,(R Z192 u100 100)⟩,⟨Z882,Z4912,Z882,Z882⟩,⟨(R Z1760 u100 100),(R (R Z5450 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2684,Z6919,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z366 71),Z4172,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z990 28),Z5052,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1987 7),Z5584,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2913 128),Z7119,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z543,(R (R Z4489 u36 36) u100 100),Z543,Z543⟩,⟨Z1182,Z5204,Z1182,Z1182⟩,⟨Z2233,Z5762,Z2233,Z2233⟩,⟨Z3430,Z7309,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7617,(R u65 Z28 65)⟩,⟨(R u7 Z713 7),Z4796,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5361 u36 36) u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u57 Z2518 57),Z6812,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z3881,Z7812,Z270⟩,⟨Z907,Z4942,Z907,Z907⟩,⟨(R Z1815 u100 100),Z5470,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2717 u100 100),Z6953,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4244,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5672 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7164,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u28 Z562 28),Z4556,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5247 u36 36) u100 100),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2271,Z5791,Z2271,Z2271⟩,⟨Z3498,Z7394,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,Z7672,(R u1 Z45 1)⟩,⟨(R u71 Z748 71),(R (R Z4846 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5382,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6852,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3996,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z941,Z4971,Z941,Z941⟩,⟨Z1908,Z5497,Z1908,Z1908⟩,⟨Z2825,Z7011,Z2825,Z2825⟩⟩,⟨⟨Z478,Z4282,Z478,Z478⟩,⟨(R Z1075 u87 87),(R (R Z5128 u36 36) u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u57 Z2089 57),(R (R Z5700 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7200,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,Z4686,Z594,Z594⟩,⟨(R u89 Z1322 89),Z5272,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R Z2320 u61 61),Z5828,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3550,Z7457,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,Z7723,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z810 u96 96) u112 112),Z4873,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z5409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6892,Z2649,Z2649⟩⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,⟨Z974,Z5018,Z974,Z974⟩,⟨(R Z1949 u54 54),Z5540,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7060,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨Z1114,Z5157,Z1114,Z1114⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z5729,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩,⟨⟨Z631,(R (R Z4739 u36 36) u100 100),Z631,Z631⟩,⟨(R u28 Z1398 28),Z5303,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2368 62),Z6715,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3620,Z7485,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7577,(R u1 Z16 1)⟩,⟨Z679,(R (R Z4772 u36 36) u100 100),Z679,Z679⟩,⟨(R (R Z1472 u25 25) u61 61),Z5335,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R u48 Z2459 48),Z6784,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,Z7790,(R u7 (R u1 Z206 1) 7)⟩,⟨Z888,Z4919,Z888,Z888⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R Z2691 u36 36),Z6931,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z370 71),Z4180,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1002,Z5065,Z1002,Z1002⟩,⟨(R u7 Z1995 7),(R (R Z5657 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,Z7127,Z2923,Z2923⟩⟩,⟨⟨Z547,(R (R Z4494 u36 36) u100 100),Z547,Z547⟩,⟨(R u32 Z1197 32),(R (R Z5210 u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2240 u123 123),Z5766,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3446,Z7331,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7628,(R u65 Z32 65)⟩,⟨(R u7 Z720 7),Z4805,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5367,Z1553,Z1553⟩,⟨Z2570,Z6816,Z2570,Z2570⟩⟩,⟨⟨Z289,Z3885,Z7827,Z289⟩,⟨Z911,Z4947,Z911,Z911⟩,⟨Z1874,Z5476,Z1874,Z1874⟩,⟨Z2738,Z6973,Z2738,Z2738⟩⟩,⟨⟨Z452,Z4254,Z452,Z452⟩,⟨Z1041,Z5092,Z1041,Z1041⟩,⟨(R u48 Z2044 48),(R (R Z5677 u36 36) u100 100),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3034 57),Z7170,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4590,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),(R (R Z5252 u36 36) u100 100),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R (R Z2289 u100 100) u112 112),Z5802,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3505,Z7410,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,Z7682,(R u65 Z65 65)⟩,⟨Z758,Z4854,Z758,Z758⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5387,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2620,Z6866,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z947,(R (R Z4996 u36 36) u100 100),Z947,Z947⟩,⟨Z1919,Z5504,Z1919,Z1919⟩,⟨(R u63 Z2830 63),Z7030,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z482,Z4304,Z482,Z482⟩,⟨Z1079,(R (R Z5133 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u57 Z2102 57),Z5709,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,Z7218,Z3317,Z3317⟩⟩,⟨⟨(R Z598 u92 92),Z4704,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1347 28),Z5279,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5833,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,Z7461,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7729,Z141⟩,⟨(R u1 Z823 1),Z4889,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5415,Z1729,Z1729⟩,⟨(R (R Z2663 u113 113) u123 123),Z6896,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z978 28),Z5025,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1957,Z5547,Z1957,Z1957⟩,⟨Z2884,Z7070,Z2884,Z2884⟩⟩,⟨⟨Z517,Z4408,Z517,Z517⟩,⟨(R (R Z1127 u94 94) u118 118),Z5187,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z3378,Z7269,Z3378,Z3378⟩⟩,⟨⟨Z641,Z4745,Z641,Z641⟩,⟨(R u28 Z1404 28),Z5308,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u48 Z2405 48),Z6732,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3642,Z7498,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7587,(R u65 Z20 65)⟩,⟨(R Z699 u94 94),Z4784,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u89 Z1490 89),(R (R Z5352 u36 36) u100 100),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u48 Z2472 48),Z6793,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,Z7794,(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,Z4932,Z897,Z897⟩,⟨(R Z1790 u36 36),Z5460,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2697,Z6937,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1009,(R (R Z5076 u36 36) u100 100),Z1009,Z1009⟩,⟨(R u71 Z2010 71),(R (R Z5661 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7146,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4502 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,Z5214,Z1220,Z1220⟩,⟨Z2245,Z5777,Z2245,Z2245⟩,⟨Z3455,Z7352,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z7637,(R u1 Z36 1)⟩,⟨Z728,Z4824,Z728,Z728⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5371,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2584 u58 58),Z6822,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z293,Z3974,Z7841,Z293⟩,⟨Z915,Z4952,Z915,Z915⟩,⟨Z1895,Z5482,Z1895,Z1895⟩,⟨(R (R Z2744 u54 54) u61 61),Z6983,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z460,(R (R Z4266 u36 36) u100 100),Z460,Z460⟩,⟨Z1049,Z5098,Z1049,Z1049⟩,⟨Z2072,(R (R Z5684 u36 36) u100 100),Z2072,Z2072⟩,⟨(R u128 Z3114 128),Z7185,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z577,Z4628,Z577,Z577⟩,⟨(R u121 (R u89 Z1279 89) 121),(R (R Z5256 u36 36) u100 100),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R (R Z2294 u100 100) u112 112),Z5807,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3521,Z7436,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z7701,(R u65 Z69 65)⟩,⟨(R u48 (R u32 Z774 32) 48),Z4860,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5393,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2630,Z6882,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z320 71),Z4044,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z966 u87 87),Z5002,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1923,(R (R Z5523 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u63 Z2840 63),Z7035,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z486,(R (R Z4322 u36 36) u100 100),Z486,Z486⟩,⟨Z1088,Z5138,Z1088,Z1088⟩,⟨Z2154,Z5714,Z2154,Z2154⟩,⟨Z3326,Z7240,Z3326,Z3326⟩⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨(R Z1367 u25 25),Z5286,(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R u62 Z2354 62),Z5857,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3591,Z7467,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,Z7772,(R Z165 u36 36)⟩,⟨(R u65 Z849 65),Z4896,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5426,Z1743,Z1743⟩,⟨Z2667,Z6900,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z4128,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z982,Z5033,Z982,Z982⟩,⟨(R Z1973 u118 118),Z5563,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7075,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4472 u36 36) u100 100),Z523,Z523⟩,⟨(R u7 Z1137 7),Z5194,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z5747,Z2200,Z2200⟩,⟨Z3386,Z7287,Z3386,Z3386⟩⟩,⟨⟨Z649,Z4752,Z649,Z649⟩,⟨(R u28 Z1409 28),Z5316,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2413 63),Z6744,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3649,Z7509,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,Z7536,(R u1 Z6 1)⟩,⟨Z654,Z4760,Z654,Z654⟩,⟨(R u28 Z1418 28),Z5322,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2449 u112 112),Z6761,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z189 u100 100),Z3840,Z7778,(R Z189 u100 100)⟩,⟨Z875,Z4906,Z875,Z875⟩,⟨Z1757,(R (R Z5446 u36 36) u100 100),Z1757,Z1757⟩,⟨Z2677,Z6912,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4144 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z987 28),Z5047,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1981 7),Z5577,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2910,Z7081,Z2910,Z2910⟩⟩,⟨⟨Z538,(R (R Z4478 u36 36) u100 100),Z538,Z538⟩,⟨(R u7 Z1146 7),Z5200,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z5757,Z2220,Z2220⟩,⟨Z3425,Z7298,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,Z7607,(R u65 Z25 65)⟩,⟨Z705,Z4791,Z705,Z705⟩,⟨(R u62 Z1510 62),(R (R Z5358 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6807,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨Z267,Z3878,Z7809,Z267⟩,⟨Z904,Z4938,Z904,Z904⟩,⟨Z1808,Z5467,Z1808,Z1808⟩,⟨Z2707,Z6943,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1020 u92 92),Z5082,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2019 71),(R (R Z5668 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7157,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,Z4532,Z557,Z557⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5223 u36 36) u100 100),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u48 Z2255 48),Z5784,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3489,Z7382,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7662,(R u1 Z41 1)⟩,⟨(R u71 Z742 71),(R (R Z4843 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5378,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z6837,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩⟩,⟨⟨Z298,Z3986,Z7852,Z298⟩,⟨Z935,Z4962,Z935,Z935⟩,⟨Z1902,Z5494,Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),Z6991,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z473,Z4274,Z473,Z473⟩,⟨(R Z1072 u87 87),Z5112,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5696 u36 36) u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3231 63),Z7197,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z587,Z4680,Z587,Z587⟩,⟨(R u28 Z1300 28),Z5266,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2316 u61 61),Z5824,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3545,Z7453,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,Z7713,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z807 u96 96) u112 112),Z4868,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u1 Z1672 1),Z5405,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z6888,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z329 71),Z4068,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z971,Z5015,Z971,Z971⟩,⟨Z1937,(R (R Z5529 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2863,Z7055,Z2863,Z2863⟩⟩,⟨⟨Z491,Z4352,Z491,Z491⟩,⟨Z1103,Z5151,Z1103,Z1103⟩,⟨(R Z2162 u58 58),Z5726,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3355,Z7258,Z3355,Z3355⟩⟩,⟨⟨Z626,Z4735,Z626,Z626⟩,⟨(R (R Z1392 u92 92) u123 123),Z5299,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z5866,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3613,Z7482,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7561,(R u1 Z13 1)⟩,⟨Z676,Z4768,Z676,Z676⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z5328 u36 36) u100 100),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R Z2453 u127 127),Z6772,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z194,Z3859,Z7787,Z194⟩,⟨Z884,Z4913,Z884,Z884⟩,⟨(R Z1761 u100 100),(R (R Z5451 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2687 u36 36),Z6920,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4176,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z997,Z5057,Z997,Z997⟩,⟨(R u7 Z1990 7),(R (R Z5653 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7120,Z2914,Z2914⟩⟩,⟨⟨Z544,(R (R Z4490 u36 36) u100 100),Z544,Z544⟩,⟨(R u32 Z1191 32),Z5205,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2236 u105 105) u123 123),Z5763,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3441,Z7317,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7622,(R u65 Z29 65)⟩,⟨(R u7 Z714 7),Z4797,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1518 62),Z5363,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2521 57),Z6813,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z271,Z3882,Z7822,Z271⟩,⟨Z908,Z4943,Z908,Z908⟩,⟨(R Z1816 u100 100),Z5471,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2719,Z6964,Z2719,Z2719⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4246,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1027,Z5088,Z1027,Z1027⟩,⟨Z2024,(R (R Z5674 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7166,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u28 Z563 28),Z4558,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R Z5248 u36 36) u100 100),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨Z2272,Z5792,Z2272,Z2272⟩,⟨Z3500,Z7398,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,Z7677,(R u65 Z62 65)⟩,⟨(R u71 Z749 71),(R (R Z4847 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5384,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2613,Z6853,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4002 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z942,(R (R Z4991 u36 36) u100 100),Z942,Z942⟩,⟨Z1909,Z5499,Z1909,Z1909⟩,⟨Z2826,Z7013,Z2826,Z2826⟩⟩,⟨⟨Z479,Z4284,Z479,Z479⟩,⟨Z1076,(R (R Z5129 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R (R Z5702 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7203,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z595 u92 92),Z4688,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5274,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2336,Z5829,Z2336,Z2336⟩,⟨Z3551,Z7458,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z7726,(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,Z4877,Z811,Z811⟩,⟨(R u65 Z1698 65),Z5410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6893,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4092,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z975 28),Z5019,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1950 u54 54),Z5542,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7063,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨(R Z1123 u94 94),Z5169,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5730,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3373,Z7263,Z3373,Z3373⟩⟩,⟨⟨Z632,Z4741,Z632,Z632⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5304,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3632,Z7487,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7581,(R u1 Z17 1)⟩,⟨Z680,Z4776,Z680,Z680⟩,⟨(R u89 Z1484 89),Z5336,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R u48 Z2461 48),Z6789,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,Z7791,(R u7 (R u1 Z207 1) 7)⟩,⟨Z891,Z4921,Z891,Z891⟩,⟨(R Z1787 u36 36),Z5456,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,Z6933,Z2693,Z2693⟩⟩,⟨⟨Z386,Z4182,Z386,Z386⟩,⟨Z1003,Z5071,Z1003,Z1003⟩,⟨(R u7 Z1996 7),(R (R Z5658 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z2924 128),Z7142,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z548,(R (R Z4495 u36 36) u100 100),Z548,Z548⟩,⟨(R u32 Z1200 32),Z5211,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2241 u105 105) u123 123),Z5774,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7631,(R u65 Z33 65)⟩,⟨(R u7 Z722 7),Z4809,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1554 32),Z5368,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2576,Z6817,Z2576,Z2576⟩⟩,⟨⟨Z290,Z3886,Z7829,Z290⟩,⟨Z912,Z4948,Z912,Z912⟩,⟨Z1879,Z5477,Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z6975,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z453,Z4255,Z453,Z453⟩,⟨Z1044,Z5094,Z1044,Z1044⟩,⟨(R u48 Z2045 48),(R (R Z5678 u36 36) u100 100),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3071,Z7171,Z3071,Z3071⟩⟩,⟨⟨Z573,Z4606,Z573,Z573⟩,⟨(R u121 (R u89 Z1274 89) 121),(R (R Z5253 u36 36) u100 100),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R (R Z2290 u100 100) u112 112),Z5803,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3506,Z7419,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,Z7683,(R u65 Z66 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4856,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u32 Z1614 32),Z5388,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2621,Z6868,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z317 7),Z4020,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z952,(R (R Z4998 u36 36) u100 100),Z952,Z952⟩,⟨Z1920,Z5506,Z1920,Z1920⟩,⟨Z2832,Z7031,Z2832,Z2832⟩⟩,⟨⟨Z483,Z4306,Z483,Z483⟩,⟨Z1081,(R (R Z5134 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2141,Z5711,Z2141,Z2141⟩,⟨Z3318,Z7221,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4712,Z599,Z599⟩,⟨(R u28 Z1349 28),Z5281,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z5835,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3575,Z7463,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z162,Z3827,Z7730,Z162⟩,⟨(R u65 Z840 65),Z4891,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u36 36),(R (R Z5419 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2664 u123 123),Z6897,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z979 28),Z5027,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1963,Z5548,Z1963,Z1963⟩,⟨Z2885,Z7071,Z2885,Z2885⟩⟩,⟨⟨Z518,Z4412,Z518,Z518⟩,⟨(R (R Z1128 u94 94) u118 118),Z5188,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,Z5743,Z2194,Z2194⟩,⟨Z3382,Z7271,Z3382,Z3382⟩⟩,⟨⟨Z644,Z4746,Z644,Z644⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5310,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6733,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3644,Z7503,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7599,(R u65 Z21 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4787 u36 36) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5353 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6795,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,Z7795,(R u71 (R u65 Z233 65) 71)⟩,⟨Z899,Z4933,Z899,Z899⟩,⟨Z1791,Z5461,Z1791,Z1791⟩,⟨Z2699,Z6938,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z402 1),Z4200,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1012,Z5077,Z1012,Z1012⟩,⟨(R u71 Z2012 71),(R (R Z5663 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7147,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R (R Z4504 u36 36) u100 100),Z553,Z553⟩,⟨Z1221,Z5216,Z1221,Z1221⟩,⟨Z2246,Z5779,Z2246,Z2246⟩,⟨Z3456,Z7364,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7642,(R u1 Z37 1)⟩,⟨(R u71 Z733 71),(R (R Z4838 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5373,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6830,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3976,Z7843,Z294⟩,⟨Z916,(R (R Z4954 u36 36) u100 100),Z916,Z916⟩,⟨Z1897,Z5483,Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6984,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z467,(R (R Z4267 u36 36) u100 100),Z467,Z467⟩,⟨Z1054,Z5099,Z1054,Z1054⟩,⟨(R (R Z2077 u100 100) u112 112),(R (R Z5685 u36 36) u100 100),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R (R Z3121 u92 92) u122 122) u123 123),Z7191,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R (R Z3121 u92 92) u122 122) u123 123)⟩⟩,⟨⟨Z579,Z4632,Z579,Z579⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5258,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2295,Z5809,Z2295,Z2295⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7702,(R u65 Z70 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4862,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5394,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2632,Z6884,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z4056,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z967,Z5004,Z967,Z967⟩,⟨Z1924,(R (R Z5524 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2848,Z7038,Z2848,Z2848⟩⟩,⟨⟨Z487,(R (R Z4324 u36 36) u100 100),Z487,Z487⟩,⟨(R Z1098 u54 54),Z5139,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2157 u58 58),Z5715,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3335,Z7241,Z3335,Z3335⟩⟩,⟨⟨Z615,Z4723,Z615,Z615⟩,⟨(R u89 Z1378 89),Z5287,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R u62 Z2356 62),Z5858,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3593,Z7469,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3833,Z7773,(R Z166 u36 36)⟩,⟨(R u89 (R u65 Z851 65) 89),Z4898,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1744,Z5429,Z1744,Z1744⟩,⟨Z2668,Z6902,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z983,Z5034,Z983,Z983⟩,⟨(R (R Z1974 u110 110) u118 118),Z5564,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7077,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4473 u36 36) u100 100),Z525,Z525⟩,⟨(R u7 Z1139 7),(R (R Z5196 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,Z5748,Z2206,Z2206⟩,⟨Z3388,Z7289,Z3388,Z3388⟩⟩,⟨⟨Z650,Z4753,Z650,Z650⟩,⟨(R u28 Z1410 28),Z5317,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2420 63),Z6749,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,Z7538,(R u1 Z7 1)⟩,⟨Z657,Z4762,Z657,Z657⟩,⟨Z1447,Z5323,Z1447,Z1447⟩,⟨(R (R Z2450 u112 112) u127 127),Z6762,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3841,Z7779,(R Z190 u100 100)⟩,⟨Z877,(R (R Z4909 u36 36) u100 100),Z877,Z877⟩,⟨Z1758,(R (R Z5448 u36 36) u100 100),Z1758,Z1758⟩,⟨Z2679,Z6916,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z364 71),Z4168,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z988 28),Z5048,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1984 7),Z5579,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,Z7084,Z2911,Z2911⟩⟩,⟨⟨Z540,(R (R Z4482 u36 36) u100 100),Z540,Z540⟩,⟨(R u7 Z1148 7),Z5202,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,Z5758,Z2222,Z2222⟩,⟨Z3427,Z7299,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7612,(R u65 Z26 65)⟩,⟨(R u7 Z707 7),Z4793,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5359 u36 36) u100 100),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u57 Z2509 57),Z6809,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3879,Z7810,Z268⟩,⟨Z905,(R (R Z4940 u36 36) u100 100),Z905,Z905⟩,⟨(R Z1813 u100 100),Z5468,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2713 u100 100),Z6945,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4240,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R Z1021 u92 92),Z5084,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2021 71),(R (R Z5669 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7158,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4536,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1231 u87 87),Z5229,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2258,Z5786,Z2258,Z2258⟩,⟨Z3491,Z7392,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7667,(R u1 Z42 1)⟩,⟨(R u71 Z745 71),(R (R Z4844 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5379,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2610 u113 113) u122 122),Z6849,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3988,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z938,Z4964,Z938,Z938⟩,⟨Z1903,Z5495,Z1903,Z1903⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7006,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨(R Z1073 u87 87),Z5113,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R Z2082 u100 100) u112 112),(R (R Z5698 u36 36) u100 100),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7198,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z590,Z4682,Z590,Z590⟩,⟨(R u28 Z1302 28),Z5269,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2318 u61 61),Z5825,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3546,Z7454,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3808,Z7714,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z808 u96 96) u112 112),Z4870,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u1 Z1675 1),Z5406,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,Z6889,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4076 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z972 28),Z5016,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1945 u54 54),(R (R Z5530 u36 36) u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7056,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z492,Z4358,Z492,Z492⟩,⟨Z1105,Z5153,Z1105,Z1105⟩,⟨Z2177,Z5727,Z2177,Z2177⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩,⟨⟨Z628,Z4736,Z628,Z628⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5300,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u62 Z2365 62),Z5869,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3615,Z7483,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z7564,(R u1 Z14 1)⟩,⟨Z677,Z4769,Z677,Z677⟩,⟨(R (R Z1470 u25 25) u61 61),Z5330,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u48 Z2455 48),Z6779,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,Z7788,(R u7 (R u1 Z195 1) 7)⟩,⟨Z885,Z4915,Z885,Z885⟩,⟨(R Z1762 u100 100),(R (R Z5452 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2689 u36 36),Z6923,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z368 71),Z4178,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z999,Z5058,Z999,Z999⟩,⟨(R u7 Z1992 7),(R (R Z5654 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z2921 128),Z7121,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z545,(R (R Z4491 u36 36) u100 100),Z545,Z545⟩,⟨(R u32 Z1193 32),Z5206,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2238 u105 105) u123 123),Z5764,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3443,Z7323,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7626,(R u65 Z30 65)⟩,⟨(R u7 Z716 7),Z4799,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1519 62),Z5364,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2522 57),Z6814,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z287,Z3883,Z7823,Z287⟩,⟨Z909,Z4944,Z909,Z909⟩,⟨Z1817,Z5473,Z1817,Z1817⟩,⟨Z2731,Z6970,Z2731,Z2731⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨Z1032,(R (R Z5090 u36 36) u100 100),Z1032,Z1032⟩,⟨Z2030,(R (R Z5675 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z7167,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,Z4582,Z564,Z564⟩,⟨(R u121 (R u89 Z1268 89) 121),(R (R Z5249 u36 36) u100 100),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2278,Z5793,Z2278,Z2278⟩,⟨Z3501,Z7402,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,Z7679,(R u65 Z63 65)⟩,⟨(R u71 Z751 71),Z4851,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 Z1608 32),Z5385,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2616,Z6855,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4004 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R (R Z4992 u36 36) u100 100),Z943,Z943⟩,⟨Z1911,Z5501,Z1911,Z1911⟩,⟨(R u63 Z2827 63),Z7017,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z480,Z4292,Z480,Z480⟩,⟨Z1077,(R (R Z5130 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u57 Z2097 57),(R (R Z5703 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7204,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z596 u92 92),Z4696,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5830,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3564,Z7459,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7727,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),Z4879,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5412,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2660 u113 113) u123 123),Z6894,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4108,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z976,Z5021,Z976,Z976⟩,⟨Z1951,Z5543,Z1951,Z1951⟩,⟨(R (R Z2877 u87 87) u127 127),Z7066,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z514,(R (R Z4376 u36 36) u100 100),Z514,Z514⟩,⟨(R (R Z1124 u94 94) u118 118),Z5170,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z5739,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3375,Z7264,Z3375,Z3375⟩⟩,⟨⟨Z635,Z4742,Z635,Z635⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5305,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u48 Z2402 48),Z6722,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3633,Z7490,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7584,(R u1 Z18 1)⟩,⟨Z683,Z4781,Z683,Z683⟩,⟨(R u89 Z1485 89),Z5337,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R u48 Z2463 48),Z6790,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,Z7792,(R u71 (R u65 Z221 65) 71)⟩,⟨Z892,Z4923,Z892,Z892⟩,⟨(R Z1788 u36 36),Z5458,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2694,Z6934,Z2694,Z2694⟩⟩,⟨⟨Z387,Z4184,Z387,Z387⟩,⟨Z1006,Z5073,Z1006,Z1006⟩,⟨(R u7 Z1997 7),(R (R Z5659 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2927 u118 118),Z7144,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4496 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 Z1202 32),Z5212,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2242,Z5775,Z2242,Z2242⟩,⟨Z3452,Z7334,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7634,(R u65 Z34 65)⟩,⟨(R u7 Z723 7),Z4811,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1555 32),Z5369,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6818,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z291,(R (R Z3927 u36 36) u100 100),Z7831,Z291⟩,⟨Z913,Z4949,Z913,Z913⟩,⟨Z1893,Z5478,Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),Z6976,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z456,Z4260,Z456,Z456⟩,⟨Z1046,Z5096,Z1046,Z1046⟩,⟨(R Z2053 u36 36),(R (R Z5681 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u28 Z3091 28),Z7172,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z574,Z4614,Z574,Z574⟩,⟨(R u121 (R u89 Z1276 89) 121),(R (R Z5254 u36 36) u100 100),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R Z2291 u112 112),Z5804,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3517,Z7433,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,Z7698,(R u65 Z67 65)⟩,⟨(R u32 Z770 32),Z4857,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5391,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2623,Z6878,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),Z4028,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z958,(R (R Z4999 u36 36) u100 100),Z958,Z958⟩,⟨Z1921,(R (R Z5521 u36 36) u100 100),Z1921,Z1921⟩,⟨(R u63 Z2836 63),Z7032,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z484,Z4308,Z484,Z484⟩,⟨Z1082,(R (R Z5135 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2145,Z5712,Z2145,Z2145⟩,⟨Z3319,Z7227,Z3319,Z3319⟩⟩,⟨⟨Z602,Z4713,Z602,Z602⟩,⟨(R u28 Z1351 28),Z5282,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2347 u105 105) u125 125),Z5854,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3585,Z7464,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3828,Z7731,(R Z163 u36 36)⟩,⟨(R u65 Z843 65),Z4892,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),Z5421,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2665 u113 113) u123 123),Z6898,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4124,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z980,Z5030,Z980,Z980⟩,⟨(R (R Z1971 u110 110) u118 118),Z5549,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2888,Z7073,Z2888,Z2888⟩⟩,⟨⟨Z519,Z4414,Z519,Z519⟩,⟨(R u7 Z1132 7),Z5190,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z5744,Z2196,Z2196⟩,⟨Z3384,Z7277,Z3384,Z3384⟩⟩,⟨⟨Z646,Z4747,Z646,Z646⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5313,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u48 Z2408 48),Z6737,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3645,Z7505,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7602,(R u65 Z22 65)⟩,⟨(R (R Z702 u94 94) u110 110),Z4788,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5354 u36 36) u100 100),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6801,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨Z247,Z3875,Z7796,Z247⟩,⟨Z901,Z4934,Z901,Z901⟩,⟨Z1802,Z5462,Z1802,Z1802⟩,⟨Z2701,Z6939,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4208 u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1015,Z5078,Z1015,Z1015⟩,⟨(R u71 Z2013 71),(R (R Z5664 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7149,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4506 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1224,Z5218,Z1224,Z1224⟩,⟨(R u48 Z2248 48),Z5780,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3458,Z7366,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z7654,(R u1 Z38 1)⟩,⟨(R u71 Z736 71),(R (R Z4839 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1566 63),Z5374,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6834,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3978,Z7845,Z295⟩,⟨Z917,Z4955,Z917,Z917⟩,⟨Z1898,Z5484,Z1898,Z1898⟩,⟨Z2761,Z6985,Z2761,Z2761⟩⟩,⟨⟨Z469,(R (R Z4268 u36 36) u100 100),Z469,Z469⟩,⟨Z1056,Z5100,Z1056,Z1056⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5693 u36 36) u100 100),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u62 Z3193 62),Z7193,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z581,Z4636,Z581,Z581⟩,⟨(R u89 Z1282 89),Z5260,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨Z2304,Z5811,Z2304,Z2304⟩,⟨Z3528,Z7440,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z7704,(R u65 Z71 65)⟩,⟨Z785,Z4864,Z785,Z785⟩,⟨Z1659,Z5395,Z1659,Z1659⟩,⟨Z2633,Z6885,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),Z4058,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z968 u87 87),Z5010,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1925,(R (R Z5526 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2852,Z7042,Z2852,Z2852⟩⟩,⟨⟨Z488,Z4328,Z488,Z488⟩,⟨(R Z1100 u54 54),Z5143,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2159 u58 58),Z5717,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3351,Z7243,Z3351,Z3351⟩⟩,⟨⟨Z620,Z4724,Z620,Z620⟩,⟨(R u89 Z1379 89),Z5288,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨(R u62 Z2358 62),Z5860,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3594,Z7470,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z181,Z3835,Z7774,Z181⟩,⟨(R u89 (R u65 Z854 65) 89),Z4899,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1746,(R (R Z5443 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2671,Z6903,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z4136,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z984 28),Z5042,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5572,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7078,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4474 u36 36) u100 100),Z526,Z526⟩,⟨(R u7 Z1141 7),Z5197,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨Z3390,Z7294,Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R Z4756 u36 36) u100 100),Z651,Z651⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5318,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2438,Z6755,Z2438,Z2438⟩,⟨Z3661,Z7516,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42430 ok42430)
