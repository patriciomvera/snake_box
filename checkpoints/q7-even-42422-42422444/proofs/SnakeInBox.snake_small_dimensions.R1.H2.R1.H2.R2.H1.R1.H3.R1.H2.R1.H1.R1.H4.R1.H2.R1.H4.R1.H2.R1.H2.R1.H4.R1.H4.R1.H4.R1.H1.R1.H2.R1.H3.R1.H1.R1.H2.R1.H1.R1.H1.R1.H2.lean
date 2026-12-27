import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40156 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 1117015860944044043) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335815) (lf 9150638997438796218412) (lf 14564335815) (lf 14564335815)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 3350935) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 16643981336) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 7822338321638029361206) (lf 13893198023) (lf 13893198023)) (node (lf 13355992209000575549482) (lf 7674566191972782178324) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 797232803100295312) (lf 8412553052910864777244) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 123159664394326) (lf 52232775720983) (lf 52232775720983)) (lf 62129454063665)) (node (node (lf 33537319477275) (lf 11543085067) (lf 33537319477275) (lf 33537319477275)) (node (lf 851282596235411612) (lf 139649252048936) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6241820701) (lf 8855464092651374805076) (lf 6241820701) (lf 6241820701)) (lf 2039929))) (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 1035913683047514136) (lf 100616656707747) (lf 100616656707747)) (node (lf 12175328513094792527882) (lf 123157382692916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13134604255219358924836) (lf 972852293282758664) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 385031) (lf 3457357) (lf 385031) (lf 385031)) (node (lf 33538124849165) (lf 1080981565829988376) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948559) (lf 8634085132875273601078) (lf 16174948559) (lf 16174948559)) (node (lf 15906726117) (lf 972859988789985302) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8633995046589074866204) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 136354743648356) (lf 122609976533143) (lf 122609976533143)) (lf 958547)) (node (node (lf 103914654638221) (lf 1053941277911760948) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 9150666016837537234984) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418591) (lf 8634103164865969160278) (lf 69825364418591) (lf 69825364418591)) (lf 2105589))) (node (node (node (lf 10000375941) (lf 3260711) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 1116987273641295896) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8412670159695316156468) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798886) (lf 6125012663782550487052) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 7527028272577902870556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151171) (lf 7896161328929044070458) (lf 5839151171) (lf 5839151171)) (node (lf 69826438324271) (lf 8781442900588476366880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386419851398) (lf 3383707) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120623129) (lf 9150593952646429409308) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769429) (lf 8855392030659290234956) (lf 66526963769429) (lf 66526963769429)) (lf 2023635)) (node (node (lf 10805829783) (lf 15435874315) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 116559775957036) (lf 14295802051) (lf 14295802051)) (node (lf 17114587343) (lf 8855491120846208843872) (lf 17114587343) (lf 17114587343)) (lf 141304358887647))) (node (node (node (lf 9740061028098481635332) (lf 3260721) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 1026920777309929496) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898083468) (lf 9371981916323250487348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755045) (lf 7674611223571009454092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (node (lf 1433767) (lf 6715425576528734748700) (lf 1433767) (lf 1433767)) (node (lf 51132995510293) (lf 116561923440716) (lf 51132995510293) (lf 51132995510293)) (node (lf 131407411994831) (lf 1071971067906097188) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5972959257) (lf 774704900767711243) (lf 5972959257) (lf 5972959257)) (node (lf 12550758555) (lf 8412526037910170271784) (lf 12550758555) (lf 12550758555)) (node (lf 14832787659) (lf 9371999943915899535436) (lf 14832787659) (lf 14832787659)) (lf 8121147447)) (node (node (lf 123705863954589) (lf 1117004865827602443) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 7896161321232462676012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025212121) (lf 74775045931016) (lf 123710025212121) (lf 123710025212121)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 3293455) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 1144039658134208523) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 7527091336166825705524) (lf 14027366537) (lf 14027366537)) (node (lf 15772475619) (lf 7969669054559328321544) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907479523460) (lf 3162439) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944579064430763) (lf 1026932871938015256) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714439) (lf 9150503894947532996662) (lf 16040714439) (lf 16040714439)) (node (lf 131407546245291) (lf 8781370836397368541204) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 117658213859356) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151174) (lf 131955757547606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1657386792259289136)) (node (node (lf 33537319477269) (lf 1008900880973791243) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114292399) (lf 8412670153098246389800) (lf 17114292399) (lf 17114292399)) (node (lf 1810637) (lf 8855473099850629562452) (lf 1810637) (lf 1810637)) (lf 140754200477940))) (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 837761893560287256) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206375243971) (lf 131953475846196) (lf 129206375243971) (lf 129206375243971)) (node (lf 134155788370116) (lf 666609713080860684) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81605370723245044590002182) (lf 3211601) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068316686594672459788) (lf 1035951066443415576) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353741) (lf 9371999931821271629878) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177933) (lf 909811792090529818) (lf 16175177933) (lf 16175177933))) (node (node (lf 47832447000599) (lf 3473785) (lf 47832447000599) (lf 47832447000599)) (node (lf 16376045716) (lf 8486457122796149047324) (lf 16376045716) (lf 16376045716)) (node (lf 8191327264458147414166) (lf 136354877866086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974899)) (node (node (lf 8117414157133615939732) (lf 12482723851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 8486313016404165951532) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382309134366) (lf 9150621006130030886998) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 2007277))) (node (node (node (lf 73735) (lf 3195179) (lf 73735) (lf 73735)) (node (lf 7046766631) (lf 963869282075574296) (lf 7046766631) (lf 7046766631)) (node (lf 12249052438445024641036) (lf 9150539922645040398388) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 127008828350631) (lf 7969687071156861091852) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 3162463) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 9150341751067296202780) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 110621361578709332299202606) (lf 972865487422292000) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143619768329) (lf 3506559) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120508441) (lf 9371972895929856196636) (lf 8120508441) (lf 8120508441)) (node (lf 12691792317210438565912) (lf 8412724216084984234060) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 991349)) (node (node (lf 1302683) (lf 16107233392) (lf 1302683) (lf 1302683)) (node (lf 14295867589) (lf 126455380754476) (lf 14295867589) (lf 14295867589)) (node (lf 9371954918370892693662) (lf 8855473108646722584676) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17114718431))) (node (node (node (lf 756683911430455428) (lf 3424565) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342758024) (lf 12482723864) (lf 11342758024) (lf 11342758024)) (node (lf 6376005711) (lf 8412553067204515938358) (lf 6376005711) (lf 6376005711)) (node (lf 66527500754985) (lf 7453277316283856453644) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 8264952078723155656732) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 126457528238156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452495) (lf 792726999885283370) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10404224882845061103626) (lf 1008892087498440732) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124077) (lf 100066832859176) (lf 4094124077) (lf 4094124077)) (node (lf 14966939803) (lf 8486466160781729382484) (lf 14966939803) (lf 14966939803)) (lf 7986798679)) (node (node (lf 123156108132508) (lf 1053958868151468043) (lf 123156108132508) (lf 123156108132508)) (node (lf 98531217821735768159698950) (lf 8634031084182186917932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890961569) (lf 720652914045222924) (lf 123709890961569) (lf 123709890961569)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1117021358502264843) (lf 1368103) (lf 1368103)) (node (lf 114362498449544) (lf 102266661453876) (lf 114362498449544) (lf 114362498449544)) (node (lf 15772442787) (lf 765686706262540296) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828892453707908) (lf 3293511) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 1026937269984591896) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 8412670160794827784246) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411765419) (lf 7969786154746709934100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516339626117) (lf 3457393) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 128653330300956) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 126458870415456) (lf 122610110881991) (lf 122610110881991)) (lf 141303419117745)) (node (node (lf 85837127663780156267462668) (lf 1080958476085461003) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102266796621982) (lf 8412724196293774934056) (lf 102266796621982) (lf 102266796621982)) (node (lf 15101304989) (lf 9150639019429028773972) (lf 15101304989) (lf 15101304989)) (lf 1040507))) (node (node (node (lf 1409359877) (lf 3277089) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 1026913080728420376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576194228418) (lf 8265060178308352278580) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61029942616135) (lf 7231790286609372577804) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 1117018059967332376) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206673) (lf 123157785346106) (lf 15101206673) (lf 15101206673)) (node (lf 15906480301) (lf 7453250302382673575962) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279848181766) (lf 3375485) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16577388711) (lf 9371900838335818137628) (lf 16577388711) (lf 16577388711)) (node (lf 9076798001593970114710) (lf 139653681234026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 811091)) (node (node (lf 1302559) (lf 14228185172) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 7527091331768779194412) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 8634103170363527299168) (lf 15101321375) (lf 15101321375)) (lf 1941693))) (node (node (node (lf 1122439) (lf 3391789) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 1053941275965161496) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 9150593965840568942644) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805189808295) (lf 7969714092754625363980) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 3375457) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 7527046286976412385308) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090831) (lf 909820588183601188) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48929945346057) (lf 98965106622488) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 9150638988642703196188) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 9150593979034708475980) (lf 15101272279) (lf 15101272279)) (lf 2040053)) (node (node (lf 1826975) (lf 16643981323) (lf 1826975) (lf 1826975)) (node (lf 14295801989) (lf 139649520484396) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018337) (lf 9150666049822886068324) (lf 53332690018337) (lf 53332690018337)) (lf 17249067233))) (node (node (node (lf 614411) (lf 3211577) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 13690830872) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 117659958689846) (lf 7449731147) (lf 7449731147)) (node (lf 66528037642281) (lf 909804097522712588) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 9371756723147742019612) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 117112149942421) (lf 117661971955796) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855513644349823500462) (lf 909820590197129258) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12550643867) (lf 1080949679992307723) (lf 12550643867) (lf 12550643867)) (node (lf 4094009373) (lf 116559507521576) (lf 4094009373) (lf 4094009373)) (node (lf 122060556288154) (lf 8412724220483030745172) (lf 122060556288154) (lf 122060556288154)) (lf 16712130775)) (node (node (lf 1335331) (lf 1144030862645379156) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 9150548925446248644652) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005191840) (lf 87969185464352) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 10469212184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 9150422829054728552500) (lf 1663051) (lf 1663051)) (node (lf 57731139018789) (lf 747672311913824264) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 1144030862041055256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 9371900852629469298742) (lf 14027448525) (lf 14027448525)) (node (lf 1071986469458493610) (lf 8191327227616722354196) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 810733704834072708) (lf 3424627) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187605) (lf 7822338307344378200092) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415255) (lf 139653010145376) (lf 135804250415255) (lf 135804250415255)) (lf 9445818464107209818288)) (node (node (lf 103914654638235) (lf 12080701492) (lf 103914654638235) (lf 103914654638235)) (node (lf 139650191966366) (lf 8855473075661373751336) (lf 139650191966366) (lf 139650191966366)) (node (lf 1826911) (lf 8412724221582542372950) (lf 1826911) (lf 1826911)) (lf 1007677))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1116985074618007576) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 9150503893848021368884) (lf 44535388921869) (lf 44535388921869)) (node (lf 56631493189671) (lf 7969660049559096819724) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (node (lf 846773498580123788) (lf 1117021358502264856) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 131953878499386) (lf 1728595) (lf 1728595)) (node (lf 69826572574827) (lf 7453250305681208459296) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782210711) (lf 3473789) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421721) (lf 8412724189696705167388) (lf 3691421721) (lf 3691421721)) (node (lf 48934106603545) (lf 8265096220299510841420) (lf 48934106603545) (lf 48934106603545)) (lf 2023669)) (node (node (lf 2080595991) (lf 15033171979) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 9371765739143089799212) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862815) (lf 8634112177562782056544) (lf 140202833862815) (lf 140202833862815)) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3522861) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 918834384642424856) (lf 3288670217) (lf 3288670217)) (node (lf 8117504253868195217548) (lf 9150611980239078457396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108012517094375590) (lf 76972793561100) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8486276978811053899804) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 8634112156672061128762) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192058031) (lf 909823886718533668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1677893641) (lf 125351036649483) (lf 1677893641) (lf 1677893641)) (node (lf 11585104750433446281242) (lf 8412490009113151242280) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16711885013) (lf 9150611993433217990732) (lf 16711885013) (lf 16711885013)) (lf 2023543)) (node (node (lf 53328528744465) (lf 1008918473160097803) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311429) (lf 8486421102795223040044) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 9372063008604333998182) (lf 53332287299617) (lf 53332287299617)) (lf 1157564758855909600))) (node (node (node (lf 80999653353768227677749252) (lf 3391803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 15301640216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 128655075131446) (lf 14027448523) (lf 14027448523)) (node (lf 13282196226605860028456) (lf 972854492306014220) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 14161207443) (lf 3441003) (lf 14161207443) (lf 14161207443)) (node (lf 97318390276241) (lf 8264961085922410414108) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002017000365523092) (lf 128657088397396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 8191327254005001420868) (lf 1974385) (lf 1974385))) (node (node (lf 837756402579759250) (lf 1026913080728420363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107357) (lf 126455112319016) (lf 12685107357) (lf 12685107357)) (node (lf 6510321749) (lf 9150593983432754987092) (lf 6510321749) (lf 6510321749)) (lf 17114783927)) (node (node (lf 11476983971) (lf 1026943867054456843) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8634103141776224976940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 118755511042136) (lf 1859683) (lf 1859683)) (lf 3293449))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1053967664244621323) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027382921) (lf 9371999926323713490988) (lf 14027382921) (lf 14027382921)) (node (lf 15772459235) (lf 5534689829625983565832) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361715875) (lf 17046683672) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 8265060179407863906358) (lf 14966972619) (lf 14966972619)) (node (lf 13355992209000575352874) (lf 7969714097152671875092) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026328744) (lf 8633913981795782049820) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 125358687682646) (lf 48934106488855) (lf 48934106488855)) (lf 1657386792662138960)) (node (node (lf 51129505521691) (lf 918828887084204043) (lf 51129505521691) (lf 51129505521691)) (node (lf 12550856879) (lf 7822338313941447966760) (lf 12550856879) (lf 12550856879)) (node (lf 6241755165) (lf 9150611997831264501844) (lf 6241755165) (lf 6241755165)) (lf 8121032793))) (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 1053928081825431576) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893214411) (lf 125356405981236) (lf 13893214411) (lf 13893214411)) (node (lf 130307497681093) (lf 5534689831825006821388) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 385055) (lf 3490125) (lf 385055) (lf 385055)) (node (lf 11068316686594672508964) (lf 1117010363385823256) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15101206733) (lf 8486529194683838267446) (lf 15101206733) (lf 15101206733)) (node (lf 15906726093) (lf 1071939182069088278) (lf 15906726093) (lf 15906726093))) (node (node (lf 954862087519248516) (lf 3408249) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93091568025196665124454420) (lf 9150503880653881835548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 139653278580836) (lf 135804653068439) (lf 135804653068439)) (lf 1007735)) (node (node (lf 103914386137229) (lf 1080962875676033076) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 98967589650476) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 8855464093750886432854) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 2105581))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 837768490630152216) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 8486457135990288580660) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214755541699262988326) (lf 6272586616372495335436) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731789) (lf 3490135) (lf 2214731789) (lf 2214731789)) (node (lf 1062952877965025420) (lf 7822176177757792567324) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839151123) (lf 8265096210403906191418) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332567834702) (lf 7674728328156437577760) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7896026205551422750854) (lf 3408255) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557105689) (lf 8634103132980131954716) (lf 3557105689) (lf 3557105689)) (node (lf 53332287332377) (lf 9150539935839179931724) (lf 53332287332377) (lf 53332287332377)) (lf 1859795)) (node (node (lf 1319071) (lf 15704580202) (lf 1319071) (lf 1319071)) (node (lf 15369543875) (lf 117659287601196) (lf 15369543875) (lf 15369543875)) (node (lf 17114587295) (lf 9150639026026098540640) (lf 17114587295) (lf 17114587295)) (lf 140204310388959))) (node (node (node (lf 9740061028098951421958) (lf 3309873) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96768366002312) (lf 1053942375476805656) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695823) (lf 9150639001836842729524) (lf 1695823) (lf 1695823)) (node (lf 57731273498665) (lf 7969759128750899150860) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 98966515908636) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 117661435084876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407411994799) (lf 792724800862027814) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5972893705) (lf 810733703893778460) (lf 5972893705) (lf 5972893705)) (node (lf 103366643761306) (lf 8486313014205142695976) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832722075) (lf 9372062994310682837068) (lf 14832722075) (lf 14832722075)) (lf 8523800679)) (node (node (lf 123705863938193) (lf 963886877550231636) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 8265096202707324796972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025179345) (lf 666609718516678668) (lf 123710025179345) (lf 123710025179345)) (lf 3293443)))) (node (node (node (node (lf 155659) (lf 3326223) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1080990363466727526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564237449) (lf 8412535051706494795828) (lf 14564237449) (lf 14564237449)) (node (lf 15504007363) (lf 6272586614173472079880) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379332) (lf 3211591) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944578930204834) (lf 1144026463994478616) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040845519) (lf 9371864823832450269238) (lf 16040845519) (lf 16040845519)) (node (lf 130307900137643) (lf 972858889278357524) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961228892078224) (lf 123155772080156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151126) (lf 136353804124246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507192107185)) (node (node (lf 33537050976269) (lf 1026915279751708683) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114292383) (lf 9150539916047970631720) (lf 17114292383) (lf 17114292383)) (node (lf 1810589) (lf 9150621005030519259220) (lf 1810589) (lf 1810589)) (lf 1153058410315284696))) (node (node (node (lf 1597603) (lf 3522845) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 11274616856) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772262603) (lf 136351522422836) (lf 15772262603) (lf 15772262603)) (node (lf 1099008066820260036) (lf 6124985642184786214924) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 1080987063388209176) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556881) (lf 112162668904506) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177901) (lf 7453232287984164061210) (lf 16175177901) (lf 16175177901))) (node (node (lf 84022336846697872777953286) (lf 3506553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 8634031075386093895708) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 139653412798566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007715)) (node (node (lf 8117414157133615939724) (lf 1026922976333217803) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 8633886968994110799916) (lf 15235326147) (lf 15235326147)) (node (lf 15101321431) (lf 9371981935014948159574) (lf 15101321431) (lf 15101321431)) (lf 2007261))) (node (node (node (lf 188423) (lf 3244331) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 1008905279020367896) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493409292) (lf 9371900851529957670964) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 135805726941383) (lf 8781343810401557757964) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 6641602571436743295004) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9371900854828492554298) (lf 14295916691) (lf 14295916691)) (node (lf 110621361574202983892762670) (lf 1071944679627227168) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 1405152774043533336) (lf 8634112140179386712092) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 12691900407449987498008) (lf 8486511192379956658252) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 958565)) (node (node (lf 14966579355) (lf 16107044875) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 128654404042796) (lf 15369609413) (lf 15369609413)) (node (lf 1843297) (lf 9150621013826612281444) (lf 1843297) (lf 1843297)) (lf 1153061708850118878))) (node (node (node (lf 106507) (lf 3473717) (lf 106507) (lf 106507)) (node (lf 96768366002312) (lf 954865381221548056) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449747535) (lf 9371783759039157452854) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 7969786150348663422988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 8412526031313100505116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 128656551526476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203773452463) (lf 8781442906086034505770) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671595675) (lf 1026906483658555403) (lf 10671595675) (lf 10671595675)) (node (lf 4094124061) (lf 102265856147496) (lf 4094124061) (lf 4094124061)) (node (lf 14161633435) (lf 8634040113371674230868) (lf 14161633435) (lf 14161633435)) (lf 7986798647)) (node (node (lf 1008894837821505680) (lf 1080980467862077524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430036163) (lf 9150539918246993887276) (lf 14430036163) (lf 14430036163)) (node (lf 123709622460577) (lf 720652914447876108) (lf 123709622460577) (lf 123709622460577)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 1117024657037197323) (lf 56628540203047) (lf 56628540203047)) (node (lf 118760544960648) (lf 7822257255745224917044) (lf 118760544960648) (lf 118760544960648)) (node (lf 8634112179769926238370) (lf 792708304429416456) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 139275) (lf 3342663) (lf 139275) (lf 139275)) (node (lf 33538393350187) (lf 1035944469373550616) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220432) (lf 8486457137089800208438) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 129207851638955) (lf 7674755343157132083220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 128657893703776) (lf 122610110881943) (lf 122610110881943)) (lf 1153054011731837136)) (node (node (lf 85837127663781805736230924) (lf 1116987273641295883) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139650460467374) (lf 8486529186987256873000) (lf 139650460467374) (lf 139650460467374)) (node (lf 14832804045) (lf 9371999948313946046548) (lf 14832804045) (lf 14832804045)) (lf 1007723))) (node (node (node (lf 2483101701) (lf 3293473) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447494) (lf 1035920280117379096) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 8412634130898297126964) (lf 1679437) (lf 1679437)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 1053968763756265496) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948497) (lf 125356808634426) (lf 16174948497) (lf 16174948497)) (node (lf 8855504637150434525356) (lf 972862188887408666) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16577388695) (lf 8486466129995403804700) (lf 16577388695) (lf 16577388695)) (node (lf 1777753) (lf 136355548954736) (lf 1777753) (lf 1777753)) (lf 811059)) (node (node (lf 2214846491) (lf 14227767307) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 7822239236948668891180) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862871) (lf 8855464099248444571744) (lf 140202833862871) (lf 140202833862871)) (lf 1810621))) (node (node (node (lf 1237127) (lf 3440941) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 1116991671687872536) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 8486529193584326639668) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365720846534) (lf 765688905285795852) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9731940489) (lf 3408225) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 7822194192156302082076) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 8486529196882861523002) (lf 1728707) (lf 1728707)) (node (lf 132507192090799) (lf 972870983906312228) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972893719) (lf 100064618266648) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 9371999917527620468764) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 9371954907919625748556) (lf 136904298930391) (lf 136904298930391)) (lf 2007269)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 7822338316140471222316) (lf 15369543813) (lf 15369543813)) (node (lf 53332689952801) (lf 9372026978707803340900) (lf 53332689952801) (lf 53332689952801)) (lf 17249018097))) (node (node (node (lf 1155085) (lf 3277113) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 14227767320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 123157516910646) (lf 6375989319) (lf 6375989319)) (node (lf 13282160193960349040680) (lf 8781559983183671934988) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 100066027552796) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834406084) (lf 123159530176596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762365821102) (lf 972870984980430890) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671579283) (lf 1116978478555529244) (lf 10671579283) (lf 10671579283)) (node (lf 11658617006051033448476) (lf 117659019165736) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 120960373571738) (lf 8486511196778003169364) (lf 120960373571738) (lf 120960373571738)) (lf 16712130743)) (node (node (lf 2617548835) (lf 1008923973335646294) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 8634085127377715462188) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397716005126304) (lf 1071944680097038368) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 954848888546885656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175202411205714526218) (lf 112162266251316) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13134604255219359170628) (lf 6494019600652427411464) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 253963) (lf 3375437) (lf 253963) (lf 253963)) (node (lf 33538124898317) (lf 1008923970718318616) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573325) (lf 8486466144289054965814) (lf 123709085573325) (lf 123709085573325)) (node (lf 1062978719843958954) (lf 972858890352525332) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 954848892909928580) (lf 3473779) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661834789) (lf 8265060165114212745244) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631495) (lf 126459138850916) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011731607728)) (node (node (lf 86322065875085) (lf 12080021515) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144016572148727966) (lf 9150620980841263448104) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 53332690001999) (lf 8634085150467459645526) (lf 53332690001999) (lf 53332690001999)) (lf 958557))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 810742494416699416) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688581) (lf 9371864822732938641460) (lf 51132458688581) (lf 51132458688581)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (node (lf 1062952877965025450) (lf 1117024657037197336) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5839167571) (lf 136351925076026) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 7969759139746015428640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 819742003734659206) (lf 3506557) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120623157) (lf 8486511165991677591580) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769431) (lf 8412670172889455689804) (lf 66526963769431) (lf 66526963769431)) (lf 2007267)) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 102266124582956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967038159) (lf 8855473106447699329120) (lf 14967038159) (lf 14967038159)) (lf 1720444884832141422))) (node (node (node (lf 79790579942186610048679940) (lf 3178801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 954863182198259736) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 9371972909123995729972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108016365720617126) (lf 7453232280287582666764) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805715081) (lf 3375461) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8633850931400998748188) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 9150639005135377612858) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735759) (lf 972874282441244708) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5972893717) (lf 126452897726488) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 8486276985408123666472) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711950553) (lf 9371972922318135263308) (lf 16711950553) (lf 16711950553)) (lf 8523817079)) (node (node (lf 10625473221738958618640) (lf 1026932871938015243) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377182341) (lf 8633995055385167888428) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 9150666053121420951658) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371))) (node (node (node (lf 95118293082253) (lf 3473723) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 15435874328) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 131953610063926) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 5903633724897170210836) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3457387) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 8412535038512355262492) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834291348) (lf 131955623329876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 972885278631592004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 1080956277062172683) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 128654135607336) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (lf 16577781975)) (node (node (lf 15235080355) (lf 1053965467167572064) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 9150611975841031946284) (lf 14027382981) (lf 14027382981)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (lf 3326217))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1080989262411497483) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 9372062976718496792620) (lf 14564253833) (lf 14564253833)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 954875276826345496) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714443) (lf 8486421108292781178934) (lf 16040714443) (lf 16040714443)) (node (lf 13355992207350703931434) (lf 8191075026037589147668) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 112160655638556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641470535) (lf 126458199326806) (lf 52232641470535) (lf 52232641470535)) (lf 1657386792662138928)) (node (node (lf 15944730714125) (lf 954857684640038923) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550856863) (lf 8265060171711282511912) (lf 12550856863) (lf 12550856863)) (node (lf 1843421) (lf 9371972926716181774420) (lf 1843421) (lf 1843421)) (lf 13872496543863466164312))) (node (node (node (lf 1597575) (lf 3326235) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 1144000075715018776) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509478091) (lf 126455917625396) (lf 129206509478091) (lf 129206509478091)) (node (lf 1099008066820260036) (lf 5682263784414951669772) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647199) (lf 3539277) (lf 647199) (lf 647199)) (node (lf 11068316686594672508940) (lf 1144031961552699416) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16174948557) (lf 8634103147273783115830) (lf 16174948557) (lf 16174948557)) (node (lf 15906726061) (lf 7969714100451206758426) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 16376103093) (lf 8265096193911231774748) (lf 16376103093) (lf 16376103093)) (node (lf 135804116066455) (lf 128658296356966) (lf 135804116066455) (lf 135804116066455)) (lf 974947)) (node (node (lf 6936696433977169445004) (lf 1144013270459334708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 7527082324569524437036) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357932668928030) (lf 9150611998930776129622) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 2105565))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 12080021528) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249052440094493458500) (lf 8634031088580233429044) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 3277145) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 8264898035527627112476) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8486457139288823463994) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834670) (lf 7969876233336327274528) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120606761) (lf 8855464061865049227292) (lf 8120606761) (lf 8120606761)) (node (lf 66526426865689) (lf 9371900864724097204300) (lf 66526426865689) (lf 66526426865689)) (lf 135256306630866)) (node (node (lf 14966595743) (lf 15704342539) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 123156845821996) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 9371999954911015813216) (lf 140202699579599) (lf 140202699579599)) (lf 17114783983))) (node (node (node (lf 11342520453) (lf 3326257) (lf 11342520453) (lf 11342520453)) (node (lf 11812544678) (lf 1116992771199516696) (lf 11812544678) (lf 11812544678)) (node (lf 5436465227) (lf 9371999930721760002100) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642343) (lf 8191120057635816423436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 3359079) (lf 14027202705) (lf 14027202705)) (node (lf 1958063) (lf 7527082315773431414812) (lf 1958063) (lf 1958063)) (node (lf 102762974726248130400632852) (lf 123158993305676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485263) (lf 972868785957175334) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269787) (lf 10470088732) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 8855247895680004816936) (lf 1548349) (lf 1548349)) (node (lf 14967005387) (lf 8265105231896812109908) (lf 14967005387) (lf 14967005387)) (lf 8523800663)) (node (node (lf 88521290514576) (lf 1008922873824018516) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736550504384708614) (lf 8412670155297269645356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179297) (lf 1103463281961631756) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3195157) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1144040758250029158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335753) (lf 8486322028001467220020) (lf 14564335753) (lf 14564335753)) (node (lf 15504007331) (lf 7969714090555602108424) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 3227975) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064422562) (lf 963886874261880856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 131407411962059) (lf 7453250299084138692628) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 125354795368476) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 139652339056726) (lf 119311441748167) (lf 119311441748167)) (lf 132507191877809)) (node (node (lf 85837127663781805736280084) (lf 1035922479140667399) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114259631) (lf 8412679160297501147176) (lf 17114259631) (lf 17114259631)) (node (lf 15101305045) (lf 9371981933915436531796) (lf 15101305045) (lf 15101305045)) (lf 136905708437720))) (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 963862685005709336) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 139650057355316) (lf 15772278987) (lf 15772278987)) (node (lf 134156258156740) (lf 6272559594774731063308) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1302673) (lf 3260753) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 1117015860944044056) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 116560715481146) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676941) (lf 6494019610548032061466) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691307031) (lf 8855392004271011168284) (lf 3691307031) (lf 3691307031)) (node (lf 9076770979996205891734) (lf 131957099724906) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007699)) (node (node (lf 8117414155484147122316) (lf 1080966172666970123) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 9150395803058917769260) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 9150639020528540401750) (lf 15101321423) (lf 15101321423)) (lf 2007229))) (node (node (node (lf 319495) (lf 3309867) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 1026919677798285336) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 8634040095779488186420) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941351) (lf 720652908609404940) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 6715389547731715719196) (lf 3154468903) (lf 3154468903)) (node (lf 1761491) (lf 8265105217603160948794) (lf 1761491) (lf 1761491)) (node (lf 132507192090855) (lf 792724797103849508) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48930482233367) (lf 85770966892568) (lf 48930482233367) (lf 48930482233367)) (node (lf 1405189058061565992) (lf 9150620974244193681436) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123709622509781) (lf 8634085144969901506636) (lf 123709622509781) (lf 123709622509781)) (lf 958549)) (node (node (lf 1302679) (lf 16643981319) (lf 1302679) (lf 1302679)) (node (lf 13758931077) (lf 131952938975276) (lf 13758931077) (lf 13758931077)) (node (lf 53332690051153) (lf 9150639028225121796196) (lf 53332690051153) (lf 53332690051153)) (lf 17249067257))) (node (node (node (lf 221195) (lf 3506485) (lf 221195) (lf 221195)) (node (lf 11812544648) (lf 1053944574500093976) (lf 11812544648) (lf 11812544648)) (node (lf 5302214727) (lf 112162400469046) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227497) (lf 792710507210866700) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 3178857) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 8486313007608072929308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 136353133035596) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017742) (lf 7674755355251759988778) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 102814874558611) (lf 1053928081825431563) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074925) (lf 9150422822457658785832) (lf 4094074925) (lf 4094074925)) (node (lf 122060556353738) (lf 9150548947436481200212) (lf 122060556353738) (lf 122060556353738)) (lf 17114800375)) (node (node (lf 123156108132496) (lf 1080980466318344203) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503777987) (lf 9371900847131911159852) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397716005191888) (lf 720657312091734036) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1144046255808168048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118761216065672) (lf 8486340042399976734772) (lf 118761216065672) (lf 118761216065672)) (node (lf 1876069) (lf 909801896485879816) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 1053958868151468056) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 8634031089679745056822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1071986469458690250) (lf 7969930269934786052116) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074931) (lf 136349911810076) (lf 4094074931) (lf 4094074931)) (node (lf 135804250415303) (lf 131956428636256) (lf 135804250415303) (lf 135804250415303)) (lf 1153054011731837104)) (node (node (lf 88521223397525) (lf 1144008871808172039) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650460467358) (lf 8855464068462118993960) (lf 139650460467358) (lf 139650460467358)) (node (lf 14832803997) (lf 9150666041026793046100) (lf 14832803997) (lf 14832803997)) (lf 1007675))) (node (node (node (lf 4630585349) (lf 3326241) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1053934678895296536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8486421107193269551156) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 1117019159478976536) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353681) (lf 126456320278586) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 765699900402073632) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 135252212498582) (lf 8634040082585348653084) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332287348821) (lf 139654083887216) (lf 53332287348821) (lf 53332287348821)) (lf 679987)) (node (node (lf 2214846487) (lf 14362001419) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8412535047308448284716) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 9150612004428334268512) (lf 123710025162911) (lf 123710025162911)) (lf 1153055660864929980))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1144013269854748696) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 8634103146174271488052) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108016365720846502) (lf 909804095509135372) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715085) (lf 3440993) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 7895981168451274506268) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 9150611983537613340730) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 999892582073188388) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143619751945) (lf 116557292929048) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 9150666010240467468316) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 8486529206778466173004) (lf 16711885015) (lf 16711885015)) (lf 2007253)) (node (node (lf 53328528793625) (lf 17046683659) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332555800657) (lf 9150639029324633423974) (lf 53332555800657) (lf 53332555800657)) (lf 17249018081))) (node (node (node (lf 42333143932933) (lf 3309881) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 14362001432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 125356540198966) (lf 7449731143) (lf 7449731143)) (node (lf 13282196222757368004648) (lf 7969930265536739541004) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 7527091322972686172188) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406036) (lf 125358553464916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762097385646) (lf 972874283515314224) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12550660251) (lf 774711497837576203) (lf 12550660251) (lf 12550660251)) (node (lf 12685107381) (lf 123156577386536) (lf 12685107381) (lf 12685107381)) (node (lf 122059885199514) (lf 8634085149367948017748) (lf 122059885199514) (lf 122059885199514)) (lf 17114783975)) (node (node (lf 2885984291) (lf 1080981567373705302) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 9371954890327439704108) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746397715736690848) (lf 111058929401892) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008892084880637976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 116560312827956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604255219359170596) (lf 7453250292487068925960) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 385035) (lf 3391821) (lf 385035) (lf 385035)) (node (lf 33538393350181) (lf 1026938369496236056) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595533) (lf 9150548930943806783542) (lf 132505178595533) (lf 132505178595533)) (node (lf 1071985919098699946) (lf 8781650059574266019860) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 954862087519248530) (lf 3506547) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074917) (lf 8412634117704157593628) (lf 4094074917) (lf 4094074917)) (node (lf 118211661586583) (lf 128658162139236) (lf 118211661586583) (lf 118211661586583)) (lf 1153054011597390000)) (node (node (lf 103914386186381) (lf 954862086109429812) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 9150638995239772962856) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 8855446079352376918102) (lf 69825498701911) (lf 69825498701911)) (lf 761917))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 11543085080) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 7896161325630509187124) (lf 42336231399437) (lf 42336231399437)) (node (lf 65427854647335) (lf 666609717644263436) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 1144050653250650136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933443) (lf 139650460008506) (lf 5704933443) (lf 5704933443)) (node (lf 69826438324327) (lf 765699904562872352) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 963857191810515078) (lf 3539325) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691323417) (lf 8634085118581622439964) (lf 3691323417) (lf 3691323417)) (node (lf 53332287348761) (lf 8486457149184428113996) (lf 53332287348761) (lf 53332287348761)) (lf 2007251)) (node (node (lf 6375596055) (lf 15301640203) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512599404548) (lf 9150422824656682041388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114587351) (lf 9150621011627589025888) (lf 17114587351) (lf 17114587351)) (lf 1720444884832141406))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 963870381587218456) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132620) (lf 8634112153373526245428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870067985174806694) (lf 7231889365801174908940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (node (lf 1433771) (lf 9150359765465805717532) (lf 1433771) (lf 1433771)) (node (lf 51133264076869) (lf 9371999934020294885434) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203907735727) (lf 96764002959396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214797321) (lf 128649974185995) (lf 2214797321) (lf 2214797321)) (node (lf 12685107371) (lf 8855211866882985787432) (lf 12685107371) (lf 12685107371)) (node (lf 1117015867454570708) (lf 9150621000632472748108) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 8121147495)) (node (node (lf 87046200935750735069642768) (lf 1053954470104891403) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517664) (lf 9372063010803357253738) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 3522875) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 15704342552) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 136351656640566) (lf 14966989007) (lf 14966989007)) (node (lf 61030076604459) (lf 7969669061156398088212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 945840594210685075) (lf 3506539) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 132503030833297) (lf 9371765730346996776988) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 136353669906516) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 972888577166475338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236565) (lf 819749693805658123) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 131952670539816) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 8486529211176512684116) (lf 6510321693) (lf 6510321693)) (lf 16577781943)) (node (node (lf 15235113123) (lf 1053965465221333003) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 9371972904725949218860) (lf 14564253893) (lf 14564253893)) (node (lf 7181475939) (lf 630578717038575624) (lf 7181475939) (lf 7181475939)) (lf 3178765))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1117018059967332363) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335813) (lf 100067638165556) (lf 14564335813) (lf 14564335813)) (node (lf 15369789603) (lf 5903633718300100444168) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3195205) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053937981860438178) (lf 963882476215304216) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972615) (lf 8633995060882726027318) (lf 14966972615) (lf 14966972615)) (node (lf 131407546245323) (lf 720657311219318804) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 116558702215196) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 128657222615126) (lf 52232641372183) (lf 52232641372183)) (lf 1657386792661942320)) (node (node (lf 18143888187405) (lf 963864884028997643) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114292407) (lf 8265096200508301541416) (lf 17114292407) (lf 17114292407)) (node (lf 1810645) (lf 8634112170965712289876) (lf 1810645) (lf 1810645)) (lf 1153058410315284696))) (node (node (node (lf 1335443) (lf 3440925) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 774711497837576216) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 128654940913716) (lf 13758980291) (lf 13758980291)) (node (lf 134156258156770) (lf 5903624713299868942348) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (node (lf 11068316684945203691532) (lf 1026943867054456856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027432081) (lf 9371981917422762115126) (lf 14027432081) (lf 14027432081)) (node (lf 16175177957) (lf 765696601867190298) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 134153036538004) (lf 8412670146501176623132) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798002144061571270) (lf 131956831289446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974931)) (node (node (lf 8117288054694580748428) (lf 12483354682) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 7822230229749414133804) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 9371972927815693402198) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2105533))) (node (node (node (lf 882786900221427845) (lf 3162411) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2751782921) (lf 954862082686615576) (lf 2751782921) (lf 2751782921)) (node (lf 12249052440094493458444) (lf 8855392017465150701620) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407143526567) (lf 7453178237092054122508) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 3342681) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 8412471988117571960860) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 8634031091878768312378) (lf 1745107) (lf 1745107)) (node (lf 110620845065368920025317422) (lf 8191237162221244547104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910037) (lf 3473791) (lf 1677910037) (lf 1677910037)) (node (lf 8120606745) (lf 9150611967044938924060) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769369) (lf 8412679180088710447180) (lf 66526963769369) (lf 66526963769369)) (lf 2007157)) (node (node (lf 10671579287) (lf 16107044871) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 125355869110316) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579551) (lf 9372026976508780085344) (lf 140202699579551) (lf 140202699579551)) (lf 17114783967))) (node (node (node (lf 11342585993) (lf 3391797) (lf 11342585993) (lf 11342585993)) (node (lf 96768366002312) (lf 1144014369366392856) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465223) (lf 102266795671606) (lf 5436465223) (lf 5436465223)) (node (lf 62129454243881) (lf 765688909446594572) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 7822230220953321111580) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 125358016593996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773485231) (lf 7969786166841337839658) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404098780955983101962) (lf 954848891969896476) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4094124085) (lf 6863008542915004121128) (lf 4094124085) (lf 4094124085)) (node (lf 14967005339) (lf 8412679184486756958292) (lf 14967005339) (lf 14967005339)) (lf 8523800631)) (node (node (lf 1008894837821505680) (lf 1008922871206674443) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736550504854511622) (lf 8486457131592242069548) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025113761) (lf 666609718919331852) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3227925) (lf 548875) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1080992560946429963) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118761216065732) (lf 9371765743541136310324) (lf 118761216065732) (lf 118761216065732)) (node (lf 15772442819) (lf 747672307484622856) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828892453732493) (lf 3260743) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 1008922871206674456) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8265096208204882935862) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411962027) (lf 7969759133148945661972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 126454307012636) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 125359358771296) (lf 119311441748119) (lf 119311441748119)) (lf 132507057660081)) (node (node (lf 85837127663781805736280076) (lf 1053936877918584843) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114259615) (lf 9150548923247225389096) (lf 17114259615) (lf 17114259615)) (node (lf 15101305037) (lf 8855491114249139077204) (lf 15101305037) (lf 15101305037)) (lf 140754200461528))) (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1008898681950502936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772246211) (lf 7822338320538517733428) (lf 15772246211) (lf 15772246211)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3293521) (lf 1433745) (lf 1433745)) (node (lf 130304007577771) (lf 1144037459110920216) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079633) (lf 117660227125306) (lf 16175079633) (lf 16175079633)) (node (lf 15906676909) (lf 7305676349792728727578) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282290327) (lf 9150539909450900865052) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061472918) (lf 136355146301546) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007667)) (node (node (lf 8117414157133615890572) (lf 13690830859) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 100067101294636) (lf 14161600707) (lf 14161600707)) (node (lf 17114603743) (lf 9150666042126304673878) (lf 17114603743) (lf 17114603743)) (lf 1941725))) (node (node (node (lf 581639) (lf 3375405) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 1035926877187244056) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 9150548929844295155764) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143297191) (lf 6272613637970259607564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 94568469331996) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 9150548933142830039098) (lf 14430134467) (lf 14430134467)) (node (lf 140203907735787) (lf 91266444738596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910025) (lf 94560952975371) (lf 1677910025) (lf 1677910025)) (node (lf 1405189058061467672) (lf 9371981903129110954012) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 14564384981) (lf 8855446073854818779212) (lf 14564384981) (lf 14564384981)) (lf 958517)) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 136350985551916) (lf 15369674949) (lf 15369674949)) (node (lf 53332690018385) (lf 9371999957110039068772) (lf 53332690018385) (lf 53332690018385)) (lf 17249067249))) (node (node (node (lf 352267) (lf 3522869) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1144016568389681176) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 116560447045686) (lf 6375989323) (lf 6375989323)) (node (lf 66527500738601) (lf 8781442889593360089100) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3228009) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 8633886960198017777692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530389) (lf 139651667968076) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 8191264189316566958122) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537361555) (lf 1080949681536499740) (lf 10537361555) (lf 10537361555)) (node (lf 4094074909) (lf 112161460944936) (lf 4094074909) (lf 4094074909)) (node (lf 122060556353690) (lf 9371909876321398472788) (lf 122060556353690) (lf 122060556353690)) (lf 16712130791)) (node (node (lf 123156108116112) (lf 1117009264881107028) (lf 123156108116112) (lf 123156108116112)) (node (lf 14430101703) (lf 8634040091381441675308) (lf 14430101703) (lf 14430101703)) (node (lf 8302034753247350751392) (lf 720657312494387220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 774704900767711256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118761216049288) (lf 8633913994989921583156) (lf 118761216049288) (lf 118761216049288)) (node (lf 55531981545509) (lf 74773770305544) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (node (lf 33538124898341) (lf 1117009263874179096) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078755344) (lf 9150539923744552026166) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1071986469458690218) (lf 8191291198819703324692) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117110136283269) (lf 3391859) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187621) (lf 139648446742556) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 136354475212896) (lf 119311441649815) (lf 119311441649815)) (lf 1085498367919390896)) (node (node (lf 88521223397517) (lf 1144008871808172043) (lf 88521223397517) (lf 88521223397517)) (node (lf 139650460401822) (lf 9150611973642008690728) (lf 139650460401822) (lf 139650460401822)) (node (lf 14832738461) (lf 9372026969911710318676) (lf 14832738461) (lf 14832738461)) (lf 1007709))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 1080956277062172696) (lf 1384489) (lf 1384489)) (node (lf 51132727140427) (lf 8633995059783214399540) (lf 51132727140427) (lf 51132727140427)) (node (lf 61029808365639) (lf 7674512144379207122956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 1144040757645852696) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966672) (lf 128655343566906) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856929895) (lf 972865486348124192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421737) (lf 9150548916650155622428) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882133) (lf 139654620758136) (lf 66526426882133) (lf 66526426882133)) (lf 111830139851395718072385586)) (node (node (lf 6375612447) (lf 15033491552) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8633895976193365557292) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 9371972933313251541088) (lf 140202833862863) (lf 140202833862863)) (lf 2089087))) (node (node (node (lf 1630343) (lf 3506477) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 12214255640) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 8855464075059188760628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071983720075411622) (lf 972854491231846412) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456909) (lf 3490145) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 8412490002516081475612) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 9371972912422530613306) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 93465468026916) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214797333) (lf 123151744958475) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446281258) (lf 94569274638376) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101272277) (lf 8634103159368411021388) (lf 15101272277) (lf 15101272277)) (lf 2007221)) (node (node (lf 53328528777241) (lf 1008918473160097799) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 8412634126500250615852) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332555735073) (lf 9150666050922397696102) (lf 53332555735073) (lf 53332555735073)) (lf 17248952545))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218878664867) (lf 15033171992) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 126456051843126) (lf 7449862223) (lf 7449862223)) (node (lf 13282196226605860044840) (lf 8191327223218675843084) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 7822239228152575868956) (lf 132503030849705) (lf 132503030849705)) (node (lf 9002984002601856041108) (lf 126458065109076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372022478413690945710) (lf 8191291225207982391364) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12550627475) (lf 11275395112) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 125355600674856) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (lf 17114783959)) (node (node (lf 2886000675) (lf 1117010364392734806) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 8486529189186280128556) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746396616225063072) (lf 134704670769240) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260681)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 1026906483658555416) (lf 96218610196643) (lf 96218610196643)) (node (lf 12175328513094859710474) (lf 117659824472116) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13134604253569890156580) (lf 7453277314084833198088) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647179) (lf 3440973) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 1035945568885194776) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 9371909859828724056118) (lf 15101206735) (lf 15101206735)) (node (lf 16175177963) (lf 7969714098252183502870) (lf 16175177963) (lf 16175177963))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074901) (lf 8486421093999130017820) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068487) (lf 131956697071716) (lf 135804653068487) (lf 135804653068487)) (lf 974965)) (node (node (lf 88521223348365) (lf 1008905281637974068) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 9371999924124690235432) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701855) (lf 9150593984532266614870) (lf 69825498701855) (lf 69825498701855)) (lf 1711434936395464764))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 954857684640038936) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140421) (lf 8265096207105371308084) (lf 51132727140421) (lf 51132727140421)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837191354318982) (lf 3408215) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486540) (lf 92369446043676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 9371864826031473524794) (lf 5704933395) (lf 5704933395)) (node (lf 61030076833839) (lf 792721502327144480) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 963870385950048390) (lf 3359103) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120623145) (lf 8855446047466539712540) (lf 8120623145) (lf 8120623145)) (node (lf 66526426882073) (lf 8634031101774372962380) (lf 66526426882073) (lf 66526426882073)) (lf 2023651)) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910645915652) (lf 112161729380396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 14967038111) (lf 9371981940512506298464) (lf 14967038111) (lf 14967038111)) (lf 1720444884832075870))) (node (node (node (lf 9740061023700435124228) (lf 3244337) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 1008906378532012056) (lf 7046766601) (lf 7046766601)) (node (lf 8707854107422429315212) (lf 8855473082258443518004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243941) (lf 7453250294686092181516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 9371720694350722990108) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 9372062984415078187066) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485287) (lf 1071953475719790628) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 48930482233353) (lf 131948911722507) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107355) (lf 98967321215016) (lf 12685107355) (lf 12685107355)) (node (lf 14967087307) (lf 9150639015030982262860) (lf 14967087307) (lf 14967087307)) (lf 8121147479)) (node (node (lf 10625756950164884619280) (lf 1080976068271767563) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 12986944727638820388896) (lf 9372063014101892137072) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227907))) (node (node (node (lf 112711552868493) (lf 3195197) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 16107044888) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 139650191573046) (lf 16040730831) (lf 16040730831)) (node (lf 13355992209000575549514) (lf 7969687075554907602964) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1220629) (lf 3539307) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 102265050841116) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232775721031) (lf 139652204838996) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856716849) (lf 1071975465952804952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236557) (lf 837764092583575563) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 136350717116456) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 8634103163766457532500) (lf 6241820749) (lf 6241820749)) (lf 16577650871)) (node (node (lf 124256223805603) (lf 1080987064931844192) (lf 124256223805603) (lf 124256223805603)) (node (lf 13356277897) (lf 9150620983040286703660) (lf 13356277897) (lf 13356277897)) (node (lf 7181492323) (lf 6272523563778688778248) (lf 7181492323) (lf 7181492323)) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p40156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217442450698d62115a1fcc05707f1403e121900ea0cf1724832c4cd0ae5403e064900ea0c70cb4421489991022262830c4a508ad2076496881ca0bf03ac0a2812aa0bb00a41ee505b8396413282ccc11068e29a282bc1c1017d415606e826120a70b54184480785be1bda054c80701514146072904f88f602fa826c0e5209711f405f5045891202fa40ac4af0bed201606e80be90030124054804910022014496891f0fe2205402d90450255412637f8492a08f12bc38e5045846e0cac117504391121fc23f2c04900e21f947e5504181b2022281fcff303bd40f61d190169f6f3edc0544f8d859a3e3281dc5831e3940e60729034a06f222c44ac92f112940d616980bea06701240548801125a1fc402f8005202140c617e80bea05f010c0454fb981523ee4096502d865e0e6a815c05505aa02fa814c4a90e39409e2e58494a04b03842fb5023894e02fa7e5c46500923f2a810c04907c5407e25680bea03b0b7c146405d8092001c02e480b901602a280dc0430111406602481490259405e33e8420a02b174c29747e180921f82809c8010151018e0248062a0233e4410b500f829e210a7a7cf4f05dd245e49a89170e6d4036024823d0066016a805c7f510bd3e1e7c38062a013052406382430592210a803c04900b94016024803500b9400e2e984949f431be4184484380923f0c4668843042a00440028fa09f8701243fc88191f853ede7db821aa0030b6437b4fff80a6073c289813c91272204449452f815212542978800901b0b64389403180620124063817d00ba20340844ffd9fc6076a7fdc0ad060109ce03782729ff30b541804ff785860b04169828c9feb250c43cc93510f13fce7dd882e9fe3041c67c4a5183f20b6c1464a23909a2944622810315dd21364268101020a2caa426ca95020e288a3f1c84d002e23343f14fef85aa08ba7f6c79f124624d44994feb8aa217c23f6c7ed1175249649389249013202405448c3918623644a448b5926a22d23dec7650b3a1ef27f4c31106b1067e06a819e927f250449f8f76901b203449787f280d3036c0344fe788fe02fa3f3c0d30fcd3f960568910908f24b4423483f923e20fa7f1c82f0feb247c3fa4fe1809602a47dc813290ef250443b45eb81c617ac0f64fdf909221741764fdd9f120bb27edc85b05dd3c7639b879f1e3a24527eccfd50f793f5e3a48f771fab1e7c78e893e9fa73c1c46d4f9b8e6e3e6c46d4fcd925e21227dbcfb7107d3ece0268fcc9077010c04647e7807602223f2c89301521f9c40547dd9076210c3ee87e50fe222447d9488d900a02a23f0c0a9100220143ee87e10fe222347d9cfb300bd3f4648f888c9f9f210c46688909f9b07dc10b4fcb87460f8a7e4c3a30a0e0fa27e3c2dd05193f1602580c904b2053c0548801100a1f743f087f1102a3f0e02d800302552176497885c9f83070c1cb4fbf88f202fa7decfb901513ed67da80a89f77247c40a4fb9902a3ede48f88049f6b201c7a4812a90c71f944314fb3800e0f8a0cfc19f1221204649688109f63012c01980c70292016c7c3c0a91f0e1fc2411c90510453ebe0e483969f5b0b741cb4f9d9f3a20ea7d5c1b902553ea6496883a9f4f0144034481f925e207a7c2c0ad1f0922264968888900702a440f892f10053e9616b83969f4703c409d4817902e24144204fa18256016c7cfc8111f3b24b43f84f9b928224527ccc7e510853e5e05e83969f2b0b8419a4f93928623de49a88f69f23210c05487e510113e3e16e82889f1b07dc10a4f8b85d63e26054885b1f0f24b44004911808202223f5c7eb12213e1605783969e131d6c3dd87ef9e121e123f4c93f128a1fbc3f4890b11d21c1412086409f0714dc5e14395891a115a1c9c39501720e4a7c0c7550792164c2794f7f83f61d123f6c7ed12553df62be81d70bb93dee03e84609ef30edc2304f778eb63cfa433c93510cd0c9e3ab83269eeb07441cb80bd0b913dce3a887d30f0d3dc62ee874d0976235445b84e49edf1d9c3de4f6d916a24d44694f3f8f221ef2434c79f1e7e21a27b5c48d0e25246648c8736904f209c45bc927116d3da63a8876f0f113d9e07083009ecb1d443c348bd928222f27b1cf5f0e893d8649388689ebf009c01486129ebb165c03e81e303553d6e0fe82df050d221616e82848fb70b6c14343bb8776005c442892d0fb53d6635185890856115a7abc7910f721c0c49f8941121518963a986250f5e13ca7aac7cd0f113d4e290851b01f91e3e3ea878e9ea30bb47a7c83b125a216a7a6c37706c5079e05880bb03cd3d2e4478f49920a205a7a3c37506493d1605b802c9e871d2c3108f418f3e237c79fc927126d3cf6389871d05b23cee24580be9e73163c22e4f378ede1e32464c92d11913cd6078811a9e67163c23041ef815602cc0f541e983de02b40f44f31979e0ddc65d4f2f8ab61e3a796c7510f1d1e2e3a8876d0f153cae07083069e532224297c92d114d14a629787410a513c9e3ab862c9e4b0fec2944f238d621cf4790c59706fe1ed278fc5970f693c764a089309e370b7c1444f1983f20a1278bc92311bb24d446e4f158f3e215448989389e271cf43588f118b1e1ed2787c64f1e053c3607a80fb03513c2e24f84b1017d3c264908f07928224fa782c4c9099600b2781c1f905b608d2780cb730a762dd23c2c7490f09) (ReplayFast.packedGroup 6 0x447c25a85f2a2431b7405f511f83c6078405f511d90aa21ea88dc2e50de144660838190a22f2164153511586be1ed2889c5570bd944461fd84f2a21f0a0434b4fed9fda1e12886c30f06b5442e038806b22014426038806f21f9441e08a8326a20b1a143c29103924a23e2880c48f088d43fe23e84b5017d43f62fe8684a1f7045427a50f9890a1bc287bc04d11223f447cc888d001a085a87ac07108e22362879c0d5017d43c63d887b308ad43be2c48572a1db0e8c875c3e31263410c02f47fd838a038c82540c38096141c49b8f4b026501e601b804b018601e449888110ff901e60c38078a1d300d4064825d00bd439e3048694a1cb00d41f190e3a086401a870c03b0115437e23f86f0834f03dc0d350dd8b7613342b650db838e03dc0bc50d98d62117a2fac6fb0c621b1a2f7c5f50f4a17ba86bc4cd0b0a16ac2b650d581e606fc0ca8178a1a71e0c33b50d182f203ec2b64fdf852207d47ef50c78fa2431a867c6191ce141b6308906ca19b19143258744a19716543da50c98ef21f2a863c5510b6617b21d7c3b1075e1d12862c89307c1430e1be8324a183163c22b4f9d9f3a085a85fcfc9042d42f61238f8ca17700cc03050b98db61f2a85bc1f3201a3e7410a47ff8ffe0862434c869064542d602981cd017d42ce0e7813aa1631a8c34d50af8c0618aa856c69f0d9e1a62855c39706f20d8a82bc2d906011c4602990568e1f1c4438787b4a1531aa43da50a783a20e42852c5930f69428e16b81d12099203e0e8880ea1430c94091509f8a9e13147c0509d873e0f8284dc6d1017d21fe3f5887ea1330734029906ea12f085c84ac01507c5424624590909f9f0cac10d4f3b859218cc37e86c6901f0b9479d47ff9f9e0f9a084c0790212203c3ff50938d3e1a6a7f1cfe303b942463e49088a11f0cb47d5508d861e0d5a7f9c5d10a0207747f9812c9ea30b2431986fd1ea2085a1dfc217107a2114443889311e60efc1f285370ce9422e2838132a1130b9437a508786560e42841d08307210e961d283f8a10b18bc1fc508385ca1f2a840c63520ff0e7c1f1507d88f60fe283dc6a505750af6172904485730af43d882b8a0f3129438e4fdf858e3f7c13a5077907e22aa0d0c1a1011141d635187b4a0bf1f241728398a0a33d0430f503d86a20e42810c46711b1406635282bea02f3e7c02d43ab87560ea43a2501380b63e7c7d5478b8f9a1e2a808c7d10eee16cc3e548398fa63cb2105c20b1072212a804c0db007a3e9a801c93311ae176a7f4c5e703d93f660a48faa9faf08547cc87f900bd3f267e783e29f6f1e0c1a74fb18fea017a400c05510013dbe02690109e5f01347db4f098f223f623f2c46d0fc91f7602787dc928306d47d8493d88d2400a49dc071202d24e6038903c926f11bc7e4403181da00c249ac7911fad24c60da905e925f015c828492d836a4062493c1b52011247e233902092331e547f449138f223c22484c7911edd241e3a88f2e80bf012402f405b8092016a030c04900c11a0e3c986828d0b1e4c34246818f261a0233fc7930cfd187e3a5861e842b013410a427580de09d20b3c06d02cd05a6036816887cb013c1f243e3809e0f8a03cc06b00f11076038841c87c3013c1f043e9809e0fa21f3c04f07cd08660268218843b013410e4217809a085a10dc04d043504ce0258132825b012c096412f809604ba098c04b026104ae025812a883701c420d441f80e2107a191c74f0645139e3a684e689d71d3427544e98e9a13a2272c74d09c9108603884208f731e443dc43578f2a0d5a1adc79506b50d663ca835889c71d3427147bb8f221eea3dfc7910f7d18863a586208c371d2c30d461d8e9618723c3c7510f0d2416493891891d3249c47448c1924e230246fc92711bd240649a8930913b24d444e4851926a214200bc91f002d23be48f88ee9073247c41c480f923e203a46cc92d2025220e496890090fb220c43e486f910621ba42cc88310b120ae441882a91af236446b48bb91b222ea451c8d9114520a646c882891f7244c47d48eb922623aa450c9131141238648988e08fbf25043ef48f5928223d2472c94111c92206440890891e7220447948cf9102233a463c881118d22c644088b0919b233448348f1919a23c243ac8cd10e9232e48288ca918b24144624873920a21ca418c90510610dce4978372910f24bc4434837925e20da3cfc93d0f3d24ce49d879e926324cc3cf491d92621e7a48dc9390f3d245649b879e8e6f247439b487f92361cda3efc9150e6d0dce43f8372802f1f7c00b4ffd818e01247fe4f8d809a3e327d5c0ef00963eaa839c0d300763e9a7f7c0551fdd1ef63c887bc80d301440344f558ea23d523c7c7510f1d3cde3a88f368c4f1d4c31343298eae0ca2787c0551e1d08be02a822e846b015411a423180aa08c2119c055046513d63aa84f48277014c09d414180a605020a1c053028504fe029813e827b014c09e462d8ea618b2314c7530c5118ae3a9862a89f71d5427d44f78eaa13da279c75509e513e63aa84f8864b1d5c19247898ea21e223c6c7510f193dce3b78f729e8f1d5c7a34f0380aa3c0a838c7d10f6941be1728fe69ffb3ff402d4fa38382014c7d1506d8c1e00b242ac91310a9069e02981c1027506960d387b3034941ae1bd86b105751e1e2aa87710f0d217606682ea9093)) (q (ReplayFast.packedGroup 6 0x1d5c4b152cb8bf6186a32dc65b0e7e195a964c1b51c454b1e3ad87b8a58b10ac34a52bf8d62021c2304f1f8eea3c7a05bc0b7004a4afa961c3a3083503be0dc80eea583082431052b9816602ac0f692b8a57f1aa434f8430a1d7005400290eaa49b0c3492652bd8d4e18aa95cc05300a24ae295dc4bb09c543961cf90e49c0f054c70352b99cf64ae40ab8e038296380a95cc0531cf60144702ce07028e381273dc15d02b2053c73d52b7843a205c09951b586fe46d278fc05700aa1b5432d496386fa3c7a4a6c96312993d563b68f54a56b180432c52b3820a46b2107c1f31116224441b8f9911e2083c10c833b0ce94ac613092af9f4e0074117405d8fee223c02e83e0a55b1a443498652a5570b247b75063829e418a3eec7dd042d4aa63a181fea54f07cc952c2d1042d4a8e2488fb19f6222aa85cc7cf21714a8637086090ca540b6170902ca53f02c405787c90ded4a761bc8f1ea537012c0de8808a53303540cb8088a52f133c94ac3b50e894a4e05583a7008a00b2948c2cd04391c5e38b87a30e354a3e07c851d02854a360cd8122a517162421190dca5134a143a24feba0220b942d987d11fd6070c943c5510bda476c7855285890a1a34941c3b5086144462d987d10a9a17b426291110a4d4a062558a91a23e49b250fc91b11f619fa4b3c4190cfd25564aa8967143e041459349678202041c5484955949a2bac0818c40929b25344aa810712a1258e9408963020a259a940c1030202267293fc053017d49f62fe85ff1aa9209e03b8371104d49ee36a92798eea1f2a93bc75d0f0949d626292738efe1d1283ec41320fa105a938c5591f0149be2fe861aa4db16442f9526b83864742934c67f1f261ee2933c75b0f09468e2bc91a2a4cb10ac22f52638c0218aa930c8a311c5497e3bf8526a3031ae42fe91810cfd497635b85ff0cfd496e1bf86b1010e0afa92cc3c307a600b2413c193104e13a282ec01b20b9495e0218090a4ab12e478e525385ce1c12928c8df121d3e767ce805ea49f22cc45e850aa49b1dac2ff8f1ca49715e43a68311240949261028620a48f17ec3a58f1ca48b47542ee5243a2ee46b28bac55b1ec9154e2a99174a4833c1c3dd47378e6e48fe45d84e2a47b1a9c3da523b8b2e117291cc2e7054948de35a87ba90d7238443552358b1a15348aa523388e21b244668808a4631e7c4158190a45f17f430e522d897614e4272522b898e15ca914c91b0fd61c0a913c27106b61a04912c8fb10f5488e48d88e10c35488613885ff2439487e47d8680a1db11b4876521da2521a0290dcfd50f7548163ca8369240948662d985f08fdb1fb42725217920a251290ad1351229484e8bb84e2a4231b3c38c520f8e921e1449188dd12021cac30e520d830a3942905c2db03f208c2904c791240f1af4480894323dd48161389203923a21dc1ab520183fa1d128ffc7a70f4247f63a281fd06c547ee2e480ad096d47e623683a307d240dc21051f78bca17228fac0e5096d03be0778fb8a3e710c477cc58923313b1e2e785a69d8b3b142e785d91d8d3b1677c85d31d8947c60e4836102f147be3b187baa3db03848f5c1c3017d47a607091e7838a02fa8f2c02923963c1408d493f927e24828f1c3eb0059476e02991daa3c3133489c50fb8b22153426290faa3bf17f430f4439887210d471851dd8e0a1fac49450e3a1c60f820a8ce3902a2388a8edc0570a51476607180d51c6d24c6233893107cd3f7e33e8fdea3af193c11a51d591ae24ca8e9c0cb08ca3ee28e8c2dd017d03ae07580ef1c493ee60258fb8a39f07d414c8272a39b1f443e551cb8c1647263be8744a38f02c405787c90de5471603f82be90930b1c175884904e5470e16381f5052209d28e0c4750c620f8a8dfc6ff05dd46f60e380f702853ef60da8fbd026146ee1be8326a37307241b091b785ba0e42185c36111090ade15b80d701190c0e18580af060546d62cb8087035d46ce3ce91ad0b3a22cc78387b8a363162c3da4f718f3a14d47b851af8bf618728d6c4bb0a6a13928d5c64111ca236a8d1c4bb234546a63ce85350b3a1ef48d3c5dd234b235c4a4487f90fe1c128d1c5350f7a139445b8944a34319bc3c2519f8b1a13ca8cec77323371f4c3c45199899a15ba091c0f302f10476091801b0239465e35c87baa32b13cc8c9c7430c5546462638f80a31f23ec8a4518d85ba0e628c5c5ad0861462626384f2a30f1a7c3da518581b212da8c1c7411ec9460630d917f91be23e28bec7d30f6945ee353871ca27f44fc224517981b202328bbc8bb126545d63b88f64a2e7161c26384f4a2e310ac86b516f8b2645b61e484f8a2d722d446e861b0e62138a8b4c3b722a1459e26384f8a2cb1624043916382e206b28b0c91d11ea1a0a8afc77f0a61457626284f6a2b703842f681c51e7945663eb87b4902b1f5c40a5157923623ec3425155898a13d28a9c8f5109d45462518f58a29f155c279514d87aa18aa8a5c2811e99452635c8682a28f180c34a51458b1210ac2b651438b1644e28a0c829126544fe47a889aa27b22d42ce88d30bb544ee1db84f2a27305c42b74625879e189289bc7b10f4e1c4a89ac8b709c944ce1e58460a263221c454512f876e186a896c11309f144ae3038605005944a647a891ca24f131c2b6503185ea40c2892c3770f69448e36e86db017e) (q (ReplayFast.packedGroup 6 0x1c4035806f141e156c353836d0471257e4a7932301212576036806f2219253e02091668e171ebc3d19112856f02bc0588287005610c20c3c35b1336214c3d7807100d601bc4a78187141e156c3538239940608241538857114611241db83b913d2131c279855912b9061e4cd835b129e0adc0c3806f00e23b440358e5f0e9e214c4af84330e16024402082388e1701c4037806d1d6201ac72f819b04730c847464187856e266c1ad898f0d4e1d3c4a7895f00e201ac3ed8239015e0a2432b82ff01ae39c40c38e55047e25d232bc6a700e201ac32b89811ca9195e353806d00e2034c1b089788473266c3a7835b129e257c3ed82b7131e26bc11c806d00d601c472381cb0fb6061c38582d31ce239cc1438633004607f44e09035090e195a11cc06b00e239540368e470396061c3538e69047225d4738826700a226cc73987170c662704201865a9367122c16f80be930326f44c049af90a626a6219808d003a265a4bcceab1d5226a4133897592f208244ba49a9935238541218ed8935308e411e8e1e856f266c1ad874f10a6253c4af87930866024c0078001013e01b4038806b00de120c218802b003e0eb42b489971c863a9c757808d056e034c7568e0b049e017c3f8888907c617fc8ab499785ba0a1a4c9c63b0cba27024c7c74f10a6253c4af879308661acc4c2c91b12fb01c4035806f114223ec2248685076e17e4314495f8f261abc3558a05225244224a7c36d0ab6214c3d7807100d6257c4c886a71316442447e88a308920edc1dc8985098e13cc4a78559068e264a4afc8530f5e01c403586af0d56281488488fd114611241db83b913da131c279895f0ab20d1c509455b941e1aac4c7435b9336156c1ad4689891e176a2adc9af0ab6214c3a789c50d4a1a844be885710aa228c88589570b5e27543c8891a8ab726cc35289c486b7266c2ad8a0706b60d9c4d4435b8ab6281c4d7806d00de27144d486a50d420c3c4be911d06b5156e42987af0f4601c403589fd0d421a242e589970892111c246855b0bd9265e4fe86a10d4a26bc4dc88a510b225f6035806f13ce2602344c9fd0d421a944d789b90df2214c21987a300d601bc4ab848f221622944508859132e1a243e589e712f9281e4d787b10f5e05c42b883630d1627124d9c36d1301156e4d983b90ab527f64d789c48d131a24038806b00de1a1c3728eed230a397a4f3c2a7137b08244de49978e9e246c3c8899693c31d3c3ca8367123525fe1b3836d12fd265e035806f132e256450449b986de0db44b686a512c126d61b7836d12c1256610482a68ab7156c503834712b12576508834712b9255e42987af00e201ac03789fd0d4a1a844c489f906da08241538857114611241db83b913ce131c27989e114020d1c4ab49af90a601c403589af26322604357931b11fa228c8858449088e12344da932093671ebc3d189b3137126d64299319135e2604357931b11fa228c88588fb128e16644ea86b90f7226e43b285ab13694c6e038806f22124524504531990a626bc98c86af130125f63b6877913260cec4be531990a601c4035806f26321a1447e88a322161124223848d26364c864de932113714c8e0b892f2a6430ee43d787a3136717b42ab89b2a63716bc4dc53198bfa26f288bc74f225127862ad89f9077215644f349af8f261d3c038806f06da4584038806b00de3c5415286ff130f246c450844690a7214c35689ae90a726f4035806f10a6261c4c186a90d46283c4c889dfa21208241b689dda22e23fa4c1c98700d601bc4ef89830d3e08241b689dd054e454c88449878d561ac44ef485390a6261c35889ae90a71d3c035806f04120db41538859263201bc035820906da0a9c42788f52212214c46f87a30c3a197c33589c11ed2284435189e0930f1d3c3d189830d46263c3c991090bfa23e447d88df116e261c4c9866b2635261e98e89850f0e261c4a7931f820a48b298ec4c724e14c6e48d831d0c394c66395879ea62f153c27953158aae131c8cf53138cc608148d7531185aa08ca0d0c0d5034143ae8758218a61f180c3508626a61b03243ee530b873e0f923eed0eb0fb94a460fb9290a6131ddc26685bd0a4d4c1e2de9198a60b0d9c5225303995a0dac583530186d62c22669c66b0cca334a906c3b923bd3a961b78371175905f60be920d1d494bfe2c684f4a5fb1da43af87651bb14bee07280e10bdd4be63be86010ca54bde08391a2a5eb176424a50e181a6438279ac03d1e694bce263856ea5e3072c09152ef8e8a0eac976c60d00591fbe3ad87ef0f714bae1d0843508351f6e0fc87da877b00e430c83bca1930e5c8648390a5d30dec19252e78d46183c2148694a5cb0c043558308a5c703840f281ed06020c2496ac59106fe1f5c96a46ef839a0e62376c6ed017a1bba969c281057546ae2fd91af0d7646aa297c7010a5d27ce29c853d0a7e35e24f1c9f313ca14ec4f149f38a8214dc4f952a58c764a928eac1f325a5396e8ea85de9c9306d40668fb8830f01ac0388e5a82fb061c0be8e48a5c306f496fc50702594b762c4845c93ef476c4fb52db8b2a455296cc74309f118fe35d863ea5af07dc7b74fb3859a3eca85bc23d216d4b5635587b4a5a708e4955500d829a06d40ef4fe39fc64032968c88f1fa23d24446800b02594b3e3008626a59b1d0c39f852c92c7) (ReplayFast.packedGroup 6 0xdac5714e538e9a309c727ca531845392e60e836f160d391e6208c451c8b1d2c529494d929a27d2721c99906de2592609c361182539066908e1f867631d26c8c2df0e29304e2118d911825387600e801b051a02e40bc4d91815e02b4146802702f132566c8833b1929385607981209c1714ec5464df5965e0cec57b49fb879a11824cfc27902ea02fa4b4c9fb133e25a44f28793141d305e67c8a138f26284c67a4c1385ba47c40e48021017d28566208ae718263114501874b0bfa0dac8ab4a0b936200b24face831d2a174c74c496f92de282c50a89f5020e1af42ce8e9c94a71e4c509c5fd22ad28461b3836f15fd283e3a6836f020e48c2504cd2f140f0cec63c4a0585be1bca4eac53313aa173c2ec8ec509be3a124eac9d51dee17447614a038f2a1e4c60b49fd8a8214d462749f9837e07aa4f6cc2b13b619bc5af49e98f2645824f3c7910f2631924efc79113bb44a48a449db9856309c6118c2d24ce17f4881868493ab137c74b85d11d01272e2a0854314a5209e2c08826938b032c95149bd836e3fca4dcc0cb25e926d632f91aa8c7f1d8c31f405d819601724d7c24720c526b61b49226935703448df49a98eca46ca4cdc47d23f5264e2348ec69263032c49840c3837a030a2fac4750be926461228f50931f0b2480747e581961f924c4c6a525a5261e2bc92b293070b549584981837605a24bfc58924c925c63aa927492db0b5c8f6496b838a47da4b0c7d1243125761bc916492af1f5c823493d8d5241e249dc0cf127924e6238893a926f11b449c4155809e24da018c1550061253e2c6914e920f162c4d7487b8b0e4c8a42bc46525d5214e2cb92be909f070409e483b8eee444238dc1cd20591c2e32f91ae8d670b8c8eb468b83a2417a32bc5792359156e2c591e08aa71f54483435b8d42451a15bc7d50aa508e63e7927a84071a3c7ad41dd85b63c62049c08b0086253a035c0930f3a266c3d787a300da01ac03786ab0d3e1aa435382390b060adc10181dd1c860d6c21884790ad21aca1adc1dd0d561a7c354899b01261e7435382390b060adc101857b00d601bc1d38e5d1ca610fc7308e670c3212bc4fc42038f5e063c1018483086200ac4cb42b780d601bc4b689610cae25aa11cc6a70d521be44c189da83bb1aac34f86a903ba02c423c84811076023401d841083bb10c400f83a7075a02348bc80d30821065e355869f0d52063c0cb80b11316023a0cbc6ab0d3e1aa40c784311316007c048418f856e26140464093831e024c34f835b0d4228144cd806b00e201bc352899106da082415388590e9e37d43cf418f81261a2c34f835b0d4228144cd885300d601c403786a513220db410482a710ae228c22483b913da19ec036818f0ad23a9a0c7c07100d6214c037899106da0a9c42b88a3088e1234427887712ba26b4414870b12ae262c036806b00de25c40c785d31da9024e1ad899b10a610cc3a782390f26065c049855b03ba01ac03888530d5e281472a910911fa228c86784488ab701ac0cb80710126266c72a86a70d562602049c99b06b608e43c9885308661d3c2ad809303b9061e21884c7016f0e9c27c409393360d6c2ad819710a610cc035806f0d4e024c05882b708620e9c1d68e5310f612cc033841081271a9c4cd835b030e156c0cb885308661ebc3d1806b00de024c10180b708f21ace729806b00de39840368e431cca0c8471681951c9e17cc2e98989041227e205bc19700de01ac03687af1336214c219818706b6156c04982031c8602dc35382390f4601c4218898b02d60e9c4bf80bf1cba394c359848d088e399c44d861910ee25744d546b390f60bdc3c9874f00e201bc38d86b522c1080e036806b0fb6079c05e848509020a1c14481fd02e215bc7208e4b1c8a1d044c941e7886200ac1d991390515024e4cd835b0ab626d44cd835b04721e4c429874f00e201ac3598093091a261a049c99b032e0d6c0c3855b0d4e080c035806f1cca214c2198e6103ce007c21880931bfe00f472983211c59079e0cb806b00de266c0368e431ca60c8471680f30231024e049800103ce017a101c06b00de080c72941e78126027c035806f0ff622c424a893d0b96079c7274985803a007c4bec287017a10c2359c99b06b6156c3ed823910a610cc4be80bd05be10c41d686b292fb1f6c4298433050e00ac218848509021ace3c9807100de196c4e091170d6525d63d787a30f961d041b0856e90f7080c4ba46b38bfe1a12159c63b0fb9065e4cd835b030e08e43c9885308661d3c4c782b3032e07764c886b306da26120cbc19701b21ebc3d180d50be6035c11c82b300e201ac03786a703ba3bbc7768eb90ba626244ef89f88caf442410489dc83bb02bc3ed86570511065e11c82b310a610cc3d7808f032e2644359836d12fa21ec4ae89af1359065e4298433011e1ebc3538197135e25fa0cbc433011a010401d808f02f61e4c3a780930002026c036807100d601bc4d48eef1d623b4470e8e8d032e080c75c815500b61fdc41881dd0ba6261a4d7c1710ae10ace429807100d601bc35786ab05662814768910911fa228c22486191de1263e4cd835b10a610cc4c780b101b2034c21883a7075a10424c7c8530866156c41d808d003e00ec2188479090210424c5c7b112f305c41b14203840e080c4c5455b8d56272a11cc8530f5e)))) (q (q (ReplayFast.packedGroup 6 0x131c0b881771d1a0064901c5930792046427c4e8d82ee09f41bb8593133e00b403f83d71d1a11828fdc367195944263c9874d122a3a6445b85f9221147de1b38cb8a3db0d9c65e51e1868e29ca8ebc33b18dd46fe1a38a82a3670d1c53f51ad897624128d5c34714f9463e1e58852a30b133c016517d969234828bcc2290cb539563e892789423284472a51658ef6149a8abc7710a4d453e11d8640a29313a48a3c8bb11c545061da83a70c5536461698d90a27307f43135135890a1c4a894d105185544760838b10a22f199493b51118e861cfc293510d8796498a885c6bb0cca244a884c4e9076e18aa882c36f1629433e74c89150e6244d2846c74f14a62c3283cca09184d418e3008f50a0bf45040c95047917613a281ac5fb0cbe488a816d17709d1403e48687029fe717fc74c4d8f8ec61aec3dc4d879b0e363a7dec7710aaa149a7adc0e506113d463b786529e470dbc5894d878d76361a78cc36f162d3bde35c86bd1b75362635c86bd1b112896083810514493bc635c86bd18bd3bbe3d287129ce71d3c529836f1ce53aa60168e4f89a21d126dbc76d2171257685c87cf12b9369e07883349ad72c5458b8d6b161d3606268813722bd35ae35e891299ab45ac4914c658e9e0dbc0838a5318ca348a669c107020a286260bc4a508c1304e7258c1693eb49ac58049d593aa27d25a4c75122f92d167258e4696031f5c2f9495d8e721ed2155c95d0555285616e928123a1284e1f9930893e3334c65c49eb8a8213aa4aec589010e25744f5837f035a15bc26a82c305a60a3400e811e93d72574211816f02d6021c1bf82c313ba0b4c81a828d01c2007408f91b493bb008c05a828c92bb021c1bf8589084605c44ae81ab0ade03d44ee8019023d27764b682c28d07021c1bf858904f205c44ae855b035615bc07a884f0e823c8c75687cf24d6070c02a89508557304c1558682933b1adc6c646838b1215bc3a1868304de1064981899d19f23aa4509499d84de10647548a148557304c34185890ade1d0c39e9199083226744f889eb05563aa41378a1113b90aae3138a110e9a09bc20c82ab0fae294c58048078eca1ad440387b90cb225141ef88c10a112c065088a0d8f261d346818b0d1a1e041c92142ab8b121ed4155893c93d7395413784190c4e27aa4f8c6830b1215bc3a184b904de10644f88a0d0fa21f347548a110e9a294c3c98ea70f3e21f48468cd51dde2c02506c4190b1215bc3a0826f0f961ad4508874d13d127c63418e55083216242b7874304de3aa44f5c74d1c9d267660986831339277e45d892b24cd272614680b500592676613826f14221d3465b8795061e480a4b7cf071d711a0e2c4856f09aa1d0c3a0873d09724664213826f08320ddc13e87b50d061d3c4b787d70fa21f544ce8e4b13be33e24cec427083226744e4802d1da227741b78b0d162e2c545898b090cd614dc4f1c6b9122527263a78e431392274a4cec9c3005a3994768874f1a62341c6968d1d1a5e14dc3358e9692df09f413c842304de26744f18a0512de0dbc588841916162c5c5898b090f7a3e4c8a4496f933a278c3a78427083225bc50689df968a3b4401689eb13be27c25a2ca531b02277c6c24a0d9b2635d46b5859d13ff1d94784496f933a278c3a78427083226945a28ed1024200b402a80570cba28344b789fe941b277c74c85ff14192d163a78a531b6e369c77881071692277c5a24ef18f26490a6d3ca531b46277c6d349e38f9a0e1c4f18eed86de2c54505c33b15e5278e213841913c633e45098ed11415284e3a78a1293c70e1c3e68427083228247788ed1005a273c4f18eed12c93bc63a78a531a423a9c5868eef8a823bb63c989fd8e9e041c90a499d8f9e2674725836f16162c5c584831f23452676211842706ee3ab485a874f083226740168ed113fa294c67a8d231a1e2c340838c65a346340a62bcb4725ee36924feccf9134b34c46898b11020e468c68349a396a24bdc6d6499d80aa02cc4a8c33507311a0e2c4856f0e7a0ddc3da827d09aa1d0c8cc842704de10644a889fd0d061f546138c2d1852452435c88fb128e1eec3ad8765189d1a0e21389fd08321a0c7258e47133a3b4401646838e9a3bb434149a1928e1ef2341c9e7083226840168ed11842247478388f51346294c3418c5b0d72315a4d1cc650f7a31324d0c9a1134a277c4d14ed591f6251c3dd49fd88321f443e68ed51c96309c721802d1da230844fe8c23185630a460f85fd0cd61d7c8824ed59d8610646138a5313323b5401649518b1215bc39e83770f6a09f426a8743233209bc3eb87cf0fa6309c4a88e4b1ddb30b476ccc2115c6307c8d181892351254676184270832294c4a88ed598463b461ec862a92a304844a8802c9d8f12941e58410909b14cc42684ea9393277c4e449dd8e9e2772756c07f1d593b1648288f89d871d243a68c489d731aec8f74eb1837e0792757c1bf017d3ab617e82c29b6f1e4c529891b1b66463c6db4ea79d4e3aae1b78b0a9d530f2c3154ea79a1e1d3c5294e9d80963ef274cc79322ad3a5e3c889011d2b248c9334951a5722542746c0e505853a1688192769d0345fc30e4e73962a39c61a28abe9cd334bc1a28b7a93bb294c3c98d2313ba347a732c36f162127de29985410a6a27da730c9230f09397e0eb8a789cbb075c53e4e559822) (q (ReplayFast.packedGroup 6 0x3a562a0896900320aac1bb87a106c615ac74a92b926072c3458b8b050bfa0ee497b866f24322afa97bc61b1e2e499a95cc3770f261d344d182ab020e0dbc95c8eed251224cc70f88bb24870ee44f54eed86c60dbc083856b0a821e4c3a6877d0e8a4a14776924325ee340c67183b91b854bae45d84eaa5a71d7c68652b986ee0d8c1b7856b0a821d3420c8ec725724afc74b8e1f0676198463b52bf867631fa95cc36f0e9a1d143bf924325ee340c7218d04a4870dbc08387930e9a490c68652b388924ac603982c09d2b3a544d18377185a3b64603833f244f2d7c90cc2fb057545de906926108913b663be8745250a3bb460f8ed9220b167449a4eed8efa14c4197865a9d2b150474a4ec7876a304c218801d0162022c1604e95985a308c60d8c25077219848b58e94986b30cc61a8e438d7a287a609c3b50c2525a6137801905560ddc20c89691c8608e46098ec719f2392c90c874f244d3b1e1c3907904de10647768c2b1d8e2c52776d17715c64414776517784de10647639176a5130cec6365177870e3bb417d8c07067e2d7a776c7cf04fa3bb421880250052394a721c96900320aac8bb8e4319f24b3c8bb826f25114a8e23c9134a513392c20c92190e9e1064913cff319ed48667618ff3188545de3e991658c4e0ed4942843108f21c4a721ce431a5e00647218c2722ca0bec734516585560ddc1a290cf16f5447617d90cf84da43841614e4392d200641558e43083209bc7638b1504de106476390cea213433c58a510585f639c2867c34714313b1e3a6836f020e3a6439891089c87106400c826f12d21d4c8468ec7055630b413e82791346390c014843101760e646c08ed8a11b1f5c2c291249ddb11e424287189d8f1d3474c85f90c4d390e7218e53a4b218b25a2c4d502ee15ba59ac5330a6e2d1459a4d6b88f210c25a2c4cd22c9283649988a3088a123438e496984de00641558377083225a411c8387182628347768239141a2d147228d6b1a5d21b6436886f11761e7c39684e89ad739145034b45847228347298d1c941b2d146158a0d1cca308c61290fd0cc223e446f926f0772306a506c74d141a39146134c138f9e1d443b68b490f9615849444a0d98aa3fcc629496984de006415584191ad61d3c6098d6b04de00641558377083225a4732836f161a2c1487e83b911f223f446f88a3241a1124103807305860bec55f496992d213346b5827904de00644d182ab083228347638fbd9c8a33ac1dc911d0e9e13ac45d89330f2234c2506c969099a35ac13c826f0032268c1558419141a3b1e299852924be1bba729c74f1fe6346a6cdc793219d283668e874f0f263a64499873111761394083908c92d335ac3a7826f00320aac20c8c131ad61d3c1378019055610644b487991cca0dbc78c8b0d16122c143b285fd21fa12ec47c890511be0c6c90649699ad600641558377083225a45a48585141a14cc41c4a0d8e9e09bc5068e451b36041c6838d311a261e449214d9b966a2d4c59084bb0f22366a6d6c2fb0e3928365068d1c92d335ac3a7826f00320aac20c89691c8a394c7638ddd16a2357c6d68791020e0ee425d902c9d8f14cc62b87d70b0a12bc2f64e539c8a1d3c6838b111a6212ec08387912429370e8bb84ea92d335ac00c82ab083225a468e874f04de1e4c84681071a06490c6874d6b84de00644d182ab06ee10645a28d6b169215847de8e531cca30b461190fd11f223ec45b89471b8614cc7b98c251c2b1af48f74dc39836307c1dc92ba9ad735ac4b4c58512d1366e1dc92129ad7106400c82ab04de30ac5a2818b8e9a306c6118c2115c6309c1dc90fd0a82294c47c88fd116e228c275818b089131963bd8652934b167492249a3875a1204218496986ee2d241378019055610641b0856f23321cf43a087430766449421887d7090212144b4874f0ca6304c4d189a51d4e15046328d6b161a198458749a3a20a268c6c18e4519f1315e2a085371b36294c6cc49a398ae37744d18dc298af1d3c5298d3718ae36d26b5c74f182626947538c651ad525a63eb826f12d22d124fbc40f007e10524b4cc23185a309c76c8e4485570ddc2c581710ade0d8c39e84d5076609f489284310fae02c405d8f45010207b40d5401986ee0aac4bc8018929b121437b4747890a0b948e2445183920d8a0f7c6b5143d0066155801906ee108c1b181752502014402b8ec6816b0ddc4a6401985560ddc1b18175084600644d883772431006615584230b120ddc1b181750e8e49942b581651692489c00c805300ae02d470a82c100e611444b4839922be27dc0f7494d88a21c3c15f41ef83de15744a65281a0620aea93dc7930bfa49d67a0861ca4cb0ddc25487d7224a1ce4932805300aa02d44a85265a06247141728718a44f0aac1bb842306c605d490cd031238a0afc17284510e2d1d1e1bb858908460aac20c838b0f9e0e2489287470e721f2c35a91c51c86270c4dd8a1f8f2617f450f51c5a062471405f52038eee1d128b6c34714ed44b692e9103222d43562fc862a816f00b408c80b69cbf397c5864e659cca309a1ebc59307ae44b270ec8f911be49ba4eed0d50be127262c9916c84ef131c2c9856f2432108c2138e1d02de05ac4ee85930792214c27c84a7022602fc13b89c89c3b164c263856f243238748b6d20301e645b290cc423084e) (ReplayFast.packedGroup 6 0x1d344998a1f11461ad46bf83b90892111403b848d175a36463e987129aff30ec61c8c351a731f4c7b44be981ca0c0258cd2370e25082e3a6820b14a509e600c827893df12bc38949519f2619fa341c74d174a30ec1b88c35143e1ad43294279883209e41a88c231836082c221c3711745082e1dc85fd0f261d344998915143e228c46f82cf0892483430d807700ea07d48e7866f041509e63a6897c8317006420c826f0d0609e40c5857713de34e45f4818f08862caa0c7c683031e1f6c4a844438f3a2b4c58c8b27041243f447c88ff11be21648ef8443054d34e63ce817b0b0634e47388bd3185e34ec87e820911fe216415182e712ad322e2b78c878e7a1ed24f7c0190316063c34185770fb625a44a8c1e706f205c42ad81ab017a02ec2b78741109e25420c5c0190d0609e40c589ef17d233e4137841919ea39141b68bc097d300643418985031e3a9c57349ef83160064341827904de2fa43a7836f13de1d3c3ed826f134610646454be988320064137868304f2062c64349ef97d2364c69f89ef1afd322e3c9836f1c8a3fcc8b08d7d0d6a196a643cba706e2391a62bcbdb1ac2321c1048b258f220c3443449e997be322c104830d06451d1e5d583710555062e3a680190d0609e40c787db04de268c20c8b2503161d1c69789e918551d1e0c580190e9a1a0c13c8985031e1f6c13789a308323ab462b8bcb1a6233ac5888d1d06da1e442c5837902e206b41dc89330e8e03fc9754c578e9a27a64f4836506da2efc5e38d91159d27a65298e9913d22c342fc85ff0d6a162c0b88c571a353ab65718ea78b160de40b88d9b823e06b26c8c3b921fa162c0b881ad11f215bc07f88b7097213a262bc65d0e8215ba0c5c019164a1a0c13c826f0832062c6768d2f185634845e785fd077243f4104917f0c3d2c963e989f5086200ac6c8828693eb1f4c95149e58f3e01dc415819283170064341827904de10640c5874d12fa0dbc4f28bcb1a6233ac68e89ef84121e4403b8f15054d2796083836f02f61d3420c879314a63a9c5e38ce70b0a01dc6cd93190e8d25f65d18c2718460dc452947478a661d3420c856f23320ecc62b84310fae489a155c74d0555062e0bd85cb0a82062c1b78fbd25711a0e013802912f90aae5d58c55186e0ee403b89331146112213cc985228210c489c8f4480330ddc00c8577055609e43e7838b224a1cf439c856f0f960d840b88747136216044b242798556108c00c857706ee09e41b1817502e24994341899f933e33ca341c5770af216049328b0a84f30aac21180190d062c9413c899f8afa2c1a13ccb25055600642bb83771d5a108c13c8377169227bc6bc84a913e909e659282ab003215dc1bb8ead08461e5c3cd82790fae3c4c2b789b1133d09e613e827904de108c2138b45083235ec4f28c3f1aea1d6c05f802d133e15bc1c284b90e86323c768830d1ae217f476290fc964b00642c08579055615dc1bb8ead08461a0c58587d71e2615bc4b2899e96372c6c69c8b190af62c9269cc57d0b0634e258dc57f0af2160458d42ab85560064879c9691db141e659785831a853b666708583160d39c669f8583165525a62bf8581160900661bb89690032158c5a44cd5a64e0e62506ccfd23ae307200cc01912d2307467e8377068a48645b8484d840e0aec17d8b7e857f081c15d82fb17010066426838720f20ddc00c896905564c9c426838b057e0e1c5068b1514162b8a15fc58512ba10c401280bf206212d415f90f316012836426896906ee1f3c1c38239003210645068753224a158e2b18362941b283498187930e9a0dbc49988bb020e4acc95c9243251128366158c211846306c61285410772198466a92769387198493b484d9ce23b6400c82ab06ee25a4732874d0832309c69889c319d6344c3c887d70b0a42341b1875302ea34741dc8933141a22ec818884d244f11e42f64ed99ce20ddc00c82ab12d24c9c76c89a3244e2c5c58a8b05161642341b187390e761d4c0ba8b0d073217f41dc932d25ee14cc29b852716114cb63378661157e2c3c994c2290cb14ac692f8e94a44f1e4c1bb8019055625a49938ed913464ca484683630ea605940ba8399256230ac91385330a6e4cae92f8c1ea65339c41bb89691842345c90c834516e94ac69588a0e9d2b11441cc4e7192d239c41bb92191cd339a46134e7186ee25a400c82ab0b96486474a8b151ce22b8a993c0af017a0bd421882bf003e022a76cc56b1e993a563c9837712d23a5490c874d0032268c1558ed918562dfc083836f126622ec32b8d0b099a4c9c299925f066e31f2993c4eb264b0edc3164ed986ee486476c9323868a0d1c5154ed986ee48643a98c2d16be3b6419f8c069db315049918f4d128a15ac4928ed924ce19a461253238eb63d342b58ed90f764c8635e8c249d2b25a400c82ab08323a546898b0b25671e4c3a683771842343c9598ce4a63305945074e9580320aac74a8d2f1cca2c443a68c271a3a34c467581070f220ee449988bb13d53a564b480190556106474a8b1526071e4c3a683771a4233b461592b387720dbc49988a325653a564b4801905560ddc2a08e9526324c0a98dc0d901154c662a087930e9a0ddc20c9227020e0dbc95c8a1f12661ad41a288bb0e2a27ac17d83b916dd4ae61a38a78a44f30b46118c1b0bfa0ee497b866f244d))) (q (ReplayFast.packedGroup 6 0x1f4c2218c071332308c4be8c2b143e09bc35a8bfb067e05d45af84a50e2e30e617f82f7017d30de3bd83f30a4d09e613c8ba5974a308a5d8d32118592e962c0841908861d344aeca1f0d6a1116252871284f3279c2c0874d084610643eb87d3088630b44cc8c23185630843ad8915143e150449286bd070a4684612838316be02fc114806705fe09aa0f7c76d0f95062e0c587cf22ca07bc13c838718de0cec7aa8cfc84f3062c3e79165183a07be00c818b04f207bc4ae8b11083209e43e78b0d159e2c141b6857f0889257657182798b160de4155895d03cd07be0c5801903de09e45d24bab8892498430f4ba5820e0dbc2c0841919d62f2c68e872f80ee1cba44fc3b900ee229213cc019031607bc1c3841904f2227a4bcc48d12d31ad4389489f86de16043a687cf113e111450f86b50f961db4676489f9eaa348213cc793020e0dbc2c0874d0f9e1e7c499886f11760cec5d88e711c3d07be11c87cf083207bc105c581186e2eac62a8c5d077201dc2fd8449113e237c45b861b0cc2318c3c587870a664aec62641ef86a2106410584430b021d343e781ef088a308a0f7cc3918662e943b6837103de1f2a105c58117460dc460d820b1845062e13c818b12d20aac76c4969855625a213cc18b055609e4583827919f209e400c84190f2625e48a0843108f212149678d9119fe31243a7836f123623ec6bf8cf698931e4c5d38c431d8627d61b88bdc92f309e400c8419134625e4624874f13ea356262bcf691af927d63a7836f08321e4c48d88fb1afe358c49988a30f3e216467a8209143e1ad44fa8077088e315c15449f5934634f46a18f5113ea4a0a6b1c9a308322f945f58be7143e1f4c3b786b50e263a9c3294c498f262e9c6178c4118920dc403b874b143e1f4c49986b511463dac223497992f235765e08c058f261d241b7893311461e7c42c8ce100ee111c2468cf50412287c15486b518092ece19d8bb29ab31e4c1b7893311461e7c42c8d4517da361403b8209143e355622382a90d6a315e2468c0585ce1c5a4bcc7490f262e9c6178c4b18820dc403b8a1f12661ad435e88a31886112422383b7091a1c5c32d841105aa098406e830084f3062c155827912f22c4259ac3b9166a2d445a5c74d1266245445d88df0c3e1cc42fd84e3169614cc7b94b358f221d3449989151e8622ec46f86610c3e2d2c3988b3509c525e600c818b055609e45718979259e1e4c3a68419159e0db448d88fb162e300e6bf8b0e92f300640c582ab04f22b8c20c82ab12f22ffe3c9836d160a21b4586497985562b3a436c3b90e9a24cc48a8a531146237c224829924190aae1bc897884f3062c00c8279055621b48a084311a621e445e592a317f633ac0b28bb780ee283a436c01904f20aac4d18419176e041c1b7874d134610645ed8bff00ee1cbc6e78dcd0f221f4c49988a31176112422383b7091a1e1c2078da10a6612ec272472f8e9a08241dc886d08920c8c450872f12352ffe6ab8d5f18ae1d443b989f508622fbe1d9929497b71d345ed8bf9180630041dc8791126622ec27584e90a6612e425d915717dd2ede1b7874d0ac633ac03b8d310f2224cc4518449077234725dac7b32331158e083836f0e9a2f6c5fc8c0307721e44499833b11762edc27584e90a6614dc25c925f17dd0aae3a6841913ce2eac1b88e47055509e60c589a3003209e42b19141086211e42428d91259e0dbc3c9874d08322ed46ac891b11f635546028d7f17fd35663c98d631aba2f7648d88fb1afd2ed623c8485259e0dbc3c9874d176a246c47d8bdd1aab01dc50781650e262fee3d3836297bb10646778d7f19d12ed61b787930e9a10645e8891b11f635fc19d8485175e4be45e4456384f2062c00c8562914b041c1b78449113e229445b882b09d2446425c81650add158e4d18bb50ac62f743a6879306de24cc45d88a30f3e20ac083841917f6355403b8445141e111c0c98165091a074c2b785f309720ecc27284310bb227d46da4d558e9a1e4c48d88fb126622ec3cf886f134610644f48d7f1aaa082450f83230d6a1cd4186871309ca11e429984311e5a0ed46ae8c890efa194a6aacd591ed235524f4c7930f3e21bc6b18d5b13d23ab63b9878897f71e9c3e9836302ca283c03b8cec97bb0dbc5fa874d0f26246c47d841917ba11145fe8bfb1afe3da45fb44458e9a11125eec793123623ec4d1841917ae2f7c5ee8a1f1afe1ad45ec8f510e263a9e1da8d6a97eb1f4c5e74bb58ac62ed25d8c74d17612ed620c8bb506de041c3a687930f3e21bc49988bb1ce2228c415841917ea339c03b8a0f088e064c0b2848d03a615bc8cc85f309721394752c5370a823662738c74d041249ec19187350f0613925fac74d0f260dbc19d891b11f610643d087a70fae0d8c0b28a0f00ee33bc6bf8ce919ca3bb46364bb586de041c5fa8e711d492ec65da844517613a961b7874d177e2f1c222c3b9088939c63a6879306de245446f89331176041c3eb8e71177e2f1c5e2920d0c3227aa738c74d1d2e15045e24bf58f261d345fe8bdf077224cc22288bb0fae27ac5fa4279803209e43c9874d17460dc4723c9331146106460d8077264a11226bfc5ff0d7a19fa13cc18b04f2158e3d98562888b1e4c4998a1f11461ad47b5844484f309e400c8e47083235fc6114e4786ca2d247524d7f8f26) (q (ReplayFast.packedGroup 6 0x24139920d0c3613ac425820711de434a3f1c683083200643d7857f097e0ee414d88a500ea0dbc08386ab00d60d444ca84bd877215fc3c9874d143e246c5298933059e238445d84bc8d07006435586a9177d12fe00c86ab0d4e2f1a1afc7930e9a01ac35587a308320d7c2fe8683077212fc56c8adf0ec635fc47c88df0c36198456e8ead0f0e2b3456a830d235912fe1dc857f0d561ebc1a88419020e0dbc452807511fa0ee42bf87930e9a287c48d8a5312661b0435e88e11176263425ed20d09d208048e784bd097e1f8a47ec6ab17a11a0e3a686a90d562f645ef8ad10d7a16041b78a1e86bf1e4c3a686a90d4e1aac5eb8bfd15ae2fdc2bf836f17b90a6e3c980190d561aa40c786a70f4610645f3835f0d0625644fa857f077221b415090fd05360a5c8bb42a1877215fc47c88fd11be228c90682a1089127d63548c1a92b325647b48c5892b30d04526468392b215fc341879317f525663a686a90d4e30ec572858106e230d2341c7930e9a1aa43538c3318b6314c575857f13e90d7e5f3879300321aac354818f0d4e10641af86831812302c570857f17e91a0e5f3879300321aac354818f08322564341857f17f72b8c5fac37110d91a0e3be86a913461a9c355841915ca16043419285031525663538c2286bf2f9c00c86ab0d52063c353841912b230246058c0d181e2b842bf83b906be35fa5f3c019143b1aac5d149b18b3a1ee20c7c7af031e262a4acc01908321aa435387a31836308c6168c25077217f46bf88f911be186c3308ead18550d7e03b913e84f315fc436418b8efa1aa44d186ab0ca6196c1da822d045210c4058847906021c5a00cc18b100e062c2c482790f9e0e2c50e8c1706be392c4ac86dd0d6a108c00c841919ea33e45e089b1203e17f4104867f22fe2fea50ecc1d06bf062c403835e93432f3c47fc33b175d0d7e0c5858904f21f3c60b801906be2c442c489590d6a1f3c60b838708322b8c3c9874d04722c342fe867f11f2237c5678b0f15e60db4104876b061a287c8ef84db12090d7e13c818b003223fc20c835f0f9e0e1c504876d0f110d7e1b785810e9a16244ac86b5070e08e44d08b4906be15bc25c8793143e346c9268c7493430dbc2c0874d143e39024acc7cf0f961d0439c91150add23fe61384430b021d343e7841911fe1db43e586b5143e308a47fc3871856114e6038341148909e60c5801904f223fc4ac8453160d256647f82790316162400c8419134212a43eb8c1715a62cac5738b2706da08244ac49a1883209e447f8cf9160e156c155826f19ea33cc67f8cf121fa23ec4d048ff8316201c13c818b0b12006447f8c1d06de2f0467a8209143a33e25a5cbe51c862f9a47fc019031609e467f8b4b06de23fc2be8cf291ff2f0467c858908321d3c3c8891b11c21e7c42c874f094a33d41048a1f23be1ad41db88ff0e2d2d2e60e82798316201c13c480d901a1c724bed0010e39114e1bc8589168a108c0b882ab0ade1d0c31582dd08a60f6414381ab12fa008c93549db8efa0cd24aec4cd24bd201e1e5862c84f309e40c585890032201c4ae87d7182e276c5718acf06da08245888a1d8fae12a420c89598bfa256250ac0b903c927ae3a6921292d31d344f5893292bb201c13c818b0b1200644ed895d17ea305c4b4495d8b12276c3a6841912ba0de41558b4904de345c5e78c2b0af20db4529495d8b12276c3a6841915c62b3c1b68b150fa62c2c2bc895c93b72c341bc917c92d31d345778b3d16a62b6c5a88e650af21e4410487d316961e7c1db8859094a24f447fc46105ce01cc154480784f2062c2c48019100e23fc4b487d7182e2c424b4cb110ab62f2c6988d0713b6344a47fc80704f2062c2c4801911fe1f5c60b8b0d19161f5c25484190bfa2b3c104895997f6236c47a89690cfd23fe4038279031616245a284230032106450a8a1d06f205c42ad82ab0ade09bc25c90fd11f20b7445b8287003a008c4be926b035606a403980ff11fe1e741b68f8309c923fe87e88ff10b239142bc89591789287650a8a1d19170db45674a1d8846322c2a285411439322e6458a0a9a8715e45854c8b8e9a10645858b1712ca15e474b8a1f0cde1ad41c28abf094a1c5c1c18c6385fe02fa50acb0d0ab6348c5e38d0f1a06276e1b685792209201e13c818b0b12108c00c880709521f5c5808a1515c5201e6118589084610643c08ae3185a30840b8855b055615042b78c1f04de1f6c4ed84b90e821d0c2ce8661100e19546124a15855607844cc8a14982f0de40b88c8a97f717f48ef83b708c21c4c38e80730d6a0b9c33f915305512c9606b871692fb01f46cd42798316006413c897d020e0dbc2c0874d23562fec68e8bcb041231e45928d3097f72fd47568d2e97eb1f4c6974ba5868628f24f5c8bb263d25f600c818b04f20dbc2c0874d083225f45d2879306de16043a6841913d6246c47d8d211a4635fc7b48d1a974b294c1378ba506de1d342c0895c974b1e4c1b7874d0b02245446f858917f62fd40b28209141e477c03983b7182d27ae3e98d2092fb106400c818b04f225f41b785810e9a257400c818b257209e24bec7d70f26041c1b785810e9a162495c8a53122a09bc7b088b717f639c40b28a0f00e62f142528f7913d509e6613827912fa2e92626c4a90bd93126254871292fb16043a684230832) (ReplayFast.packedGroup 6 0xbf63558755016a44941bb836f109a1d243e78419143e1ad447e86bd0e2e0bf4818902b00ae196c4df48fd86ee1aac4e992bf07064712426c6ab13764a02150c4230d560ddc4cc928081271aac00485870eaa44943e7908d06ee131c43d8793083223f43a7809312f234dc6908b150bfa0dbc74c8915143e09bc7b088df0d7a213469491df114a0edc63e84f9061a0a824bcc979164615ec5a049798b0615f46a848a586ee161c26387551149024e47e80090eaa1aac846887b012625d4004887b0b0e387c263856f02ea282c20c83770d561d5489287cf06de39141378cd492b325642bd857d1639024e3aa86ab211a21ec0498975857e33942c18b0a857f15ec2be8b048127106443d83770d56161c3aa91250f9e268c15f874f211a131c4ba80931d56287c72286bd04de2294688409390f6161c355841906ee1d5489287cf13460afc4ba84c712f2260c4368b0f239610c4058809305860b0417d826f1ce5260e299853b24be2c224bcc87b0b0e25d43ad874f13460ddc263856f02ca1e4c20c836f122a24cc48e8a1f1c8a24944148f070d6a1af413789350f7a25e48d089830cb608a4197915f16e5260e76389711a0925e629985d122e603fc0c649758e9e161c3aa8377098e1e4c20c8b0d06de247447a8d7f1a361df48e58745086217e40588e99012609bc16042bf8e9e1aac6778f19162e348c2c18a1f1c8a1ad413782bf24f619843378d2b22f22e024accd490b062ce24a6c77d25dd23f661588fd08a523fe47f8c310b062ba247fc57b0afa2b9247ec00910f61d54355908d0b0e44943e78c2d13460ddc26384191846308447e886d184a472c21880b101260b0c16082fb04de27b247ec5330a764caa452d1cb086202c404982c091431af46bf8f9323dd227e17d82c290db35fc3308e84909735fc7c9829a8fc749bc3a3d23f11c51cbe104820716ad110e2218ae28e530dbc64546c18b2e3dea341c33b18ed158e3dc89790bb512fe1dc89ea854303fc191429b8d7a1d8c3dc4279877245aa0f3c36d03cd082e18c8f1c83cf082493d418f82062952035c80d129900662c78c4c8013106400c87a30f521aac35386a9001201ac1c3807503ce082c0c78df515cd082e64a8c44831f307467e8ce10b063572035c00919f2006435586a9031e00240358b0683171ad438b41218a0e38ea035c12100d60dbc3c9874f00321aa400486a70f4610640c582790412082c3548ce084f30dbc3a786a90d4e1aac3d1841917da2f4c5f585831ed22d2a0c5c36f0f261d3c6c28d3b1b06160c48e88f51afe315a090c06b001200641b787930e9e1aa435386ab083204840c5820919c2082e2c180771236287c42a88a11aa9065e257871683171aac35386a902420dbc3a7841917da2f4c2c18a1f16961ad40c58bb28243106469d8be50b063012035c0190d561aa40c78009174e279c6178ae718960dc42c180770d4e31043a58c450d5230bc4d184191236287c45086b50d7a11242238c43076e123438b865b0316104406e89828013006435486a70d561ebc3d487a30832002411c838700ea079c03581211622281c6af8dcd05363002090c20b15dd01ae00c86ab0d5200240f387a30f5201d40358121032e0db435486a708320a845a3827916450a861b686a908320a8458282798f2609e20f3c7af1316079c242897485430e1c3538e1e832f1aac5e783870d5623fa090c6a90d4e1aac20c8ba30f26308c60d857f10da0a8457190fd04de262a03ac76d1b6e1f2c218928507661d12035c58102f61e4c00c87a300120e1c11c874d0d521a9c0cb806b0d561ec43d7841900ea041c1b7891d1266245447a88bb1ec212fc090927d1d3219fc13786b506c61f2c0b2876d141e339c14c8e7106460c3464444bf86de16041c3874d178e287c35a87cb0eda268203ac5810f261aa43538a1d06e2308c4368c1a8013006435489a30d4e1aac20c818f001201d45a98b4315de2b6c590879104120db42bf8b3480eb1aa435386ab0f5e1e8c03a429b8b02227a03ac5810e9a01d414d810706de12fc10485631ac21e4448d8933122a238445d8f6106461ccc39a861d09ca14cc3c18f2d1abd158e1b781070b021cba25fc36f020e16042b18bda853716044f3874680eb16043a68d571b9e31545fc80770f22041c1b78a0f123624cc0b288a1105222ec8cc84470326368424681d30cae2c046d8400980321a9c35586a9031e12fc03a857f0536002420c8bfe897f01d414d800900321aac354818f032e01ac3d887af02410a9e4788890824301dc083857f06da1e4c3a68b450832246c4998a0f10aa22844148165088e064c2b783630366033c1d9826f0fb626142188ff3054a0a9c090846323aa38aa03ac0190d561aa40c780750d522c1203ac29b0012006435486a70f621ebc3d1841900ea339c10481070b020db43c9874d14a624cc48a826f105222ec7b083631ce20c8c0b287350e52063427281d30a663cb42f88f090ba2354203ac6a90d4e1aac3d18074897b1cd419140759ab6041c2c0836d0f261d344f48933122a22ec7b08e708013006435586a9031e002403a435fa5d6238a03ac0190d562b3a004c4bf0d060ee42bf80190d561aa40c7829b06be18bc3d7806b0df20d4420c810706de229403a87e3077215fc2fe87930e9a287c48d8a53126612f436088e11176))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc20a4bd78c0218a25d9c77d07e6196206ac1a9035a03540464bab8e4e27aa5a9c5bd0ab526864d08c2a96971d843ae8c92968b3e8c7924b43823e2b9a59ac47d0846115a1a2c34516e12c8624185c895df1d6c3b0875d194d2bae2ff86b70d01089e32c8653044e1bca574cc210a8e14ec5244ae786f22b5c0e181a895cb19c43348c5e95c31ae43f74adf82da257a56ec07123a50cde19b833906862da219bca57066e28aa56dc7610ebe31c256cc53b0a8e29d256bc1a9035a03540f64ad591fa31f419c8a8095a331cc19c8a76959b0e9c2184a53898a165498b4a4d898a4c5a50ec36d17a1283e3be82290c021952505c7a30f1128262ac878c93f31aec332870293eb345c19d8c7293db0f3c45049e98d5a44324f3c6ad2299274e2ce853b0fdd26363b8878c888f123c03b8446914b1f9c20848298b3a3df20f7c1d72489067e3e681ee81270b2c7c540758eba0bf2012c36d17950026004858700ea1f5c263856f02ea2d1443d80250d5212a458081e501c21c7203ac0090eaa161c45287d3130a263403a887b01261064613874f1cca161c263856f02ca067c4148b10931b229498e8008905315f43a78d310f2224cc414898d020229f24c6c57d1cba0632452c093184e024c4528387141126163559124914b024c004887b1cca26344e789850d5634bc1bb89a30b0e131c2b78b4510f6344c45285330a7645cc2798045074e10c405e8f4504fa4ac468348a59622344c3a7857d1a3a34c474b833b0cc231e46928361114926160498d2f0832002404984c70b0e21ec2b78165131a39943a7819f130a151c53e49858832002404984c70b0e21ec2b78165131a39943a78b45139e067c0ba89d3074e495c21880b108f227e45888587098e15bc0ba8b450afa34746758bcb1a6201dc3c889851cea39dc2e98e5093a739942798d310f222c442be89851a39067e6e28d4d167a2fcc3c8819e939f0f3c4e4c6a70c59270e1b68bc8937f0db45e240b786da082405b40938012024c3e985591e5926ee16a8714936f1ccc19140b5841202d24d0c36d179d265e3be89738c1a1d124b2c04101ae02224afc99706c523f619d834714ad228e78b878485fb1d247f642a188221f9c230419f8b060a8205bc915016b3d8446f8323016a187a049c009098e161c2b78175168a21ec04980b7033e257c61588a3162a1a9c3aa91250f9e1a0c3a7841906de0bf2451c74f0d4e10648b287290f9e4b3c17ec8fd1a51067e05b8c2b0012131c2c3856f0846109c05b8093033e273c17e419f833e10642c386a707aa131c43d87290e9e22842b787551a52228c47ec79317ba34da0cfc4c70b0e21ec2b78423084e1a9c3aa819f211a0bf44db857d12e5067e263858707aa13e4353887b033e09de13b8d16816f002405b88fd0012131c2c3856f02ea2d1443d89649333181c31342fd8d4e05d41bb82fc931b23f400440b7801202dc47ec4c70b0e21ec47e856e91471f3c88a419f89522c040cf8f3291431a9c93140b78e92024c353800910f61e4c20c80b715c622848b287290f9e247458b88f5259e300a450c00910f6131c2c38b450ade05d40128b0b15c6268c35387550832449434187cf161e2c5c425859d1612153c92f8a0a816f0024263858710f615bc04986a702ca106405b88a12282459421887cf08f21214967836f0e921e4c48d8855123a23d44998829237e35fc6748bc900ee1c5c0c882e706420aa2450c36f0d4e161c3aa841906ee449434187cf0f261d2448e88f50d4e46fc6bf8345223a2de205bc009098e161c2b7874901261a9c0b28755083202dc1b287b50f9e30b434188a118491a0e35392ce816f1a9c3c98755083224cc48e8829114623d405b91250f9e30b46bf92cf1849024e00484c70b0e15bc0ba8b4510f61a0c04988fd12bf00944bc4093801221ec26385870ade23f4004887b0d062c5400484c70b0e21ec5a2856f02ea00944c685fd01261a0c615841919da345c5e7807704122eac1db895f03d22a040eb8e4c931b3484341c009098e161c2b78175168a21ec34188fd131926563bd8744931b131c2c38965804a25d2341c009098e161c2b7887b11fa1a0a426c2230c1a07fa341c00910f6024c42687290e92131c2c3879312ca245446f8b0d159e08248ef868322752596049884d083200243c984c70b0e15bc0b2887b0e522d144b28683131713cc8b9804502311a0e3a48915124a131c2c3856f02ea2d1429989c3130a08e41c38682930b1d2448a89250a66270c2a7813d237e1d6c8d0833b068e295c53d8a2b130708a44ed49658e92339c5e382a1926601dc41488a305412136426800910f62b8a426c093001221ec26385870ade213447ec6a90792272425284f900821182426c4430e9205943c98419126620a445180b7983621345d1402591fa10c40158025003e02da47ec0b108f20794580484d80ee0a862248191016b0edc07f84f88127002443d82a1012602d413bc57d162902d63aa86ab211a345a049c2a10126108c35580090b0e1d54263856f02ea21ec20c8277016a30ac3a78d21162a273c1b790310316287a150c0930846109c35580090b0e0ddc263856f02ea21ec150884d0afa259417e484d8d561d54846837702ea26dc17ece8d25010a8604984230d5600242c38377098e15bc0ba887b04ee0a8417e89652501) (ReplayFast.packedGroup 6 0x25f64be87129caf245445b84e513d60c641db90d51e3924fe49f926680f33adc7458e5700f23a8293ec1372599490e09b833487ef0fdc36b8c649ceb0bdc36c871687b31a9c1ec862c81a70bdc3698716811b034c04649f593ea308256ac58b2485114e73a8ad508a549ee11081fea4cb08941cb4f418eb63d02930c64d0e8949360e88396a4873e8c2b990dd039602fa920c77d0cb148fe07a81aca27344e41465237808a047a915c6071af5305e3bf8c169b574bf46d542f585820b0c17a828ca11b458484650038b3a400a90fcc4524332da4909c341145531161a48c4497ff070c5ff42a384e20a8a8fec5ab233144361bc910c9dcf1e543c98cdc9da71b3434b4c4f8f7a313a6bdc6a70c4d354e89287169a8b35146bd857f1aa539ae3d387149cc7398c7738e6b05323b6a731ced305220a7c7314ed39cae0a5476951f5978215e45e251dd88fa17228ebc59923312f762bc8bdc9f2705bc7c951d385a60a228e7c4cd24e5468605e91a0a38b0b4c16c8696a35b071c09e4ffb81723fea8d3cf8505ae0c0282bd12520ad46860588300a31b071c07b813aa3170e9c016517d825a002c46c42758cfa09d28bbc33522eb073409e4ec38e9e3b0a7a0d2fd1e8145961708230a2c34c8c522834916bd2c865908572a2b30b9437b4f458b1613540b78f4522af2f7c2b94f458b163e8c2b7843102de3d128aac16b0add454e85a8334a29b32f41388d30868b0d1460e5141866a44fe07c8744a277189c3028607064e44ce085802ca20f0df488345198a32143c3a25125815e02c437b5123899a3e8a88ec2e30461446663c86bd18ed2ec65d88c269a8b15e42bd8d449ee73de47b94e4f8efe393a88ac5951e0a00b408684f4a21b16448ac5105810e48ea854ca831a6e0d1c616508d98562dfc1a18a80a0c331f45bf833d1501408e09c915ea03f03d43a2500f816202ec0f650018b2e44ca7f9c1c50b913fb61a18a829f7b165c86c4fa38b1615b27c9c4d50add36ae3ae8daa9ef33de429b8f790a8a29d27c1c4d308613dee6ca8abb0a7236ba5f0cf8317c214fc51f4f7999e214fc5394a4197d62fc429c8a409ee733f4685853915013dae29690b30a4d3d4693392d30f0923f647e84529e4b05c42b940d581aa3d443e38379098e05c44af802b1e493d4606a87c706f205c443d895f06c63d740e885ad00464742012c025184d3d063b18da89e4b164443d918b0ae53c5e05780ad07313c562fe867e96331d6c4a18b18940f281c6134c6384721b5425785b70e2e0e246314f138efa195277bc7910f26364a722c5511c893bb635c91dd24cd3b662a888148ab716ac2ad4adf91ba403a06acadf06f20c941bc87c70b2205c406a895e9d8f1d9446187b895bf2b7c3e3859106f205c44af8363003a0b7476381e103520c9408f4ed58ee61f52768c9430f751f563ea91749d8f0de43e3817112be3d7401180bf084616b44834d999f361c2a255c7d10b22448c3e542978cbe1adc14b449b8956126c05f4aa7954e14fc6cc4a9d8a762a72752d2b918452a762a38a9c9acf3a9429d8d669c3f387c61140b78e9602da762c7011fb93a9e3bd87451d1b182c9764e858d520f248304e818c1a088c32c4e77932e00b2739c34914ed39c654d8d650a7e2a3a461c8c30a1537d645888349b7f1ae46fa4b43840a36fa3e3c3791ce21f1c3bf8b430eaa13147394e7196861f1c1bc887b02e22d4c7384e7595aa30aa739c1711aad1f1e5a181710f8d39c62df8bfe8f8f0de43aa84c710f635543e38d569cbb153c8aa4e4d8efa08a430583ed0cb1391e95f8c2c888b1aa42224e4587e6103a721c6a908c12fb635c8bed1f261a02720cc751c3b0d0453c4df58cd60a5a14ec7cf0daa08e438a90a30e250a5e3a582971202247493d890d11ea1c141488d5a852f0a7448688dd11ee48bc14b8d5a9b9b38746ad4dc781a21bfc1658fdc9b7f19bc6da4db785fe12cc38b4db58f0a3c5c9174a9b8a8a14dc54d4c09916a30226d8c8c10a1536863e790a89b37451c906490ba482242a6c8c3f30cb5361619e8b7495bf0de40138ade94131dcc50449bf937e30825fccef717f2371a6bec5991e11358e8d38f3e9abf1ae433687b91fa648ba14ec5fd0e0a0a4c14e8e811ab515563b88554943b28746164d5d9daa356e2fe86809ab30db45e34d57a3fa257a6aac58b02e2450c2b981d116412d0e2c581711e8e2d0a6a8c57919e9353e3c98f4124dd33563b9878c994f0ebc2074c95923617f490f4c938b82108c2b84b4386f22d0c4af4c8b8932408a644c0572089317e2ca817124552b9e0b88ae683cf1d2c0f343af875e0fe262dc74b24f51f8e1dc87e281ab007401380d498b306a40d58041023d315e25d924e98ab02c42e44c53a3ea039405e8306989b0d245384c45867e295a61dc0bb096d0e5620c8394986b151453b4145828a17722b1c8d31286158a617c55d20f9305e2678744981f22dc6044c0d88320edc22b4c0998121392605c111064d302607f832681ab047c06a45638eca16742b14c058b3a363a601c8f10ce92ffe8c68362968700740138b4297fb0f4c3144bfb8afe353a5fcc6b71b7d15562aa878c97ef1f4c3c34bf58796115a5f9c57b0af230ba5f6c6b90ece1ee25f3c90112861ee25f2c7910f2637725efc48308612f762bd8ce097b71b6c250871297b3)) (q (ReplayFast.packedGroup 6 0x20528c9c3cf2326253a9ffc3cf149921260688848a7fb0edc52644458f9e11129fdc7cf11421a9c1fd8712943f1d2c50f4f218d623c82709c69f0ded3806114826a9bff155c7c04dfd9bfe384c6fe82911c01384e14a82991c254fe63d38788a7ef38a430c8e30a7eb17249f9c5850ae5386e7e883e29c230b041834dff9bfe384414f8e1aa7631dd430493b0a7e313342ba48078f62201a9f7c73f26b54fb6356862a96931aac5a452d98b260f5496c89e6a7d71e4c2c1890092e71dd44b9538d8052134c8778b41a71a15b2451c8a324dd0ab61bb82ad05ae0d8c0e480be965f2cbc2bc8b40a7d315f42bc8b26a7cf118422e83b7083246029f2c4230b5a15b29f1c28106ee2624045c2c101ae022a9f0c37b05754f7e1b8857d12014f763d78712a7b70ee493753d98ba606dc0ef53d78aa216ac2f653298422190239cc73b0e720fcc99447a18f421ea438e53d59f3e04ba9e9c1f3047a08629e8c2fb12793e6e7cd861aa79f410c030445588aa40ba911c5fb24454f368909010a797171485c53c99ae6151c5494aa98a82151455453c78276009c11a46dd8dba1c528adc7ab0f421ea48ad53c59d421c4a8adc4af12ae456c40a53c389661c727c4c0d11f114f062a7852aa77f1a943048696a6a31adc9a8925ca5d70b9c97550cb8eaa0dfc86553bd871e04f29ddd01f00594ee63aa8335039a45044b8813ca76f43bc978d2f10ad90a8e1b482a2a76b45ac73053b384fa3d329d8c6df0ca54ebe0208090a75b1abc96753ab8d5e189a9d4c59307aa13ca9d3ce4f00593a862458ea0a74b10ac48353a38eea1b7c32a4c5d979234941388cb4982b155c1ee4ba9975230541388c5ca6971ebc3d881aa918712ec3b287bd0b3a14d4461408d8b2a4d2a01dc03b01190abe1578302a74348d42c6854d273f0114279539d86220d5a9cdc48b27254e663a6874f148d3b4e3048ed2a1831ab43164fc981e603d42b74f578b2a13e2771c65f0d761d8c7ab4ecd8952430273fc6cd21cd37463ab87449b973b240ab8e9a9b5336a455a85391b15372631a937c87eb1dec74083f500590ace23a82b297432e8412d825504923b325d0cba1047609347714ba19dba09047674b9b845209925ccc59309f52e5e2f680e30be12e563a6858112012e4e3358d4e82ff38e473f817f1d05199e7188e2b1c6611d40f9839f1f91198e3338663172e2e8432f8b9a8ccf199c5cc8b950cca2e4a5ccc6610cd62e62333c6690cde19c46e446638cc637443338dca8cc7198c3368dd6a71f00cc9c7539784ba018a9cac033200d4e4e17286f29c13052c0ae81611c114e469008284a01707241b090d085d7402c175538f849e016a97fc55725fd2b3623c8acca71b072c0bc538b839e0502701c15703a639ec7014f8985963e244d5484983ea0a444244f8b80de0b1c1488f8aa7130b1c177538783f20b6c117505381ba414a56bcad7038206a28d6c0f723594e1601e811ea707036c0f6538189020eb41fc537f8c664a9c42288f30ce5083e31a820f07c54df687b83e326f7003c00a8f6ea6f316749bbca7503ae2c229bacd191506075c58b5373a42e15cc2b78629074e2f7a42bc70310ae3c52321c6610c854dc621590eea6df16142d7856e827f03c409f536d85c608ca913c5ad244e15b29b5c46509254da62be9244a6cf39d41c85365880609aa9b1c59926c3163425787d722254d7e1ff8266a6bb18049adc3250f62189a1fac60b07ea19624efc4bb0a6e277c272520f8e96483c392872324e94d668c68530a42f1d0c2b78573076a2f7a79fd2171e7d4d5e3bb85bd0f954d5608a917294832f8452053538eae472a9a8c4350e054d3e2c98460a69b182432a534b9e0a13ca9a4c7b309e94d1e8f788eb128d3f4e217856c8e173ae47e9870aa68b3c0c132534386d624023f4c5ff0d721d6c3f49196a5d723ec975534191a6250c2ed86fb0f71448e2de9122992b1d2c64a533f8f2a075c1b58e5aa61b0b2498641bf837e038c7df533d837e05e2824c0d120910ef621a83bca17b0cb485e504b81be01440e8904aa6770b6c05f533988da0e8c1f0533785120a140fe8694a66b06e4096508b837a422a999c69114094cc6352932f8c06189a996c6cf0e294cae3678696a5e7161c97953278192017a992c7f7200d4c86304910e8427084c3204ae78b162b9a344c57b0d110d66187836706b14c6625d8508a62f142c0a585dca607166449f52fd8fd6494a97cc73f06691f7e3ca830f0fbd1fb63f68784a5db141c02e52eb9ab609bc15d52d3916a4aea887c6a5221d4b462468410a57f193c88e4fbd86f60c9a78ccf19185926d63b189b493570b2c4d5498f865a263a769c69f1da53c960438fbc9d0b162c7924c938b12324a605c5931d091ca61be8c0a88871ca422152b38d5e18b24c4c377131125fe351897ea3fb16148fe4f938b163e4a958c6af133148ce1ba83269dcf1e4477351898b0e4622427c0f1109d20ee2c6883aa3cb00ac8f2420f84aa083a871c07124653ed60258fb49fc7031c7f1445b80964b4222cc45b0f5e11627e4c63b1f924a9202ec14900ba3d2449680130006438a077c06d01dd4a8e3a58900a52b176c8d28f3e9d171f442c28e8aa5131d7c29f8784a5070dec3da528181c63f9a890c6db2241435633282fc9d6f108c2b64ea185b247a2745c5af0be5) (q (ReplayFast.packedGroup 6 0x1bbc31a8e2b05c61ffc1f08887090a38d476791310779221e06d80510e2202fc71181c502411ffe30c8039073e222c44383bd1c6a224c3fd889111e2300c6fd855f041e121471787010ffe19ca601c0cb00bd1ffe3188e3f0c6a38ac171805511261fec8748dfb01b647aa377d42f07c5083e2af80691c72102c718839f01b6119c71493f7007209541078e2b04c23e9c194801d223a18bc5eb83e316c228c444883471805157e0348e39081638c41cf8e3f0df61bbc714406980d2157a377c2552861157e1ef8533091a103a034c0db00a200fc3ff83a31c6a01a437784850abe18d471582e323d5157e06d805108ce0f9c27f880f1c7501a601f87ff074638d4299846707be38fc1ce86311c5e1e0ca1a83e709fa140c27f8e231c7607049c58069027a157c66a826101f213d432d8da8a86b1bec31880db112223c486982371f4d1ffe3ff8e3f0c62470437d889111e2434c462c2551c511ffe06d84670dde0f8c1f086350a0613fc7158e231c760b8c0e0848b24fd1bbe06d805108ce22447e88f9911561bbc3ff8e2f286a50da3ffc05112d91bbe7e888ab11223e6444788cb118a036c23380bd091638ec27f85cf286e38bc3c1854b02a63e9c7118e29046e0984715863503e61ffc10b832b01461bbc3db8992a86f03443808494a86b173c71d81c5017e0b1416f82e31c5a38ac0fb8635048a085aa19ce39081638c2a18c63127ee4704a17c2a70ce524de12f8060912f0e8c49b88971fa24702a16c14b1f554b5e03792d6a857091471e49ab848250ac42f89aaa85718ec23a8fd1107e0f8c00a92a4a84b0344168824305652b362268acca3ab119c8258e369e9f15a471a456b812a18cc1228fb3108a220479d867d0ad638d26e3c4031c6507c637e8633048a0b2402681f1001a005400281f71c5a0b74143828d051e0d841768e2510be3f443fa91c100be38cc6fd8dc71c7611dc0dd90489b8f015c16e848703a2412c8e88e3701b611ac6e381b31c4d3cee37e8633048a0b2479d86c508ee1edc71d81d123aa07dc71682dd1e9e086c1958398a3ab1bf4319824505923d3c10b49918dfa18cc12282c9209201bc036800d1c5a38944c8821706c20b7414788450512220433d86c6a0934754714456b848a06c40528141091a15ac8ec819f9c4e06cc0db819e8ad7120402b86fd0c66091416491d11c5a3ecc4228fa911021fc4363867b1346113471890e9080637ea0a0c6fd0c6602940d882c91c6e0e74719805709020eb40a091d11c5a3ecc42288b11102412436384330cf610c20cfd4231c75066646688ae828338dc1ce8e3305ce1bf431980a503620b246f281991c4a06e40dd8e231c7614842b2855f2702050419591c9043618244229217116210cc82441998c661ad405282110ad215ac71d81bd036e388c71380f7033247c47168fb3108a22c444084950b3e1b220ccc0db0332450c7c2826b064e067c84650339c6e18bc1648f9d00b20b9c819846708d611a47198e3f1c76015c2f380e7101d3e76000800d1f39179e31781c5090e015c3278e2b1c7a0b2412285e70ffa02fc71b80db1bf650a4a128e34a85301c42329032931f263c71145e79c7a193c7158245059218bc16f86eb0dc638b403781f71f663dbc42288b1038a121c1f985c90b96179c71b870108ca125c71a84331345509e0318dfaa84b19143258de50aca1d12a11c5691c494a3e94790cca8431edc2e445f59c7a0e761ce825b13550e7631882cb0dfe0344233885f10b621947e88883116247041f385f50d92412424a839d0746167433d84331c6a2f7c71d541f9c5e0b2c37f823701a238f4a0d941d91221fe48e0800700bd506e43182eea833092471e54178df61bf471b8e2f05ae24baa0ac35d06fe2212a09c37f00f606baa08c7cf017e448485c847d0e31503e17f871d0a2b037c13643b18c9e0b8c244851507f24e041d8451597ee14521d8c02b076208d4849838f0ded145626685148f57019420b45158c9e074428a848905c60e3c37b81c90f5547b68f68c2ca81729c460d834719d91eae2ba91990d1a1eac8e753c192024c169828e9f174514560e881cd0a2a1ddca0584c52781502e3598027003a502c22953e18d560bec9f0540d9a1e150467a4e9fa60a0da4608451587263d1c229450d8a2a14343a2451b8a36147c7bf4bb7947a29c45228a77143229cc15f8bb69c1b09b41194e079c0e38340a78e9e9c0f058c703540ba186046c19446438bf6190aa04ccfd162a041c6154ba7831e2a62292c5250e892b4e09c8acb8efe14aa50bca17174e2b4c0828aca974f04040818ba6942f28fc50b8107147545562c59154a60b0db41b38bba9d27165c22b4441a60a29a221ec4411d2610f471b4441888210d471a4fb181963ec4767536b829204c29a6c489257e193c01583f8a5eb119c97a48a98b6e42e220ec8a9112a1072767c43526d538660e480fc9c1f11dc4a04af18d9a4d32576caed1d9e097c7074aed84a6095470c4a2583923d32510ca2116520414576418f944a063c57851c5a38a28aaa03c5790afa2b0a8e2cb7503ae2afa73dcb5f0e5e2dda702c69f238a1b4c38a4e039cf6380c70254058b02160c69e53fb8c021b543ba93fb0ca526562628994a8070f2c9f650c1879643022efc48f0bbd395e25d8e5682ff12ec29b84e482fb05f40bf54018aae) (ReplayFast.packedGroup 6 0x36c37d86fd1c6e38bc71493f7254e211444988f3077a38e485f8e3b080611dc719839f288d0ef63c18674805f38ac71e80db005e38fc7d38e29007e08fc9fb937f0df6199c153c4031c6d07ae71493f726fd00be7158e3d03d638bc122802f1c6626e471683ff080638a49fb82b91c6e0a445ac87010c5a1a9c5ae402f9c7a09141538e3900d238dc2048e31073e18d416480db1f4e00bc71493f703e60efa153ce3d081a38dc2028e29077a38ca0f5c0511c7a0b6406d83090e1a38dc1078e33091225b20a9c15301b63e9c17081c301b6014411b82611c5238bc71e81eb017e38cc153847f1c6e0ef61de806928650a9e0288e3f0abe18c437e8e370ffa103423c8e3b1c7238d43c184ff26720a9c33b415385c2070c028803f1c5238c40a9823704c238bc71e81eb1c660e7c1de8e37250238fc37e943082a738f4170801d045e0cbc711832b046218bc02880db038602fc231803f1c6238a40f582551c660ef41cf8e3707c61ff4447840d1c763d2471c81bd02a507ae02880db03860b8405f847b1c6e122471f86fb090e38ec23181eb1c5e096c06889410f06173c24a88ab11de19e41ff93f683d7014406d81c305c202fc244847b04c24b948298713226e1e943eb87cf03d6458c7e04fdd880238da0a9c50302a604c24dcc48901b601449354941880a38e215ec6350c6638cc15e8e3e906f002c00692b68fe706d4226c32f1c450836037864f1c66013c71e80c1016202b4057820d1bf6037c06d88051c6e389c71784670e020b1c14882511fba0bb40db88651c7622c4a2292f51c7108360fa864f1c6638f431780c1016200cc12b805f21da1fc43f987f91c6a211c4a0883710c638bc163829123860834176867b27ee1c041d38e37089a10c24a0c0e51c6e2504233846b1c66193c71f494181c2389c0728e37018202b44088889006618bc0378de5137238cc498891f09fa004c4a080a3059e38fc323864d204e388c0a48507025638ec195868aa04f0cbc89f8142928301244a088d91c4606cc712832f237926e60708e2701ca38dc0198c030c5e1fc43fc87fb1f5223c445890271c56193c71f8e3d04ae1bec33989b927ee4a3e1fe8e38a04f07d4166823d042d3f5e06e8dfb0066039471b80c1015a3794053846508ce11a42358e351c6638ec71f852127024a3c327832b04a63f5c715450d81ba37ec01980e11c4e039471b80c1015e06d40a494651c561434232846728ce38d47198231046a4e0411b832b09fa016c7cf936a8a1b030406e8dfb01c2389ca328e2b029206d401980b1015e37948138e330a1a08c411a82370656016c3f8881102620cc427e83aea04f038471380dd1bf605240da806f0092039471b80c1016202b402e8507272a13f471d87f10ff6236445882cf1c7e42443e486f9204e1722286c0c101ba37ec0728e3701c2389ca328e2b03f600ac0a481b5016237941fc850d09fa146c71c93951c7617643f88811119204c42d3832b0f6e3c5aa33cde508ca119c2348e351c6638ec28d9380a8cb06d416689aea07b052409d8e2284e70b1c148903d04e5518e71f94398c6238f294fc4fd0a0e50e20d3c1bd037606dc7118e25034e389a822c2e11bca009c82287451c9e1dec11a504581d2009c09281c909fa0b8402a873f0c8e08c411a823706564114097881b1e92224c3fb94631c663604407929f0d1a4ce471a54638392122405f94550182509a822ce2302a6052c0a78e391c4e37ec85f80db208a14c2a30c88910225184195832f1c46053c09854619e1e3c0c719862f07cd205671e870105ce12340e980e700ce101471c85d902c2096c40a545f8a4238ea80ac469202951760608e3723b2037c2008e271bf638e471e815f272d0666785819908d638da0ccc2cb0b963c2c71b86ff092a0664363545b83a21f2434893f4a36f0d840e891b6a8b30d842b381d105ba29440ee828f0722015c0e8848723a203046f2832b06620cbc3a28e230d2619243478e3524160ebc71f807108e2515411b84fd0a220b2c6fd815100c63a743fc8e2710c6476437f82eca8af26bc715545581ba38bca28945384b638f2a28c0db1c4e037c71b80dd1c5e019c2028e3d1c721c040a685d9102b28dc51787d70e3a1ebc40a544f8cf60a3240bc013002a04b440b8216a89b223c4488f491f3204b40088216a2fb22ac4538fbb22f943aea1f90ea900b0144402542d86560cbca168e22a89705ec0bc504384be0f8c82180628bcf0264052846708ca11a42358e331c6a38ec71f93811d42179c717503985920b3471790391c59178e23f87c90bc61722a24d38f1c51511e1f191c10c5e18d471f8e2b04c244c488e50bf80a2036c20581c51c6210142068e331c6e0e7c2338e3d041e157c717848b017e0b1416f82e31c5a38ac0fb8635048a42faa22c1b1036a06cc7118e250a2603dc09e5443865e38aaa20c3e3287f18d471e543d84ae50ee01990eca873050c711543583f20ae406e902b05aa414c97282c10f4e0ddc5ed8396a85f11ac71f51d59c5236a4898c01d1f4d2d667168e291c5e0ae41488b589b5307ec0fc8e2d01ba38bc15c829107fe38f431493f716b309445ac47ff9c46012c71682e10ffe3e9c06080db01ba389c71781b5049a3e2a090c80f0241221e06e8fa68fff11cc8ea8e3a877b0e7c233855f041e186471780d10e02)))) (q (q (ReplayFast.packedGroup 6 0x146e05d80b9046a3c0c01582b907f2100c20283ff0a3645744ea8a3e8abf157c173826d0241157e22d8811030601a40088e271c7a38a41a78e3f0abe38b47878e330ddf06c40e681c903a2388c07592df1c75116e0c1812100d21fc442d88ed038e37ec00882611c4e38bc714845b1e0638b42afc2c70522217222dc069024238f41308e2f0022389c066834f1c7e02e431782230c9e193471983bd05e24e241478e2d039a074414392ad1c4638ec33d8e350a0e47e21dec7011c6e10342048e3927ee0ef21a7c2cb16b9071e03490bb1c51060e0c18dfb065601a4714803300c21fc440881c3039a07247138e0f1c45060e0908229065601a413081cd1c4638f40d8818309fa04c440c8875069e3edc71c8a7b0cca198453f8a79081627220c1ce2f02a638940e58e3b14ea141c28089411c65054e7148fab103221d47db8e39080a10342058e331c6e38c49fb839f02a61bba090c069015a02e409081c7039e070471281a51c76389c22d8dfb217e04e47d3801d04620ca451580ad1f4e00fc6f381611c72103471b8e3d17ae174c9fb8b91171a2b1c5b085570302060c4b48b8888b704840e08e2702ba01a451541218242157c719926b08b5157e71e90bf065600447138a2d1c7e388c03481b123aa1c4471780cd05961bf40a5855f02620bbc431881888b742fc19580111c4e28b471f8e23036211d489887111c5e0334165855f08b544c60569130a37b3d243fb8062945b388c03491bd145a49ac940c14f1bf549ae71180112463052c71346ef8e02119c37751bd815a00747d38121a026048471150138386389a090cdfb00d2031c0a481211c7e28b4714803300b61fc440881b10392008c075812c824337ec119900d00d2031c090901322c70724712455f89fa458c71c85031c66100c9a68e370abe38fa8b1c4051c6643f628390e583a238ea85fc0ad01724aba829c25b1c5d28c61828e2e945b02e411892bf1c6608bc195862f036228b45188dfb03a238ec23990bf1c46141c82950bf88e6070471380c721ca018c71887f7080e20c42fa8e36946338f42058bd727ee28c2516d2bf1c7207340e88e230a5238ec2808a2ca0a704c440d88930bc540360ae8e2703823f660a78e229d3b11d42358fdd1c65178e28383e6816708dc0e180b31c4d08ce0198e28816707240e88e251c7601b41198dfb0166178c714423388ee098471e8e2f05961bf4066941b253502ce0598e3c82430cac05680b9045e4e1c1198e2d1c5201bc16785e3024237ea22dc45b1d3a01bc0078e2d07d218bc9054e0f9fb238925aec6fd05dd19ce1fd8e30816702ec05680b9016637ec04b82cf1c5a07e493581cd039207447138e231c4a03ac71d81491c5200cc12b805b20261fc43fc832b102223c411a892d25c218bc2808e331c720ff49fb867308021bec71b49b987fa38c22b5c057017e474417082d71c5a38ac717806f03ee0af4064856b2555167e168824b08c6121c23d84810d9238ec71b8e35019650a42cf8494926318c49e783e68bc7070c0e88e271c1e38ea090c2232261008e0fc8e2d1c52008c2f1864f041a048471945e383f238b471484fd0056008c4568e330a0e140c71d8e390916203c3e481d10a1a25ac2f180e691e707e47168e2909fa00ac01182cf1c7e226c4078e3b0a0e38cc32788ad89120fe244dc2cf1c7e0b1c717820d0a192106a1e8e28906b20d471680a7012e0b14072902b125e11fc23c8e331c7e38d431883a30d8637ec4209387046e50ec7144841865e388c0a79042906b0b1c1678e2f1c7e039423f902a8fff120c71d471181ba098416a82311f4e38f401f8bd7007e4fdc7148e230022389c130814b04aa28c2361c2610812039416a8e3d226208c471493f717ae09545bb467781c21c42224c4670066300c3fd88b10ff223c43f888831112032c33b8e3f0df618c48e08495092619cc4988fcb073e15ec71a84490906226c71d88f50b3a1b0c36482cf21f919de05d803318061fc444482d5090a122c71a8e3b1f964ce4283862f1c4619d619793c68beb032c0ae93d88abf11ac06785d90abe20d445884950baf1bec71e455f819e176480643bf9c620e7ca1842a784c2083e2fa8e2e82a7518c317820f1c5604940a98e2f04c24474905801d0ffd054e23382a70022389c0288153115a203c1a5ce3b1c7a174ca1b42a78c5e083c71580111c4e033c0da804f01ba38bc7c58e2d00ce482a107d43f03e608640a9884083d738d40edc3a307c5054e0088e27019e052c0da8de31bce3d2441888731f56077c0ed834b0bae0dbc9184069918a38f2008c15300d238e4008802f880a38ca008c0691c7242fc71d840b1c6207ac01782371c5638f406d80510c6a0e7c23983e311223f447cc88ab1f6638b416f80111c4607043889281090a38dc71a820f1c5e03443808ece802338ac01782371c7a18d40348e39081638c41cf90bf1c7611cc1f188911f32223c7a4832d04320044845406983d6036c02880691c6e11fc153926b1c590a9e7158e3d054e38cc31a81eb00d238dc1df8e31005e08dc06d80510abe02e47d9884511264c2c27f8fe91c750a9e03482a68abf070c940406983d638f406d805100d238cc24491eb05ca07ae0f583bf881638e471e840907fe38dc0348e3283d738f47158e3f005e08dc0f58e311c7a38ac319802f046e) (q (ReplayFast.packedGroup 6 0xa400d8021004e008c6f28235045e1acc30490e70ca208dc71f835b0d4638f41658e2f282e24bc13087451c6e38a46fd8f0500663ec41ee8e308143005c16280e90042009c01180a11c7e0b3c1658e2d1c5e29443ed836106a23894714841f045e08dc17c82611c7a02fc6fd8835006638dc2248c031c661fc4243881d130238ea20fc017014238fc1678e2d14a20d84197828789aa03f2106c41f0265028600b82c501d2009c0508489091612147198e3b1c6a083411a832b050e388c283908b083f3d2c99c4287804e005c162820d065e08d2106c0a1091238cc2428e350746122c71d8017014e03a46f2862f07c6222c40f820d06a2260404e80fb1c49083605086e90c5e121471a848b1c7612247198017058a03a4011839b0e360cac0618e228143005c1628021004e008c05f80a1051a38b41638e2f047a0834714423d8de20bfc11840a1858a005c0138de509aa027411a83870ded02763239260802f0b140108027004638ac16882c9059a38fc7178e2d1da238dc00b896d017e20147138dfb013a0a1c8188e29238e1bcc3788033047a38ec3e285d309aa18bc05380971bca1d148668e3321da271471a84332509027671582cd1c5a02741b080290042006c00b82d11c7e009c6f2868f014238ec20f84d11d52148c07e441f89aa516a050ce2b059a38b41688e3f0d2238d433d809d06c238941a882c91c5e008c1628017100a37ec010896d1c4e3b4471b80a701d2260441088250fea2264210841f000e0e8c21c8e3307fa146c71c409d9c560b247178023058a005c4028dfb004225b47138ed11c6e0b3471682d11c7e029c04b8029004e3794146868f07223eb472787c91c1e1b7c71d80f9115a388c9768e32802f38ac1628023002e0e5c1688e3f090a38d42448e330746122c71d82cd1c5a029c074835106c238944c088211fa2510200bc2d11c7e121471a84891c660e8c2458e3b00423b4471b82cd1c5a029c05180a1013a0b1407480270f6e1b94146835106c238a471281f3130220844128017119e00cc2d28dfb0ba62172768c2d11c7e008c23f90389c1f1f1434787449b8f121434691f2887b058c71c441d88d6123471a843d092219f41d0841c8b3f18cc168824b042e211445888810b3d2e46025804d2886388a5c6c46b08ea38dc4978e3296bb46f40954ac7829206d4074800301d6512c7fe401385c600cc11b80b3004638f45ae805f20561fc407082ff05f2222440888c91c4e05745c68e231712004c563850d0dea38b40ee83871e052e3671382e300463794197868b1e2e38ec3db87c508d206dc2e985a709fa409c0fd864704692e267138023036a04ac195839116c33c5c9198f5508a52d7624484491c652b1e317864f123e38ca516c0b3200d27561219326937b38cca1c8e33073e119c1f18fd11156175c49d49b98046120c968899385ae2012477c8931c6202cc24b8e3308ce4bd41cf909d0df21bfc1f184ff1c7e18bc8488e3a892f176424b8e3b08d223b6a1b8e3c892f0eb42ec80b31bca38f43809437092e11ac2198e3f250a159447690cd115923b66f2851f0e891246059848d1c6a10f42328490918f1224011887585b220122a5c0b31c5638cc0f992a5108a22c40088e270bae4bd22a4c2d91fcd146e063815f200d116e4228fa911261fc41f1800700c10ef6130865a84eb38f42248e2883630b3c13a418188d60602077c023058a0b2c0774181836a012c05985d90df645f424a40ef900a38ba017d0051c61008e28d8e37004611a487240238a3638dc05980231c5606c46f381c31c4e0ef40e681c903a2388c71280eb1c76174c0a5802f1c7214044de8fb9025a0604168881b118e233c2a5854913262e543ad8ed0805f116c6fd80ef005d033e0a68e388197018c3f88811211d02ce06580cf016521760088e2681df03bc42e4861849638f2377c2470fb903be87e80ee8abf102c71e90811c6103be28d8e370386389c0678467039238942af814b01dd157e377851b1c6e070c71381d11c76174c23380cf00ba37ec2af8e39004638ac0d880bb05a20b3471f8e2d08160f9c718888f1fa2232c45585a7092212543db843d0df24cca377c023287e38aa2afd0130a3638dc0d880cf0bb2053481f855e8a37008c7158e3d0492146a2afc14d0ddd146e42e845b1bf6146c71e80231c560cb471481f30abe086228dc845112638f422d8dfb004638ac2068403081238e47198e310c6a4c2c27f85030a3638ea2afc6351b8d146e0e78e2288b738f422d80c72025116e0118e2b0496116c719900d237a1bba22dd00d08b638e428d90051371146e0118e2b0fe220440e681c91c46423c712445b804638ac12581d11c76018c3f88811039a07247118e250a0203ac99a43bd80da458a0e3d20105190706146816986a205a2011c023038e389c00881c11fb237ea0e3c02302962172090c7af0e39008e09081c71c5e098401141c7838e060e06680c90167389c0088dfa8047116c4088183024206c40e681c90dde388c0758e33016604b471f80230d65071e22d88831022060c0908069036202e42af885f10c21fd44778831038e37ec0088e271c7a38a40ef86ef1c66146c14782911c5a07e47818f0f050e18bc71f867b077a02cc16586c71c4611dc0e78e3a8a37048400882e70306379428d864f1c7e02cc42ec1cd1c45) (ReplayFast.packedGroup 6 0x284715863b0779076e19980210046059c05f80a11c5603dc07c80291bca0d5420d84211c6a10cc0ed85230e8a1a3c1cc8e2d065604dc7c6883d112a0d4a0edc02303b510ce6f2802301f2106c2108e350c5e43341de8e3288431a340ed874488370d5419980210046059c05f80c1014238ac07c80f7002e00a46f291590de618bc86686f91c660ef471a8525086210cc256868b1c6e0cac233849320ee086a1dec3330042008c0b380bf0182028471580f71c4a005c236937d0366389c00887dd1bf50d76026806d03763cbc054832b10460e6c1a8898086ab0ccc010802302ce02fc06080a11c56013407b8e2500da03e400b80e90052009c6f287b70f8a1f243a28e3b037607dc71a846f01522024405882311963e6444c89810b520d4427e8353051a38b48438f8c86a719ec3048421115a0e8c719433382ce028471582af902638f20fbc68d0a49076e3e283330731059e0508e2b2832028471582af03b638b4231804d01ee3894036801702ce38cc2438481091238ec71a8e3f037643d433e880b0fe2226421e4167814238ac15781db1c5a07dc231804d01ee3894036801701d2378c6f3835d1c7e122c2428e3b1c6a06ec1d180a9111a202c7b788231fa2226431c863d1302059c99c841b06a60d54282903a86bb07dc23180f71c4a005c952863b108a4b5c44981bb103a38ec1d184831c690abe07b80f901660aba0edc463014238ac07b8e25002e076c0dd81b31c76389c2458487002238fc7198dfb0c761bba0edc46301620284715804d01ee3894036801701522024446880b10463e644668fd111320ef471f81db0902120c719863b103a00549528237285638bc1ae867b1f421b1a1aec027051a0d7419380090611207623183e283b703dc712806d002e118c0508e2b009a02a4411880b11320ef471f888d1fa203a40138e35103a0a341a8898103b5207671a846300da005c026880b113222343fa867b0879076e71d84871c6618ec0ed443d88c610841d183a11c6638c41ff83fd1bf638f421e824b00c50ef623180e9004e122424584851c6638ec71a898107460ef2409c023048a092c71788051bf5149621885890add148e6f285231c7611cc2378e331c6a22b46e385248a47008c6f2881d1c66119c71b852308da38d2291c813095a12d45ef92850d9e1d1429185c8903b148445648138de21bd434687c30e891c6e0108023018202cc05f847f1c6d1ace3198e3c843b425410e468781ee11dc23a84711c7638cc71a8f532701194601480210046118c2358431191638da050c32f014116969718e26855f38dc23c847d0ae90a9e23a8237054e37eca1c87e0814303e40138de5046a028471982338c9219443a240a19bca03e40138235013a38fc317822f01ee389400b83df014208cc6fd8687055e06ec71d848308fa38d471b85a5283d1a1e23a80e9004e02cc71b847908fa38d471d8e3d07460f8c44b888b1c5a207c44a8981077b10841a8944e855f379404e82331bf638fc23a82370c5e01b43f042339c7e11d402783df046e01b400883bd1c4e38bc71e81b3019a20240a9c863069d02866f280f9004e08d404e8e3f045e008401180bf014237ec15380df1c6d02860108023017e03046f280f9004e08d404e8e3f08ea08bc11b862f01ee389403680170fc2008401180bf037606cc71d8e2723b247a4a0f4017804e37941628017055e38fc0a982350142388c07c809c81430b14010802301420abc71f8027002e054c11a86e1017e1b7c11782331c66028c074868700ce37ec0a7802325c204b471d84fd0a06172471c85e5171104ce011908b025604cc71d84fd0a06172471c85e524611a1e162802301420abc71f8027002e054c11a86e10dbe18bc1198e33014e00a400d881b11260f8c2f183e707460e7c71d84fd0a0638d471885c91c721a1c2b2856926e24b3c60a435b9c6e476407280df1c4e38bc6fd8149272d054e1578e3f002e37940a984d50139054e19582af1c7e028400b80a3012e0b1407480271bca08c411b835b1c5e0b1c716868f065e0cc43a28e2301f638943598dfb0022389c71e814b02a51ace0a78b5c86b7008c1308e291bf638f400988351c6d0abe1198e330142005c0538097058a009c35a82cf059638b4717835b1c6a0e8c2d2832f1c460abc11882611bf638f40a7863120850abe87382290d3e0aba2d2ce33046a08bc3178237077a38a4a1d8dfa86b708cc0508017058a009c011835b046a4ec41cc42338142005c6f282331c6a107c2d28e3e883f00a401386b30c9e1a3420f45a5858a008401182331c6a120405f8017004e0b3c1658e2d1c5e169411782f916c20a122d2c2331c6a0d6e05082cf1c5a1a4c00b8de5066213543a242338142005c0518097058a03a4013841906b60cac19782331c46169471f82cf059638b471788850d4a38a487382310e2208dc6fd814f0066405c09545a59c4600a432788ad09a2411407e441f9c9e22b2119c35106b60cac00b80a301d20cbc71182331bf60044713814b0256204c40f841f0912121c71f8e3b059e2604716843986c2389220fc2c50042008ca2a80be84670d6c00b832f1c460cac05182c501d20084011814f02563d243fb82331c6e24bc23d8e2f28ba02fa119c0a306b6005c1978e23065603a40a7812b1e921fdc1198a2c86b710640508017058a))) (q (ReplayFast.packedGroup 6 0xcac71380e1072205b40f241bb825a3894013806f00e238b40dd8e348383066471782d90e36028471181bd005e38cc283801701d20a4a0ccc0a11c4606f40178e330a0e005c0748183033237ec0088e2703b638fc0e0829382963ee2125c55f1c710706013806f00e238b471a81c10d2240720edc1830142388c0de802f1c66141c00b863b285606020e0c12d087106660c1819883771a440bb828c833302847118017037a26ba0c0d0f726f60fa2061c02f1c66028471180e90042008c06080b3017e38dc23e84791c76030c71a412d82ca028414340c98bca07b2017cde5005e032471584d5046503de23d8e36819f02841968e2281930284711832d01ed018601090a2805f028471180e9005206641fc84fd019e38dc20084031bf6054403080a5013204b47cf802e80c300a40cc80cf1c6e100c6fd83fb1c6200d420080a102a238f41fc84fd1c4603a40108023030238ec0de812d03763d2406080c90fee02fc717806105aa092c7154181819e38dc0108181214638ba0c0c199019e38dc2018dfb1c7a028471180210046060c12e81bb036a389c8ec880f0ad638fa067c02903320fe426880f7065602847118017004237940e08e3b0a22147c0678dfb02a2060405281b50372389c712896d1c5e1d148db85f91c5a37ec71c80b3091a378c6f38e3d082e4e5c380825d076e1fe43fd886311e222c4176849505260a442ea891511be1e0c30f8678830300a40cc83f9038238ec28880a1019e37ec0a880b309fa388c00b80e903762b740ed8e34819f00a40cc83f9038238ec2888e3909fa0284711801701d200441ff80cf1c4e38f471881b50bb206040968e3f1036231c4588e2f092e12420e0c0b3091a00a40cc83f909a213f40508e230096005c0748599037a11a40dd8dfb002210140678e271c7a38e429585ef1f7245f449d85d10ee227043328a00837700a40cc83f909fa0284711801701d206ec09681c11f7106ee0508fd8833303dc19580a11c46009c05e8235065a38aa07bc0a11c46012c00b80e901ee118c243848108f6122471d8e351c6e38fc0de80710166202c7f088b10a0238e41fe8e311c7a1bec76740f7814206ec7a487f706a637ec1998e2b033238bc1aa815107fa03dc718435583065122017c40107f600ba0edc0a108d238ec2b4856501f9066601380231bca076c16a902b125e2e340cc8e3686670d4c6fd81bb1e921fdc40c8f99002e08f41998e2f0132076a1a9c1bb103622c4008840307fe10147138e371c6238e42ec849111de38bc0ed88c7285d0cce00b8861000900be0a8802e800b001402f423d84862754002c005042906ee0508e230052008c6f2823d012a02940de81b50372076c71d8e271c4a38bc00880fb1bf606ec715824306a60fe419990cd23b203e607c8e3e86a7028471180e909fa14440a8812e8667076c71780170052008c6f283f90c5e433410d8e3f108a1bfc4588881092a1b242e594208377025417081ba847b028471180e902564a04067c011080a033c71341db85ae0284711801701d2008401180bf100a03040708dfb1c4e05240da812b1f6a07067a48001264906ee0508e2301d200a40138de5037a06d40dc8e3b1c4e389400885671bf608cc11883f9046e13f4288815127aa018a0ccc4651c7e38d4327841f047903de8748e3c8143028407b816985ca38fa07bc0a101ee059e16b8e2e81ef028407b82e11c5503dea1580f682830b7471640f781ee11ac74e84750d0e38dc71c8e330c5e0fec2018e311bf638f437e90e90ff223c486940f781ee060c4c88e3c81ef028405e80af01ee389400b8021012a02940dd81b31c76389c407801112da0b8471f8dfb1c5e38ac1218141056638ca0a0c02301f315ac71e40a18042008c0508e2b02ce02fc060833303b638fc07c8e3502d2389c07186771c5e06640a08e3c833300840118167017e05a471391d903b638fc33b8e2f08d603040508e2b01ee38940368355209105a61a98e3301f238d40ed8e3f0042008c0b380bf018202841aa816908ee11ac5c686870ca238ec71b8e2f0c1219ec29081992746322c259899a82d303dc71281b306aa076c71f83330042008c0b380bf01820284715804d00da005c07480270152202441188cd02d24b5c3658e2d0cf607021aac1db1c7e02843598e2a82d303dc71281b3014238ac0ed8e3f0f6e1acc0508e2b009a03dc712806d002e00840118167017e03040548823066603a4797832b02d20e6a1a9c1db1c7e0ccc010802302ce02fc06080a11c5603dc71280170c7611d41a940f983b638fc19980210046059c05f80c1014238ac07b8e25002e11c407c8e330c760d4e1a98e2703664df21a9c0c103e300441598dfa81f30d4c3db81db1c7e11c419980210046059c05f80c1014238ac02680f71c4a03e400b80291bca0d541fc862f0eea1d143048e3d282e438c36481b31206389c41f8677042e07c4717435586a61edc0ed8e3f08e200840118167017e03040508e2b009a03dc712806d002e13f47a98e3b037602a446585a886a7076c71f84710042008c0b380bf01820284715804d01ee3894036801701d20d4c7198355026e3d4c1cd8e3b06a206ec401898086ab0d4c71981db1c7e11c420c83330042008c0b380bf0182028471580f71c4a03e400b80e900520fe4317835d27ea38ea1a9c1db1c7e) (q (ReplayFast.packedGroup 6 0x12341218183206504be0b18062825b263c6fd40fb802e008c04bc4fd027902560c18e2f016638dc01180fb125e38cc04c80971c463f6404a85071c76413402a825f1c5618d4196845b043502567ec8e23030638bc0598e37004603ec4978e330132025404b812d1c76413423e80551c56204c31a8817289a0f8a096cfd91c46060c71780b31c6e008c07d892f1c66026409680e90bc6015431a8e2a825b223c4498f490ff64b84001893681f7060c0b340e9804603040598e37030638bc2a48e3f125e02fc719847923820e8c71a40cf8d4a0b0a030c0570046018471f802f04d501860308e3507f638c401180cf125e09aa067ce3d1c5618cc1d08237019e38b4169826a819f3ecc41e88951271018671582371bf60fec71880611c7e030c0b38e3d046e37ec0c190e902a61fe2061c3fb1c6200d471e847b00ae008c05f892f1916030471789a300be19ec3f888831e7501861d68057046e38f41fd8e311bf611ec0118de5005e38bc87487f11f520b9405f8c8b0966268c94286911c5a3ecc3178061115902a626692028143005c0118de508ee11bc71f8e35075a015c01783fb08f6099c02382e30c9e00b405f88ad03f612cc030c4cd24061bd202ec0211c7611cc71984011c4e37ec0a48e390ba228ba017c0e50a9100866fd8099014a029c017802300420b64826402f80aa515a010ce2f1c4e37ec0108e2b08c6008c17280bf0f9200bc02e85691c6a11b4719864f0966422202ec02308c61f242e484fd02920264075892d1e921fdca24402f80463c2a010c099014a029c4d74017805e38cc0968e25002e11cc2368f4f1c75005e0968e250142388c00b80e90042008c0618e3b00c203ec0978e3f0376122c05f805d1c6e476482d80df1c4e38bc6fd81491c91017607d80c31c7604bc71f81bb019e01840508e23002e03a402e8e27036a0a4a02ec02f1c6602a47158021025e38fc0618e3b1d4238bc02e80111bf650fc986405d825e38fc0548e2b018638ec010805d1c4e00447508dfb048638ba02ec0fb025e38fc0dd80c31c76033c03080a91c5600bc71980a11c46012c00b80e9036a01747dc888d1bf605347e8824a825f030c71d80fb019e01840968e25005e38cc0508e23003600840978e2f20b638dc09982370282389c02e88871bf5050609980a91c5600444308dfa826703ec0618e3b005e38cc0548e2b0c76033c03080a11c46005c0c081b503e2389a097c02f1c6602a4715863b018638ec07d80cf00c202847118017004250ac0c081b51c4e00443fe8dfb284a38da07dc169025a38940618e3b0ad238d403080a91c5600bc719863b23f219f40a04061818638ec07d80b3030638dc0308e2e81f700bc71980a11c46140c71c84fd015238ac0618e3b002e03ec0da8e2700220ccc6fd8e3f048e0aca07dc0a11c4602a4715832d005e38cc0508e230a0638e427e80c31c76005c07480fb025e38fc0dd833324623ed2097c0a91c5600bc71980a11c46012c00b863b03b622347e8883f043903ee0618e3b025a38940e080fb1c5e02bc0548e2b0142388c02580170036223441f812f1c7e0b7c7168f8d046e090c7d38dfa825f00bc71980170c7650ac10d40fb815238ac0178e330142388c025801705b20b4c71f8e2d0c7601bc7c8929081530b8405440c981920542054c0c31c7604b47128023015238fc3e48354815302a40aa80c31c76033c0178e330142388c0748027041e37ec02e8e2701f618bc1f3888f11263d243fd8133045e0cac0a7812e826702847118237024f053c03140fb841e37ec0178e330042009c1188237283e09d48f440a982aa030c71d80cf025a38940178e330142388c00b802701f6049c0548e3f041e37ec2b48e3500e21f94153862f046102a60508e2301f6049c09480c31c76033c0178e330096005c07481bb091602a47a487c9026503ee0aa80c31c76033c0968e2501f60284711801701d2009c6f281991bf6004471381b5041e38fc04e81bb046a0cac7da420f805e38cc05080271c7a1c441ce8e2e833300bc71980a11c46140c71c8155018638ec067801701d2009c0ed8199036a389c10780b106a50d560bb839686a7030c71d85e5004607b2107c4fd005e38cc0508e230a0638e41998e3f004247a4107433389161f244b541db818638ec0968e25038301c47a7419980963ed440588010656224c00382350c5e247a0aac0c31c76033c0968e250142388c02580170042008c71b87fd08fa389c05f81b50ad238d403888d90fe20d6c71e40cf8042008c06080b3017e11f471b40c3825a389407d802f1c66028471180271bca141c0678e2b05c2030c1958235045e027411b8e3f02aa060c71782611c5238f46fd8033029e24c20aac12d1c4a030c1958027019e38ac17082351bca03ec04e91b91c5a01bc71f862f045e028471181bd005e38cc283804b002e03a40108fb910160a9c4498e3702aa38d40a581bf1c4d030e0678e2b05c2028471181bd005e38cc283812d1c4a03ec00b80e9004e3794845881b1126030c7f0806f00e2003c7168e3507d20d843178a51046a1a4c1988744818700bc719871b1c7e50e406140cf819e0664717802f1c66070471f863b05ae028471181bd0a0e005c07480c3106e3f820e0c1991c5e028471181bd005e38cc283812d1c4a005c074802305b21c6c0dd8fe10382) (ReplayFast.packedGroup 6 0x26431786311c66100c71b86fb08d602cc3198e2b241638b416780111c4e008c1ff84051c6238e42ec8495083a22bc2408863205638bc128809f85220bb204cce3d0132027c71b840901de38ac714823f0ccd03be0b389c1013238cc23a804d013e38dc2048e31073e0f8c44980df009e00447138023241638b4167819f0fe6202c0c18e2f20560b54250823101de4ac4182419f809a482c7168e3d262238bc15c8e2904a20a445ad41678d6a026432d8e3308ea38f4026809f1c6e1024718839f07c63f4406f804f0022389c02880231c522f5c07786c3270e4cec71784a103061bf4128897b0fe60b2c44640ef9c7a013404f8e3708124fdc71480991c6611d4718839f07c6222c7e680df004638b45ac81f520560b5423c84a11c6a0c1414781b0813f03bc71c80991c6638f41ce8e2f0df602cc0088e27081638c40a089bd1fa238ec45589b9013d03be0b389c1013238cc71e86fb016611d402780111c4e4bd445588b11fa20f8c1f383a309fe38d471d819f090603bc4054167813238cc71e839d1c5e037437d80b308ea1ad40088e270046196c81581671c62102c71c92f511563f441f183e7074613fc3ff8e3482cf026471986b50cb638f4011839d1c5e037481586fb016600447138141137a3f4471d88ab0906027e7678e34813302641f880991c7a11ec71b86fb0022389c2438e3b0ba6027c6dd84050bdd027e35a809908f638dc0088e27090e38ec2e98d1116021f5c9ee40999c7a026482980990046037481594191c55026601180991c56027c71780dd2055027e02680991c5647540b38e3b1c7a1bf417386b5009a004471382e1209608bc71b87170fe62e44235809e82cf38f437e82e70d6a01340088e2700a2008c23b81b705c202fc11780df172238dc38b809f92f63e2204cce3d01de026471786fd043a217c41f92a71c5102660118992809b01340598e370806027c7178023132638cc11b809f1c5e38a41308e2b004638f4028804d016638dc0178e3f0c664a9c4228893013211e40f5404d813e38bc71482611c5607cc06e82371c7a00447138051002e008c0b3880508c601340518ed105a238dc71f88c7041e122c15e8e331c6a38ec1d185d307c6223c44888cb1f320864195929f0b45013671e8023013e38bc0b3880508c6098471582370022389c0268e3f118e122c7198e3b0c6a06dc9be404d9c7a008c04f8e2f02ce201423182611c56013471482370022389c31992a7107e09d444681b71c7611f4a2284871c6e152c71c42759c7a38ac31986b500e2270471a84810cb5059e0b3809f813e38dc201809f1c6e037c028802304ea41bc71f429385ca02fa13ace33013e38dc11b8e3d0dfa10241df409f846e0044713809f1c5609d471181b502960a9c1498e32854f38f438081830022389c15381df105e20cc7dd886327120bc41a78e2d051e38fc0fc8f0f061650b471242a78022389c2ec89408527004471382751c46052c0da81831c7a01441ce8e3f0526174c71d8067101d0a4e23381df1bea50da13ac09f1c56095e00b8023065e04ea04fce3d0e0208dc0088e27002e008c164809f1c4606ec0a68e33043a2194458893b1c76148409e421d83060bba0a6c2c908ce18d4a1b88ab1fa220fc84b409f8592060c11b8e3d0022389c0da809f1c66119c6e4409f843a08dc04f80111c4e06d4164804d1c7a1c040c18051202a38eca28814d049711ac4078e3e829b0b24026852e813f004471381b5059201340c18e3d00e2027c0068e35075a12042028e39029a50dc455917d107e13f48428216843b004471385d31c760874038806d284638d210ec0111c4e176471c81b50592013471e8701030608dc20282ef1c66408442d421b8306077a107c48510e906ee0088e27002e174c2ec81ba8283119c83f40fb8022389c233848b069500167198e2b059202cc23189ab1c7e12142458e351c760014a1f937c800b005c01181b7037a389c711801101f637ec99c889111263e643fd81410009069e71f84851c6a122c71d83a300e2013c0598463002e008c0fc8e2d058e069c4468fd107c24a7c283844c834f076c0d341f19c5e1c0424681830912120471f87171c6a07c40fc8e291c5a09447ef41f1890238d403884871c76122471f870108c608d4118823703b6271c7c441db837a11320e0c0591c7611a40598e290066058c24484811c7e38d471e82570df6017c7d887fb1c6222c424a85cf251d01662438163038238e4243805500460b8405f80591c79070624383fd0a2238c49c080351c6a38f40b18e2f04ba1c047d841638046004c81541319c5a38bc163806f02ba1fcc1958183065e388c7e2944908c60cac01187f10fee2044418812b0262077c56384fd0b96166c1c385c91c75004e0708e2702ba38a401980e11c4e039471b80c1002e058c9888f03046e004c716805b1c7e14343fd85d71c4622c449d90b31c75058e71e80e51c6e0384713832b1c52030400b825700c61fdc418887302c6388c7db85f5037738e47ff8e3a82c70304714825700c61fc4408832b0a1a3eac7168e25241607e417c830a80b338bc12e81990fee21cc02c80af02c638341958fb6833338a401980c10a36017c713824f01c238ba0a1c017004613f42818e23065e050a0aac2430592060c00b80230fea20fc031823d02a20506195813a8267)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ec011804d1c4606f40da8e3b1c4e03240178e33000a37ec0018e2b009a388c011805723a238b400787f11f5242f2026c04d012f005c011813c801f00146fd800f000638ac121818300c501c60978e38809b00d4026802f1c66015c0028dfb001e000c71582430046014c71181bd1c76203c07c405380a638dc026802f1c66000c715800f000a37ec28b85211c7238ec2e78155115623b201ac0971c5a01340178e3300ae003c0018e2b059200146fd8243030601240118035111a01c471a8481017e0b7c71f80990c5e3e7204cc0031c561acc4e04097809a003c0018e2b059200146fd8183009201bc4468035800a37ec00780031c56090c0298e370fea00d4718802f1c660ff40aa4035806a300a029c053005e38cc02b847b01dd02560da8e2680a738fc0178e33001e000c71580051bf6090c0c1840102aa38f442f834e809b00bc7198057001e000c71580051bf6090c0c1802308c60134029815123a238b404a8e37012e38fc1fd8e31006a016c3f88e3d1f5218cc7d94095812a38ec0178e3300ae092a04bc0951c7600bc7198057101d02560178e3300ae008c234847708de38dc71f8e3505ca3efa029c02f1c66014c71d84691fb9014e0178e330a223f740028dfb014a00bc719800f000638ac2328e3502664e02026c02f1c66015c0028dfb001e000c7158243002e008c09d813d0656148471d846908ee11bc71b8e3f1c6a38f47df82df1c5a3e347d487f121d219ca017c0170046014c052804d012e00ba029c0031c5650fc00782c9000a37ec12181830fb900be0268053012a11b40178e34812b003c0018e2b059200146fd82430306013ea1f8180805f00bc71b80231f7e003c0018e2b059200146fd824303060acc71f8e3d05be18d47168fb3108a3ea444987f107ca001c4ea404d801e000c7158005025900be00780031c560b240028dfb0486060c233943f0fb9000e001800f05b638b41628183000a37ec7148033049e0a44175805e8007003c0028dfb000638cc12c802e8007000c71b80550046413a017c0031c6e015471e800f030600146fd8023017e11fc71f81532839000e02a800f05ce00146fd80231c7a097405f802f03e238cc1ce8e3f034e122c24282351c7638d419581db089a141c1069339000603ea017ce3d005e0fc4719402f8c5e118c0028dfb001e1c04011839d1c7e122c2428e3b1c6a3f2c7e888ab286e24ec2e581ed1c4d0046163809e801f38bc71e80051bf6008c007862f118a0044715805502c638a40268e330c6238fc017804e809b00146fd81c101ed004600780230c6618d471f8e3305b23222007c00f000a37ec00880531c46053c4ad4011801e015402989db001e01540028dfb1c56014c711814f065a254a007c0051bf6097c0078e3f004601340088e2a809b01340028dfb002e008c815846307e238cc0598e3708f211f441a8e351c76031c714809902760252063c0051bf601c416a80231bca08a40ed87e1018e1692059c0b3013238a207dc8930ff6300a026c0051bf6008c0268e2b02c60b5471480fb013238cc49781c11c6d03ee0028dfb004619d404a40e99efe08c204cc0051bf600cc8768e3508f2013e2248e36809b003c71f80230023004416b80be80230b440028dfb004602f423180110fba38cc4978e370df6167c0f98e28802300146fd80170046025407488911f323f3c09d400f800a37ec011802f05b238dc05f80b30912121471988411c6900160118051013238fc0b4800f000a38bc16c81b10dae02fa002c00f013238fc0288023000a41bc71b4005801e05a431781671c66026471f80510046119c00282e3017e121407d8e3511560e8c70d400f9c7a0374717825b02d2026471f814d1c5619343238e3d01ba38bc06f8e3702ce38cc233862f004637940078e23037650dc4558fd107ce13f4813400f829a38ac71e80dd1c5e037c71b81671c66119c06081690c5e013c0088e2700a2005c0da804d286e22ac4538fd107c605041f3800f074638c446c8e35007e23cc8c5404d82d2026471f814d1c56191c06f8e3701ba38bc06080b10c5e059c719804d1c7a004471380231bca172c2e98e3b033e0b1c71693870f92473c2e4419f836a119c027819f1112236400783e2833f1c047ed414d82ce38cc71e80df1c6e119c06e8e2f018202c405781690c5e00447138813059207ac0a6416982ce38cc71e80111c4e067c715863502d202bc05880c101ba037c4098e2f1c6e0534164846703d706ec964937c82d3059c7198e3d033e38ac31a80991c7e00447138051004607ac0028e2f005e0b641078e37017e38d4233848b074638ec1f18f29127500167158167013238fc71e8051004609140b480bf08fe001471b4169813205a20f5c1671c6638f40cf8e2b0c6a013437c81b11c5e09145bc41b1813238fc02682d90611067e04c8e3f009a38f40088e2700a2008c171936d241644743f98e2d1c52067c05f847f1c6e50d40d886f90e0228c20d8c0111c4e026471f847f1c6e122c71d80b300de059c719804f009a405416391a11c5d067e03781671c66013c71e80c101ba037c7178e37058e0a4412884671d89059e04c8e3f118e38bc0b380df1c6e004440a8e2682cf026471f848900a203be0118292813338a471e80990c6238cc3198e2b0c5e013407780af1b5208c2077ce3d009a) (ReplayFast.packedGroup 6 0x394a055c6d32135029e31687b1064d02961dc861a814718045fe40a187e645e204fc7270e46160490a409b8f620c9204ccf471f0902562c08094812f02c41c785b30fa2154494385ef0b22079204ac103242901c62e3902280df00a400f811880c327cc03085450a8e3592036caa9279101a624191e6801b00347368e590522399a030c9f300c2367a031c4a31e6501864f985431ad9017e02f8aad152e14d4551405f80be2a6c547405f8a82382a02ecde91bd6417a02dc65f0bf61c0c928861a80b338247034057876e228a029c37b02160c9a027c589009b1d5c941404987922e62019c27106220da41ab402f89760ee42bf84e2804707442e440218d4a0a0434d4017885642c200acb2f0b0215f46bc40138d624412008c2e523d500360068ee905323b72006c29f052a3b5a005c2d90e1a0c1a003c58908c1001637686f5090a1a6a001c6a321cd00060068e2b00d2001c71180051bf6002c71381490002000c06080af002e38a4019889b00b638b43f881f9102200440758b88802347c4185858b2825003603480071c4600146fd800b1c4e052400080a30006030405780ab002e008c76882d1059a38dc71f8e2d065a3f0c7cc800d1c4a0d848f8817b0b1638a47f1941327a6174c144862f1c760e5c3679090801b001c711800300d200146fd800b1c4e052406080ca801701a4000800301c238bc1638e2d059638fc1648e2b014e028c0038e23000a37ec0058e33001a1fc4a3084fd0286141c71c83331c75003600180051bf6001c71180c1024d002e00082c71c5a0b2c71f82c91c56029c05180071c46000c06080b1000a37ec6f2864f1e1e0cc41d7814f09fa5124a3087f08003001c7118003018200146fd8001014a00bc005801323b1002e00080050042000c073800b1c6a389c0088e33000e388c0578dfb001a38ac03084b10186017471f400b800e388c002847108de002a006ce29000e388c0028dfb02920084717800d000603040578023271e1fc44238049002a38b2024c7f910c61fc444180211c5e003400080111c66000c0608f031e1e18bc71f8e3d0dfa0bb41478f170fb61edc33d86c4805f0084a298e2e8043000405280071c46000c06080051bf6039471b80138026515a006c001014a001c7118003018202c405780051bf60cac0068e2b004203847138149055e210a010c00106560034715802108d238ec24680111c6602940038e230006030405580051bf638bc07382430bce210c28881508043001c7118003000a37ec71b91d901ca389c4938e2e801b0cac0088e33014a001c7118003018200146fd8e29002638dc8ec80e51c4e38bc0a4824f001a04c407581f9005e38fc95f8021014238ea017c003002638dc0728e2f002238cc23b94591c75004e0088e33000a37ec234846b1c7638fc32780588023001c7118003000a119c23a84731c6e4764005ce3f004238ea000c069000e388c0028dfb029e001c711800b012a002c02487f910c61fc442380071c4606f471d81b91c4a004c7158001005e38bc001801723b238a40088e2d03f20d848f8830b14a250540674011800603048e180110cf61be437f91c71c7d00560fa82728017000400a80028003001c7118003018202bc0028dfb004601bc036809b0002002c7168e2500b60d843f88811210e04aa009c0071c46506471481f300261fc47d4832d0429004e71480051bf600cca0c80128093000c0608005284d00be0038e230006038471381b5002b03040028dfb00923e1a009c0030182017a006c12b1f3e4e3a003c003000a37ec00380e11c4e057402980151f52000c0038097018200146fd8de5005e0cac3bf80131c56013c11b82f91f1a38b400682d11c7e080c3a290eb0a3a38ca006c0131c5600547d4802f0656013c11b8f8d1c5a000c003804d00a6038471380c1000a37ec0248215001a23640d98438809f004c71580051bf6091c02740538006001c0728e37012e119c234945f1c65013e0098e2b005e0cac00a8fa91f1a38b402680970006001c0708e2706c248cc0d2908d056e4712026c0131c560054017832b1192000c00380e11c4e039471b809709fa03040028dfb1c5207cc85b8fd701460b4471f8f850f921edc71d85d30b4d00d62878414802700146fd8003000e00bc00982291c52094c515402f8046005c09d40158006001c0708e27012e03040028dfb002e008c6f287f1002a38ac009877b006a38e42878f7f009a3fbc81e802e809b000c00380e51c6e03847138097006a38e42898e3b0ba60054715882d018200146fd815d0fe6077a01ac003000a37ec3f88198802b1fc40028dfb048e000c00380e11c4e03040028dfb02ba018a003c097000e38cc2908e3b0a2e38e40028dfb1c5e095c7158155105e22ac00a8e3708d2173c4764015812e001c71985211c76145c71c8e2f000a37ec00180e31c4e057c0db85d10435001e71782571c560b240028dfb0486025c27e80070fe222247d4943f042e00541f24007802e008c09d80051bf638bc12b8e2b0486025c27e800301820cac0038e3b0a2601c2003c2c9000a37ec121800308e600d40db8e2723b2300c11e8007218a211201ac0030182013a017c23700c5003e29d854119e1000e00b8023005e38cc01a8003090e38ec0de8e23027a00d40178e330006121c71d81bd00a6388a001c035000a)) (q (ReplayFast.packedGroup 6 0xd6637190e6857f1dfc7ca41ef898a467a0dfc1ef0aa21e9c3d981ef06fe47f42d590d70bda17c48ed815d037d07be0f7877f0a3507be0f7847906ee0dfc288837b215107be3d984cd06b215bc23c837f06f607bc15f87910b320d9468b8b15185615f43a7890111a612442998f7d15011246615874f0f220d9458a857d1202250c2cc84cd1e1224243b18c7d1a5212442908232857f1ecc266856f0b3211e41bf837b057e345c67e854315010afe1b28ec3002a2c54a048cfd013e3c220f7c7910f6613341ac856f0b7e16ec2cc837f06f61e9c3d883650e921d6c28f82bf0a02240448a88d312863d8445b92c70d6a149c1cc85db09b24d04246871319f630a4589810709d607bc1db86190c5a347a293c2bf0a3e151c2a08a728a47151c53444d98e920d943c8837f06ee2bfc2be890112864b1c35a89a70eb60e649a084d919710afe28f835906fe148c84f82be8a4713343d9856f0b320d9449a451f86f6121e8b68c2086b3147c1b28359090e166449a847906fe0dec27f857d0b0245b41bf837b11fe427c61f435986ee0dfc2888359162e15f468c435986fe0ddc2888cbd0a3e1d241bb837f02ca14441bd83650f2a247443b83591859147e1bf837708f2144469b837f02ca11e41bd8365051e3cc43c88d17162a30ac2be874f123a21dc1ac448786fe0ddc86d84cd0a62146c1f9837f06ee144426687ad0392121a119c7ad0465146e23c837b08a513663d387b109b114463d987a70b7a4c1c3bb80a90925143e78391ee8a1b1c0437d8ec08a0f1d343a78c1c8a0b3d8c0bc450392a21efa280c99f0b02350a243d0db090d13fe8848ae289fb2df4614834314fd13668188714876b1dfc7ca8fae815313343d987ad0f4e16f49ab930701520e3c2b690db076a4a14346817922be009c32288070c25125e2d58018892b13342de93070eee436c295423384660cd208cc0850231124e0e49082892345cc266877f0a5a03c41994487866a499407442f785ee344a23ed2850ad911ee20383fb259911e63d3878688ef308c53c834316ed11d628990db233111ce8fe85ab13b911c661192b91a4111be5a0857285a31d843ad8c9e84af161c12b425381c6094a11ec763047907060e082d088db0ed46e3446b8eca26c2234c75513291196213938c88b71d743214455838a3fa2226c585244d0d76013835c88931ab480044478aae464221ec46d2585013e358804e829f0b540a74439851e3a7a005c0e5001510ce2c293e488431f249cd441f8d523b3220ec6092745106e16b8fc087d3121499943e78d3e4caa1f2c05526750f8e3db8f4086ab1e041aa41838fa2060a1f0c587224d0efe3bb93ca877b1a7c73f43af898a4e8206cc0d908a90eb63bf9296874b1d7486a43a386fa44ea1cfc74d0e6d0bd635582f4873b1e446df439b8afa111a1ccc7491d2d0d7600d8f44852f1e4c14b429d9e3e0a721adc75724e50d563ad8daa86a715ec880434f8b122cd21a5c7cf17b50cce08c811d008a4622198c74106690cb6089810d1d190c2e2c786ad09462fd200cc7d700310c160af823885ef29f40eb8b1085e315ec1dc854127690bbe2de85872612268c89342ed8af6177a175c2e7091a1c22171c5fb005e197c8a380a485c3167494a42db8d56432a0cec5970ae6067496e42d18f8e1ac494e42cf8d4e4f0a166c75324790b2e3ae866105f90b262e090b8858f1aec0fc42c589660af620b83a508290ace1bf8b48855f180495a865305c609d2153c22b03fd0a7e3a69214852717e430d4291844a08a437842798b1e41c213ac48b0de509ce2bf8278812b1d3404a425d87e61dec262852684b3040c3f64257a3122b34893425388fe00420f9c1f3233d09460b291fc849f00241c0424b877212ec08188268493187443581ee848f091c6eb86bd1bb5091e35c86bb1ba909167238d36848737646ef86b71bb908fe3bd852c847b17fc35e864084772b5421680bf045f16fc8aa421d8ef24ef419a421b8c121834146421985860ae41bb901c842f12bc2ae421588564edc26a811b008a01044bf420f9ade1514552420d8d722b7c93742038d361a5416f86f483f3242c38141f5a78a1c720f9c5ed168a17c20f6c0e103d907c629680f11ed507be1878367064507ae2be81ee83bf068c23040e9866a0b8407441db92de236a0e0c6a3253906f635090ae8377136478e41b98f2a0c4448b41b78b7a13348a241b38b9e363a0d8c20911ba219c4db861c8353005c3a19370834f1d3c2bc8543020a069c3a78579020a21a20d3c735242900be29a802e824f41b484940fb824e03ea0d2c5132715067e0808105160d066603786131ebe007408c41838eea16dc0c0c6e90f9505ee565925f026e478a0b4cacf06d22bfa0b3c74d1b85058e00e80270235057e17090a682bb02bc50a4155944205540818107149d055654981011885054e3ca934282a31ae46ad414f84c208c20a6c1ab008206a20a4c27115d5050e9ad866282832454395861a827703d48c241338d0248941ab4131a6a639da097d2f120c904b6020931a82571f5c8c3412784922bb207dcaed048e08ec70b40f98b62455207bc6a3258903be015828505160b7c97340eb885642b2073c6310a11033e2a082fc81971a941408377058103262478702818f1aa43eb8f1081871aac44f40c18f9e0bdc36e40b39332) (q (ReplayFast.packedGroup 6 0x15e469d492f92a624ba4adc51d0e89254e7a38ea492a31e443c98dce929b1ba4114877d00ce0cd41c690b4925f347c3388b77125e2506114893712770e341c788830dd30fc43749178926f08a43be8335039a3e94132493181e205f2497cd1f0cca346a496d14122ed249e1148bb2923f0884134490ba7d2160459c49038f5e13ca267c4cf10cd23fe4908f07232d23ce079811a91e30edc07f8f5684b3151412c48ef8d5240a20f9c4c50b1a07ca0f7c54d03dd07ce91a854d03e523b62d5829491b31f5c254858f0bed233e1b492a2919b021c2cb81aa91971aa44b148c984e20542463c7d912c523168fe85ab21b60a52458c6b90ff51b8637086e3017d120637092a10902439a2b4c56917bd22be900828a80bb01dc02e48ab89de460a363c2db0eaa16541bc86c6914f09c46ad489f898a219a44dc58d0fa2131c8b9936f0b5e277244bc77510d21d12449c18708dd224617982f9017d223e0e190c88b8b02c405d81e483031ddc2e28180911b10ac62f42eb85d6214a3fec37f0ff9222e8d68ad691130884016488384ca201413448818d621fea420c2390b722102047c0d7011d014602889b290eb0144757463380a218ca318c0510c61018602880608a430144290456b80a215aa076c05101d90cb6028832c8477014411d41f580a207d2439c0511871049e028812680d30144034413b80a204ea435c051152121a60288e8c90cf0144753417b80a205ea098c051026102ae02880aa90cb01447df401180a20042431c05128210ab602882ac90c30144895408d80a202321fac05107e9217e028915a90bb01449e6485b80a24482423c0511d4102ce02880b2874701441d1484580a2462a421c051222921060288c6289570144255449b80a2126a41fc051191520de028894c906b0144977483380a24962418c05123c920be028896c905b0144818482780a2447a412c05121fd203e028880e9047014479e40bf80a202fa410c0511e1500b6028802c903f014478240c78eae031a40ec59106f24b5409580d4903712ec29b8c0e903316bc8a24817839205e426a8504902b16bc9b78f830ae103ae35486cf085603ac16e933687cf1b3c3e787cb0e821cfc3bc856f23720f9a409c0510ef20e3c25548118eae0df48c348098bf61da46cc424984120922403d0d10ae11d1e335879d07721d1c13948038afe0ee417887478e4a1c9c3a3861a84e709cc730480181fe0ca23ffc54501291ff6358808705811fee3f592eb0e091fe63d38324883b08a420e47f78d6a287a34ec6090dbe1a723fac48b20cd1fce2c4842b002e402c2b847f18eee094a3f6c0510c623f4c01647e58b0a16bc3a1873f0ada1a343e247e18e8a1f76028906c84a701442d782530f8b16bc8e647bf8b1241d23d6c07b0b8d167e34f859e8f0f1b7c93c47378b5e1f442f8471b8d4a1ed21d9c5bd0a5509f613e8597010e1c6c1d483b321b11c6e0288379005a0d8491f471180a20aac8a1827d0c611c3630486df0d2e1e8c93c47098d523cca380c051022244ca37fc0e105a60c2237ec7d713dd1be61158f128deb03c409e46f3a27e04f2377c7230e5a1fb236ec4bb053d1b2e35485a88d9312ec0dc46c7a30e1f1a362c4bb0a151b0e35e8d5c8d67161c8b346938afe0bf2343c3b7231103ee1bf80870d620b0a02ac5810d0d014602a805104d203ec4bb404d8d560132348c58d22251a3e35b87028d1703dc3a191448d0f14dc95d467d8bf6197c30d467b898e45ba063c375018d19e62c694008cef1d2c81a46758afa0bf2339c6950d360b7c9c84667879e15647b287a30f4a465221ac6b7086a1c0a312c73f0e821564312417f8b02040c0bf4651a2fe3c52326c1d124f20e4a321c75f0eb6343231ec66d16fd18ee3a5874d1b050b463af82d08c731aac4ab45e58f0219ac2f246358aae163427d4061982e4e9a02fc06100bd18ce3a2863189aa134c016461f98ea348419f8b768c332afc579833f162917d61d993528bcf1ac403145e59a3e34cc3378b7c8bc717dc0e285ec86b30d6410142538fa217c412985ec8bbf1e4c46e88f7120249bc21d925c80430084242910e8bb3306c1b78b048baf29fc1a38c288bab1e443ca8cde8ba736cc6d1859d1ba51746352861104fe1a5a2e7c06704d9171e1bb8281203116ee5fc8dc08b6b1e9c89b871501ca3fe2143c177050d10d621a867e8b531d5485245a7a22e440c575400980120f822d2c051007a4eea2d1c1730b7e466201fc03f07b90a56266852a848f41e42c0857f164506160c2824714ca14dc52e42478a72151464e418594b6323429f8c968213131c26a811a81db10b42b88573101e1d0c34e40c58b0a16b42b84037806e031414a80ed030a0422121c247048510f621e90372671115e3eb858f09521c7422e80d708ad167e3e7932c8ad71abc31692b124b10d7e2bf83b906be029222bc45d2036115a2b4c06f030d08663d387b10431157e13f861124f5000e21580028233132c08c454ba7521d0c4f3454984fe18440ff421985f64c3c10c87148a5f1d2c0a9452d8e96353a10cc37f0f4e1ec4316917b25620862293c48f0e111486016861112e1147e3d387b10e39146e17d89c90e2a4ac4987917b0433036410c44eb8eee16cc4b084d98386420a248c5b515a511e64068396831f438415c4101831e2e9c59881011895) (ReplayFast.packedGroup 6 0x16fe26385870ac311bc07985728a27207c3a244fb8e8615b227bc0ad18a9101e34f86cd0e25061e3a192fe804726e4011877d09ee008c2038186899f0e3c1c6809c880f1df423a874309f6101c8b9418780461df423a81871372008c2f285130daa133a289c7430c16182427d83d1079221a45ef92ff0b0e15cc72e81771ee913ee2c384f8830f26e4011877d030e13de08b810f10d211d20c3c0230bca08e43aa877d098e4bcc1f0858708ea13e40e48e5d0c120f441e48837235a061c1438f96899f44dc19344a18fae1a4223ac755098e1d121f8c60b09ea26543d9832687cb2b143378b3883ef0f440fb8416877b1d5440f91c8865b0f4420b803d09f507de01e84f6813b128425980be809b4b4c4a14023865a179401184a10dae44dc1929160804701343c081f70aba008c115832d0efa179404e83bd211a1d5c1f241f7865a07dc2f4916083ef027401185e50c8e275204ec023045a02742f284b303a202fa011c09d009a1df42f28af103ee008c36a829d088a19543d789c1242d0c061c680be83ef17943be83f30cb6490436c85bf017e12cc19a83f3026e144c4fb8868813b0134196877d0bca1e0404e855d03ee128436b83f1126e0ef432941f7809a1e0404e855d0bca0cb43be830113721d5c0fb822b077a0f961f2934d13ee18ca1f2c7570efa1794329913707da0c9c80f85a5005a011420b41f78bca01343c0809d13720f94196855d06021d5c0fb877d125907de36c82390e86182c3228415081e27dc839803f10d23e9c35480dd0e3a1e9422e81f702ee3eba1f2c5e50efa2bc44dc8301065a027402687810aba195489b871707ca0cd430689c51ff604d4267886887cb1df432a87430e2e44dc5788757070a0e0c402882d082e355c0bb8869008a0c9a1dec6490c8e10544fb88870e2d0c063be85e5096626e43ab83010d3e182476986cd077a2bc43a283e50df215841c2863303ba0dec193870f08e90c064dc85e5096612940268781013a157411c832d0efa1ce44db822d07ee0c049a68faf1ba217846b583250f6615c22f0c01f0bc10c06115822d0eae179411c832d0efa194c3a283ed13463ebc1808fbd099e1c040844301860226442b845e1875217824dbc7390bca12cc3be86550db2454a39cc9b90bca12cc252804d0f0202742ae8239065a1df430683f7130a1924323873910d2133c2da8324930b0cd40e690991f4a271442fc7b11cd51ce600d905d0bc33e9c20944cf86f60c9c02082f488eb010416143f787060e1405f409d8bca0cb43be83f31b02027426780bd016212841fb86d7126e1ce489b87170c1a44444db886923424b9438987a508ea020417a44cf899e17944dc85e10c8e17a63ab91ce8bc30fcc1168c650e86408c05f84b3226e0c92267c5e5065a02741f982390cb6490436c874320460e5a04ecf4722c1013619685e50fae133c4ee86d50db226e402685e904564d3442f85e1249a1d5c3668375130a26f404e45e9809a17944ee86d90daa2804926404d937217942578a210bca0cb44ee89b913e628b47a387d70dae1b64257886b0eae1b342f4809d009a3d9c47784d309aa10c499e85709063007c4184a2d8bca27744dc86d9095e1b545008fc114432c0450ac7b3064928062f284cf13721df41ba8385138d27ce36b84af13df048400885ee90bf12bc42f88d9082a103c01f83a9239527762f284af13ab44dc19289b8938f0cd44e2c13d01e20c9a4e0d1ad066926f62b3895e899f12bc1f98551082a103c42f89f711b200fc82e84ce89eb1d0c305899509e920963eb8825017e409438b4995822e26522dac7b10b6926e61969160936f1d0c324853093671f5c3548c4893631c048dd49afa73e13d2090c7d725f612d40908b9691b31f5c35484a9003207d446c49918f5e1e9438a49778e2e1024133432d8bca0cb411480a1126e1b644bb85bf017e21cc4c84977924e1d0c114893707e6360481183f510e60194133463985f618e2107c20f0a6e14fc54c432d8bca08a449b89a7065a12bc73a877d04d2019c8a949378dae0fc432d49359b6e02fa196c935126e17944bb89af065a30824d7c2290efa3d1c4d78334865b1d6c1148a45183e2ba460e859d065a2b8c2be81d71ac525de4d88935926a0d1c53a4935a37e24dc8b682290b3a0d1c539832d143215f41b78934865b1df44bb832d2771267e0b88f4c928310641f049378bca269c4a08229136224dc60f899f184126c661689379e8e24da4a0c313128126be0e689ab9f4a0e5c70086d91cea100c8bc49a78dd225341c788731c0125061148781068e42a453b899f14e91ce634f848084eb19846934071924e1d0c11483f301421ce413a927d0dd21bac0388867017e01944fb80e504cd24be7c98c588bcb24bc330866b1a4e24bc2f2892f0cd646cc6148f471281233e3ca88ce933f1df419a81251185265e4cb8d9d0a7e2aaa4cbc5470a762a8249dc229127509d61f9877f0452393449380a11d02182493e9111005a09d403282d904cd25762d5895c932b043c0164993897602524bdc38d03061df43e2897b105e00444c8c0671c01094e2c282528be316142fb85f10b6220824c7c7430ca926062c287550aae46448b9833301e6407c304921692f73a2c1c7882092ef1d5426389971eae0f441e483c1005a4724304835c92db019413449618af6)))) (q (q (ReplayFast.packedGroup 6 0x1a9c09a824a8d23008c2f68690902f00a41ae46918d4e1a443138137049520463a980e88e1f04dc07446c7846244744dd46918d4e18b491588328c9340bc06b8d528bdb1a0c01145e5998214ec661400f801e39c22dac22b0c650d3e1a48abe826b1a9c39f886101e204d491983270f4e0d3c7c2898508f10d3e88e85b484971cfc090c3351332459205bc34f0b9100be256849d017d008e2f28649005e02dc3bc88a9071e21cc4168991005e02dc2f280230b5e204a011c02f004602dc2f281210c92221c12544019ebe407a125c6390cc212bc3eb8a7b1a0a34941258cf70b5e1a42125c5fd17922c3c0bf88b911f60c6c674824b03a63a2a18dc9b30d52205c22b4121816e00bc2f2838f10ba16cc2a88120816f02dc2f68401063517b605b80230636441c330846d94f60d1c612431b816e00bc32480230bca099e2c687d7095e19e42ab85e30b8a21cc0efc4af0cf2255c38b815d1c2502de2f2802f0fae008c05b82670b22077c18d846c89671b4405585b110d511b66918d1b19ea339c681857f1d4a0df4408881b1a3a251470a431b8bca00bc13380b71d4a1aa43eb896284cf02dc2f2802f0c9218e413382db8f02348c67a8b0d178e3dcc53c8d030f220dc44c94267816e179401786490c72154446c819084a33b6442385ec83231d246918cf5161a2f1c53c8ce70f221604081837100ee1e7c4158251032102de01180b70cc21c3c53d41df8b2212bc3eb93d681cf15fc58f40b78cc2179401786490c72008c6958cf7161e2f243c88371016e341429b899314f502de01186610bca00bc324863917920dc42c0855111b229ec674854502060ee40b3406b8fae26cc35484a900d6115a017c02f1a1e008c01786611a2100be23685e501ce221c3e78649004600bc88386c704ce3a943308d250f9e0b6c2ca8749184a2f2465a8d0506ce0c3c3af80b70af633a426384a50d520f2436581df09f102de2fe879324aa02da133c595071e0efc262854f149a21cc4d783c110860884133897700ce216a017c02f08da179407388870046346c67a8d1d0eba15042bc87930bfe26dc1c38d03196612ec18d836706d2308c9748bc686371d2448e829f0fbe03fc8dd8c22831b2f1c1b48cb2805f11b42f280e7110e192401186610966063467b8d251a0a15e43c985fd0ebe12ec4dc8ce9005e0ee425f88b9073e0d94470920d0636259a4dccd250f261f3c22286a927a21ad44b183871792317421c8c9490c715e42bd8d3c8967179432480e7077e008c330888710c61de41c78873105a33dc6928ce90a8215e453d89b9096630949748f470df32f241b48cb489671f3c1b68367179232d435586f9071212ca4dcc3b90f26059c0828967864a309249bc4a50d52164c60583c927a20a869c082a0902f1ad44b3446d937211b407385e50c92008c44392b918464ba41c38937102d26e62368d0f08da2c342f280e7110e11b49f48cf51a3a15043c989b91a0612ec4de8c2325d20e1c0b4809514f126f61b789fc937311b44dbc5e501ce1de4324838f077e21cc416899194f20d1c1928c2290c71aa406087cf071e0efc43980bf095a1c72236c0230cc23444073886308d9254e2a3853b153d205e3aa87790b0e11d440b9216926f1f3c25284450d52164c1e4893d08c21b6c3598fe510e5221e34f83ea90c71d5433087790bca1f3c011874914f62c3c2a381d7068e3094974838702d232d43ca93690b321f2c367881725e511b633080e7004601b4236482d8f62147c06084b38966218a236ca7b19ee2c3c1a38c2525d20e1c0b48cb50f2a264c682851106490fae3e786cf052b133c389418d8a7615046b440e7831a343c0c68d2307d6039a0fbc2fb1311039e073818d14f232cc0fb8d03052a100695c910718450a562a38cb30f221d24586857d06d6075c4d241f783ee165472e81151d4907de84f8ce70af6153c2628a790a8e1d240f48b0d068e075c61192e9178e01dc0fb40e7831a343c0c68d23031a0a546b3882d0f221d2453c8cf51a060d1c2bc859d0976308c97480e7178e32cc1b48401161a0df46078914880305fc7b68f7c81cf12ec2ce85790eba48cc1ba80ff1036195c4a288b308d622f40734295852a0fae0c68952852b0634a06818d1a1e06346918649004617943a48a79068e308c8618cb325d22f1c1b48cf50af229e43c88b0d03ae0a542cc9244852b13343ab91cf0efe20dc19a829522be0894110840107d63ebc30993f108da466434f8eee906f436c5da8324905b06340118d1a8e730f04421418d8046198453d818d0cc2008c1a38f471849063633080231a221984011818d1a561e4433080230e9229ec65a85470e7234142ce8347184a4ba48838b0f02d207aa39cca7b0a8e1d242a7909f098a33a42bd8347184a4ba48838bc903d22c3c03b81d703ef4cfc728848d03ee02420c6c661004601b4695818d0f221984011874914f632d46828cf7068e15e425d8c2525d22f241b489a502ae48520c6c661004629ec65a8cf7031a2c3c387c347218630920c6c5790f221984011874903ae040c1b592450f3e059c2cc882b0772063467481651df11c062c287b48df31aac329c82d0e39192601186491a3619a45bb416982d20dac1b88bba8c9319843378b788c8b31841a38ab68bd3160c69d4483a5e6120c2df45e18afe35c2117c4cd045d) (q (ReplayFast.packedGroup 6 0x1b6e3ca879319b11a463af87611935146e1a08a7a83e716ac0f940d98d560bec10c862d0a360b0c3e780d88a371aac28d404b8b0a1cfc02546238b3225022d4c5bf22e50a5614a898a87e311a430683f08ad31ac42d44517979a0db4614451598f60d0453f44e38eaa227a23ec5990011118e1a08b68852b05dc14a43b5804623f21aecbc71a3a09c465942958b1a131c97985730b5a15a213cc7530d5a09e20dacbcd06d232e20d7c5811379063e39684e2828716042bc8ac482430dc45ab40cd8fae23ba03cc8690ca900d6610857b1835008e011803500770f3c05389cf17ae00ea01ac023261e00d401183250f620ca48618f27008a046c079935b0e861ecc860937280ab16bc3e285850c6243e42b640538b8a17ba025c7430b5e11f43e240358046014c14a8035025a188c01dc121117100d6029838f071a050c3118295006a008c3c0818f0f5e1ec435686af06ba0ed4033803b060e012c197826480774e0c01d81ae8097063c1ae8053070e008c3578f8f0c46050c35685170f020e3c1c6803500be157414a82370ef20cac0f48055076e18a4302833520fa1b6c033803b017e398c03c8463142e3a0c7478e7d1d2206d402580cd1f150d76311814300461ab43578053071e0e3401a8781052a0d741dac3b504d90d7608e9385270600ec079934a831f063c348802305eb189c302835d0165063e31181430d22145c011862d076e189c0298387071a44e43c0838f006a017c2ae829503d202cc02a818f05f240bc17a87790a2a0cd20c7c18f04d914563a182f90a2a02fc3d387b30b8211f43e540558c4600d43c0816908f6048427f8a0300a91b6e82a83b5876a0c1a348d0c10045145682a83b5205e38421dac0b101ca0ed20a1c29500a6008c35387cf02861b6c1c7885b10e614548bd412d8fa20e3c3bc838d115204b405f43c7878e4fb2311c05312760a5631182948ce3407c08d462380464d748b042af80fe117214ac295055d14762998412899f28ac3348a7a852b014c8b080230d4e050c36d838d0f9e4fec01a8781071e133c3e4871d100a20bc51083b482871f3c14a403580a600d41928f47218602a201ac0350286147445c41438046050c02987cf071e0efc1c6824b90e60b3c05f4143806a1a4428e86710046050c1e9824b026e21849ad424b8a3a1a4401180350ce2050c9ad8623049519c657286708287008c01a87810c5218b430386af22ca0c0c0a18ba10ce120463ca8793196d1476029877900461d4c30083f31c9e4ad4115883317ad145e416866510b900d6498803502430d1c53d866514fd025e808838f071a208404b86f0813b1d0c07440359262014c3bc80230d4e1f3c1c783bf071a02fc04e82cf05fe037428b83d302421d4c09b88612406147401a4517a57a105c20887430a2e2042498c0230c02249c99148638f9e0e3c1df838d1087503c05f412d90e612d48bd40538046014c096894510860f3c0de80a71262218c4ae4991879e26424aec023128a0f3c053895c936f207c27949918aae19224c2c57b1faa11aa4bbc6ad25b204340594287879e0a1a4a2c023261e008c4a28329064a4d6c3d887b3016643040799216928b210c4bb8665128a30924bbc023025a25747a3832921860c949ad93ef0f621ecc3a18f27008a046c07980f1066a08944b3d24d0add25760298c2910870d1c4ae8843128a199453d495da61e008a4a2c12d00a6008c498c77d0452283c95a84892725240e987855111b223b63bf86ad016604dc47648d9a1ae268c4ae48b99852218e3328c2490bb218c6a5857f1ae5210e02991b2905b20b46bb857b1a8120b62bc8bfa896f180449342af855e12da051c0a30c65206e5c18583158517ce2bf8ac0825b014c09682af0be519c65b1866516c91926314862d0e86240a2f9c053025a12de25b8b7c814f18a405385ed8c0a181c4ca45b5a7da4b64268c73f0e861d4c07480f122e912de3328b788287050c19493ef064a181c19a87b101e220cc31643bd8f262e7a1dac55d05790abe33886691a4d04d605780bd096d04b60118053025a18043be8753125a008c3be86010ea604d41e985b4826b2f5c011412d8c021df41f992b5045618a4419812d055e3602048c60107b60ef2029c0230d4e02448c981350ad6006c1da80531f7a0dec85043b5812204d431c9160826b008c04886a7026a02cc341930f0d4e00a44ab82ff0dfa12bc3eb897d01761214245830b06ba0ed223dd1e118390ed60f285850be50ec62a88bd88123008c4e78090850f161c526409180464c3c01186a7016600a4860835d012104b63a986031c9d02462f6812d0046430435380910c5a0bec99882190586036606c864881231e0c01186a7016643040488627261e0c9419487430f6603cc9b94091850e008c35380b3218202420bed09910bd024600d809102f90bd617a84fe82fb110c08e87810aba07a458d90a909fe1e440be816513920edc1d88c1d00ab1d2448a88b702ce01540818a4887630d1c5db428780461a9c05989990efe04dc1438f27066a0afc31383251e8e2214926839708f644dc1d88d80850f008c35380b3026e047426880fd050e0ed2096c023261e04b217ad1ad126104b68b08f4722c2008c353862d07a60e8c860922b0bda04d47de837b05ea04b43244135804617b48b086910d4e18b41e9922b0c4e) (ReplayFast.packedGroup 6 0x4ee4306825d138a1ecc27a425d8142108412e466f8cde18344fb466f8a661a1c2998a030cde25144f7466f8e92281c3378b931942151c5314a078e920d044ba8b9314f9280e7c0804909922652500cb5f06da2d5a4fec3671969270e4e18c2493ef088c132826903fe0b4c033830693e71f1c98246eb9e36474c9af865a8cd7356461146658aa230da1dad1f7185100ee1da80230dd600ec3328c7726ba008c01d866b0dd631d24f7ca9d154d06462ca81908dd700ec375866b1c3927b6332866b1a3527762a08c3487531dd41d446eb876a00ec332935d0a3514a62d781830fa23954375886a80a715442d9898b0a52014a053c3cf014d09d613a8d1e84af16ac86b825700a610c201dc03b004631ec1a0803b14fd2516262854f128a1dec1f987b303e20c9a226c55723124644263844d0b520f0421849d58a9e097220bc55107e640441728417047e0e421d8ccf50b022c321d4c6eb0ca900fe82e83b10aa21dec1f983a9007d099e13385410a8e296a4e0c79302cd26f63c986dc937716f49ac91988a53127c294898a848b09142bc8581167509166b9857d1651039e122940501cd0ef63c883bc93730fcc3bd935927e1263e4c78b2d0afa35da4c7c5790b022cfa4c5d11b202114a625883f30b6640442a890990a512586612836f161d089e3a08743044d257e4ca832690370bec40d403b876a4ba401d43f587e60fd21d4c3a91ed5030e1bf80810185206e35590ce88c74eb486080d882eb05d40e8857087474ba447e42cf9c1a09aa125c0b300360e8c47e40c185fe0b3a01dc03b13721a9c1a587cf08c60304125803b13721a9c1a590c1016600a421884d50b8605cc2ba47299aa2343a2f4c81b0bd11a4625785b3077e40442a889ee8cc31c9c3b0875d1696321425f8ca28bc31d7434842db8e520e8a133ca5f0a8a323a01dc9b900761a9c17a90c11371064608a8e5c812b25842f08d488077025401d87d7095e064435386fd12fa122c05d9125076a079451041dfa0ae1bf20c8c09512be00ec04a819104ce19e42e2815d1ece077a0c8c095007601ac0c890f3131506464c7866103220b6a4c5c09500461d244c586611c3a482465245e98bd22c9a122d405165100ee122803b137302544d1c02313161984720498b8046146c63b495da24a36da150c6a9094a427c2c983c90542302a452d3811149118e04a8462899f265491944638046262c3348463099d04860908abe848b1e044ae802313463d1c12249a392ba268c7a38442934726e458d879112ba025401187491e8e268c48089431c2a281a4dcc95d218202540118f471c3e19844d1cc77067630924c7cb0f06e22f224c5cb79067e31da4aec0230942257458d8ee7004602544c5873502d202540118749223231e45d7922118cd262e58d81691dce1d243cf887d1202250c57787bb223231749ce8cb492bb0254860895d12bf348c3308d2a92bb140477380230e9205a448086a9094a2c643d3832511f925660e48123064d25163bd83f30a9e13140f88e5c92832fcc61f857f186124c64a08a56921731bc2bf8c6c917345345e8489f8f8e1cd2412c2232551192e639857b0af2320230ccd190af233fa1f2c65b13460f9204ac09521860ed2250c73518fd105e0e881cd0a510f962b68741131d0cb66338369175d02561da8757012a15dc1f2864b0c3212bc3eb84a10aae19e48b98e75065a178c0f285c5104a019c20b4619812a0ed42bb864b0c3225d2337c89f0afa160c641464b812a008c30fc5f3068228642c08a728be72bcc2c08c6e87cb02542bb83b50be627b430c83e50cf2242c32543e592b219bc1f2857d0af62b021f2c9590cde0f942c18b848c331d5c35484a5079211843f38411098e1acc08b8089219a2c922f9c095004618644f485f28c33025401187810c32187c2c0866f16e1206e2c0857f163917ce40d833f0be5025634180231172025411c81d10daa36dc3ba885507120b2405f48558472074436a83050722196c16b93651ce90a961a08af2812b0ed415280948f07153c11f4095812a0ed4011874916222b3c5798793123a21dc0198f4715fd02561da82a5076a3d1c04a431b92622f0204acee7012a12bc011874906360d043a4891d10ee250218dc91b10aa247447a8c6718ea31e45d785fd04e20c6c90e8c6d0d6a01dc91c8716854b3d1c0b4423f8ef60fcc740895f231a08fc2b38528812b0ed47a381691dce02543c180230e92247443b88f5128a319c6398c7518f22ebc2fe82710d021ad438b848d267e295a04ac3b51e8e05a401183b51e8e3b9c1738749012a247448d887710aa0a944a2c341128329f451e803314d10a9663a8baf18ce31e42fe82711d320a9420c8077181631b204ac0231e8e3b9c3c18749012a1cd61a08a7314ee29f451e924b14d102566338c6f14ae31e45d792050e6a0252498ccad006633e241accab006633aa325c757095e155c33c858d22e61c5c1969009082f043c20a84170c9613c441a490b82ba3d9a04dc09b053922e61da8f471262242c45c493180461e043a4861f0cde24c41888b7b240a2d5a498c66f00462da2485c33f16d522e60118b670cde31a244fcaf50af62be2417c23903a212bc42093669037206c640858315ed206e2c0857f15e917ce40d85810be520169f4890b1ae1050e0a19407170d1f269f082fb2689))) (q (ReplayFast.packedGroup 6 0x1e4c8838a1911ba49bc1db8f4705e629a448a81b90afa12e44a78a76842717fc35f8212854b0a9450c45ed93ce17b496c465b9cbe343a326c9f3088518ee3a787de8c5f150440141b186da06c2232c793184d11562c4846481c7038c22a43c78c0a0f1a30bc7490c7513d63c9921c82831d2c0a044cf8f223cfa10ac5890429027e38f809e819f15e406741318eae04c20cec7b1033908ee266823a89071e4c64a412f899a04ba20bc6a527c5105633487e887f715fc3f143f186da2eba1f6c01911f90f7608a92da803300641b2832487430d041c5ca1906e228f218dcaf306e22eba182cc6706d62bca179ca1906d629a2154cd1319f2195c683418d80320d9401d92e91e8e05a4179830505520632182c77d04520c9c19a810b22e906360b4879d15b61e1449188b5060a06343008629076e441c18d8369195a4aec657431b97824aec5e1430595b61e14491832d02d21e741b285fd220e0c6c1b48cad060a32ba18dc74917822f0c3648bba860b12ec60442f397960da465b42d197960dc458842a98f020aa48838f7285530aa41b593010a7e2862154ca690a7e32ba146ca7d068231e2144c589082d099e16182c105e60a3211fc5bf086202ec0918482844729dc2bc8a72841f0bcc13240dba03a196a063c3ab007f01141ee40318eea133a00cd2e926ba0064018877d04520cd40e689a71e8e26aa01bc66f129d00660188757006e036c01f80c710820064168820f047e2074879420f80761e443c98ef712a2083c1398d60803300dc01880db003100fe06d8031006e1f5c01d8019105e00fc25489b311de39d47bc86b50dae0b9c11182670fde1664435861e84cf00ec1688f790f0a248c47b8d2304ce31ac65488a71771099e01d84a91ef2348c1688785124623dc428874904ce33fc5e883b709b61c2420f807308320aa478a86170372337201fcee7047e0b4401d8f790f0a248c43c803f121508fe01d8f79140d00fe18d857f047d00663eb83f30aa212bc2078415007e019c354858f0032178c41140db806200dc2c687d70eae441c2ab84af0cf2178c0f280db1b6e131c866841484cf00ec1688d23114634c211fc835177d08e688380e084473b9c01d8a0681c31f5c226403781c200dc8618500830301941e68083008d03863c08031006e03841ba81810f8e00ec375838b0f0203840c087c700761bac14e86a912890606299823f00bd038611b862f00761e0407087830daa1f3c11c8181060a0a24326865b072217042ae8ee51de60fb473a8eff088a3ecc21883fb107a3bf477d8895074224e2070c78100be060413340379e8e00c401b8577220e25d423286a90792129460586b308c239d421189951fca088c44140379e8e00dc01880e100761d2477387830a6627bc48d822711c231e4343926e81c300ec07088550f8e1bac50340e18eea1d5c29984c7053a25cc3a287af09e900de01880e107e200dc3c1c03b044e0e6463f43f183020dd43c141818daa0c146c840e18a660fc2018c0310efa08a419a81cd0fb600c407080310efa08a41c68335039a0c943d3818111051f6e09e80f10651144e01d82fc806300c428a44eb9a2a15e467d44cf90d2144a202c4cd10cd100e6ba857d1655097647f8c78830b37142bc8d92806f11a4305860d099d00c601d878104ba061401880e10efa08a419a81cd062646b44e2813d0f4e1ecc1ba837d003603c47c28f8f072e3e940f2808905ca38048bc8403080a1cd47798eb31d3639e46e580371de903863be8229066a073405082e5064a0dd41cb403189d606143be82290dd20e3419a81cd04ba1d5c189803b0f0224b48d689c5043a49fc3a187a70f6603c40338e0101ca038439a803126de1572018ceb31d363b240188e208e6b14cc2fb805e89d7061472680a1124e108430689b104521df419a8387106d0ea61a08a7c830b430c0c242898fb60a2c144860d0751136625181f089430d04539449f93ba29ca1c5c7491202248c93382fd0e4e1d845338c990ffe2bf20c2cf4703090e261c58389017d105e3ba83f3099a26ea0c2c25d0c3e06120f8c7d10b5e13647454185882e3b9c250825d00761e040f884a3044e31e424f82d1030a0bf224fc03b0e9239141db8d4f18e9089e3a48ee7123a21dc1a0893083e3105c77384a104ba00ec3c089450a663dcc1f9877b09d6103c24f822703e20ca2275c77b07e600fc82e849f044e3daa20bc4a104ba00ec3c084eb082e128c2c790c715b63dcc17e44eb80761e54391872d0f262c0c663825914d9105e01d8781128a14cc7b987d1082e1ecc27544a184ba14044fb82678e923b9c480892300761cd413392670941281e56d82fc93ef097401d881113ee281c2998a12940f1d24480892300761e14393876118de485407f8a038a220c9a4fbc7491202248c3c0805f15b61e124a2c749122a237c48089230f0a1c943938761128a31bc052921514b2040c57a49458ec21c9c6488a610ffe2bea12ed1071e8e0972375c1e90f260bdc6f8425d84ba1bac4a786350e821d0c26584c9022e280c01646eb8cde183411186eb03fd19be1e883c1132a207c97f425d8cde1df4114825d066a153c0e6813d021e0ca2337c03b102219bc4a28adb05fa15dc4ba83c90d66119408b810f132a21a44fb466f8a6609743374a03844607fc78d865484bb1df41148335039a) (q (ReplayFast.packedGroup 6 0x1a52292cdaf1b2a264c5aa444f8ade15d43d7844f226a1492397c37116291c7e4d189128e3b075c68b471582061c2637783d8806f207c01b4235815e08d2237c74b24e900a60148587085e11ba37fc0b9015a0c1a37cc42f0b7d1bae35d8db8850b0a1433742c78ec60b1a214c42921611b26590856e8a872ad46c585431b7916ce21690dc88d316cc234449d8e3a1c54256849d05ca426470c80be8d871a7c38e46918c02134233ac59308bd19be002869685bf0b7c14246618fba1a5a328c0450ce1113e2278d6a8c3f00a400f811a8be71df44e345ed8ca248ba0fcc6b903f116ce305860d12bd168e13884f48a272a8c6cf81d7166d12862ce86bb1d8d0d7e32f85fb06bd127e2a888d888af16cc40944358ef2094a201d19111b105e61c787790b0a0e1c2d787c5100e12142188815005205e2200c7790f890fc646e88f724de303478a418d898e06341d3857285a703ec3fe82d3038d0f763ae875f1a090f6604f82fc878f1d7c29d82fc8767127c2a3854519e50ea61f88c0683771d240dd82fc874715e463943a18cc20bf21bec4030af2160459e4341874215fc2bc8d4c8283248c49288dd02810cee2c28736865b13343bb83b285e314dc13942eb876e05fa162cf2318510a3632682fc84730bf411c8ce10af633ca12bceab184108e63a48901019e15fc67242278afe2f5206cd3ad01b1079e1388cae836b02c4162418d898e455c9794075851a063452b818d00ea151463781b500ea151c29f818d0a6631c463981ef213e0f0412b41b580ea151429f818d0a6631c463783dd11f906360f38341031a0e8c03a8a73093e28641c585810f0201d47b988fd036a3d1c00c82270d22014a0f3d0c311f906360c680a711f906361a0803b14f2079c0c681ef10760edc541926f11b60cfc19d8f071456291400c8e1514f506360f383a3068228f403a853311fa06d49aa818d143229ec11c8583232229c211cc8fd052e14547a3823883cf0e8c1a08a3d00ea14cc01d8a770a7629d484f8a710af6079c522935507161a1c29642db8afa1604547407585b6295c16d807506922da216dc07503690b368da825d81f61bfc3fe424b9a76123c6b8419f99a6067c53941f38226043443041b990a6211400941b5867e484a0c8c72f1cf608145d14075836a01d463c417f85d603ea03ac1b5007606440dc807511fa00643c9831b05b631dc2f6875d0be60bf203ac17f036a064403a81b9049623f400c879318f607cc63b87d10eba445c12e8c7e849705fc0c880750372092c16681b5007623f400c82db8e922bcc18d8c6d18ee4fac4919276859b1a9c4cc87d70952163c1ec8457019a26cc1e3880d05fe121401685a3017d092e0da81b900ea1f5c0c8879302fe23f400c81f398ea0c6c63b82cb03e617ca0dcc03b036a0ea447e801902fe06fc0dc86af18ee31ec88b86b70b4e24a413787eb24a60aea0dcc1b5075223f400c817f007606fc63a8c7718f617f43ae91170d6e228c49189290ff623dc3f586b1086a31b203ac191036a00ec1d188fd00321e4c6398af3063631dc2be8074832306e40bf88fd032200640da803b049631ec4f18c7e837306442c888fd06fa1f5c16681b502fe23f40c887d721f631bc00c8c770eba31d401d8273119631b20c8c8fd00321e4c0da803b032206e43e3832d18e631bc63b875d019d06e616d8191036a23f400c803b037231ec63b875d0b4e0bc413787fc85b723f420086a705b510060da83a90f8e0cb40c888fd00321e4c6398c6f18ee31d42bc82ca875323f400c87c885e331cc6378c7505e231b20c8c8fd032205fa0dac1b507510e8669f857b1ae90c16200811a836b0c141d18761036a1e4c1d0861f0a250c160bf8305074600ec3b081b50f260e8425082fc8ab74dd476444a18aee4ffa125c7770fa216cc4c580bb0cdd06d601d876104961e144918879060a05fc47e8019220e06e40da889f0ab619d4250803b0b4e278c45c4675979a00cc65c41b58cd206d2337cf47210506d647b87930ec200ec3e381b50a3619bc0678bc51a220524658466f8f2600ec0678d148a372f0467d8cf7029232b20dac1b50df244b420c91228943278c695424b860a1a9c12543ed947a0d1c5d1430580761d841828785124612841d183ed0f2605fc47e80190742146c5ca86751625146e3c9866e89430e8c06a830511fa00641a0851b0a2a28f453482710b4d0c1625083a307da05fc01d83048d7f1f5c4ae8551095e3b642f181e4860b135c18283410c3e0e2c1cc8a82860b1e4c3b08341054a0e2c3488304894338741f683a311fa0064250876101aa0d0428d8a3d14d22a0c13886c289431afc70e876100760d0425046bf8f9e232a33ac9e3162d19be01d8b95019e014c58544a184e629c21f6c3ed094119a62c88fea87db23f497487930ec205fc01d83411c3a441c152838b060a015c0f743058cea29da179d25d086e1a3a0bfc17f18f205fc1d442d585aa08d20dcc6af05b505fe56d82f300761e1449188b515b623f40c681b918de295c638817f21860a920dcc7490a360d042ff8a7314ea12ec0dc8f4714d10bce1f685e100761e14491892505e623f40538c7911fa441c15287490f26441c46e8c7524de0edc7a38305122a15f498a8c7285e70fb42f0803b0f0a2494491874911fa0d0428d8a7d0bfe0bcc0538e1c85e7) (ReplayFast.packedGroup 6 0x3f242ba800b0d2e1cfc19a80e3844a0faa005c781042e038c2cc869f0d6a002ca07800d01562f842d887ef0ab515d619287b30652430c08d8fc90f4e3d1c1f380050d3e074423c414f8822053c3614515801609b21f5cfaf12cd0f9e002869f07d60b9212cc7b304b10b9600285e3064a1ecc03a825987ce170c2e088730b3d02a69a48326800b09640548f47000a087e110851504c90016002853305ca0ca419287b30fd2087a054c2e504b215d488383251e8e02a22bac00504b20b943bc853306520c9408787b322ee088429bc10f022e1d5c01683ab043d027e1948f471f4a027a28dc4550c26473a28ac6ff1f490b967a382e4878b0894134417b803603d409b817b057e4932172c3250f661e9c19480051ef214cc23983b285bb0b9416e8696813f0cd479a8262800b096404f80050efa08a400c8609277100167a38004860f1f744b84245878a00b2073c0e705f900160028259064a1e9c04f8329021e09148838757060e11544ca8221213e45dc39f8f8f03fd0c1e2df8023047e2fbc3ac8515089a25d2077c3250f661ec4194910701de265411081ff05060f241838264800b091412c8023013e0c94194810f0f62045c3ee897106aa1ecc3d391070df216fc4ca842b000a088433082830a2a25d4263894f182a1f242f88f2b04c514563c2892302d21d2448083990ae909167a3824504b2027c23ad1070652043c23a43c58f620f145f78675208243c223ac779113611d42df821d0442304a272c61d11c224a41ee878487630f7417e424584b2027c3ab8329022e043c0a0c7790fba1d149dc8221103d027e86182590eae027c3be8229003218248e7892c813f3d1c04f8259028209143ae875b1b1a16045a74245813e09640118785124623dc0a0824507620cec2c08b0e8763091412c8023013e05043c283b112521fac49188f711ba15dc96583b7064a1ec4879833b0b022c4c1ca8b10848b027c12c814106520854879414182d2008c0a080e787321d74695409f84b21d5c3bc809f0452276c00c86df039a182432e895b0de5027e7a3825907e20f7404f857704b2008c3c2892911d61fac07382a506fa091458d880511460c941db87b1131e0e5634783952259039e0738805110617a2073c7790eae139420087e511061ad449680e7042217ec32044e59636125610a8328813f096404f83f181520c9204fc3f102d209643bc80230eae027c20087e50d6a24b4194821101fe0f743c282fd12521cac3ca86ef11d6190466243a18916080a0a0c0230f0a248c3a4839912020e843ca8cd7199605041398cbe87e305a412c80230e920e8449192770f0a1b6c393875f122a22dc194832501fe02a42728d688743008c3a489010f2a1e4c66388010ddd027e0b48023074249dc3c2875f166635a4400809e874305a40118749124624043ca87230a6e1d2449189010f2a008c6588cab196618bc656433b8a3633e2196c48d07e10a961c785af080216141c690f9100d09667a390c3054a096429985e30fa216bc2c2833b04a62e5c0ae85c50e8221d49b742598bc60a9444a82a50bc601d40af816904b109d62c78fea84b3096413a85e300ea220c87983a084b309d43cb872d0e461e5412c42a5a1860a9211cc23912450a9603a8f470bc60a940afc7750dbe182432a81dd02be1c32152cf47054a178c19684950a2a003c2f181b700e914560b482750a02145224ac16900ea1e54391879713e206dc24a8537996605063c281410a470edc7ac897f2082010419444958bca14dc2a08ccc865b3d1c0b482a50bc6148c58d832d0a6612544d183a0892b1e5439189f1195a32ac1398cb2865b16f43bb8495065a1e940e690828a4705a42f08b1b0e92148c3ca89011246003c3c2827593da09d2291ccb5197232b46578cab19660b8c658451585fa1d743b08c76854b01d47a382a508560ca408ac4c70b0e04542b042a5a20e3d1c2f1889b00ea3d1c0b4839b054a14cc4cb89ef23120edc4ba85150f2a19dc4a98d108a2b148c658439b8bc61dd43048474854b3d1c26385870e92178428a82a513461e14491889d12ea054c1948561083232c4655839b1775226e2c3854f092922562ab889a910716bc3f287f284b32bfc53482591959219e6588579195921561378165035107963eb84af0aae16340f2472f8e5e2f3a428c7dd08e91c76540871d1629211635484a507924d3a1b8c79115022c545e78d171a161c741b889a49083252c8f7483da51610ac10148379b1616045a648359a5e0a5c5e7482f82fe0edc33e48238b321ad4345481d8772452405248139a5233b41dc9034897f15fc25f40db94a2036a401c04508211ffe2fe8bec8f570f343d547e9878226523f1cab915761ae455e47838f062f3a3efd30f00e91ebe08d80f50f5d1f26033840b081207923e2c40b05a91ebe7e48bdf0ac1178e1928375072507962f181e50bed0fa608d806505a9087e08b89b6800b0fa4002821f03fd06968c681a525e512062408882860f259418380e508c1173e05f88730b9d1bae3758eca8f070da465d47379b2a1b746d7442f82e2162c269842f0ae51bae0a58ea28b77403c4b54185885215e42dd8bf90dd60612214c7371b12361a077c0ef08510b6616c83068e6f365c4ce8d9285771e445f3408b81160aea2bac79519790b5613682d504d10b7e35190b105be))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c09c801500d60114020806280d705a467e811b02123f242b0859908320aec41b858110962d42027c01f0652001c2f192e908aa087c4ca4029803e001c1948215003e178c974810f022e1f740774007803e00a43e7804f003e00a435487cf0eae0384194806d071a1de400f80290f9e1d5c044806b0b12038c3bc86a9060a0114020800708be0e3c256886480d7007c365810f22ee08840354089871a0e3c04441158dea0cd2044c6a90f9e1b3c017871280db00a4044832902ba04543bb80e300d9057600f812f8d9e1112044c01f00521f3c002812f179e04542ae805f01d61154194816301120a2c73182ff088a129442d87ab0b8623cc084844e825f00a43e7801f095207c474587410b8a24f49b7887302e64cf208ac02901db0a8400f4029a5d200a2063ccc9199e195c66840298052007c2c493070a222562014c00502d200a4063805f162a2a046858cbb19fa1e544c940e78bf634a2063c01f000a00a40718329022a10ac0634029803e1f4425185af110600a2044c7e712ca010413182350111038e860801e81c3162428887b480533a2c2e28028818f09dc09c402982ba1bc4447401fa1863d1c50a80e10bc600dc00f83290eae13343bf812f252e085c01480e3057900de2f1802b8ff23ab200fca15000a1d5c07680e10bc60ca400f82d525d20c9404f87b1044200ac063803709a6042401e80e7050630ba073c2470baa039a01bc56118261d12015cf270c4e0f0c3a18216803f03b41948741042e187c194874101da085c00f802b000a4ba49d780ff006d085e2b0843117be02ec091856e81db1d5c19480e10bc64c3c01482dd018e027c97481dd044a088419287b11f0a0fac7d783070e86134c076803d04b20fe410b42dd81c20c943d8873f0e820b741f541cf8ade073c36442f79c062a02014c0290bc50b963ab8163142a0f9a073c16901cd0af604f85e280bb0f3c3244037806e0172142c74b20a1096611082250509038697480e080db1d5c182816300d903867aa82bd000a096450180e0857b038450a8fea83cb12143e540e19eaa03840f28179057a0ca216ac23f17de16fa0f2cf550652079415ec00525d2096607f93af00b9079619480e103ca0b5419241e58fa211320dac1b500ce0792070cf55057a4c3c19480e104b20c92070c0ff01c10b563d981630b5e3f241f442bda5d2001419480ff275e043c08b88510eda225402e40e1800a0382073c61701ce34ca0dac1e50aae06d2070c0e11a6501760f489790e5e017214ec3b7129d098632f8d28829f16e41c8413b8f2a1e4c66d41399a66348441a8d2880bb01745e740e79a42204c67e40e19a423dcc6948ced06be33f202ecb1519da1c7402e4005a5d20012054c02d027603c4295406d807a0b5200cc5c322a9002e20b80410195001600290c1000a0c943d88f2706520114861800b064a1ecc7a380190c3e1eba00cc3cf0009002e9878005800a002c00c869f053a178c02bc77d04522bc2005cf47000a01b413090c300ae01b400582e50eae0ca40b1851a80af0014036826100ad01ae3ab8117021e091202bcf79000a01b4354800b05ca015c3eb89570dfa0bfc054896300d502a61c7885a80af01b400284a500160b9401187810eae15743d58df907ba02a44ae90c302d2022402b83b08153129435487cf0696053c07340578aee0df440280571c8501b6172806d220e03842628005001605a415e835505ee14cc054877f1f1e3b9c011835d08b615dc52687e9064a088448f87b10f4e0cd4204813908f1116e3a4891b11c2116a1aec1e90cb60d7475e445b8efe008c3ab8325098a1ecc3a28a4d082717e489743558b1a1afa17bd107004607a42a78ec926ea196c17b875b0732228c2bb93fc81c301b40708533220e002c19483250f660d543a084f3078208fa1aac2e500da0ca408780e1082645da070c2bd00160b940369107000a03841aa8023220e05a4773897505f9104e29982e504420ca419287b30a6d0af600582e508ea01b2141c7d70f621ecc2454217842e1042073c779043a3d7c496406d80160b9401180050eae0ca419290c306ca1ecc15e82830efe027c0638211060a00f477387490d7e2c6c073891d0a6601b4a0688e508260f7c22d428380160af477382e5064a1ecc3d387b106ca430c011800509160d54007828289171bf4257897d0b8a122c58043e7a39e304c09743078c620faa15ec2e5064a1e9c3d88005071a0af41df838f10850af63ab82e506521de406390c3001600143c083050c3e00f40bc82c90aba0fe4209428396360bf2130d1070541085e10b841280c302ac34b400b800a0b9400582bd213e430c19283290eae098425281630efe1ecc141868d00c219440208e42857b002c19287a72186001449b800b21863d1c24a42838f661e9c34f845d12ca24f2130c4a5226d053e49e82610579002e17283290016053c08b810f060d053e172800b0efe0c947a383e7029e027e8618335039a027a0a7c7b3099a038a005c2e507ce002c014c329021e045c3ee83250f66430c7a384c70052265411081ff05060faa005c2e5064a1ecc8618f4706520f9c002869f02c6187c442803f001600f41348225029e145434b855b8e860faa0a7c7a7226e22b40a7400b85ca0ca4861811b01e203d47a38163110a4ebc19287b30f4e0f9c002869f0046) (q (ReplayFast.packedGroup 6 0x2cc9d590cf24fa0be41f783f6831f43cc0c7839919fe077e07a83b72565063e73282c513c63c6207ac74901ea248c3c287231755055606c908c81eb22d407a40a79cca3c6470a896080a7014c3c08f73000e1e0423d84ff261e110c01d80a680a74c3c003844300761e0423d84ff00a60ecc053c581014e1e4c51186ee814f160417e83d90eba0552029c7df261e014c29988d880a7001c01d8443261e029c23d878109fe16041cc80532151029e00384430fbe00ec3c086a7014e2c6c846886321521e441d9818e814f1a9c98780070ea6029a0c7c75b05f9029e05385ab049e435a0b4c2fd0f0a1e4c4918c27116a2c447f882a882bf1d0c0f98f56829f16a48b99189074e08fa0a1c06f0d6504fe9588fc68263499c93b86448247312c6238c3d180a30fa037c06f047d0176299805c8237105c02180ca81eb063c4804007a5d2430c9ae8f47000d029e3eb8700800f001c4e481bd024604c2003c0070262029c3c0803f00760f4c1e59257027e14cc07a81230d4e48ac1458143065205ec08d4143807e0014520805f03be003207ac007014e04fc3a980f51ef104fe1e5800702d2029c3c0803f00761d249878ee7027e04549338923093e2c6c480413f800e04c4002930f024635ec26883288247048c08a41319e8e001c0b480050f0200fc98783bd014e00ec0a789c9027e04c42998f790efe057c462814282bf1d2448d88fb02be15145b8415f946a289c5198a37029228a20a7d30f014e0f4c1e583c3064a0ca43d987ae827f1e0401f8005170104c60b480050f0200fc1de926712462dc45ca8abe81eb1dfc07a832882470d2453e8a7b082a29fa08ac781007e00145c08781007e0d24541403ba61e00ea084c53d105103b636686090f4e217c7028be9080d03a65b8833f18dd02b60568c3a81c7180c31940df827e2dfa01fd0c3007d026e3188130807f3d1c07683f101da0e1c076803f071a0ca400280df02c6045404d8230818f28f429f8bc2807f03a406f832901da001410b821f045a0854528803f06f61ac40af403f8eae03b43bc832901be03a410b8235042a03fc0848501000a017c2ae830302d2031c0b4803b007e0bf4393875f053e33c2063cb7f0276053c0638737040a038c76d4109843e085c074832901be03b43ab838f02460e3c11681630c3e1de4200936f0212191c32785a50936200a11ac6ad0469045607681150651085e974821f01da03a406f832901fe1de4002875702d20c0c9d781dd042e09642ae805f1636398c5ab8245029d09663ab80ed0ef203a410f81dd042e05e2122c3491479085e30482170e8908d630086510c55087e07680e906520e3c37a89da822b1de41c7811481eb180c32881bc81d30ca406f8163000a4594194800501da1de43ab821f01ea03c4074421f843a03b206fd2e90eae03b419480df10621de410f8743132a08ac496421f81be0ca408b810f0eae225a06fc0ed046a0ca408b810f0eae037c7c0821e81bf045c0768779099213c406f42358eae03b419484ef022e043c10f8779022e043c3ab8325043a3dfc122421f8ef20b543bc87e0842f1c342b2869c83e30e3424d40dfa0fa00143ab8fa70162037c65341a58e8624b20c3c5851fd5057e83582c100fe0c220aed21f20c1053e6008bf1137a2faa09fc0e31a6504f637386e5017d04e62bd857917a503be5c58d830cda3652076c00520c2001e622800681c70ba45e740e18c7a34ca063c0151b062d1c6d28ab102061b7204fc2710905022626183ba80db20842fb406b885616249b885710e861f0407b40598772488a01fc03b0f2a1e4c3778cc6806f0f3c0de4007a43200167a3803706520014003877b0452276c09b803d1276027a01ec11709c500de2f18007000a1dec26685bd2186144401e80590512187c01b83f3137200fc2988f3508224ec46b5405988d2001a01ec0051406178a01bd35d000d001600380051ed21dbc3d387cd0bc608a44ed8327006303c48bb4005800e00dc00285e30452276c0e6813d235a17cc26a87b30d91001600280070452276c0e687da800b430c0188037000a01ac1bd8fbd0aba07a4850813f007a0164540406b800a00dc0188cfd0e9a2f3c0f4805f0aba0054036806b027634bc48a88b7065203fc0b180c70dba0a2c13885131d7500c688392e9006e03843ab84c7000e1dd404488af021e045c01840e183d200148b986b3034a102c17b40898736001a035c15f000d00de2c2806b000e00dc3be822913b6073400292e90f061d5c49691770be646b437a87430bf2182490b90c30f621e9c9b793f30ade04ec7d284190b32127469b8d2f0a061f8c35c8f7b0a4901ae01b80070efa08a44ed81cd0eae24b4027c6f5030d00de01b80070bc61dd426c4031800e21a43ba8757006220943a24037800e178c027806b006d01b658a836b197501ae3e886df277e1e1c13d814e809f001c2f1815f006f1f440c187750b5e16142498814800f001c01b8f55000d00a624d8f38800f3d1c003401f8af2345a003d0c3000e013c014801f01c6178c3bf875706520c9404f87b304420f9a014c01f009e00a400392e9000a0c94071828300be185c00a83711a6d007e0278329042a007a027d2e901da00a6194804f000e178c035802901c60b92035c04f0652001c01492e9003e001419287b10f66038c30b82431a6e) (ReplayFast.packedGroup 6 0x9044da42f1a4ce24a43f5892311ee1d6c6da86b91dda0544381824d10910ad62999190856313840d842af8b32212a0d4c913104624fa05bd1910aae02da09ec6a306ee0a04065807f08a20e2409e84250d31049e22186b50d764c844b040ab89521f5c2c786a308560abc7ac845d008601fc15a82b10e3206a4093817301550bbe7ac897f094e2442157c6b10b1210ac3df873d0e7615b487780f703961b4c055802f055d0b0604283cd12fd02de21586a3098e427c1e483e126e2072c05b425793b2275c405411b85024c843718e94809746bc28788da80170094005804b000a031e5bb834914f1012e012800b1d4900860df83808017012c1b2800b064a1762005c04b06ca0c94160804b1422110c0118021018e1d7c1068e4b0016046c12b853b0f0a0bbc1c38f1885df248478387bc8237008c1068e4b1422155c08d420d8ebe0bc2063cc1f06de2c22010c04b08860b04508836500461e0401082570c5e392c0058e650a9e423440d82c5018e0bbc78c40c7891e1a1c10640218096284422182c10042127a025c04b018e0014180cc4d16dd031e02587812815012e0258975018d0b9601182fd12760f72149c02305fa0f1c1ee893b1a19041e61083c7183d031e02582c10046031c0028325022a1ecc3c883990e92245446f853300460ecc0838f0106920a4c53b4107898a25c420984f2818f012c243810715b2031a170c53b14e9031e3c080c721520b0484680230096121c49d846d0eba18bc23d920f05fa1e543c98131027e0d1c1048a69001628f209fc3871821041e3c080c721520b04011804b090e18bc09f847a818f0b0401183990f22012c083834714ee031c149c3c714e9031e16080230732031c3a48791122a237c299877f0525041e52285471841031e3c080a52119012e063804b0b061e0408a84fe8097041c06382c10f02045485487790095087e1c78779027a1f2c2db8300820f031c3c0811521520b0423d810709fd053e34f9210820f1e0484680230e920af42a2893b148a041c23640c7829e0014063858302b70d3c50c40c78582008c0a78325043e1e443a4891511be0b843cf882b073214cc1bd8005018e056c343924882b72afc515807702b50b860f7841312e1087e87982c100460e640a78329064a1e9c7a3821e854f0ee4274421f8a661e0410f8f72829f1e0417282c100460a9c170814f073214cc08d414f8582008c1cc8533054e0b840a742a785820b8487980230f221d2448a88df054e1e041a293db1cd10b863c082e105cb160c27f42e18f02423417082c105ca0bde3be860904524ee2172c7910e9224044738023073214cc2c6875b08da17ec91183b703de13cc0da87410e86175c9dc86bb26510b863c0908d054f0b0487980a58f221d2448a88df00460e647bc847b00b20294153846c8043032c4c480d70b0a00842d6842d09f5012e3aa84c700961d1216ec60923910b66304892685830b0490f42d5a62a3072160c781000a114a0d9c943121a06cc4fc41938bf6237c474914f235d056e0b0815b03250a56104920e820f17ec02c810705290af61dc80f4855b15141cc42a78bf2249a150c5fb11ba44ba14ac72d10390a4e3aa917323120ccc1db8293203d0a262a68402831b161c0c642138ed6084a141c7970ddd03763eb80dc84c7183415342598c4a199a127c3d50b6909163a58f9a847f14e44c942398e962022119c77d046508d63b282e0843f16142394217870e355206bc0d70559046e2638587052901ce35285270af6032424782e70d6a0b0c2e8807301020d4c225881f08320edc34a8f57021a1f72005c11b00161aca0efc6a50502443c51286e10cdd05a6257840681bb12bc2c293d6804b00949d6802500771f7c0038781211a00de3418b9b0452283c13480dd05b1009601280370076057c3144131a356309a01dc3cf004b04c49598025026206f401b87df000e1e043a4847b281611b44e485450afe00ec4089305123623ec0b48c27147630a40a48a4282d346cc5348a7d029228f201dcf79093e1f1a012c1310fbe001c3c0847b28164acc003846d0eba00ec2bf81bd004a204498282fc804b1e141c3802502d104c601b8131261e0f4c357881710c2189a098c3b7000e4c3c098864d0766001c01d81de826304c498787df0f02127c7b94131876e001c01d8131260a077a098c007261e0edc3ef803b070e04c401281df8f02077a0f9c2390f09077e23d940b0afe03d20c7c591098e10042d781550ada0e34242882682ab1004745838d21bd05062d784aa80db1644228836307060654036405d892220842f7925f07de209a012ca1d12423c1c0128e151385014e2d6842d07c100de3ef800700761e043a48053211a13fca05858300ba00dc0a0815508da49dc4918153070e32e45088811074900de029805d000e1e0427f940b0b0600ec854875b006e029a0a0c7790ea606f430183db0282132c3a240a78f0a05a44908f07014d05a617e83990f2634c201bc03700a505564e78052827f0e1c44d40538fbe001c01d930f027e014c7bc83dd070e2844879817902d1014e003930f027e0f74879805300763de43c289211e0e029c17e81df1ded04fe3ef8053261e05541c381bf027d055602981bf261e055409fc6af25660f4c09f808a82ab00ec00387df00a64c3c3c08155031e14cc8b081bf0d5e))) (q (ReplayFast.packedGroup 6 0x1e0485487910eb601e423d862f019e502c052930480f3008c1dd8f51124624847838781215201e43c880470e96131c10b93c080f3121c3c0857b2816121c0238023098e19ec1eb80ff021a01e41a381b1147901e63c090a9211a307c23586b500f207845d840798efa08a403c4153876e3d6209fc781007e001402380230f0a248c46e8153027e008c3c2892311ba011c0bf8581159e2d0c9249169162105fe0118785124623740238bc1168649242918cf882a72dc40908abf17021e445ca413f827e36d4310920f076e0d9416882ef064d04fe3a582051e8e2eec0a98ace80e71e1449188dd116a01ca06bc6a308563d6424c82030e864dc48a281cb23b9029e67c85791a2501ce0398620814b05d406a408d8f0a248c46e88a32582309a039c0730c3501fe30a819080e71cc4104832109ce2f0202ecef1184d011e9748046809309fc1aa40478f024234024804700ba01c631c855100e10176236804700921e0484680230c7215442eb805d08f601cc358858f09461fc4854910b0a8a01fc27f808703a24f9c098407388da017423d80470f02423431c85d7009215443ae8023281601cc13984ff0a8a10d4854807f8f2206ea02ec0470f02423431c85d700921544011883b03de131484f90a9076e4b2c46d8f07041e002c6c7859900b9011e0248781211a011c02dc229124e4be409b896d10d1011e24380230f0211b4023847b0c5e15042bc940b00fe175c052805a80ff01243c0908d00460bec1d384a521521c5c35a891280b71e0427f802324ee248c23d910b0a5e0c1c09f90a8808f01243c0908d0a9e427c03f805b008e0bec1bb822104c901fe0248065a13e002a024c781211a01243be837b0452019401186390bae01fc23d8f79011a0dfc2c880a72816128c04280870372276c8d680f10359029e2bf8352811b01fc7bc847b00ca1e0484686390bae0124114802309fe160418389db235a062c3c084ff004628441b58387229630b4178813080ff1e0484680490efa0dec0328557011a011c1bb404988da0f740328781211a008c31c804908f63de41be827324ee13fca0589230b02163c251852f22d60c1c03f83b71822029c2f390691312109406b404980ca1e04846846d009201942ab858d0f024234011804706ee009c110837b0abe087409890a90d7a07fa046c0650f024234024c049001501960118487077601943c0908d04520e940bf855d08f637dc317940b011a3c8449d87d8811b121c23d857907761e042ae8df903d213fc08e808d1d923a6c0c483c6874b1e0484682fb04c9062e1cc893b215105fe3c0908d00ca04f4005848709fe15f41dd8023127642a41cc8365074904f6726877d06f608a41bf8595008e00b44ed810d111502360f493771d910196243802307761e04846861500ca11ec317940b011a0bec9e884a50f9e1c5c85486b50e3d0236243847b0af20eec3c0855d1bf20f741be81e909fe047417e8ec903123a6a032c46d07761e04846813d05f601949e88c0b0f9e1064854886d016e04c2032c46d00460eec93b892911d6248c46e85fb07ba1e04846861b076e0994136800b04220884032808d0c8210340c5413d890e11b4011927712521fac49188dd0bf61e04846874b0bae186c88583b721520ef4358859302fe0e5427f81310afa054c09e9058877b016c00543bb95b2121a0f8c38f03e10e9e358838f071a0efc3e7802f0ca5083e112820e874b1e043ec8568810b02141e685e685c33c041a482e114ed0e860a386c4873706dc40841f38f3a1e5c0f942eb817202ec37b40a58af2150493b8923125245ac3f582ea80e70014011878100e6164423d85d708da502c7f5857f077217ec85492f7014a15145228391863a1c2a039c00500461e0403943898afe33ca1bec78107ba11ec2eb846d1ef209cc3c2940b124624a446e87eb105d07ce00781f286df10cc05f41bb948a1d742fd858106de19dc237831703750c1e0cf836f0e1101fe2c783dd0d62008c3c087d108f613fc2eb846d1ef216043c28923125245ac3f583b70bce0e5403f821f026101ce23d940b0c5e121a02dc37f000a008c3c085d708da502c3ae8487091e016c2998785124624a444e87eb00e61a3c098405b808e1654002802306ee08842a481310d6e07fc02d830706f507fe3a0873f09e607fc1db826f1b99011e040806507a2044c023437b804e08848bb43778e72023213dc38f017d04664a786350e821d0c26584c9022622249dc40498aae00141e48f81009204642f341e18fba03da0e8c00510a6004c21281ab03c209ea0d5c08706fe165c8da81d103550dc62cb808313f509ee413889104f6496a1acc6a3085616b42d88f3900fa02fc1ac874306bf1f740b79370867f0e8434a4309807e231a079c08706fe1a8c2cb825d0ffa03ec8da81ab04f609fc7ad80f3061248ec949846080d701ac0bac33f0e8605d21aec7550d46131c446842b07ae4dc48a2816f0fba03dc3e1867280d71a8c2cb837900d6321c19f406b82e201aa1aac58b1f261fb21a9c747057907e635c919703f20cb61968942869f131c1a2c5c11d6d0796351883c80d301a40f241d181e648da0e4c1d1039224ba19fc42b1d0905d62cb842b01ee4e940b881750fe90cce351842b01ee0ccc37082028667165c215816b0ae10c1e1db8a52860b1e541b389008483) (q (ReplayFast.packedGroup 6 0x19ec07f857d09fe06e43aa87d9016e3c8403c8d2e8373098469940798bfa30ac65d8249179d016e02d8078835304dc4b683f48277249c05089d50c12108203cc229000a011c3a5813b070e276c8548385235a1e4403c801f123a3c1c0d481b1189e31420d8ccfd12d2342a0d4caad0f7a2a8a09dc047000a30ac023813b003e2a0467e8d0b19761e544b4413b808e00143be837b0e961d540d48195103e0b744c1813b039a24747838877185608a40028d0b1976345c69787bd061e0d5c13890a9179e1ba44a6889104d506a63aa8e4d0efa0dec2bb8195103e00b416e80f1130613e48d683c903190656114877d003645da00fc01f19f903c6078898281cf0c3c073824483230c3c1224189897608e20adc15b175a0da460c415b86da0d9c5de41518f22400a026c04d08d502263c886bb245100e632f85fb0ed211bc01c8201062e491c2608088820f1da435d8106827f12ec10586dc827312ec3b4839e824317ec3a5861b2446238c3969046822b1e4435d8984821347ec60e41078b3a0aea07bc139044e2f8a03cc58700f101462c384c70592224a00bd14501ee005c9b884f703960142046cbcf041230aa03cc4c70d9101ce5238579149501963a0837a808f011c0118065000a0454039815b011a0d24090807916e21604156407980ca01e4083804700ca0014046834900e604840ad8079022a1d6c3c88781007e008c5b9853f05fa160c18084c7016e2dec14e88a2811b0194002807302b601e408a87910eae011c0118a3d14560e2c102808d020e29cc2c0846f0bf2473a083d235021e041a046c047022a1d6c3c0808d00163dcc09f408d800a1d5c0a88a3d14561d6c01192671686248c53e88dd011a131c16e408d947a28ac9898a7a80f3019408a8791000a011c011807900e6056c046892324ce04241d98a3d14ee28ac1c584c50afa081423785f906b504261a4854716e902363a5808d06922d5c9ef8b74811b1d2c51e93df14ed01e603281150f22001402380230e960b8493389231256235c039815b00f24f7c7398b7480f32f0c5e28109147901ce86180658f02011c011807900e6110c046818900ca11ec1f6800b0322163c29987f1037242a20c8c78107320af48548275281506263c084ff0b0616040c0d40b213e11ea046c78100e613fc023844300f2008c046818108f63dcc1838a45183e040c141823e830306040a8c53302a106063aa80470f02110c84680230c2a0e64854800b098e0462046c78100e613fc03c908d008e008c30a85830b02502c23d8755098e046415a8643098e02341f64151a322002a08cc4330ef20e3c1c3888308024dbc28290db0daa0a444ed408d816e0a7404640318062276a039c079008e008c3c0874b0b220fb4039811908f605440c085330a8a1fc452290a906da08243c8891508de3d0c7b0873309be0c8a0c0c151023211ec039804700f2008c3c081a9260a0e1c06a90a90eb6499c1398923281645ac35184a3076e3a4c360842507ed054608c847b00e601e401187810afe502c8b890d70b5613340988419030242a40a8853309ba125c8c085d683034a2c8b88457131607c4294415190da1994236411980e601e491a810d020f0ebc3aa828921ae0eb42904073808e0fb403c80230f0201cc083847b1ee606245228c1f25120834491940b119e45ac60883b722a20352083c073008e0fb403c8781211a008c3a581070a6604641db83d106ee0dec3bc877d215211b43c8922306da291429f8c1e820f011c1f680230f0206245228c1f2512248c4678c11070e06c4854407380f216443c0908d020e11ec2bf940b00e61de43e885af06f607c41c68e8b10d60d146498631032a0602039c47b0f0215fca058f73008e0fb401190a90c863d444918073032223dc3c08f73008e0fb40118c11037604c404685fd04e20edc34281510832107c2eb41bb91ba1e04023908d004610ac0c5846d22d24b2a0c5c77d0c120dec16f4073856201ca083c0790f02423401181070a6604641db83d106ee0dec3bc877d215211b496588db1e0e3ddc75c818a820f01e408387790aae094a083c781020e502c2238078820f1e048548023020e06c6981887a820f008c02383ed1ea2248c26381b111ee190c6088107026202342fe827108761a12083c023008e0fb47a88923098e06c403c88dd0eaa135c16a83b72596041a0d8c8dd036223c496041b9a2e20374098839d0bad06a63c083990cd242a20c8c1a901a9062e9b185d6820f0b742364079808e008c3c0848700f2041c22184ff0afa019423d83b3060e1c54522410780f2121c3c080470046041c23d83b30c5e15e4a05818b260a2d4c052418b8f0242340118399215224ec23682cb16a60e6a0c4c36d0529041e0c4804700f2041c982864d15ce10bc089810d0a41062603c84870f0205fe2bd909f2815041e2ca802314a639741db83c107a204342968521026101e6243804700461e041dd8079088607a427f857d07da483c1048a45020e075c6f840798776121c3c0908d008e008c03c8387260a062423d857907da483c104817f05c9062602383ed0f02423403c877906f61edc1dd84870046131c1c38189281619ec1ae83d7021a04c401685fd084e302c49d85d708da13942d3820904e230420c4c047260a008c2bd920f04120a4c0bfc795182101e624380470046) (ReplayFast.packedGroup 6 0x34cc0048cfd00321d2c8548791007200142bf8581281613fc35184a306e20d648a2806506a900860048019004225ec02380051a5e1e4c114877d1a66342c67e874b21521d9435c804f07060e144ed8d5d243646b41378581215613fa027c047000a32ec68590a90eca34bc3c9837b19fa1d2c2c28fc71aba09c45e7921b0afe1604a0584ff24b60dfc7d2841b03910086002804f00421074854404f8c121df4114892d07060e143d484808043011c6858765001233f400c874b0c121df411486550d6a1e4490d80050afe1604a0584ff0856128c0e8818a8013006400280470c2a1d54004877f0a9a48d40f7804f1a5e00843eb805100a632ec4b883ab0c2607f40cc837900d9014e002883b2152011c69486bd0bfa13142c680b480a30ebc91a822901e20fd2027c0190156008600c800903de0edc002883b2152011c699802100de34a2010c13b001300841c38021008e00640278d2900a202ac69780052152001400485991096106462f81b480a30064010804f008e34cc694808d0031013e3be822913b64ee41c2804e8043011c00c802100a222546858d2900a60014697805b21521af465d809f016d02ae34f80a98fae12bc33c81f526c1014e65d87950b1a1d54263805301521a7c0958957000a0bec43980f9070102a62638d291a660a7433b4051803208a40548021008e0014685801905ee34bc028805ba1521d943a58d330d72287c31182ba8043006430a80210ef20dec055805b01a60e3c3bc8755098e050408c817881a7063c152405b800a131c40c805b281502ae11480a9898e4dbc8d689da8043011c00280192152008469480a90156001469786bd0bf632ec2c684c7016b02d405bc639179d02d6138868111f230ac18780b48157011c0028d2f2152011c00281b91a6634a400c84c7015637fca0540ab8e96177c4a18eb88153011c0468d330eaa1634095869f000a131c02980a9095210ac055819d070102a626380052816160c27f80f910e6255a046c0052152131c4a783b700df076c33e405b8b1a160c27f8557135e0dda010c02100a3163426383eb05ae1b640cb4021800a0bdc010940b000a42a40238d2f1a661ae43be837b1a161d9465d858d098e3f1c1f58d5d05ae09c45e7925b130100863be837b000a160c27f8557032a0dda00cc04700b60064010838700a1019e40e940a80a3001400f8d290e9642a43c88051240e34ba028c00519fa007c6948051000a42a43c88cfd0bf6019c1db83b9281612947ac4067800a0a140fb808c80a334a4854879100dd00be3a581068043011c00280671a5e00bc0108cbb0f2a006400f805b00a2024e3a58901121a247447a891b1a5234cc0dc8677052e1adc9a88bcf281606fc4404067805e008402380051976006400f805b110e1e5467e8d290e9606e402c81b7281500be0238cbb0f2a006400f805b1a52017c023800519fa342c3b485fb0e9604fc6154021808e001465d87950032007c02d8d290e9642a43b180211a5e1af490d4021808e016c00c802f000a32ec67e801f0126008425280d3099a16241f54021808e001402d8019003e33f465d80931a5200bc3ca85fb1a2e502c1dc8285004208bc2c585b310e609b41328067044a08ea010c00519fa502c1dc8cbb0f2a0084a04881b02ce2f3c10489ca812734a4854879500df1d2c69981b9007319dc0448059076e12347ac940a805f001469490a90ec632ec3ca8cfd003e17ec68b874b1a16017c2ae859d097612fca05802f1a66129401c83b7081e0f7c98c8901117d00e63ca8139061e30aa017c74b0395006600c83870c2a011c002805b0eaa0064049877f098a25c40178d2921521d8c3c880390e962474783806f1a5e11f414d406f92e21d2c308860f0a9e13143bf858722e626bc6be80a8805f345c2bd857d281613fc0e081711d0a10ac8ff8c12803300e400c802f00a30e3c1c683bf0b9d00be023800500b634a401c802f0e961754854891d1e0e23d40288d2f0536188c6bf40518032153c26287550b0e46248b989af0782473c290861102f5006601c804700b6024c694802f0032302c097844508321fdc697401980b6024c3bc8039071a18544438755000a131c00c814300de063402881730a09006616484c70032173a049c047000a016c6948039005e42a41f180052152011c68b8d0b0b3a1d2c784402f808e001468b857b2816427c02380051a2e131c2be84ff0af6502c2bb87550cf604340498779071a36841a7801906f600bc0d180bf033a4a4c7214093800a011c68b857b281619ec263857d09fe15dc8548c0b108a02dc20c819b1a5e0abc2b740398eaa011c002805b1a52345c3a58d33037200e4049817f213e502c2478089022505fe68b857b0afa502c27f81c1070e1f62049c039008e016c69980930a9e32ec69487950d0e19da049c047000a05fc68b4039808e001402d8d331a2e1d2c01c80930376044e1c390a88127345c2be84ff098e085a01cc047000a016c0dc8d3309ae345c11b874b02262a044e689d11856342c65d8d290a7a278418287950bf619dc3f588d308de00e410482ed0d12149c06481d903aa166c04941cb9a2e42a40ddcd0b020e34a2089c047000a345c2bb857b0afa502c27f83c90cf6131c8c88113021a06ec3bc801906f600b42138573251a116420683c5107d06ee68b857b2816)))) (q (q (ReplayFast.packedGroup 6 0x11c0028011001244a44d0804f19760144697805300ab08a44ed81a9000a013c65d83871a6e08a44ed81251a2e26848948d0b027a230c67e4053808e00140278cbb1a5206e4089804b80960c746154051870e452c1c1806903be0be43d6404f86ce30aa008c5530012013c0088051070e001402a8c29000a002402a8d151a6a0b140088365063e34b403680531a4d01b635e8a090aaa33ec4d48d0880971af402540558012013c0088365000a015403782291d5a276c3d281cd00e601b478c40738012013c008805100aa0d441478005046e011c1958a45069a3084438837303ae28242aa8c1d2352307a037c005185a001402e8c271d5a1e8c61283650cbe47bc458894680ab0024033805480db155437a888a80cf3ab43d2855500ad015618e80551a321c2c6884055862a0c7c18e87991412155402a8d2b19fe062468640558e1633dc8d18d0480a3014400283b514220d948f68067184e01b402a80539d5a1e94504855500a501b61b2865f1d72251c75687a31161019e0028367063e32c450485550212468c6574011809e002400286a500ce452c1408387070600443378069058a3c644b081270cbe3ae44a392fd131101a60b687dd0102032a033c051000a00241da804f00ce0044002800923da11041da80550cbe1aec10783971f8202ec0e690890dd5019e002800923da0c7438589fd00230b640084055800a3092028c7cd1d59013e3a88009000a4c14326851700a20c741c3804f000a287498289bf0886197c163848f014a306a028c005260a19343a88387143a1c2c027c9c304523cdc00889db0c121462014d1450e861fca00cc419055d005e00c835f002d00661af81e4801300242aa80091eaa00242a98009233a0064002874b0052014475687a30f4a1e9c02a805700b21e4449988bb00ce013c032cd0119e625a4610404f8e961e44480894312360194027406780b6309a032c6b908d6341432f82970ff62f0a02dccf9020a0aa202cccff185a34c4686879312d1015e1148983235a073c3b9875103490156280805300aa346468a8d110cbe1d8c6798d130afe07e467240558af215ec67f8cfb19ee10a432f8cf119f233842ce8c05065a3b8a029c983235a001444580f1109e3162028ca090011013e3a58d351a12349c3b2859d1a5a1af415d40298012467400c800519aa15642998a7f00521d2c5398a7d150629d452287930bfa1d9409f402f954a2adc52a8a990ed204fa014c00500e629dc16d85790af62a645468a9514362a142ce86b90eca17f43dc92691286106446e88f70d0209bc01491df076e3c943e38a3f119229aa014c2090ffa28fa010c6b9057500660048f55001215540048553003200248ce8005002233542998029009e17ec028865f00aa1e443b18021005e30846808ce5097608fc585817501ae32c41db8190805f197c3c880210af200bc02980d719c5015629980510cbe34642bc80531a1a0b8c06b8cee80a71d2c1db840b244604840ac8de080a334d43b18d150af2342461484bb0b3a261c45988b5117a234c98b404f8e9634ac68887910af2245445b8d05263e3092014ca7b14fe00a453b865f0f2200843a585790112041c33b848d02a62a1a014c65f0bf6135c3a58a55155e2a942bc876905c604fc545879514de035c0ba83b70202048200cc0090aa600248ce801119aa156467b8cf319fe006467d802f19e1006667f857b19f633c4670865f180a035c150894280231dcc3a882290c1224b2004c0190022061c0088047001233f400c80dd005100e66cd82a6805300148548791008e1d2c69980291a5e17f435c80391a5206e4049876321ae106492e91810bda30ac47c84db062e241201cc551124e02841f987430842497a014c047000a1e4416c8d29037200848b8940a80431d2c2bf80588023006400887d700421de41c7838d115221cc05f84b5029e0e3c3bc87d7028224f40bc4021808e001401080110012006401c863912ba2f3c67e8d0b1a5242a469784af0d7a1da401485850e96120c50f82bb04e210642cc8cbb120e2c0475885708053161425787d70afe1604a0584ff0d5226cc1b8880d12fa0bac24285ad018a00a494c8b008073011c00c800919fa00440108039009e1a7c37e89570da20bfc1fb404f800a32ec85487911a1634a43b485fb09761d2c48e863b185500e634f87d7000a15fc2c0940b09fe12a4215923b00fa1bf440684b28043004400c8021071e060c1c686d512690086008801900ae08a43be858500421b5c36c803907ee276c25a82ff22ee46b406687a1242e450201ccf85216a0cc41f540218b0a1df44d9865525f246b490b4011801200640108039009e1de41bd8387071e1f4402380051a5e06e467e8d0b097610d42008155054a14cc1c681e30bd600441fd805500d2502c1e6808308b1013e02380051a5234cc69786b70f26342c3b481b919fa1d2c854804f243600142bf8581281613fc0b8837901aa0d8c7ae808507060e1413e836e809f011c002874b1a1634a469786b721521e4c3b4921b197634a43c98d0b0ed233f425d857f0b02502c27f84a3150230ac0738105076e214c03c4039808e342c0108d290bf606e40048cfd0976006401c87d1071e087c05788210fa2087c05880af008e001467e85af0fca21ac27f94090fe616040334039808e001401081b91a52) (q (ReplayFast.packedGroup 6 0x1e8c059930f0f8e3dd47c94019805e15e467b8cff19f205bc7c9881709aa0064877402f8f8e3b9c02b81d31e1a1d142fc8047185a1d3c02c802e808f1f1c773805700b6011c02e80630e9a1c849cc8c3d02963b1a031cc27057613d43b18ba880b73b9c3a7805b14fe33ec0398d0880b71d3c48d88fb126622ec031833b00b601cc35c84f503ce2f0a031ca7b020e29d202bc06300ae30b2031c79100c6011c92285dd0e9a234467b8f070245018e3c880578e9e4914023c5991f2500a603385550012467468f8d231a1e19ac504800d0e52340c0838d1a80371dcc014801b0f1200e63d192ce8037155400d8d190f22110c504850100ca29da00dc5550036014c2be84fd00da00a4221804700724ddc28381d7020e29ea01cc029003613f4023811d00a615f403687910606110c0f487730f1a14cc98786ed0072396c4d2850d1d0e067c60f40478ee6199a00dc555003600a475683850f4a1e8c05984d502ee1b2200dc555003500e6376874d085237ca00dc029088633542998ead0f4626643d287730ea22824059801b0a0200e40718ee6807300e49ba937726f2141c4ff4039823a07a401c874d0e421d3c9cc8ded19ee33fc61e8c47028e128201cc01b248a166426a86330ade46b40b9926525f100a60048d0f0052155400484771d5a1e9402b402988861554004865b03d2282408e89551bde00244aa8805023a003466a85331d0e00e472d92450b32174c01486fb008b1bb4744403d8afa2c3201cc00d012a24049228e5b11a6174c176824b1512351c4b48c3280571a4431540158ee61d442768744801b1d343a78c40801301fc3ab803d001200348dd810b02221012006c009007a1df400a807f064a0dd426685ab23fa436c1198530801301fc861807f25d2020c01e8015010a011c015800900fe00fc5f2872f00fa33f45e782051a5e1df419283751f1e1ecc3d88757065203fc018822d001a0104022855b0e8a12e40318247007233b203eca3900fa2b22006c07f065200241928375008e00ac5e7803f0132469c7d3891116fe37f412f800c810b01fc1928083007a01fc1ba8f8f0eae0ca413188311329020e01e877d00fe1d5c304892d0456020c8dd810b0222026a041c07f25d218540238009005601fc00a803d0efa1d5c304892d0456020c5e7872f064a1ec43d3837502d2077418186970d36193c2fa803f0baa1d5c3a284b9065203fc33886510b4a010410a851d001a091c14f80ee81071d5c3048745103e045c194403d80fe4ba403f8325008e0024015807f007e00541ba80830f661e9c3d884af0079020e5e7861501be0c0c041820516fd00f601e80b908f101f65c7823f171500f67e0924d1601005603f92e9008e00240158bcf00fa022403f803f0e960c947a3832921860d942ea80930efe02340ee808501da00f400a879f10b2027c050825b19760a8c69740a183d247145b68b9d04e23ad204fc25516fd0216004807f005600fc0448047064a3d1c86180930efe02343d987a70f620d94194808502c61b1a046cf47064a0cd404c91a702fa147a042c00900fa00ac023807f007e17544b8909f149a17e44bc83b716fe0954142407d80fe430c01580470e5e0224046807f00123d1c1948085007a00545bf8bcf040a316c03e8d2e810b01fc19480ff0056011c01f8f470baa1cbc004809f002a2dfc5e7820508de1cc42fd8084813f00ac023807f007e3d1c2ea872f011a00244b885f916fe2f3c102827708dd023603f90c3005601fc01f80470e961cbc0468f4700fd024e397874b011b17545408d171a6e342c38e82770a7a2692044c07f218600ac004804701c201fc9748088807b043c01e40898012011c015830301be0222018c77d006102260f4871d1d7d02162a1829f1b15020e3318edc80ff00ac004908c80fb1df476981dd15e101e62bc84bb0eca167403c402b8ee61f54015406f983a0d0c539402b80de4ba4015406f80de002402a406f8ee601bc3c6407b868629c2037c06f0af200242ac8b71183a0d0c111405380a62afa037c02b25d228240158773001201540378c1d00f63d54036407b8e961e342aa8533183e12ec3b2859d148a01cc03cc07902ae052c927865680f312ec2ee8f7111aa051c6d840738f2226940ab86dc80e319b43b186bb0326243c382824d048101be037834314e63d541a1820700121dcc8cd84fd00aa01b43c8878d0aaa14cc53a84bb0eca16740d78d5f00a629f40388281055501c62ce87650e961104784406f801201545b88ead0f9a01b42aa8b73145604148d1406d97023fb4616406194f60d0c612405199ee15e4688402b80a228243b9919b00560182034d0c300960ca2030c00900aa0c0c27e8f5500d2018433682e91db901a65008b8114562d7c5b88791034d01865d28ba280ab2dd4610834314ed014e50c834315c501463b9800900fe013e9fc83248097058c008d1651b4e45da004c005008e0024008919d134218e40238005001200448ce91291342013c65d83871a6e012c69780c300aa34a4028805280ab467402a40538d7a0a6c4a188f71ab609bc4cf40518b321c42025c2fb0d56171c8a5828100f60e140348060802300240028047002244a469989a1009e32ec0288d2f00a60e1c69b86b9009608a44ed81cd070601c468591ad0eca42ac1378d5c809734a40dc804a80a7) (ReplayFast.packedGroup 6 0x205c894808b04de13d201dd0c1006f00246908555001500a63bf92428017002c0128059001700a400580012756181c95986ab05f6086416180430c0a00b498790c1102e0362014c00b233a00a2012d0c10049002e000800b0aa600dc357899121824acc998802501660edc6858cfd0976205ca058cfd0afe34bc3c98ec3281244a481640378016154c00cc00908e1003e2368d288017000400586af00324cc486082f4801700242388019000200247568a0919aa343c68f87cd0e5214cc005800f03a612342478ce7004706ac429400f80121e046878d03001e08d469140198002008c00c86af004a4acc99880b3076e0f3c58d811d006e44a4697805f19fa50244e04037a7561cfc3a1820f25660f4c99886af0ea63ab466a87a70816022c13481c7065e0d8407e4023a18200660048ea51a1e340c32d803d001e002c7aa8470801f14cc29e8cd51561002e0048d031a461d94687859d1ac500060008781001e0024005908d1d4a04b400c8037261e025a00cc00107da003c00580091d4a1e04846802300ca264401d805d08f6502c2bf8387087203d41d883b7037a2042005c001001e0024752800b0b22018c00c87d70d4e255c2a884af04a21bf200cc0010f0242340048ea500c600dc236800f0bae0064033d30f093d00660008781215200648854063801600041f6878121521d6c3c880091d4a1d4c011800f00ca018ca0580670d4e443405484390d2611ea033c0010f0242a400780091d4a019484685d70076442c2364063800200248608ea480170004031800a80cb26447bc4063803200040048ea5001e1e0427f844321521d6c3c8802305fa16044c8847a803300040048ea5001e14cc2a580191ef100060008057001d01865b98c1f068629d202dcb6f00f6306a02bced52119011e0308b78800300040078903008d00662a888ec8003011c02d86a7001e1f5c02b8ed50166255c25780c10dfa000400c880f24d900664238f9280030064000405b808e00dc02d800f1daa30aa02dc00f008e3b54685805719fa34a43b48bcf1a663b0c4d0805b0fa20174a05857f000216441c38cbb0f2a018c10f86a10962078c39a8e568003502c5e784ff023a5024000405d89461ab400c827908920dc40d08e8a80b7003c0238ed51a52015c67e89a121521e4402d940b0afe06c4540405b86161ab400c8419085602cc69782af1f25015e0238991001d011e00780090aa6348200cc9e9003100ee3a9805c800301dc00087e7011e09b200cc4a306161ab41e588a51e65003e00780192119003e023848700ae003c3e7838d00de016a007c057008e008c00c800f00b6019401d930f070e193440887490bae11b4098875d12021adc067890d01920602032c00f010a016a007c04700b600ec00c804700b6008c1ee80650afa15e42bd8067001e07cc1e586ad0aee008c2758cf7261e01fc67c4065808e015c02d83dd00461d24032807d001e1e14491930f070e1934408890080fb0f741e783bb037a1194146406580b6011c011805707ba0194007930f070e193440882fc80cb008c1e78083037a0e1c4084057808e008c00c805b00ca1a9c03e877f0d06015c0598137066a0844854846d026208f435e934680fb0064854804700fa008c60f853b0b3a24fa03ec0192152011c1a3805b00ca1a9c01180b3012601f4111808881271d4c3be82290c024502044c02300fa003c7a88923124222f43ad8791068e1d242368a7314ea277c25d859d13a60c642848637122d01f61a383cf08da29d40de89d30d7a04c2032c07d00b6006404280652151021602385770af24ffc23d4065808e1d6c3c8807d00b6008c01d930f0c9a033c1438cfb00ca33da03ec0192152011c02d807d0076008c2eb846d0d76274c60f407d803242a4023805b00760d1c8d9807d14e9020e1a383ed14ea0db41e340658e92019203fc78512521fac1ca407d8a76008c2ce87ef15c21aec9878ab280cb0e6448081b280b7011c02cc0091d49011e02380191a2d011e02c805b00ca0e343e783bf071e02fc060804680cb016c02c8019008e1a0c02b8065050e3b0a032c9a1215234a469780652411016e00c8c2b00b2016c1c687cf008e01be35380c1069609ea02dc0590032011c4d086a70e9e342c85487910eca167402d88a1037a34a469786bd10960aec4c28419003e302ca05405b9a161d3c1e7805f19fa007c72b405980b20064615405980b200643a78029261e12dc02d83870032056c6998bcf1a5234bc65d86b70bfe09c427a80658aee4ffc00f405b80320164014930f0ea61d3c4d090a91a662f3c6948d2f00b632ec0bf920880b717fc3b186bb06da1d3c187814904e226b447d84f502ca251c2bb91d70f71016600c8c2b008e1d4c02c877900b6006402c804713421d3c3bc8d33179e34a403280630afa15ec00f806789fe25dca05406586f61d4c0de860307a618ca031cd2f070e1adc2ff85a31975016600c8c2b0e9e011c00c89a10ea6342c69990a900b234a402ec77d00b708a4300892c80b30454083940b0afa007c1e584ff02be279a02bc6a7265d011e00c80298012348200dc59d0bb646946c740199eaa1dcc004802908ee1e243d192cf001200a423b85550ee61e243d1930f0c9a1e9c3d2878d0a66199c8ce805500361d4400c80b2805f01bc5b840298aaa467400d80291d5a))) (q (ReplayFast.packedGroup 6 0xc40138001180e00242ce876500660964637403398ae4c7a018c001002e00940b0801f003a441c637802b18e200be03c8072805715540044025804a00a60048001004f155463840258012007400b80010a7a16743b285dd11a6235445a88c104b231bc1d0922c803f002412c801f002607a40048f55003a005c0008c6d18de2bcc63f874d0206075c3c8802725d2047401293aa804f2bcc18d89e5175d007e00f80091eaa00740008c6f18fe1d340138c0725d20c6c5d794030bf218043018c7922323d1c27a827118cd009e0048f550002005c57981d7003e31bc081801303d20c4c08e9403004b000463f873f0c02180c8cd91190089007e12c8008803b0024009800f0af6000498e8c6c8037000463a401988120b3a00bc00114ad004e2a9800880170004009400980160022009c337148900463a5891c801f004c280800f051e00443e3801d065601d443380a7003e3d548cd86190ede00cc028887d0d7a2102009c501001e0a3c00887c7003a0cac03a886709d6007c7aa801d0622003c00886190036029a008c50100261a8c00c800f051e005c0758025003a004419c8222804b258c3e683088033004c007828f0a02005c00e801310ce186421586a30f3a006435a868b0d32166413789091fea4e7200ec0010049006e13886b90f3a0d5c099887d0e4a252c8cb400f8036003c00f401b803615e40078001141a0014074401b801e140400090c313e9003e00791f4802f01ac3e3400f803614041bf800f0026005c0b8825d1199005e00d80170a02004c00780870d620dfc07982cd1fee0074013811e802f005c2804025874631ba00bc37f0649004e5ee838919c9003e009882d002e004c1a0800f10ba17fc000864b000a3d546a28501102e06142b58095004a197c01488e111d623ec3f5867d0c7e084c33f88570d1e1c141798467087a22642e680d10b42095a014c767128e465a009cf55000a140401588530026108c0148501010e0dfc2bb816b045e23340d68ff31f2648da015c50106fe00ac0b581c3119900ae24c8029912203ea007cf55275a1dbc00b80010a021d442bb802b005e294401887430c1a182c10d80db017a003c05c8028801f3e8c169800e8063195432c8489140900be280837f0aee05c4017871117fe0532017c26f0a0216640178341012a20b432587ff1a8900be0b8837f17fe2332015c501055621342bb85010002005c01593ad0ede00143a887970f361ff41a08095105a192c4a08d450bfa1d9c18686b9005e1d1431984b90102245c48282b9121a250c47c82e70e0e1ee478a85cd086e3392017cf930ede0dfc0188868805721343b7837f0ea200ac305802f02de00b4018c0811416099a017c74306fe485c466857324b60714211889080570dfc3a286330ace02040a682b9038a07b2014c3f30b91005e000850106fe1d442bb93310e361f3400b850106fe046c1c94017800a140400b80290d4a0dfc161907b01020122014c0050a020b9c17c802909721d0c015842b0d160ccc23f801280571e5c3cd8095105a192c4a08d4510ba1d9c18686bb0bf6197c43f40299f4645542168890802f1a942808599004a10ac19f87430582005a012c7970f360254416864b1282351442e8767061a17ec32f8ee31b1e250c46e89172596136c21f8ce080371d443e9801b004a14042bb82b2804b140407b86a92361006e280837f23e900663b3879d0f76250c43c939d10aa2462008cc1d0af23082006c74b0019002e002800a801f10c424283e4801700040ae40098002114a003c5350b3a15e425d846b1d8e250c4a488b511ae05149164001800e00049ae8008800f000400492e900161dfc0028325000e1ec43d3919d007e48ac363808c800f0004005800925d200141818329064a3d1c86180070f621ecc008803f179e037c9ff8163001e06f4315828b04861bb40128edf1dd6010414c8e6e8023155400540098016000400280090aaa004200acf55007d002e00a80010032002c018877d0c021d5c11580a280330024000800b0efa001402780108017000486180150002002c00c800527de012a00cc3250f6200141e7802a802b0ca4000400b80020014004800b0023031c690400b800a1d5c3b98069065200440879177064a07ec3d388ab0e890006000800b00ad003e00c88328003002c84685550002003c357800b211a0154030877300361804931878d076e3d54299806d002a00bc1fe8579006d006e0058055211a467427e877300c2003c0148001008e3d543c6806d0a661674602894911ae1a2402d824f005e463c2bc848d003500a60058029233a4232014c001001e4ac4000800f0d5e002c846805500a61dcc2be802924c60edc7aa878d00da14cc048802f0aaa0ff40308037a0c61ad4026402980160154029857d09fa42343b98001001e1abc3a980470aaa0964030802f1eaa12ec29a806d0b3a1aec763804d024a0edc04e862a804b1d4c3a186050efe1c3c0164019826e00a415f8230801f002c00484768017000400782fb00160094061801927564acc430826d08160ffc93e40258002003c00c930f08c50066007919d0031003e01b80250016019c0074037a1820096005800f056e0062007c00f004a0164007c001001600dc35793ad037e00ec2aa930f256602cc6998d17001e502c69783cf07a615ec2ff86b71d86) (q (ReplayFast.packedGroup 5 0x104025873f0f4618ac00cc01500064eaca0180190022009601f802514e1006609a8c530031002601a800880a320e4004404f99aa0022026c78b0011012e3c78008806f1dbc004401b8f1a0022008c009008a00540038a450e9e004401980371072012c009801d147a14cc0148a8306da006c0a840118012011400a8a45009a29e401f8f551506004418e870b14f63cdc02785590009013e0048015008a29140268a79007e3d545418011063e00742aa91a3005100460048f550026007400a8a8300a21e44522874f002225bc53d8f370a66054402740518af6003c01e8a70809b002400a803f008a29143a78f5500260074541800b14f60134028857b001e15f45388977143101360048015007e3d540228a83148a002c53d86bb063a0132028c009020e013e2aa80288017002c004404da61e1bb4770404b97ee0022024c7630eca3412023cd390011011600a800280873cb400440419e6e0022016cf930ade134c016403f800629fa017c789001100a653a802f0052000a01ec027232100e6432856c806b1f4c3c4873f1af50016002800314e50016002802f16e100ce7aa8008802b0054019402f8012005c19e802f148a3d54019c0010bc500c625d859d099d00be11b8032801700e47b440078016000e00480031072156400e801706720024001919b0eda30b43b88c1f0b9600c42838c1d001e00ba001c0170672002461480351eaa30b400386b50d721aec61380031849001e00e8017067200247aa8c2d0aaa307c2ce8129006200d47638007097249c460e4035802e0ce400480350aaa307a01ac0170672002401a8f55185900d600e853d002e0ce46148c1b091e172c01a8234805b4ecc016403b8e160c743c8896f002100de3e986ab1b5900ce0008336806314cc00b83390012263400e853d183e0cf4014c00516e5009e2ac8008804b123c00e401f8fa6002200ec01300022b4400e8013184100760098a77000a005c0098d84802f004c000801718e5006e2ac800e802f005c000801d003e00943c8801b0e96009c014853d0eca16740178c6f0062441c579831b03d500c60008baf0a7a1d2c60383a904124a8c922879f117e052c0ab886f097a142a013c0290012009400e8017000214f401387d30d56158c018836500f22d242c38c6e80631d2c3c88900804f009400e802700123cdc01280170a7a1d2c00e8001005e156463740278e9600040138c7b18ee0e4408340278062009c0028001180d00c60008c7b00e231da013c00116d100960048f550049007e0048f55003e00960008c7e803f007c00080250e9a1d3c6379107180d0096004801d002e0004012814b02c2) (ReplayFast.packedGroup 4 0x2001c001800b0026002400287a3005e1cfc00c8628800b000c0058007002226643e2862c800700ac00a80030026008400d801d002e00545228011009200340078533061a008c0128a7b0bf6007c0078791005229dc00284bb0272245c1dc85630d5229c2012c0150095008e00a8053007e012c00a803b148900860138010803b0114018401b802a000c00d80150022009c0068013001e00ac00e8037005e1e943d18047006614cc5228025091a00c43c88029000a29fc3b2859d097606bc50c8371004211041b68a3d004616ec0b8802c80431e4401089eb02a629f2018c0331505009601580331506004429982350051006e0098011004e003c015801d0066011c2998015004a000c0028a83005229e453883b9227a4aea003c015000d004600a80070026004426b800f009a00c400a801b0006007454185350469006e01580288023006c3a080430f4a013c009802b006200440208051009a001401e84f3026a102416780e5007100c6015803500a2013400a801b0eb20154001801d002e00945228029150629e4186803d0e9e17ec018800480ab0104029c015000629ea01fc015007d012e0018a78807304d4056899b007100960018024806b013c00d804300a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40156 : (runProg 6 (evenMask 217) (s40156,get4 s40156 0) p40156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h82 h89 h95 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40156 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,Z4667,Z873,Z873⟩,⟨(R u100 Z1849 100),Z5308,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z3613,Z290,Z290⟩,⟨Z1058,(R (R (R Z4836 u32 32) u76 76) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z5454,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2741 u54 54),Z7077,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z452,Z3818,Z452,Z452⟩,⟨(R Z1229 u96 96),Z4973,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,(R (R Z5618 u32 32) u96 96),Z2196,Z2196⟩,Z2897⟩,⟨⟨Z655,(R (R Z4203 u32 32) u96 96),Z655,Z655⟩,⟨(R Z1547 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u62 Z2367 62),Z5776,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,(R Z4746 u76 76),Z945,Z945⟩,⟨(R Z1897 u45 45),(R (R Z5345 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2586 u54 54),(R Z6879 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z312 7),Z3675,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1093,(R Z4873 u76 76),Z1093,Z1093⟩,⟨(R u100 Z2062 100),Z5490,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2803 126),(R Z7211 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z491,Z3858,Z491,Z491⟩,⟨(R u28 Z1302 28),Z5008,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,(R (R Z5641 u32 32) u96 96),Z2233,Z2233⟩,(R u57 Z2936 57)⟩,⟨⟨Z692,Z4298,Z692,Z692⟩,⟨(R u1 Z1666 1),Z5190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2420,Z5803,Z2420,Z2420⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),(R Z4782 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z5376,Z1937,Z1937⟩,⟨Z2635,Z6919,Z2635,Z2635⟩⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,⟨(R Z1127 u82 82),Z4910,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u57 Z2097 57),Z5542,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2840,Z7443,Z2840,Z2840⟩⟩,⟨⟨(R Z544 u76 76),Z3881,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1404 28),Z5040,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2254,Z5714,Z2254,Z2254⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z736 71),(R (R Z4451 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1740 100),(R (R Z5237 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u109 Z2441 109),Z5847,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3245⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3548,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1002,(R Z4807 u76 76),Z1002,Z1002⟩,⟨Z1976,Z5411,Z1976,Z1976⟩,⟨Z2668,Z6977,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4937,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2154,(R (R Z5598 u32 32) u96 96),Z2154,Z2154⟩,⟨Z2863,(R Z7560 u82 82),Z2863,Z2863⟩⟩,⟨⟨(R u28 Z565 28),Z4055,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u95 Z1487 95),Z5082,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u109 Z2326 109),Z5749,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u57 Z3022 57)⟩,⟨⟨Z788,Z4547,Z788,Z788⟩,⟨(R Z1787 u36 36),Z5268,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2481,(R Z6023 u116 116),Z2481,Z2481⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3388,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z4691,Z882,Z882⟩,⟨(R u100 Z1857 100),Z5316,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2544 121),Z6760,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3642,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1073 u69 69),(R Z4853 u76 76),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2022 71),Z5462,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2749,Z7081,Z2749,Z2749⟩⟩,⟨⟨Z461,Z3825,Z461,Z461⟩,⟨(R Z1233 u96 96),(R (R Z4982 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2210,(R (R Z5622 u32 32) u96 96),Z2210,Z2210⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z664,Z4227,Z664,Z664⟩,⟨(R u95 Z1594 95),Z5151,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5780,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R Z4754 u76 76),Z952,Z952⟩,⟨Z1903,(R (R Z5349 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R Z2610 u82 82) u116 116),(R Z6887 u82 82),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3690,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1102 u54 54),(R Z4884 u76 76),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2070,Z5505,Z2070,Z2070⟩,⟨(R u126 Z2812 126),(R Z7314 u82 82),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z5016,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨Z2237,(R (R Z5645 u32 32) u96 96),Z2237,Z2237⟩,(R u57 Z2941 57)⟩,⟨⟨Z701,(R (R Z4371 u32 32) u96 96),Z701,Z701⟩,⟨(R u65 Z1694 65),Z5203,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u45 45),Z5809,(R Z2427 u45 45),(R Z2427 u45 45)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3519,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z979 28),(R Z4790 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1949 u54 54),Z5380,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2655,Z6928,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z3750,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z4919,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2850,(R Z7484 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z551,Z3885,Z551,Z551⟩,⟨(R u28 Z1414 28),Z5046,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2264 u36 36),Z5732,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4458 u32 32) u96 96),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u100 Z1749 100),(R (R Z5242 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2452,Z5854,Z2452,Z2452⟩,(R u95 Z3257 95)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3566,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z4813 u32 32) u76 76) u96 96),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z5425,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2675,Z6986,Z2675,Z2675⟩⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,⟨Z1195,Z4945,Z1195,Z1195⟩,⟨Z2161,(R (R Z5603 u32 32) u96 96),Z2161,Z2161⟩,⟨Z2868,(R Z7641 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z625 u45 45),Z4094,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 Z1509 62),(R (R Z5089 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2336 109),Z5756,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4575,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1791,Z5273,Z1791,Z1791⟩,⟨Z2493,Z6041,Z2493,Z2493⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z4715,Z917,Z917⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5327 u32 32) u96 96),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u121 Z2551 121),(R Z6794 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3649,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,(R Z4862 u76 76),Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z5467,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2761,Z7124,Z2761,Z2761⟩⟩,⟨⟨Z483,Z3829,Z483,Z483⟩,⟨(R u57 Z1248 57),(R (R Z4987 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R (R Z5633 u32 32) u96 96),Z2220,Z2220⟩,Z2924⟩,⟨⟨Z677,Z4243,Z677,Z677⟩,⟨(R (R u95 Z1600 95) u96 96),Z5172,(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨(R u126 Z2390 126),Z5784,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z966,(R Z4762 u76 76),Z966,Z966⟩,⟨(R Z1920 u69 69),Z5366,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2619,Z6893,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3696,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,(R Z4892 u76 76),Z1110,Z1110⟩,⟨(R u100 Z2074 100),(R (R Z5514 u32 32) u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2818 126),Z7337,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z518,Z3873,Z518,Z518⟩,⟨(R u95 Z1385 95),Z5020,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2241,(R (R Z5649 u32 32) u96 96),Z2241,Z2241⟩,(R u57 Z2945 57)⟩,⟨⟨Z705,(R (R Z4430 u32 32) u96 96),Z705,Z705⟩,⟨(R u65 Z1701 65),Z5211,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2431 109),Z5839,(R u109 Z2431 109),(R u109 Z2431 109)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3528,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R Z4795 u76 76),Z983,Z983⟩,⟨Z1954,Z5401,Z1954,Z1954⟩,⟨Z2659,Z6942,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z3758,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z4926,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2854,(R Z7506 u82 82),Z2854,Z2854⟩⟩,⟨⟨Z555,(R Z3986 u76 76),Z555,Z555⟩,⟨Z1447,Z5052,Z1447,Z1447⟩,⟨(R u100 Z2273 100),Z5736,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4463 u32 32) u96 96),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u100 Z1753 100),(R (R Z5246 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2461,Z5860,Z2461,Z2461⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R (R (R Z4827 u32 32) u76 76) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2684,(R Z7025 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3799,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),Z4951,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2171,(R (R Z5608 u32 32) u96 96),Z2171,Z2171⟩,⟨Z2874,(R Z7676 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z635 109),Z4111,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u62 Z1520 62),(R (R Z5117 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5768,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,(R u121 Z3047 121)⟩,⟨⟨Z811,Z4586,Z811,Z811⟩,⟨(R u100 Z1797 100),Z5283,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2503,(R Z6343 u116 116),Z2503,Z2503⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R (R Z4738 u32 32) u76 76) u96 96),Z941,Z941⟩,⟨Z1871,Z5338,Z1871,Z1871⟩,⟨Z2576,(R Z6816 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z3670,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R Z4867 u76 76),Z1082,Z1082⟩,⟨(R u100 Z2057 100),Z5472,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2769 u125 125),Z7167,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z487 u76 76),Z3837,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1291 28),Z5002,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2225,(R (R Z5637 u32 32) u96 96),Z2225,Z2225⟩,Z2928⟩,⟨⟨Z681,(R (R Z4262 u32 32) u96 96),Z681,Z681⟩,⟨(R (R u95 Z1604 95) u96 96),Z5184,(R (R u95 Z1604 95) u96 96),(R (R u95 Z1604 95) u96 96)⟩,⟨Z2401,Z5796,Z2401,Z2401⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z4766 u76 76),Z971,Z971⟩,⟨Z1928,Z5371,Z1928,Z1928⟩,⟨Z2629,Z6897,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),Z3712,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u82 82),(R Z4899 u76 76),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2083,(R (R Z5518 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2827,Z7428,Z2827,Z2827⟩⟩,⟨⟨Z538,Z3877,Z538,Z538⟩,⟨(R u28 Z1397 28),Z5036,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2246,Z5710,Z2246,Z2246⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z4443 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5221,Z1729,Z1729⟩,⟨Z2437,Z5843,Z2437,Z2437⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3534,Z141,Z141⟩,⟨(R u28 Z987 28),(R Z4802 u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1972,Z5406,Z1972,Z1972⟩,⟨(R Z2663 u116 116),(R (R Z6957 u82 82) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3763,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z4932,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,Z5577,Z2138,Z2138⟩,⟨Z2858,(R Z7516 u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u28 Z560 28),(R Z4027 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1470 u31 31),Z5067,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u100 Z2282 100),Z5741,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3018⟩,⟨⟨Z776,Z4527,Z776,Z776⟩,⟨Z1757,Z5263,Z1757,Z1757⟩,⟨Z2472,Z5868,Z2472,Z2472⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z268,Z3591,Z268,Z268⟩,⟨Z1051,(R (R (R Z4832 u32 32) u76 76) u96 96),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R (R Z5439 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2692 u36 36),(R Z7032 u116 116),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u65 Z428 65),Z3805,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1220,Z4959,Z1220,Z1220⟩,⟨Z2187,(R (R Z5613 u32 32) u96 96),Z2187,Z2187⟩,⟨Z2878,Z7812,Z2878,Z2878⟩⟩,⟨⟨(R Z646 u69 69),Z4167,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1536 126),(R (R Z5122 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2360 62),Z5772,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z849 65),Z4651,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5299,Z1817,Z1817⟩,⟨Z2507,(R Z6695 u116 116),Z2507,Z2507⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z4679,Z875,Z875⟩,⟨(R u100 Z1851 100),Z5309,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2538 121),Z6731,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,⟨Z1062,(R (R (R Z4837 u32 32) u76 76) u96 96),Z1062,Z1062⟩,⟨(R u71 Z2018 71),Z5457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2743 u54 54),Z7078,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z453,Z3821,Z453,Z453⟩,⟨(R Z1230 u96 96),Z4975,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2198,(R (R Z5619 u32 32) u96 96),Z2198,Z2198⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z656,Z4211,Z656,Z656⟩,⟨(R u95 Z1590 95),Z5138,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u62 Z2368 62),Z5777,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,(R Z4747 u76 76),Z947,Z947⟩,⟨(R u109 Z1899 109),(R (R Z5346 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2592,Z6884,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z314 7),Z3677,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1098 u54 54),(R Z4874 u76 76),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u100 Z2067 100),Z5494,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2806 126),(R Z7292 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z492 u76 76),Z3859,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1313,Z5010,Z1313,Z1313⟩,⟨Z2234,(R (R Z5642 u32 32) u96 96),Z2234,Z2234⟩,(R u57 Z2938 57)⟩,⟨⟨Z695,Z4302,Z695,Z695⟩,⟨(R u1 Z1672 1),(R (R Z5195 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u45 45),Z5804,(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z4785 u76 76),Z976,Z976⟩,⟨Z1942,Z5377,Z1942,Z1942⟩,⟨Z2637,Z6920,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z336 7),Z3722,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u82 82),Z4911,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u57 Z2099 57),Z5544,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2846,Z7463,Z2846,Z2846⟩⟩,⟨⟨Z545,Z3882,Z545,Z545⟩,⟨(R u28 Z1408 28),Z5043,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2255,Z5715,Z2255,Z2255⟩,(R u121 Z2961 121)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4454 u32 32) u96 96),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u100 Z1741 100),(R (R Z5238 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u109 Z2443 109),Z5848,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3254⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3550,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z4809 u76 76),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1977,Z5413,Z1977,Z1977⟩,⟨Z2670,Z6978,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z369 71),Z3782,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z4939 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,(R (R Z5599 u32 32) u96 96),Z2157,Z2157⟩,⟨Z2864,(R Z7586 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u28 Z566 28),Z4058,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5083,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u109 Z2330 109),Z5752,(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R u57 Z3029 57)⟩,⟨⟨Z799,Z4554,Z799,Z799⟩,⟨(R Z1788 u36 36),Z5270,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2485,Z6029,Z2485,Z2485⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,Z4698,Z885,Z885⟩,⟨(R u100 Z1859 100),Z5321,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2547 121),Z6767,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3644,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1074 u69 69),(R Z4858 u76 76),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2023 71),Z5463,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2755,(R Z7091 u82 82),Z2755,Z2755⟩⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,⟨(R Z1234 u96 96),(R (R Z4984 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2212,(R (R Z5623 u32 32) u96 96),Z2212,Z2212⟩,Z2908⟩,⟨⟨Z669,Z4231,Z669,Z669⟩,⟨(R u95 Z1595 95),Z5155,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5781,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,(R Z3120 u92 92)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3458,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z4755 u32 32) u76 76) u96 96),Z958,Z958⟩,⟨(R u109 Z1905 109),(R (R Z5350 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2611 u82 82),Z6888,(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨(R u71 Z319 71),Z3691,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,(R Z4886 u76 76),Z1104,Z1104⟩,⟨Z2071,(R (R Z5510 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u126 Z2813 126),Z7326,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z514,Z3863,Z514,Z514⟩,⟨Z1341,Z5017,Z1341,Z1341⟩,⟨Z2238,(R (R Z5646 u32 32) u96 96),Z2238,Z2238⟩,(R u57 Z2942 57)⟩,⟨⟨Z702,Z4399,Z702,Z702⟩,⟨(R u65 Z1695 65),Z5204,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2428 109),Z5810,(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3521,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R Z4792 u76 76),Z980,Z980⟩,⟨(R Z1950 u54 54),Z5381,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2656,Z6931,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z4921,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5550,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2851,(R Z7488 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u28 Z552 28),Z3886,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5047,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2267 u36 36),Z5733,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z746 71),(R (R Z4459 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1750 100),(R (R Z5243 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2454,Z5855,Z2454,Z2454⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3568,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4816 u76 76),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z5430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2677,Z6988,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z4946,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,(R (R Z5604 u32 32) u96 96),Z2162,Z2162⟩,⟨Z2869,Z7642,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z629 109),Z4099,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1510 62),(R (R Z5102 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2339 109),Z5757,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z808 u96 96),Z4578,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1793 100),Z5275,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2498,Z6043,Z2498,Z2498⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4723,Z935,Z935⟩,⟨(R (R u100 Z1868 100) u116 116),Z5330,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2556,(R Z6795 u82 82),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z302 7),Z3651,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1078,(R Z4863 u76 76),Z1078,Z1078⟩,⟨(R Z2053 u36 36),Z5468,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2764,Z7158,Z2764,Z2764⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨Z1288,(R (R Z4988 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2222,(R (R Z5634 u32 32) u96 96),Z2222,Z2222⟩,(R Z2925 u116 116)⟩,⟨⟨Z678,Z4247,Z678,Z678⟩,⟨(R (R u95 Z1601 95) u96 96),Z5178,(R (R u95 Z1601 95) u96 96),(R (R u95 Z1601 95) u96 96)⟩,⟨(R u126 Z2391 126),Z5785,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3473,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,(R Z4763 u76 76),Z968,Z968⟩,⟨Z1924,Z5367,Z1924,Z1924⟩,⟨Z2620,Z6894,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z3707,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,(R Z4894 u76 76),Z1112,Z1112⟩,⟨(R u100 Z2075 100),(R (R Z5515 u32 32) u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2821,(R Z7393 u116 116),Z2821,Z2821⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨(R u95 Z1386 95),Z5024,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2242,(R (R Z5650 u32 32) u96 96),Z2242,Z2242⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z707 7),(R (R Z4431 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2433,Z5840,Z2433,Z2433⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),(R Z4797 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,Z5403,Z1957,Z1957⟩,⟨(R Z2660 u116 116),(R Z6947 u82 82),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3759,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z4927,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5572,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2855,(R Z7508 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u28 Z556 28),(R Z3990 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1455,Z5053,Z1455,Z1455⟩,⟨Z2274,Z5737,Z2274,Z2274⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z758,(R (R Z4466 u32 32) u96 96),Z758,Z758⟩,⟨(R u100 Z1754 100),Z5258,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2463,Z5861,Z2463,Z2463⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨Z247,Z3585,Z247,Z247⟩,⟨Z1044,(R (R (R Z4828 u32 32) u76 76) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2689 u36 36),Z7026,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u65 Z418 65),Z3800,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R (R Z4953 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2183,(R (R Z5610 u32 32) u96 96),Z2183,Z2183⟩,⟨Z2875,(R Z7683 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u109 Z638 109),Z4114,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1521 u32 32),(R (R Z5118 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5769,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z814 1),Z4594,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),Z5294,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2504,Z6345,Z2504,Z2504⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R Z4741 u76 76),Z942,Z942⟩,⟨(R Z1893 u45 45),(R (R Z5341 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2581 u54 54),Z6818,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z308 7),Z3671,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1084,(R Z4869 u76 76),Z1084,Z1084⟩,⟨Z2058,Z5476,Z2058,Z2058⟩,⟨(R Z2770 u125 125),(R Z7168 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z488 u76 76),Z3839,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1293,Z5005,Z1293,Z1293⟩,⟨Z2226,(R (R Z5638 u32 32) u96 96),Z2226,Z2226⟩,(R Z2929 u116 116)⟩,⟨⟨Z683,(R (R Z4263 u32 32) u96 96),Z683,Z683⟩,⟨(R u95 Z1605 95),Z5185,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2406,Z5798,Z2406,Z2406⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),(R Z4768 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1929,Z5372,Z1929,Z1929⟩,⟨Z2632,Z6898,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z3713,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u82 82),(R Z4901 u76 76),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u57 Z2086 57),(R (R Z5519 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,Z7430,Z2830,Z2830⟩⟩,⟨⟨(R Z540 u76 76),Z3878,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1398 28),Z5037,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2248,Z5711,Z2248,Z2248⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z720 7),(R (R Z4446 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),(R (R Z5222 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u109 Z2438 109),Z5844,(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨⟨Z162,Z3545,Z162,Z162⟩,⟨(R u28 Z988 28),(R Z4803 u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1973,Z5407,Z1973,Z1973⟩,⟨(R Z2664 u116 116),Z6965,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3775,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z4933,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z5582,Z2141,Z2141⟩,⟨Z2859,(R Z7518 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u28 Z562 28),(R Z4030 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1472,Z5068,Z1472,Z1472⟩,⟨(R u100 Z2285 100),Z5742,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z779 u32 32),Z4531,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1758,Z5264,Z1758,Z1758⟩,⟨(R Z2475 u64 64),Z5869,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3317⟩⟩,⟨⟨⟨Z287,Z3594,Z287,Z287⟩,⟨Z1053,(R (R (R Z4833 u32 32) u76 76) u96 96),Z1053,Z1053⟩,⟨(R u71 Z2010 71),(R (R Z5440 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z7038,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),Z3806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,Z4960,Z1221,Z1221⟩,⟨Z2188,(R (R Z5614 u32 32) u96 96),Z2188,Z2188⟩,⟨Z2884,(R Z7813 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z652,Z4179,Z652,Z652⟩,⟨(R u126 Z1544 126),(R (R Z5123 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2362 62),Z5773,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z853 65),Z4658,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1845 100),Z5301,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,Z4683,Z877,Z877⟩,⟨(R u100 Z1853 100),Z5312,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨(R Z1070 u69 69),(R Z4849 u76 76),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2019 71),Z5459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2744 u54 54),Z7079,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z456,Z3823,Z456,Z456⟩,⟨Z1231,(R (R Z4980 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2200,(R (R Z5620 u32 32) u96 96),Z2200,Z2200⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z657,Z4215,Z657,Z657⟩,⟨(R u95 Z1591 95),Z5141,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5778,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,(R Z4750 u76 76),Z948,Z948⟩,⟨Z1900,(R (R Z5347 u32 32) u96 96),Z1900,Z1900⟩,⟨(R Z2607 u116 116),Z6885,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3679,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u54 54),(R Z4875 u76 76),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u100 Z2068 100),Z5495,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2807 126),Z7303,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z5014,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨Z2235,(R (R Z5643 u32 32) u96 96),Z2235,Z2235⟩,(R u57 Z2939 57)⟩,⟨⟨Z699,Z4310,Z699,Z699⟩,⟨(R u65 Z1689 65),Z5197,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u45 45),Z5805,(R Z2425 u45 45),(R Z2425 u45 45)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R (R (R Z4786 u32 32) u76 76) u96 96),Z977,Z977⟩,⟨(R Z1945 u54 54),Z5378,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2651,Z6925,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z3729,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z4914,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5546,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2847,Z7464,Z2847,Z2847⟩⟩,⟨⟨Z547,Z3883,Z547,Z547⟩,⟨(R u28 Z1409 28),Z5044,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2258,Z5716,Z2258,Z2258⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u71 Z740 71),(R (R Z4455 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R (R Z5240 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2444,Z5849,Z2444,Z2444⟩,(R u95 Z3255 95)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3551,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z4811 u76 76),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z5414,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2671,Z6979,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z370 71),Z3784,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4941,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2159,(R (R Z5601 u32 32) u96 96),Z2159,Z2159⟩,⟨Z2865,(R Z7628 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z599,(R (R Z4070 u32 32) u96 96),Z599,Z599⟩,⟨Z1500,Z5085,Z1500,Z1500⟩,⟨(R u109 Z2332 109),Z5754,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4562,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1789 u36 36),Z5271,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2487,Z6030,Z2487,Z2487⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,Z4706,Z887,Z887⟩,⟨(R u100 Z1862 100),Z5322,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2548 121),Z6789,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3645,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1075 u69 69),(R Z4859 u76 76),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2030,Z5464,Z2030,Z2030⟩,⟨Z2757,Z7112,Z2757,Z2757⟩⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R Z4985 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R (R Z5624 u32 32) u96 96),Z2217,Z2217⟩,Z2914⟩,⟨⟨Z675,Z4233,Z675,Z675⟩,⟨(R u95 Z1597 95),Z5159,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u126 Z2386 126),Z5782,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z961,(R Z4759 u76 76),Z961,Z961⟩,⟨(R u109 Z1911 109),(R (R Z5351 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2612 u82 82) u116 116),Z6889,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3692,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z4887 u76 76),Z1105,Z1105⟩,⟨Z2072,(R (R Z5511 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u126 Z2815 126),Z7332,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z515,Z3866,Z515,Z515⟩,⟨(R u28 Z1349 28),Z5018,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2239,(R (R Z5647 u32 32) u96 96),Z2239,Z2239⟩,(R u57 Z2943 57)⟩,⟨⟨Z703,Z4411,Z703,Z703⟩,⟨(R u65 Z1698 65),Z5206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2429 109),Z5812,(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),(R Z4793 u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z5386,Z1951,Z1951⟩,⟨Z2657,(R Z6932 u82 82),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z4922,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5552,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2852,(R Z7490 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z553,(R Z3974 u76 76),Z553,Z553⟩,⟨(R (R u28 Z1416 28) u32 32),Z5049,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2269,Z5734,Z2269,Z2269⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4461 u32 32) u96 96),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u100 Z1751 100),(R (R Z5244 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2456,Z5858,Z2456,Z2456⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3569,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R Z4822 u76 76),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2679,(R Z6990 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),Z3793,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,Z4947,Z1205,Z1205⟩,⟨Z2164,(R (R Z5606 u32 32) u96 96),Z2164,Z2164⟩,⟨Z2872,Z7673,Z2872,Z2872⟩⟩,⟨⟨Z631,Z4107,Z631,Z631⟩,⟨(R u62 Z1518 62),Z5113,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5759,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4579,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1794 100),Z5276,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2501,Z6109,Z2501,Z2501⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z4726,Z938,Z938⟩,⟨(R (R u100 Z1869 100) u116 116),Z5335,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2560,(R Z6800 u82 82),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3663,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R Z4864 u76 76),Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z5469,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2766 u125 125),Z7163,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨(R u28 Z1289 28),(R (R Z4989 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2223,(R (R Z5635 u32 32) u96 96),Z2223,Z2223⟩,(R Z2926 u116 116)⟩,⟨⟨Z679,Z4249,Z679,Z679⟩,⟨(R (R u95 Z1602 95) u96 96),Z5180,(R (R u95 Z1602 95) u96 96),(R (R u95 Z1602 95) u96 96)⟩,⟨(R u126 Z2393 126),Z5786,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3475,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z4764 u76 76),Z969,Z969⟩,⟨Z1925,Z5368,Z1925,Z1925⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z3708,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R Z4896 u76 76),Z1116,Z1116⟩,⟨Z2076,(R (R Z5516 u32 32) u96 96),Z2076,Z2076⟩,⟨Z2825,(R Z7399 u82 82),Z2825,Z2825⟩⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,⟨(R (R Z1391 u89 89) u92 92),Z5025,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2243,(R (R Z5651 u32 32) u96 96),Z2243,Z2243⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z4435 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5216,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z5841,Z2434,Z2434⟩,(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),(R Z4798 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1963,Z5404,Z1963,Z1963⟩,⟨(R Z2661 u116 116),(R Z6953 u82 82),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3760,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z4928,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5575,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2856,(R Z7509 u82 82),Z2856,Z2856⟩⟩,⟨⟨Z557,(R Z4010 u76 76),Z557,Z557⟩,⟨Z1464,Z5054,Z1464,Z1464⟩,⟨(R u100 Z2276 100),Z5738,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z765,(R (R Z4467 u32 32) u96 96),Z765,Z765⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨Z2465,Z5864,Z2465,Z2465⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨Z265,Z3586,Z265,Z265⟩,⟨Z1046,(R (R (R Z4829 u32 32) u76 76) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2690 u36 36),Z7027,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,Z4955,Z1212,Z1212⟩,⟨Z2185,(R (R Z5611 u32 32) u96 96),Z2185,Z2185⟩,⟨Z2876,(R Z7728 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z641 109),Z4123,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u126 Z1533 126),(R (R Z5120 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5770,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z817 1),Z4610,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5297,Z1805,Z1805⟩,⟨Z2505,(R Z6379 u82 82),Z2505,Z2505⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z4744 u76 76),Z943,Z943⟩,⟨Z1894,(R (R Z5342 u32 32) u96 96),Z1894,Z1894⟩,⟨(R Z2582 u54 54),Z6823,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3672,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1087,(R Z4870 u76 76),Z1087,Z1087⟩,⟨Z2059,Z5479,Z2059,Z2059⟩,⟨(R Z2771 u125 125),Z7171,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z489 u76 76),Z3840,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1299 28),Z5006,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2230,(R (R Z5639 u32 32) u96 96),Z2230,Z2230⟩,(R Z2930 u116 116)⟩,⟨⟨Z686,Z4274,Z686,Z686⟩,⟨Z1659,Z5188,Z1659,Z1659⟩,⟨Z2407,Z5799,Z2407,Z2407⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R (R Z4771 u32 32) u76 76) u96 96),Z973,Z973⟩,⟨Z1931,Z5373,Z1931,Z1931⟩,⟨Z2633,(R Z6899 u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z332 71),Z3716,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u82 82),(R Z4903 u76 76),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u57 Z2091 57),(R (R Z5520 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2836,(R Z7432 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R Z541 u76 76),Z3879,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1402 28),Z5038,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2249,Z5712,Z2249,Z2249⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4447 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u36 36),Z5233,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u109 Z2439 109),Z5845,(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3546,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z989,(R Z4804 u76 76),Z989,Z989⟩,⟨Z1974,Z5408,Z1974,Z1974⟩,⟨Z2665,Z6974,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4935,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2147,Z5583,Z2147,Z2147⟩,⟨Z2860,(R (R Z7520 u82 82) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u28 Z563 28),(R Z4035 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u95 Z1475 95),Z5070,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R Z2291 u76 76),Z5745,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u57 Z3020 57)⟩,⟨⟨Z780,Z4539,Z780,Z780⟩,⟨Z1763,Z5266,Z1763,Z1763⟩,⟨(R Z2477 u64 64),Z5871,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3318⟩⟩,⟨⟨⟨Z288,Z3596,Z288,Z288⟩,⟨Z1054,(R (R (R Z4834 u32 32) u76 76) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R (R Z5441 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2735,Z7049,Z2735,Z2735⟩⟩,⟨⟨(R Z436 u89 89),Z3808,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1224,Z4965,Z1224,Z1224⟩,⟨Z2189,(R (R Z5615 u32 32) u96 96),Z2189,Z2189⟩,⟨Z2885,(R Z7838 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z653,Z4195,Z653,Z653⟩,⟨(R u126 Z1545 126),(R (R Z5124 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 Z2364 62),Z5774,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z856 65),Z4659,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),Z5302,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2512 57),(R Z6717 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,Z4687,Z879,Z879⟩,⟨(R u100 Z1855 100),(R (R Z5314 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2542 121),Z6749,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3633,Z293,Z293⟩,⟨(R Z1072 u69 69),(R Z4850 u76 76),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2021 71),Z5460,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2748,(R Z7080 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨(R Z1232 u96 96),(R (R Z4981 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2207,(R (R Z5621 u32 32) u96 96),Z2207,Z2207⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z663,Z4219,Z663,Z663⟩,⟨(R u95 Z1592 95),Z5150,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5779,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,(R Z3118 u116 116)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,(R Z4751 u76 76),Z950,Z950⟩,⟨(R u109 Z1902 109),(R (R Z5348 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2608 u82 82) u116 116),Z6886,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3689,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u54 54),(R Z4883 u76 76),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2069 100),Z5502,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2809 126),(R Z7308 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,⟨(R (R Z1337 u89 89) u92 92),Z5015,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2236,(R (R Z5644 u32 32) u96 96),Z2236,Z2236⟩,(R u57 Z2940 57)⟩,⟨⟨Z700,(R (R Z4370 u32 32) u96 96),Z700,Z700⟩,⟨(R u65 Z1692 65),Z5198,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z5806,Z2426,Z2426⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3517,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z978 28),(R Z4789 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1948 u54 54),Z5379,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2652,Z6926,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z3732,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z4915,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5547,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2848,Z7465,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z549 28),Z3884,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1410 28),Z5045,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2261,Z5719,Z2261,Z2261⟩,Z2965⟩,⟨⟨(R u71 Z742 71),(R (R Z4457 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R (R Z5241 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2446,Z5851,Z2446,Z2446⟩,(R u95 Z3256 95)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3564,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1019 u82 82) u116 116),(R Z4812 u76 76),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R u7 Z1984 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2673,(R Z6980 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z386,Z3786,Z386,Z386⟩,⟨Z1182,Z4942,Z1182,Z1182⟩,⟨Z2160,(R (R Z5602 u32 32) u96 96),Z2160,Z2160⟩,⟨Z2866,Z7639,Z2866,Z2866⟩⟩,⟨⟨(R Z621 u45 45),Z4082,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 Z1507 62),Z5088,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2334 109),Z5755,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z806 u76 76),Z4563,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1790 u36 36),Z5272,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2489,Z6031,Z2489,Z2489⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z888,Z4711,Z888,Z888⟩,⟨(R (R u100 Z1865 100) u116 116),Z5326,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u121 Z2550 121),(R Z6793 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3647,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,(R Z4861 u76 76),Z1076,Z1076⟩,⟨Z2044,Z5466,Z2044,Z2044⟩,⟨Z2758,Z7114,Z2758,Z2758⟩⟩,⟨⟨Z476,Z3828,Z476,Z476⟩,⟨(R u57 Z1242 57),(R (R Z4986 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R (R Z5632 u32 32) u96 96),Z2219,Z2219⟩,Z2920⟩,⟨⟨Z676,Z4239,Z676,Z676⟩,⟨(R u95 Z1598 95),Z5163,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u126 Z2388 126),Z5783,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨⟨Z35,Z3471,Z35,Z35⟩,⟨Z964,(R Z4761 u76 76),Z964,Z964⟩,⟨(R u109 Z1914 109),Z5363,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2613,Z6890,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3694,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1106,(R Z4888 u76 76),Z1106,Z1106⟩,⟨(R u100 Z2073 100),(R (R Z5512 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2816 126),Z7336,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z517,Z3868,Z517,Z517⟩,⟨(R u95 Z1384 95),Z5019,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2240,(R (R Z5648 u32 32) u96 96),Z2240,Z2240⟩,(R u57 Z2944 57)⟩,⟨⟨Z704,(R (R Z4427 u32 32) u96 96),Z704,Z704⟩,⟨(R u65 Z1700 65),(R (R Z5209 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2430 109),Z5814,(R u109 Z2430 109),(R u109 Z2430 109)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3527,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z4794 u76 76),Z982,Z982⟩,⟨Z1952,Z5388,Z1952,Z1952⟩,⟨Z2658,Z6934,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z4924 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z5557,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2853,(R (R Z7499 u82 82) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u28 Z554 28),(R Z3983 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5050,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u100 Z2270 100),Z5735,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z749 71),(R (R Z4462 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1752 100),(R (R Z5245 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2459,Z5859,Z2459,Z2459⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4825 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2681,Z6991,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),Z3795,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),Z4948,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2166,(R (R Z5607 u32 32) u96 96),Z2166,Z2166⟩,⟨Z2873,Z7675,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z632 109),Z4110,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u62 Z1519 62),(R (R Z5116 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5760,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4582,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1796 100),Z5281,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2502,Z6111,Z2502,Z2502⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z4734 u76 76),Z940,Z940⟩,⟨(R (R u100 Z1870 100) u116 116),Z5336,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2570,(R (R Z6804 u82 82) u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z305 7),Z3665,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1081,(R Z4866 u76 76),Z1081,Z1081⟩,⟨(R Z2056 u36 36),Z5471,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2767 u125 125),Z7164,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨(R u28 Z1290 28),(R (R Z4990 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2224,(R (R Z5636 u32 32) u96 96),Z2224,Z2224⟩,(R Z2927 u116 116)⟩,⟨⟨Z680,Z4251,Z680,Z680⟩,⟨(R (R u95 Z1603 95) u96 96),Z5181,(R (R u95 Z1603 95) u96 96),(R (R u95 Z1603 95) u96 96)⟩,⟨(R u126 Z2394 126),Z5787,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R Z4765 u76 76),Z970,Z970⟩,⟨Z1926,Z5369,Z1926,Z1926⟩,⟨Z2625,Z6896,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z329 71),Z3710,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R Z4897 u76 76),Z1118,Z1118⟩,⟨Z2080,(R (R Z5517 u32 32) u96 96),Z2080,Z2080⟩,⟨Z2826,(R Z7407 u82 82),Z2826,Z2826⟩⟩,⟨⟨Z535,Z3876,Z535,Z535⟩,⟨(R u28 Z1396 28),Z5027,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2245,(R (R Z5652 u32 32) u96 96),Z2245,Z2245⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z714 7),(R (R Z4442 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5218,Z1712,Z1712⟩,⟨Z2435,Z5842,Z2435,Z2435⟩,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3533,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R (R (R Z4800 u32 32) u76 76) u96 96),Z986,Z986⟩,⟨Z1971,Z5405,Z1971,Z1971⟩,⟨(R Z2662 u116 116),(R Z6955 u82 82),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3762,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4931,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2136,Z5576,Z2136,Z2136⟩,⟨Z2857,(R (R Z7510 u82 82) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u28 Z558 28),(R Z4023 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1469 u31 31),(R (R Z5060 u32 32) u96 96),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u100 Z2279 100),Z5739,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z771,Z4525,Z771,Z771⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨Z2469,Z5866,Z2469,Z2469⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z267,Z3589,Z267,Z267⟩,⟨Z1050,(R (R (R Z4831 u32 32) u76 76) u96 96),Z1050,Z1050⟩,⟨(R u7 Z1997 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2691 u36 36),Z7031,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1215,Z4956,Z1215,Z1215⟩,⟨Z2186,(R (R Z5612 u32 32) u96 96),Z2186,Z2186⟩,⟨Z2877,Z7809,Z2877,Z2877⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4138 u32 32) u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u126 Z1535 126),(R (R Z5121 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2348,Z5771,Z2348,Z2348⟩,(R u121 Z3056 121)⟩,⟨⟨(R u1 Z823 1),Z4614,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z5298,Z1808,Z1808⟩,⟨Z2506,(R Z6694 u116 116),Z2506,Z2506⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z944,(R Z4745 u76 76),Z944,Z944⟩,⟨(R Z1895 u45 45),(R (R Z5343 u32 32) u96 96),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2585 u54 54),Z6833,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z310 7),Z3674,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,(R Z4871 u76 76),Z1088,Z1088⟩,⟨(R u100 Z2061 100),Z5480,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2800 126),Z7198,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z490 u76 76),Z3854,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1300 28),Z5007,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2232,(R (R Z5640 u32 32) u96 96),Z2232,Z2232⟩,(R u57 Z2933 57)⟩,⟨⟨Z689,Z4286,Z689,Z689⟩,⟨(R u1 Z1663 1),Z5189,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2411,Z5800,Z2411,Z2411⟩,(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R Z4774 u76 76),Z974,Z974⟩,⟨Z1935,Z5375,Z1935,Z1935⟩,⟨Z2634,Z6900,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3718,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1126,(R (R Z4908 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2093 57),Z5541,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2838,(R Z7442 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z543 u76 76),Z3880,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1403 28),Z5039,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2252,Z5713,Z2252,Z2252⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z733 71),(R (R Z4450 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u36 36),(R (R Z5236 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u109 Z2440 109),Z5846,(R u109 Z2440 109),(R u109 Z2440 109)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3547,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z990 28),(R Z4806 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1975,Z5409,Z1975,Z1975⟩,⟨Z2667,Z6976,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z4936,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5586,Z2151,Z2151⟩,⟨Z2862,(R Z7521 u82 82),Z2862,Z2862⟩⟩,⟨⟨Z564,(R Z4039 u76 76),Z564,Z564⟩,⟨(R u95 Z1476 95),(R (R Z5075 u32 32) u96 96),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u109 Z2323 109),Z5748,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z783 u32 32),Z4543,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨(R Z2480 u64 64),Z5872,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3321⟩⟩,⟨⟨⟨Z289,Z3599,Z289,Z289⟩,⟨Z1056,(R (R (R Z4835 u32 32) u76 76) u96 96),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R (R Z5442 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2740 u54 54),Z7064,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z440,Z3809,Z440,Z440⟩,⟨Z1227,(R (R Z4966 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2194,(R (R Z5616 u32 32) u96 96),Z2194,Z2194⟩,⟨Z2888,(R Z7851 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z654,Z4199,Z654,Z654⟩,⟨(R u126 Z1546 126),(R (R Z5125 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2365 62),Z5775,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4662,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u100 Z1848 100),Z5305,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2518 57),Z6719,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40156 ok40156)
