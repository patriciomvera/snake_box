import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235328024) (lf 90117) (lf 90117)) (node (lf 15436406918) (lf 11543461932) (lf 15436406918) (lf 15436406918)) (node (lf 7449731147) (lf 1130534359360454692) (lf 7449731147) (lf 7449731147)) (node (lf 7584194667) (lf 765696601867157530) (lf 7584194667) (lf 7584194667))) (node (node (lf 42334217805837) (lf 102263910252602) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 8855392030659290234956) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 6051162634893771505672) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7674728336952530599984) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 10469212184) (lf 1220629) (lf 1220629)) (node (lf 11658617006051033448476) (lf 1080992560946430042) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 53332690034775) (lf 8781650052977196253192) (lf 53332690034775) (lf 53332690034775)) (lf 3219847)) (node (node (lf 837756402512576650) (lf 8855211860285916020764) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15637995717) (lf 1130512367516958732) (lf 15637995717) (lf 15637995717)) (node (lf 65428391780423) (lf 7305604288900155785236) (lf 65428391780423) (lf 65428391780423)) (lf 3227975))) (node (node (node (lf 1204359) (lf 136348502523928) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 9150539922645040398388) (lf 7046733833) (lf 7046733833)) (node (lf 62128917192781) (lf 1130514568553513002) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8781559990880253329434) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 1026937272601968724) (lf 385035) (lf 385035)) (node (lf 134152566751396) (lf 131955086458956) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076770979996205891734) (lf 7969669054559328321544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 8560226103384309628990) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 918836583665713176) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 8559955859918876213260) (lf 53332690018385) (lf 53332690018385)) (lf 3260685)) (node (node (lf 1302559) (lf 8633995046589074866204) (lf 1302559) (lf 1302559)) (node (lf 15638077577) (lf 1130534358286712852) (lf 15638077577) (lf 15638077577)) (node (lf 131407143297191) (lf 7453250299084138692628) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 1053928084040663068) (lf 10000343173) (lf 10000343173)) (node (lf 128654404575370) (lf 117659958689846) (lf 128654404575370) (lf 128654404575370)) (node (lf 15101206673) (lf 1130517868430622782) (lf 15101206673) (lf 15101206673)) (node (lf 131957436268750) (lf 936857579513495584) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1140957193) (lf 1138778) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 9150639019429028773972) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 8191093033839028895752) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 8191327257303536304202) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1117009263874179096) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 138000118751274) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430691536) (lf 7969687071156861091852) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195163)) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 1130493676758532122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 855766396733489174) (lf 8121098345) (lf 8121098345)) (lf 3506533))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 8265105217603160948794) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632852) (lf 1130525565817438282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 8560036937906308562980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936845489248239752) (lf 15704612970) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33539064422427) (lf 125358687682646) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 7674611221371986198536) (lf 6241869909) (lf 6241869909)) (lf 14020074998952721350716)) (node (node (lf 5972893705) (lf 1080989262411497496) (lf 5972893705) (lf 5972893705)) (node (lf 8412670172895966150788) (lf 1130522262853320712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 7674737324360576057356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309867)) (node (node (lf 3557138469) (lf 8265060173910305767468) (lf 3557138469) (lf 3557138469)) (node (lf 114912724082829) (lf 138001460477984) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076801067) (lf 7674701301061115166742) (lf 61030076801067) (lf 61030076801067)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 102263909990424) (lf 155659) (lf 155659)) (node (lf 2617548809) (lf 125355869110316) (lf 2617548809) (lf 2617548809)) (node (lf 14027448523) (lf 1130511269750145062) (lf 14027448523) (lf 14027448523)) (node (lf 7584194661) (lf 936833390257373210) (lf 7584194661) (lf 7584194661))) (node (node (lf 95118293082253) (lf 1053944576715079738) (lf 95118293082253) (lf 95118293082253)) (node (lf 131953275011216) (lf 1008918473160212556) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311441748119) (lf 7674476113383164837896) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 7674755358550294872112) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 954857684640038936) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432179319744348190) (lf 16107044954) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913148743045081579550) (lf 666609712812425228) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 33537319477275) (lf 98966515908636) (lf 33537319477275) (lf 33537319477275)) (node (lf 14027382921) (lf 1130534357749841932) (lf 14027382921) (lf 14027382921)) (node (lf 108203214755541699262988326) (lf 738671705165398036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195211))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 1597587) (lf 1597587)) (node (lf 860169) (lf 123157382692916) (lf 860169) (lf 860169)) (node (lf 101553901350691461298487312) (lf 1130531061228175402) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1957999) (lf 747687700647411744) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1117009265149542484) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 9150548947436481200212) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 6125012661583527231496) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 8191327254005001420868) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 1116994970222805016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5570617411) (lf 9150666049822886068324) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600517712) (lf 7231799293808627335180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211535)) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 1044949476048404616) (lf 1130494776001740822) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076843046387410583718) (lf 7674755343157132083220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 837764098019508268) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 12214550582) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 936859778536783904) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (node (lf 1107986125593821334) (lf 136353669906516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 6494001586253917896712) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 8560262142076933308496) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214797335) (lf 1080981565829988376) (lf 2214797335) (lf 2214797335)) (node (lf 14295802051) (lf 1130480481410842632) (lf 14295802051) (lf 14295802051)) (node (lf 7181492323) (lf 792710503452639244) (lf 7181492323) (lf 7181492323)) (lf 3326235)) (node (node (lf 10625473221738958618640) (lf 128653330300956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8634004080183119200394) (lf 1130507970409906202) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145191) (lf 1044917583901622294) (lf 16175145191) (lf 16175145191)) (lf 3359083))) (node (node (node (lf 79174032212100) (lf 1026919680415924276) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 1053944574500356154) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785941) (lf 1130531063778312272) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445818464107209818288) (lf 8560145025396877279270) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 9150666042126304673878) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 7453340364479616499720) (lf 6510321741) (lf 6510321741)) (lf 2105581)) (node (node (lf 50029725442067) (lf 15435874328) (lf 50029725442067) (lf 50029725442067)) (node (lf 12027736546106338197510) (lf 666609718516678668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474179749) (lf 8781559983183671934988) (lf 128108474179749) (lf 128108474179749)) (lf 3309873)) (node (node (lf 125906229502117) (lf 9150503889449974857772) (lf 125906229502117) (lf 125906229502117)) (node (lf 8117504253868195217548) (lf 138003205521440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133265261412394) (lf 8560172038198548529174) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 117656804573208) (lf 548883) (lf 548883)) (node (lf 319497) (lf 9150638997438796218412) (lf 319497) (lf 319497)) (node (lf 13893198023) (lf 1130522264866586662) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 1071941381091754010) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 112159514902604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 123158993305676) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 6051198663690790535176) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 8560226095687728234544) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 1116987273641295896) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292319) (lf 125359358771296) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926440472734) (lf 6493920523659648335884) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 837755298638151708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14564335813) (lf 1130494775867523092) (lf 14564335813) (lf 14564335813)) (node (lf 131407277777095) (lf 909808493555613716) (lf 131407277777095) (lf 131407277777095)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 131953475846196) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 1130514568956166192) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143398363182) (lf 882802288551657504) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 14227816532) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 936823494652723208) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 8560199086184591867974) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1035940071326973976) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 9150666050922397696102) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212121) (lf 8559964867118130970636) (lf 123710025212121) (lf 123710025212121)) (lf 3326223)) (node (node (lf 4228112407) (lf 117658213859356) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 693636808134836246) (lf 62129454243941) (lf 62129454243941)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1026915282369413164) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 8634112154473037873206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 1130514570432561222) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 1071971067906097184) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 450585) (lf 1117010363385856086) (lf 450585) (lf 450585)) (node (lf 51133398212635) (lf 7674593206973476683784) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410180968664) (lf 8781695132953935151192) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 5972893719) (lf 128649974726680) (lf 5972893719) (lf 5972893719)) (node (lf 125908377182403) (lf 1130493675550572552) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 972854491231813644) (lf 15772475619) (lf 15772475619)) (lf 3211553)) (node (node (lf 10625756950164750401552) (lf 8264952087519248678956) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1679437) (lf 1130517866014703642) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 6272640665065582018582) (lf 16712016101) (lf 16712016101)) (lf 3285391))) (node (node (node (lf 352267) (lf 837769595577647158) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1130534362850115672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007735) (lf 8560226090190170095654) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 954848888546885656) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 1053965465221333082) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 7453376393276635529224) (lf 6241755165) (lf 6241755165)) (lf 17249018097)) (node (node (lf 85231410240267290920763402) (lf 1117024657037197336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13893165251) (lf 1130485979237498892) (lf 13893165251) (lf 13893165251)) (node (lf 9003074083391570215076) (lf 6051207677487115059220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277119)) (node (node (lf 125355869642884) (lf 8265096202707324796972) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898083468) (lf 1130494776941264932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411765419) (lf 7969930271034297679894) (lf 131407411765419) (lf 131407411765419)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 125353654517784) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 136350985551916) (lf 3288637449) (lf 3288637449)) (node (lf 16040714439) (lf 1130500274902138922) (lf 16040714439) (lf 16040714439)) (node (lf 15906726093) (lf 7969885237237047148570) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 1053954472319729740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 8634112166567665778764) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 6493929528659879837704) (lf 135804116066455) (lf 135804116066455)) (node (lf 991349) (lf 7674737351848366751806) (lf 991349) (lf 991349))) (node (node (lf 954848892909928580) (lf 12080021528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17181425840) (lf 128657893703776) (lf 17181425840) (lf 17181425840)) (node (lf 122609909481630) (lf 7453151215494289850380) (lf 122609909481630) (lf 122609909481630)) (lf 3326217)) (node (node (lf 120956816408724) (lf 918820091930968092) (lf 120956816408724) (lf 120956816408724)) (node (lf 14564237449) (lf 1130512368053829652) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526567) (lf 6125057704176870785044) (lf 131407143526567) (lf 131407143526567)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 85771235835932) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 8486421108292781178934) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027432081) (lf 1130534360165761072) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058063) (lf 1044931877552914464) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 126453166162010) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 9150611997831264501844) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 6125057697579801018376) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130743) (lf 8191327255104513048646) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 1008922871206674456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 6272586616372495335436) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227927)) (node (node (lf 12819095707) (lf 10469720092) (lf 12819095707) (lf 12819095707)) (node (lf 58829979607107) (lf 1130525562327777302) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161895) (lf 8559982887014198624278) (lf 7584161895) (lf 7584161895)) (lf 3375461))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 136351656640566) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134467) (lf 1130531063107223622) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 1071984262045827104) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 15435874315) (lf 14026940557) (lf 14026940557)) (node (lf 991257) (lf 8855446079352376918102) (lf 991257) (lf 991257)) (node (lf 104576584825608357357961290) (lf 8781397851398063046664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1007675)) (node (node (lf 1677893641) (lf 1117015860944044056) (lf 1677893641) (lf 1677893641)) (node (lf 14295801989) (lf 1130507969201946632) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 7453250294686092181516) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 3422904355) (lf 100067101294636) (lf 3422904355) (lf 3422904355)) (node (lf 42336231399437) (lf 137999715434528) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084363) (lf 7453277321781414592534) (lf 61030211084363) (lf 61030211084363)) (lf 3457393))) (node (node (node (lf 1400971) (lf 12214255627) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 9150666026733141884986) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 1130534363923857512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811091) (lf 8781695105466144456742) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1035913683047514136) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 1117018059967332442) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 8560199052099731406856) (lf 14832804045) (lf 14832804045)) (lf 2105585)) (node (node (lf 6862900449933387776138) (lf 7822194192156302082076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15503909063) (lf 1130494775330652172) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616103) (lf 8559964871516177481748) (lf 61029942616103) (lf 61029942616103)) (lf 3178821)) (node (node (lf 6912598055) (lf 1035922479141044268) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 1130514568150859812) (lf 6376005711) (lf 6376005711)) (node (lf 9224444023324234301610) (lf 8560289131788860375062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 94567328481304) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 8412724198492798189612) (lf 126456052375686) (lf 126456052375686)) (node (lf 6375989319) (lf 1130496976098770982) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 855768595756744730) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 1008908580441292858) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 9150539935839179931724) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 6124949611188743929864) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 7969876242132420296752) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 810742494416699416) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1117021358502264922) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 8781695088973470040072) (lf 53332690034719) (lf 53332690034719)) (lf 3227907)) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 13356277897) (lf 1130514566540247052) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (lf 3260743))) (node (node (node (lf 1597575) (lf 1105944) (lf 1597575) (lf 1597575)) (node (lf 401417) (lf 116560312827956) (lf 401417) (lf 401417)) (node (lf 12396716473473078771788) (lf 1130517867088445482) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 15906676941) (lf 8560226083593100328986) (lf 15906676941) (lf 15906676941))) (node (node (lf 385031) (lf 1035944471856726100) (lf 385031) (lf 385031)) (node (lf 134152566751380) (lf 136353133035596) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061472918) (lf 8191029983444245594120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 7969885260326791331908) (lf 2007269) (lf 2007269))) (node (node (lf 47832447000599) (lf 102260621656088) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 8781316788803793485836) (lf 53332690018337) (lf 53332690018337)) (lf 3293453)) (node (node (lf 2214846491) (lf 8855355975473992138780) (lf 2214846491) (lf 2214846491)) (node (lf 15638143113) (lf 1130488178931875862) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266394310) (lf 7453376399873705295892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1116978478555529244) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204810) (lf 1035927976699183158) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16174948497) (lf 1130522266477199422) (lf 16174948497) (lf 16174948497)) (node (lf 131957436235982) (lf 972886377069330464) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214731789) (lf 1026943869671735392) (lf 2214731789) (lf 2214731789)) (node (lf 855784546461073558) (lf 128657088397396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885015) (lf 8560027915313891016712) (lf 16711885015) (lf 16711885015)) (node (lf 8121032793) (lf 8560262138778398425162) (lf 8121032793) (lf 8121032793))) (node (node (lf 1677910037) (lf 14227767320) (lf 1677910037) (lf 1677910037)) (node (lf 11953868503918561476612) (lf 138000521404464) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 738667307118886924) (lf 1859683) (lf 1859683)) (lf 3244315)) (node (node (lf 999903581552459926) (lf 9150611967044938924060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 129206375243971) (lf 1130494776270176282) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404901) (lf 936831191234117654) (lf 132506789404901) (lf 132506789404901)) (lf 3539301))) (node (node (node (lf 1630343) (lf 98965375369268) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 117660227125306) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726246480931749908) (lf 1130531063375659082) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107210014928) (lf 8560054953404329705510) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 8634112172065223917654) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 8560054936911655288840) (lf 6241869901) (lf 6241869901)) (lf 2105595)) (node (node (lf 1269787) (lf 1117018059967332376) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1130525561388253192) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304034852) (lf 8560181039900245147660) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440941)) (node (node (lf 6778363941) (lf 8486421102795223040044) (lf 6778363941) (lf 6778363941)) (node (lf 121509793849541) (lf 138001997414432) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076604459) (lf 8560145016600784257046) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 112159514787864) (lf 286731) (lf 286731)) (node (lf 401447) (lf 8634112148975479734316) (lf 401447) (lf 401447)) (node (lf 14027448519) (lf 1130512369261789222) (lf 14027448519) (lf 14027448519)) (node (lf 7584194637) (lf 972862187813208090) (lf 7584194637) (lf 7584194637))) (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 8486511192379956658252) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 5534689829625983565832) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 7969903263730184568880) (lf 2056419) (lf 2056419))) (node (node (lf 83417800140907063963435012) (lf 963864884028997656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11732412989545260630046) (lf 16643981402) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025162959) (lf 6051198665889813790732) (lf 123710025162959) (lf 123710025162959)) (lf 3449251)) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638143175) (lf 1130485979774369812) (lf 15638143175) (lf 15638143175)) (node (lf 131407277777123) (lf 747678904554356756) (lf 131407277777123) (lf 131407277777123)) (lf 3244363))) (node (node (node (lf 873778601320824964) (lf 810733703893778460) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1130534359763107882) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 1044926379994693664) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 14228185172) (lf 1187979) (lf 1187979)) (node (lf 4228309031) (lf 117661971955796) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 7305604282303086018568) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 8781623064364780814404) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 12482723864) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644359235) (lf 131956697071716) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517664) (lf 7453160222693544607756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244303)) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 1044953874094915720) (lf 1130496975025029142) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266164902) (lf 7969930269934786052116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 94567328858156) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 123157516910646) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1130512371275055172) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1071967769371164704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 1035953267949748324) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 1008923970718351446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950553) (lf 7010510420318724866056) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315284712) (lf 8781623070961850581072) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48930482233367) (lf 1117010363385823256) (lf 48930482233367) (lf 48930482233367)) (node (lf 15369543875) (lf 1130485978969063432) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 891789696731185164) (lf 15504023779) (lf 15504023779)) (lf 3391773)) (node (node (lf 87046200935750735069642768) (lf 9150666010240467468316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053955576194228362) (lf 1130511268944838682) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16712016103) (lf 1071939182068498454) (lf 16712016103) (lf 16712016103)) (lf 3391851))) (node (node (node (lf 1138699) (lf 1035926879670681652) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 12482986042) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 1130534362313244752) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445818464106941382832) (lf 7453376409769309945894) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5570256915) (lf 774704900767711256) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 131955757547606) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 8560145008904202862600) (lf 6510321693) (lf 6510321693)) (lf 2105565)) (node (node (lf 50031738724379) (lf 1080992560946429976) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736550504384708614) (lf 1103463281961631756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497435301) (lf 8560226075896518934540) (lf 130307497435301) (lf 130307497435301)) (lf 3309885)) (node (node (lf 125906229436549) (lf 112161729380396) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707800064226900869260) (lf 138003608223776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288167125515646877738) (lf 8560181045397803286550) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 9060433944) (lf 548899) (lf 548899)) (node (lf 860199) (lf 128654404042796) (lf 860199) (lf 860199)) (node (lf 14966972619) (lf 1130525563401519142) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 8560036932408750424090) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 1008918476045942860) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 8634103159368411021388) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 675614713043927048) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 8191327243009885143088) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 11543085080) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015844192414) (lf 8634112177562782056544) (lf 105015844192414) (lf 105015844192414)) (node (lf 123160269340830) (lf 7010429357724455305228) (lf 123160269340830) (lf 123160269340830)) (lf 3178761)) (node (node (lf 86322065875085) (lf 8633913981795782049820) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638077637) (lf 1130496974890811412) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777063) (lf 936830091722489876) (lf 131407277777063) (lf 131407277777063)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948559) (lf 1130517867491098672) (lf 16174948559) (lf 16174948559)) (node (lf 13503516619794991923246) (lf 909823886718533664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 14362001419) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 8855446078252865290324) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 972852292208558088) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 8781560015069509140550) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 1053954470104891416) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 693631310576697356) (lf 123710025179345) (lf 123710025179345)) (lf 3195157)) (node (node (lf 6375596055) (lf 1035913683048022044) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 1130514567211335702) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 6493947550754970746902) (lf 66527500755045) (lf 66527500755045)) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 1035922481624170540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 126456051843126) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1130517868967493702) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992432) (lf 999917870841004064) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 1053968765970890854) (lf 5436219409) (lf 5436219409)) (node (lf 991287) (lf 14362034262) (lf 991287) (lf 991287)) (node (lf 52232909905947) (lf 7969741112153366380552) (lf 52232909905947) (lf 52232909905947)) (lf 2056315)) (node (node (lf 18143619751945) (lf 737304) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295867589) (lf 1130494775062216712) (lf 14295867589) (lf 14295867589)) (node (lf 15504007363) (lf 1044912086343483404) (lf 15504007363) (lf 15504007363)) (lf 3244321)) (node (node (lf 2617548835) (lf 98967589650476) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 1130525562596212762) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 6494001593950499291158) (lf 16712081641) (lf 16712081641)) (lf 3309935))) (node (node (node (lf 614411) (lf 1035927979182309430) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8634112156672061128762) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1130531064717836382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974947) (lf 8781623047872106397734) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 963856087935844376) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1080987063388209242) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 8191246156226359771144) (lf 15101305045) (lf 15101305045)) (lf 17249018081)) (node (node (lf 85232590831888008332066826) (lf 16107044888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14430036163) (lf 1130488178260787212) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041038983332) (lf 6493929535256949604372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309887)) (node (node (lf 125356406513796) (lf 9150539918246993887276) (lf 125356406513796) (lf 125356406513796)) (node (lf 1695823) (lf 1130496975964553252) (lf 1695823) (lf 1695823)) (node (lf 129207851638955) (lf 8560226081394077073430) (lf 129207851638955) (lf 129207851638955)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 126453166161944) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 100067638165556) (lf 7046832165) (lf 7046832165)) (node (lf 16040845519) (lf 1130507971483648042) (lf 16040845519) (lf 16040845519)) (node (lf 15906726061) (lf 8560181047596826542106) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 1117004866834595916) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 8855491109851092566092) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7305586267904576503816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 8560181067388035842110) (lf 958565) (lf 958565))) (node (node (lf 954862087519248530) (lf 1026920777309929496) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2097342) (lf 9150666047623862812768) (lf 2097342) (lf 2097342)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 120956816408716) (lf 8265060165114212745244) (lf 120956816408716) (lf 120956816408716)) (node (lf 15637979273) (lf 1130514567077117972) (lf 15637979273) (lf 15637979273)) (node (lf 127008828350631) (lf 7305649324896429572116) (lf 127008828350631) (lf 127008828350631)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 1008892087766876188) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 8855355989767643299894) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353741) (lf 1130511271360757822) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994831) (lf 1071953475719790624) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 128652189450330) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 6493992579054663139336) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 8560262136579375169606) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851398) (lf 1026937269984591896) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235375299) (lf 137999045009434) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942040) (lf 7305604284502109274124) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277079)) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 1130531059885998102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 8781343815899115896854) (lf 8121032807) (lf 8121032807)) (lf 3391845))) (node (node (node (lf 581639) (lf 11543863340) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 8633995063081749282874) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1130534361642156102) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 6494001601647080685604) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456905) (lf 15436177510) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 9150593984532266614870) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 6494019600652427411464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056427)) (node (node (lf 2214797321) (lf 15033171992) (lf 2214797321) (lf 2214797321)) (node (lf 15369543813) (lf 1130512367248523272) (lf 15369543813) (lf 15369543813)) (node (lf 57731139018789) (lf 7674638245168773726220) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 6644129827) (lf 8855274919476792344620) (lf 6644129827) (lf 6644129827)) (node (lf 44535388872717) (lf 137999849668640) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084331) (lf 7674638250666331865110) (lf 61030211084331) (lf 61030211084331)) (lf 3482023))) (node (node (node (lf 1663115) (lf 12214951990) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 8560226092389193351210) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1053928081825431576) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 15301640282) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 8781587002582412951560) (lf 14832803997) (lf 14832803997)) (lf 2105569)) (node (node (lf 711654513434574986) (lf 774704903854850076) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127008023044291) (lf 1130496974353940492) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 6051225691885624573972) (lf 57731273252903) (lf 57731273252903)) (lf 3227973)) (node (node (lf 6912663591) (lf 1053936877918961708) (lf 6912663591) (lf 6912663591)) (node (lf 7449747535) (lf 1130517866685792292) (lf 7449747535) (lf 7449747535)) (node (lf 9224435015574619766954) (lf 8781695096670051434518) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 98965106622488) (lf 286725) (lf 286725)) (node (lf 126456052375686) (lf 8486511174787770613804) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731143) (lf 1130500274633703462) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 891797393312579610) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 1026922978950807610) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907527) (lf 7231754255613330292744) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023651) (lf 7969885249331675054128) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 837764092583575576) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732412989545260630046) (lf 15704342618) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 5534689831825006821388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3252619)) (node (node (lf 18143888236565) (lf 8412526031313100505116) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564335815) (lf 1130517865075179532) (lf 14564335815) (lf 14564335815)) (node (lf 65427854647335) (lf 7674539170375017906196) (lf 65427854647335) (lf 65427854647335)) (lf 3293511))) (node (node (node (lf 1204363) (lf 196619) (lf 1204363) (lf 1204363)) (node (lf 860209) (lf 117659824472116) (lf 860209) (lf 860209)) (node (lf 12396644407632502292496) (lf 1130522265135022122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676909) (lf 8560262112390119358490) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 1053958870366240852) (lf 385055) (lf 385055)) (node (lf 1098977826827436180) (lf 8265105231896812109908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 8559964864919107715080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007253) (lf 8781541999571487998020) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 1008908577555300376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 8855491123045232099428) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801)) (lf 3326221)) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874766020804) (lf 137998775877654) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266394278) (lf 7674737328758622568468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204810) (lf 1053942375477100598) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 132506252353681) (lf 1130525565012131902) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407344877774) (lf 1044943972181000224) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3288473613) (lf 1035951068926492768) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161190) (lf 9150666041026793046100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 8781388844198808289288) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 8781695125257353756746) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48929945346069) (lf 1008923970718318616) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940561512599404548) (lf 138001460928574) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 747674506507845644) (lf 6913040483) (lf 6913040483)) (lf 3277083)) (node (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053955576194228418) (lf 1130496975293464602) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15638257893) (lf 972859988789952534) (lf 15638257893) (lf 15638257893)) (lf 3359079))) (node (node (node (lf 1122313) (lf 1008905281906409524) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1008908577555562554) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400518164) (lf 1130534361910591562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464107210014896) (lf 7969786164642314584102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1543675923) (lf 16107233392) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 126458199326806) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 7969786148149640167432) (lf 6241869853) (lf 6241869853)) (lf 2056429)) (node (node (lf 50029859676187) (lf 15301640216) (lf 50029859676187) (lf 50029859676187)) (node (lf 56630687883331) (lf 1130531058946473992) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 8781541968785162420236) (lf 125909316706469) (lf 125909316706469)) (lf 3457325)) (node (node (lf 6778429477) (lf 8633995055385167888428) (lf 6778429477) (lf 6778429477)) (node (lf 114912724033677) (lf 138002265882656) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261609034) (lf 7453367393773962166294) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 116557292929048) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 126455380754476) (lf 3288653833) (lf 3288653833)) (node (lf 14966989007) (lf 1130514568285077542) (lf 14966989007) (lf 14966989007)) (node (lf 7584194605) (lf 999883785980084250) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552868493) (lf 12483387450) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 8855446073854818779212) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 5682263782215928414216) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 8560199074089963962416) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 1053936877918584856) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325111) (lf 8486529217773582450784) (lf 12819325111) (lf 12819325111)) (node (lf 123710025162911) (lf 6124985642184786214924) (lf 123710025162911) (lf 123710025162911)) (lf 3482023)) (node (node (lf 18143888187405) (lf 8633895967397272535068) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564253833) (lf 1130488178797658132) (lf 14564253833) (lf 14564253833)) (node (lf 128108608643239) (lf 765693303332274196) (lf 128108608643239) (lf 128108608643239)) (lf 3260747))) (node (node (node (lf 1089541) (lf 810733704162213916) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 126455917625396) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078755344) (lf 1130507971886301232) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929871) (lf 909820588183601184) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187975) (lf 117656804606038) (lf 1187975) (lf 1187975)) (node (lf 4228309015) (lf 1053958868151517268) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 738665108095631368) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 8781695121958818873412) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 954875276826345496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 136354743648356) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 7674521151578461880332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260687)) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874766020744) (lf 1130500273559961622) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9076870067985174806694) (lf 8560226080294565445652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1008900883859898412) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8486529194683838267446) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130525565414785092) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 972891874627551264) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1053967666459263076) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1026938369496268886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570708) (lf 7305658325498614562824) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153058410315284696) (lf 8560289168072744091736) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677910025) (lf 14362001432) (lf 1677910025) (lf 1677910025)) (node (lf 117111747289283) (lf 1130488177992351752) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 909804095509102604) (lf 15772459235) (lf 15772459235)) (lf 3440925)) (node (node (lf 10625756950164884652048) (lf 136349911810076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053954476615417994) (lf 1130512368456482842) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803301) (lf 6125057705276382412822) (lf 136905372803301) (lf 136905372803301)) (lf 3457387))) (node (node (node (lf 106507) (lf 1053941278180196404) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1130531064315183192) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818463007429755056) (lf 8560199068592405823526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10134659219) (lf 837755296490422296) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 136353804124246) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 7453367386077380771848) (lf 6241820749) (lf 6241820749)) (lf 1941725)) (node (node (lf 50031738740763) (lf 1117021358502264856) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736550504854511622) (lf 666609718919331852) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041039229124) (lf 5682272796012252938260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162431)) (node (node (lf 98967590576260) (lf 7896161321232462676012) (lf 98967590576260) (lf 98967590576260)) (node (lf 8707854109071898132620) (lf 138004279394336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411962059) (lf 7674755344256643710998) (lf 131407411962059) (lf 131407411962059)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328869400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 9150666019036560490540) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 1130531060959739942) (lf 16040714443) (lf 16040714443)) (node (lf 16175177963) (lf 7674638252865355120666) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046280383705464964) (lf 1026932874555457612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 8855464088253328293964) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 6051207670890045292552) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 8560262124484747264048) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283269) (lf 1053941275965161496) (lf 117110136283269) (lf 117110136283269)) (node (lf 17248542897) (lf 8855473106447699329120) (lf 17248542897) (lf 17248542897)) (node (lf 123160269275294) (lf 7231790286609372577804) (lf 123160269275294) (lf 123160269275294)) (lf 3227913)) (node (node (lf 121506572230805) (lf 8855274910680699322396) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027366537) (lf 1130507970007253012) (lf 14027366537) (lf 14027366537)) (node (lf 128108608413863) (lf 972858889278324756) (lf 128108608413863) (lf 128108608413863)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8633913996089433210934) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206733) (lf 1130525564072607792) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090855) (lf 936845484885409824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 123154631229530) (lf 1695883) (lf 1695883)) (node (lf 65425170161703) (lf 9150593983432754987092) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 999873890375434248) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 7969930297422576746566) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 13690830872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 9150666053121420951658) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490649) (lf 6051225687487578062860) (lf 141302345490649) (lf 141302345490649)) (lf 3162391)) (node (node (lf 6375858207) (lf 1053928081825939484) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1130517865746268182) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274597) (lf 7010456384819777716246) (lf 7047274597) (lf 7047274597)) (lf 3490145))) (node (node (node (lf 73735) (lf 1053936880133685292) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 128655075131446) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130522267014070342) (lf 14295916739) (lf 14295916739)) (node (lf 13577312604388730732592) (lf 1044953867785797664) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 434201) (lf 8412724221582542372950) (lf 434201) (lf 434201)) (node (lf 52232909840411) (lf 8191102041038283653128) (lf 52232909840411) (lf 52232909840411)) (lf 1007723)) (node (node (lf 2214797333) (lf 1026943867054456856) (lf 2214797333) (lf 2214797333)) (node (lf 15369609413) (lf 1130496974085505032) (lf 15369609413) (lf 15369609413)) (node (lf 15772442819) (lf 8191102043237306908684) (lf 15772442819) (lf 15772442819)) (lf 3277089)) (node (node (lf 2885984291) (lf 7527091331768779194412) (lf 2885984291) (lf 2885984291)) (node (lf 51132727140427) (lf 1130531060154433562) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117024664621465828) (lf 8560036930209727168534) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408241))) (node (node (node (lf 1155211) (lf 1116992772206690358) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1071978764957499486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 8560289140584953397286) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1008892084880637976) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1117015860944044122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 8781541966586139164680) (lf 15101305037) (lf 15101305037)) (lf 2105593)) (node (node (lf 85232590957989897477251082) (lf 16643981336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503777987) (lf 137998104789004) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 7674521155976508391444) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 1026919682631049348) (lf 9150548925446248644652) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436465227) (lf 1130507971080994852) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234498250) (lf 8191327228716233981974) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 128652189450264) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 102266661453876) (lf 303113) (lf 303113)) (node (lf 8781650092566125297862) (lf 1130511270018580522) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 8781541976481743814682) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 13691347020) (lf 385041) (lf 385041)) (node (lf 3557072917) (lf 9150639015030982262860) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 7453160220494521352200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 7674755366246876266558) (lf 958549) (lf 958549))) (node (node (lf 954862087049461892) (lf 1053942375476805656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17181425840) (lf 131956428636256) (lf 17181425840) (lf 17181425840)) (node (lf 53332690051153) (lf 7969660049559096819724) (lf 53332690051153) (lf 53332690051153)) (lf 3195149)) (node (node (lf 990878240020267148) (lf 8412634117704157593628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638143185) (lf 1130517865612050452) (lf 15638143185) (lf 15638143185)) (node (lf 135805726941383) (lf 7674584206371291693076) (lf 135805726941383) (lf 135805726941383)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 1026906486276390940) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 112162400469046) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178579089) (lf 1130512370872401982) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796814) (lf 936853181466918944) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394321723526) (lf 737287) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 135802505322663) (lf 8634112170965712289876) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 7231862342004387381256) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 8781623065464292442182) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 1053958868151468056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8338874188302428700867) (lf 16845283360) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564942032) (lf 7453178237092054122508) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326231)) (node (node (lf 12819095703) (lf 8855446047466539712540) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 1130534358420930582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161893) (lf 738672804677025814) (lf 7584161893) (lf 7584161893)) (lf 3424613))) (node (node (node (lf 1122439) (lf 819754097288069172) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 112162668904506) (lf 130304007577765) (lf 130304007577765)) (node (lf 963886882651390098) (lf 1130517869235929162) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507191877809) (lf 7674593222366639472676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 1080992562758418538) (lf 14026940553) (lf 14026940553)) (node (lf 34638710399019) (lf 123159664394326) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 7305676339897124077576) (lf 1810525) (lf 1810525)) (lf 2056379)) (node (node (lf 48930482233353) (lf 1035953265466703896) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377247941) (lf 1130514566271811592) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 8560172032700990390284) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195179)) (node (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 138000118136864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564976683) (lf 8191147084731138834454) (lf 59930564976683) (lf 59930564976683)) (lf 3359091))) (node (node (node (lf 1155085) (lf 918836587893719098) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 136351925076026) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 5682227753418909384712) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 8781623050071129653290) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1080949679992307736) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 1053968763756265562) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 8191327221019652587528) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 837756402579759242) (lf 8264916049926136627228) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8486466157489704943750) (lf 1130500272888872972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808365639) (lf 6125012668180596998164) (lf 61029808365639) (lf 61029808365639)) (lf 3162439)) (node (node (lf 88859811120685952352403462) (lf 1080958476085837868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1130525563267301412) (lf 5302214727) (lf 5302214727)) (node (lf 9224444022773874507946) (lf 738675003700281370) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 100064618266648) (lf 548869) (lf 548869)) (node (lf 319525) (lf 9150611975841031946284) (lf 319525) (lf 319525)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 909811792090497050) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 1053944576446644282) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 963882476483821644) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8560181059691454447664) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 918828887084204056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1432179320012783646) (lf 1117024657037197402) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913153249393488019486) (lf 5682263784414951669772) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3318163)) (node (node (lf 18143888236557) (lf 9150395794262824747036) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638077639) (lf 1130525561656688652) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118798886) (lf 7969687075554907602964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663))) (node (node (node (lf 1597579) (lf 1138712) (lf 1597579) (lf 1597579)) (node (lf 7046832137) (lf 8412724202890844700724) (lf 7046832137) (lf 7046832137)) (node (lf 12396716465226540220432) (lf 1130525563669954602) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906480301) (lf 8781623041275036631066) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 1117009264881107028) (lf 647215) (lf 647215)) (node (lf 134152566636692) (lf 8855401042256591503444) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777753) (lf 693629111553441800) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 8781560013969997512772) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 1080966172666970136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 9150639028225121796196) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 6493929530858903093260) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 4228128799) (lf 112160655638556) (lf 4228128799) (lf 4228128799)) (node (lf 972891882010476680) (lf 1130493676490096662) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8781695141208057757862) (lf 8560181044298291658772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 810742499986800684) (lf 10000375941) (lf 10000375941)) (node (lf 128655344099466) (lf 1080963973643976758) (lf 128655344099466) (lf 128655344099466)) (node (lf 8855446076609906966672) (lf 1130531062570352702) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 1071965570347876384) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 1053965467436007520) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161174) (lf 131955623329876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930389) (lf 6272640657369000624136) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456473) (lf 8191327260602071187536) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143619768329) (lf 1026938369496236056) (lf 18143619768329) (lf 18143619768329)) (node (lf 13758931139) (lf 138002266234954) (lf 13758931139) (lf 13758931139)) (node (lf 7181475939) (lf 765688905285763084) (lf 7181475939) (lf 7181475939)) (lf 3293467)) (node (node (lf 53328528777233) (lf 126454307012636) (lf 53328528777233) (lf 53328528777233)) (node (lf 927853687049044106) (lf 1130500273828397082) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803303) (lf 999881586956828694) (lf 136905372803303) (lf 136905372803303)) (lf 3424615))) (node (node (node (lf 9739988966106397196292) (lf 1026919680147488820) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 1035930175722438714) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1130525566220091472) (lf 119311307530389) (lf 119311307530389)) (node (lf 8892402629997261095088) (lf 8560081975002093977638) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 128657222615126) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 8560081958509419560968) (lf 6510321749) (lf 6510321749)) (lf 2056413)) (node (node (lf 32437539397651) (lf 1080990361923141656) (lf 32437539397651) (lf 32437539397651)) (node (lf 12027664488512300269574) (lf 1130534357481406472) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307766132901) (lf 8191264172823892541452) (lf 130307766132901) (lf 130307766132901)) (lf 3522861)) (node (node (lf 99517413499013) (lf 8855355984270085161004) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132676) (lf 138002668584992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133265261609002) (lf 7674728322658879438870) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 116557561364504) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 8855491092258906521644) (lf 7046832167) (lf 7046832167)) (node (lf 16040730831) (lf 1130517866820010022) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 1044919782924877850) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 954875280517398604) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 9150593979034708475980) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 666607513789169672) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 7969930285327948841008) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 1080958476085461016) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325087) (lf 9150612004428334268512) (lf 12819325087) (lf 12819325087)) (node (lf 123160269340878) (lf 6272559594774731063308) (lf 123160269340878) (lf 123160269340878)) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 100066027552796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15637995657) (lf 137998641659924) (lf 15637995657) (lf 15637995657)) (node (lf 135805726957799) (lf 891794094777696276) (lf 135805726957799) (lf 135805726957799)) (lf 3342667))) (node (node (node (lf 872488965) (lf 837755301926486044) (lf 872488965) (lf 872488965)) (node (lf 58827026571307) (lf 128654940913716) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448525) (lf 1130512369932877872) (lf 14027448525) (lf 14027448525)) (node (lf 110620845065368920025317422) (lf 936842186350477344) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 1117010364392734806) (lf 1302673) (lf 1302673)) (node (lf 3691307031) (lf 1117009263874228308) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769431) (lf 747672307484590088) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 7969903275824812474438) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1008918473160097816) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 128658296356966) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 8191029985643268849676) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293455)) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766004360) (lf 1130507970141470742) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 1026915282100977708) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 125356540198966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 1130534361507938372) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 1044949469739221024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 1080989264223535204) (lf 3288604689) (lf 3288604689)) (node (lf 450613) (lf 1053959967663145046) (lf 450613) (lf 450613)) (node (lf 52233044189211) (lf 7453232278088559411208) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121531563521933528) (lf 8781650096957661364312) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48929945346057) (lf 123151745499160) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311491) (lf 137997836353544) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 936825693675978764) (lf 15369789635) (lf 15369789635)) (lf 3178785)) (node (node (lf 10625756950164884619280) (lf 7822230229749414133804) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1053955576127045770) (lf 1130514567479771162) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175145189) (lf 8560027923010472411158) (lf 16175145189) (lf 16175145189)) (lf 3260783))) (node (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 9150611983537613340730) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1071975466422616152) (lf 121510330671253) (lf 121510330671253)) (node (lf 958563) (lf 8781559997477323096102) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 918820090991050776) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 1035951066443415642) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (lf 1153058959936815324)) (node (node (lf 50031738707987) (lf 15704342552) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821735768159698950) (lf 1130484879725854732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041039229092) (lf 675621310113693716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244351)) (node (node (lf 125356406571173) (lf 954857685043019820) (lf 125356406571173) (lf 125356406571173)) (node (lf 8707854107422429315212) (lf 138004682096672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411962027) (lf 8560199059796312801302) (lf 131407411962027) (lf 131407411962027)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 123154631229464) (lf 1106053) (lf 1106053)) (node (lf 401445) (lf 131952938975276) (lf 401445) (lf 401445)) (node (lf 14966972615) (lf 1130534359494672422) (lf 14966972615) (lf 14966972615)) (node (lf 15906726117) (lf 7969786158045244817434) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046286980976582794) (lf 1035940073810214988) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 9150611993433217990732) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 6124994647185017716744) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 8781650074967428808752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810733704834072708) (lf 1116991671687872536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1556656) (lf 126458870415456) (lf 1556656) (lf 1556656)) (node (lf 1008928926440472734) (lf 7305577262904345001996) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260681)) (node (node (lf 86321998758028) (lf 9150422815860589019164) (lf 86321998758028) (lf 86321998758028)) (node (lf 15638143173) (lf 1130511268542185492) (lf 15638143173) (lf 15638143173)) (node (lf 131407143526599) (lf 1044916484389994516) (lf 131407143526599) (lf 131407143526599)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 85770967400476) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 102266795671606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948557) (lf 1130531061630828592) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090831) (lf 972874282441244704) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302663) (lf 125353654517850) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 123159530176596) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 1044909887320227848) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 8560226107782356140102) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191810515078) (lf 963886874261880856) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191888) (lf 6125012663782550487052) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211543)) (node (node (lf 10671579287) (lf 1116978477548650524) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 1130522263792844822) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 7674539171474529533974) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 188423) (lf 1080958477897957420) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130525565549002822) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 1071975465952673824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 991285) (lf 8634085150467459645526) (lf 991285) (lf 991285)) (node (lf 50033349713947) (lf 8560036922513145774088) (lf 50033349713947) (lf 50033349713947)) (lf 1007707)) (node (node (lf 48930482233365) (lf 1053965465221333016) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369674949) (lf 1130500272620437512) (lf 15369674949) (lf 15369674949)) (node (lf 1053968771944571074) (lf 8560036924712169029644) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3227943)) (node (node (lf 2886000675) (lf 8855256905078282829868) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 1130534358689366042) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 8560054944608236683286) (lf 1925227) (lf 1925227)) (lf 3441009))) (node (node (node (lf 1269899) (lf 12214919222) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1130534363252768862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007715) (lf 8781650069469870669862) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 1026906483658555416) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 15033172058) (lf 4094124085) (lf 4094124085)) (node (lf 15101304989) (lf 7674755336560062316552) (lf 15101304989) (lf 15101304989)) (lf 17248952545)) (node (node (lf 85232590957989897410068490) (lf 6641602571436743295004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503843527) (lf 1130493675819008012) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616135) (lf 8191029990041315360788) (lf 61029942616135) (lf 61029942616135)) (lf 3547567)) (node (node (lf 1368103) (lf 1008900880974168108) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 1130512369127571492) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023324234498218) (lf 8560262110191096102934) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 131950724382744) (lf 1138823) (lf 1138823)) (node (lf 860197) (lf 112162266251316) (lf 860197) (lf 860197)) (node (lf 1712209) (lf 1130512369530224682) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 7969903251635556663322) (lf 16175177933) (lf 16175177933))) (node (node (lf 647185) (lf 1008922874092453972) (lf 647185) (lf 647185)) (node (lf 99517816152213) (lf 9150666036628746534988) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 7674521149379438624776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958517) (lf 7969930293024530235454) (lf 958517) (lf 958517))) (node (node (lf 954862087519248516) (lf 12214255640) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2097328) (lf 136354475212896) (lf 2097328) (lf 2097328)) (node (lf 53332690051105) (lf 8191020978444014092300) (lf 53332690051105) (lf 53332690051105)) (lf 3244301)) (node (node (lf 120956816359564) (lf 8486421093999130017820) (lf 120956816359564) (lf 120956816359564)) (node (lf 14564335753) (lf 1130525562193559572) (lf 14564335753) (lf 14564335753)) (node (lf 135805726941351) (lf 8191093040436098662420) (lf 135805726941351) (lf 135805726941351)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 1035913685531148316) (lf 9463472261) (lf 9463472261)) (node (lf 102266125508746) (lf 116560447045686) (lf 102266125508746) (lf 102266125508746)) (node (lf 16175079633) (lf 1130514569895690302) (lf 16175079633) (lf 16175079633)) (node (lf 131957436268774) (lf 909835981346619424) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1187857) (lf 1106010) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 126458065109076) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384981) (lf 7674584199774221926408) (lf 14564384981) (lf 14564384981)) (node (lf 16577650871) (lf 8560226109981379395658) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768341) (lf 1080980466318344216) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 137999850315814) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 7674539165976971395084) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162395)) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385855918090) (lf 137999044313114) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032805) (lf 792716001010778134) (lf 8121032805) (lf 8121032805)) (lf 3457381))) (node (node (node (lf 1237127) (lf 918833289358835764) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 9150539925943575281722) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 1130522267282505802) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 8191102056431446442020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 1117021359777448042) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399003) (lf 9150611998930776129622) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321755) (lf 7453250292487068925960) (lf 6510321755) (lf 6510321755)) (lf 893021)) (node (node (lf 5972959257) (lf 1053967664244621336) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182341) (lf 1130517864806744072) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 7453376395475658784780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244331)) (node (node (lf 6778298403) (lf 7822338316140471222316) (lf 6778298403) (lf 6778298403)) (node (lf 114912724082885) (lf 138000520839200) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076801099) (lf 8560081966206000955414) (lf 61030076801099) (lf 61030076801099)) (lf 3252619))) (node (node (node (lf 42334217707533) (lf 954865384912748602) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124826914795126800) (lf 8412670172889455689804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 630578716770140168) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 8560145030894435418160) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 1116978477548142616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 15435874394) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 8781623031379431981064) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 837755303000948874) (lf 8412490002516081475612) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14564253893) (lf 1130507969470382092) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 6272586620770541846548) (lf 56631493189671) (lf 56631493189671)) (lf 3211591)) (node (node (lf 12215181446) (lf 1116987273641672748) (lf 12215181446) (lf 12215181446)) (node (lf 6375989323) (lf 1130531060825522212) (lf 6375989323) (lf 6375989323)) (node (lf 1941613) (lf 747682203089240090) (lf 1941613) (lf 1941613)) (lf 85770966892568))))))
set_option maxRecDepth 524288 in
private def p30606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca27c0c401080a31427bfc7870e1302a438487309efb1cac0544f7b81520da43958f798fbe1e027bbc75b0f5a1e127bac32706d13ca603a86db1e513dce193848706dd3dc62c183689edf125428c4f6d8bc60c9c26a83c0941b01dc5064f6b9e06315a7b4c73902493d9e07180e914122f127b2c0e90ed13d8e00181249ec301040344f5f80f6102405e4f5d9eb202a23b4c76901513d6e3ef87389eb31ce47abc7df0e551da63968efd02491c1e054864d0e5e09fe13f87070ed13d567aa8bd303662e8a7aac1ab035e2ee27a9c5e317653cee037807117893cde3f68734989f015c79b4a0b94161c4a3a2c7d10e891c060ea807107ca0f846278c65007a0c9400a422d845a3d340308c010e023cec10e8b67007e01a27a6c22d1e993cae0d58124845b1c04116825b1e65285e02e80688e0308b4372870100f202cc7aa82628e032e241168f4b17de030c03686e70dca3d3c61582631eaa02dc0e081bd037231dc5de8bd70336061c3808147027e3d4a380c0e900ae278c50b86db1e5602a41378c1703fe0aa409287370e021d040b8823313913d561168f4b17de2e241248f551eae060c0c38f3d17ad3d5e0618a1700da07243a887010e3a020c016802f1e0e2d9a7aac15502b63d4e5d08b67009a3c1a7a8c7ef0e813d3e36e86db048d3d3660b820718013d2e37286dd0db6098479fc079048d3cee11682811e671b8c18f47058fda1df237ec3f700b606bc05487270e561bf438287930f02109428083669e431d04573c7ef0e510a86252848715cd08b61508f2f185601c45f78a171e4202bc05981c1037a06e463b8bbd17ae278c0a489ff01d208b406180c901a22e245b38c6b007e02541e883e107ca319462784d5064a05cc1dd87450fa21e32116c05700e21b7436d8f2b015208b41178a769e5703a402b8f329e432fbc3718f2b1e423cfc18f4f2b97de3ce40aa815b17422d9c02080690e171b8c3854f219e763c8415d8c170dc63cac18f80db04222d9a795cf2f18560a847a48f3b1e420aec60b826f00b22fbc50b8f3900e23cac7a34f498dce1b7436d807500ee066c4208231105d3d1e05e83f31e8b07247a1c0a91e83282c3a74f2b97de3ce406180c901a22e245b38c6b00ea00fc7954f219e760aa45f78a170dc62ef402b8149063e3c8409287350dfa1d3c79f81c9017e030c06480d117122d9c6358075007e0a2421b80949e7f060c79e8bd713fe061c06b8b889e7b1b740bec07702f927fe4ff818700ea2e2279dc6dd06253ce6347868300be018416487e49e6f03a40548f338e4e1ca439586fd0e021c143a787410e72072c0b98501024d28260dc8f248e671cec3e8875887231cd43f687128217072408587510fde1cca150c39114121a3c33f8f3305420a8c79ac04d03e13cce0f789d303ca3002798c7fd0fb93cbe36e86db1e5b01e41214f2b817a10bc04a4f2987c20f2a790c0e301d23cb261cc7070eb51f2e3fa87ca941b1b745064a1783421b740d181a517ae2ef4509c077141b03d40c04a0b8fda1c9a4ffc183030a061c5d08b8913f3011c04849e38db6100c1ff885798b63c0c63247e58dba02dc18947e18dba1f6605783128e2301840ff439187221b8c341867f0d9617441c845b780c208021c8c3910b6e2862386c70d0fb116de2db8c388e17036c18f45b78db6284c2d784a70746173c2e28b67142e283430086ab0a921b143f087e50e221c2c3e287d70b0e0834329439198721b94371868b0cfe15b44ff85b710ae0e4433145b798f219fc372868b0ada1a0c2db89e306fe168a42bc6db10ae283c4fe835506963c844f349e38db6214c50589f906aa0d2c79089e293ff1a2c33f86e50ada21644ff86db14220d541a58f28987330e47954f2d9e4a2f5a795cf2b0ba22862795c6e50dc61b6c34586830cfe15b43648355069628444ff88591e5327a4790c3cd076a319261ccc711e42305c3618c790b9e082c1088c3916ce036c1444f2785b2244a792c6dd1e4701dc0c04f2198e21b0c63c80610b8a080278fc6a506a613e423846cd89921b32387c70f0fd53c7627581c50a55022e04583f0831f05ac0c74f1b8d4e0a3c151452d8dc214b478d87f29e2f1ae478b4f1b8fea1ec278cc6b709863c5e37a8f158d421b323a6c74d0f431f9c3d045c78d42171c35a86ca8f4f1e743fe87a69e2713dc0cd4f11850e02f2787c0290aad3c3627e808b03351ece36285290fca1f9c3d94f0b8d4615b437684709e130bcc120c0790481124624a849101fd3c1e02e8f0581b601a2251c33309453c0e03d841106660f3a780c6a705410bce36e82f28edb1fb43b64eff8f063bf63e8873a9df70a441504ef9816a02e40154ef78d36158c77ac6e10f7a1f9c3fb4ef380f61b6c5b18413079d3bc635b850e9ddf106c05e46d18dea1b42367c6b50d9d10a61fa84289ddb03b408c4eeb89ea0fc2774c4cb0da13b9e35086d09dcb1b6c36e8a769dc71df4770c7ed0f25128e03d8411078d127625186870939144e5ae84d516c50f7e03d832d07bd143e28980bb0a1d3b7e206851487bf0f7c20483c69dbb07ac01544d989b21b843d38edb8ffa1fc22f4c6d70c0a0ed42f44ed98fc61eee3fa87ba9daf13d43774ed58862110405e4ad99daa2acc2558ad89dab12bc25a8aa688ab115422b802a9da7137c36b850108a21362362c6990d89) (q (ReplayFast.packedGroup 6 0x1b6c80250418d161a0c36d8bbd0b5a178c7818bb2a07f02cc36d86dd03ae091c5d5503585ce0c1a809c6db08021014809503186063f72807d00f01513ece2f18c1a8433084410c4fa583822f825c8c14d1e091dbe0eb82e70c5b092411a421997b6068402a80c9028e08640e0821118263ea4799862d182e1dbc523cc03048a08745f8476f9f6609cc05487270e561fb43ef874f0e723e92316c0bb0db6190432c8229182908660a380c9205a068402a9035043208343168bc9185a03a47828b8d0e6a060c0c387ed16fe1c4c0338f8f00662fd2316c1a1206a08641068147019202cc02a86e30db61b7413a8209042a18b41218a4701d23c145c687390306061c3ef876f063a0c141738b7b1f1e2fca523d02d0db602cc36e82431e760684057805505422f1c5ea8bc50512075c330865917a22f5c1fd85e301523e5c3958fbb03f918b610c903504120834090868f0d060b3481680bb0d161b6c31682a1178e2f041228bc5050619045eb8fdb0bc63c0c7cb85ad14a518b60d08147019209d410480bb00aa1b8c36d806f01d23c145c6873b0e721f443ef872d0ede0c7414180a9060a1904173816b206229143168a46843340d4090902d0386051c0d080551786301c0748f05207e2e3439c8b79030606143ef8b910ede3f4410c8c0304e20b9c1825035855e40d210cc25504ae301410c8bf0a07f40b45e1806f028e03240d080b300aa1b6c36e8187039240f43aa82e70fa2300c3908243049200bc041503d81d201bc81d817087cb0f94049503b8e861d043ef87ef0e721d440939039839640de23d851b0a1d40d61568c06a06700bc0c38082a06330ac1228c00a05f01540334a618a4a121c530502d83723f92815c0bb0db60ff42008c5718ee40a62d08644a04f1d440e4502580aa00d40334fa98db63ea2811c2791855408605d80b300aa1b6c5fc8f03079e2fdc190848706cd407e1568c1aa03b168480c8bf704423162100c5750401406e292842aa03302ec36d85930c89405e20389e2a02b2fb432c8beea0272f947818be2a02302a4184900f8e5a40363e8877097b32f741228bd89e8302a47a081ce9fbf1b747ef500b9eb61d0a573c01501522b9c37f47618f5a1d82804c78106cd401e02f81bf091a04da3bdc7df0ef51e1e3ba878684ab01d436d86dd04aa090a802c6590c81400e7c480a8a0031ca40544f2185ce02a479081709dc302a42158ee10e4d3fee03c8f4e848b1b6c36e807904a609125f4c05517b62de406481c9005e3fec3aa4bb797d22eda7ffc2e702e13fae02a80c11fd53fee03387d10e2d3fae04180671f6a1c7a782c0e90249136e173823488a3137c228850109b52e3e0388234971b015406481a50392049448acf5b0ea5054e79280ef141a054a150c199141a3fac3478683058e28241508153971e2e2c0a98ba485431a3c3418199141a3fac1638f390592080433f8a0905461b8c36d891505ae25b42e586ca83333ccc0cc8b8d054201740208f0485433fac15486830db61a345a68fe506223ce45df82110452056c5e18bd5057608045d18f9f0aea16542c98bcd17ae10147fd82a117a53fee02a8ffb08f604ac7fec73b0fa21e0c1b64ffb8192015428785190a36104c0e78bcf0ea60c9c7fcc7df1fef1e041b44a2f88f6143c5e947258f361dd439247238ec21eb439141998dc60c7c3738101145e066414e8bc10db63e3c7facfcf13913e3e03a80d704b63e3a517c1010d1e19fc15186db145d1c26384879a9fe71b843f187f50fe5282e0548a0b00cd2fa65f48ba502ba2d2a5f4c14f02962d3a5dbcbb717d2051c5b04ad78dc61b9c29d86830d1a127c36d8ba917b6304c608847f0a462b5a7f8c0af016e3d827f7c32706cd3fb632e86408e1f1c3c3d24feb9fd63e723d4c7f50f513fae36d82d112dd3fa639780a89fcf2f245068bae8f3f1fd43cf4fe58dc60c6a7f1c3cf187d3f8661f840118913f7e0dc83129fbb1b8c18c4a0d836e28320c9c0770dba00bc0188b7f172a03bc0c9817e971f051c0a08b8e9fb72f142f18bce8a27144c5a64fd988420ed462e4fd784f63cca7eac0e91f4d3f4e20780bc9f53100c1ff8fa89f0b03547c24a0981de28227e8c0af016627e27e7cfcf1fa22dbc0c28b729fa306340c38b8c9f9f2e3c5df818b16e93f3602e86e30dca1b6c03480b101ba19143208fcb8b9219b27e4cbe5034a2eca7cfcf9f1746068c5d24fc783422f740d181a5178a28345d54fc581522b9c3ae4fc381aa01a27e0c6db18423c0c60f4fbf8db60f2c1f083d1005e02127dec1d70b0607f27ddc7df0ead3ee65d58b9316aa3ede0a081249f6b1f7c38a4fb38dba1b6c03580711f63091c6014fa59f4a015c36d812708f6073c28d850f1826121c2808c0b160a3c0c7d7c5e318193eb60a381c89f571b6c20084051f5330347818c0a9f4f015c0548f5902593e9607180e914122f0a7d1c0bb06250f8636d807b1e060f2c5c083e118a53e8606780cb169d3e7e0d281ab177d3e7636d8a549f3730342c18c509f331fbc38e4f978db62f0c5e785831e062f3276dc67b0dc23b6c3ee4f9598a63dbc6334f938abe3cc633d8f310f713e463158b049f1f01240484f8d8fde1d727abcf570ead3dbe20b8f6e9f17068c0c380a9010a3e2639387ed0e353e1e02580949f0b01d401f80909f071b7453a4f298812) (ReplayFast.packedGroup 6 0x1547b8902301521cb43e887710e561f7c3c080b720d941be02a80a90e5a1f443b8872b0fbe1e04191906d86d241ae2ba820320d30aa418250678d1a13fc3418363094a1b745358a6309aa121c5d950659ff640b4831c2a120c33f6c5eb505f8bc60f021f2c0af01660f9282dcffb0342416a82ecffb17ba40b45e281a10dce2dec0cd818720b2309c82dc1bf1f5a2eaa82cc4d51371408e1389022a0af414c7b8902d04323fec79d81a1017602dc05980550db60f3c82c8c2b04f2415a82cd053205a08647fd8f3b034202dc02a827120af02a482ac72b0fbe1e04190805504020da2829cf7106c63fec81681a100aa101420183f70e122f5c615822d18ee31ac7948c49037e2e241738bef177a061c81ec14720793dc61b18f33043202ec05980650db6190480c865d1ee20ff41fb8c5d20a30f3c19683a89ee33ccc05d86db0c82197432386450aea086480c902d1ff63cec0d080b300aa3dc41148c2918d209c4054904d0e56109c3ef83d10f020f2c1b4832718c5413e1388bdca09b1b6c3cb879b0fbe1dd43c0873106d202a4190832704e23ff61e78c209dc314947704f71843240648168f7104522f527b8cf3301761b6c32086450aea086480c862904f606841148c47037a07047b88bbb1ffa31ca825c14d024d41267d28bea9ffb03a47fe50459f6a1e5a7fec055028e121c7fe8126a083178c53b503385fe3b6a814c6db2051405613882e70022004c0bb83b90475401613890349ff3121c2018f7f06d93f8e7818c609f53121c7d342379ff6306c8168f3b017602cc02a86db0066075400a82370642178c7f14f81828e03a47b4c7df1ed130b60a38b8c975b051c78247099f02316c1fe8c64870b31140df8bae84431c9c05442198dc608640de831d0e122f6c064902d178601bc11081a100aa2eb46098fa901521c9c3f6879301761b6c1c286410c8e197480d8c0e8e131c241c28bad041a085461a900518e52ffe06580cd17be19745f34bd9986e1644617470997b202ec36d83850c8218a45d6902d041a082410a8f711f7e2ffc61b80c90cae1c241fc8c328e1340b41c28fbf00de18a405d86db0c823dc411081a100aa1c246164fbf978e40145ea4f71a02a2f7a616c0bb0db60e143208647175a2ffc61b8657203630ca5ffc0bb0db6190432286e70d161a0c37186dd200a19742d48bff0a7a31a478182450a4a318c61484d514cb0b9c5324bd9870a08640de820d17b12fc67818c3c84430e1410c81bd044209d41348bd9985a401410a8c4684430e1410c81bd180e09c41358c03180a40141228c1504422fc21c2c219037a0e144f1c9e304ee09e460349e3982e09d46244385a08a08640de8bad01661b6c36e8385182e2fbc6248c7713c62dde1238c2a93c740b45eb806f034201544f180a90e521fbc3ae8741017602bc05986db05ce075c11a824913fe05c40ba8011000613546328f030796316c1e88f8b17123ca437e8c6a870b411410c81bd175a40b436d8385182631145e98b77184e0b9c5ec8401080a3dae7b58c6097b32ddc61381d7205a2f4c03781a1017602cc02a86db01521ca439587ef0fbe1d743c0823b0bc6318478183cf18ae0c847b84b7781663d3a1c2c219037a1b8c18e8407208a40b40d080bb0166015436d838505422f0c5bb8f3b178a3f6c05485e31e060f3c3958f971ff22f325bbd02d0a4709141048bc0870b3efc1c28bdb04122f621c2c407208a068402a806f01521cac3ef87811f7e410439687d10f561c9c3f6871b205a02cc36d86dd2092412c1c284d51842090c12a824920662e0a1c2c1a10a0a148c2928b77183e30941c28c2296ef40b43738255048a066c4dc818704122dda825c6e7181a300c26a825503362de40c389b8a093101c82281a100aa01bc054872b0fbe1e047df90410e5a1f443d587290fde1e2410c81bd0d161a0c36986dd06c616b48248b3f180e303426a8327078229ac284850515fe15242ec82e505be1214241851f1db5412620381a100aa01bc05487270fda1c6c05986db0dba160c824824304aa0914124820920662dda824cc2109aa2bfa820c0bb0166015436d86dd07620f3c190824718063dc47e04fbf880e41140d0805500de02a439687d10ee21cac3ef87810e4e1fb438d8219037a02ec05986db20823c0c1e583cf07a20c84824832d083e3ca48258c09209a2e040c38fbe981301bc6048b79006a061c042504d80aa3dc2825c0552095412605980bb0db608640de84070342015403780a90e5a1f443b89041079e0c84781872b0fbe1e04824904b97b63dc45f1504984321b6c05980bb037a101c0d0805500de02a439687d10ee241041e583d10e4e1fb43c9903518821494212504183421b6c81a9041187d410e36d86dd20862f82823c5e314d1411610c81bd175a40b436d86dd0192032c06080cd177e2f845f58bef17be2dd45f382551e522f74821cbe505ce178c26a8a68843308641088ba8a083135481fc5e316092eb610c902d0d1e1a0c36e81c1037e0b345d78ba3175208341048bad174e09145d582e7207e07ec51b503f843206fc5d4820d175a08545dd9005205a2e8c0e08baf04122e9c1228bab05ce40fc0378275174a03240d080550dba410c8208a74a0872ef434586830db61b7411d8a730eba16b43f78f030e522ecc20080a89ff30c847fc50058176))) (q (q (ReplayFast.packedGroup 6 0x7047fd823716e22e2e811908096e3070c0e081bf046e05ac0c180eb1e6640b47fd8f3b034202bc05980550db602a439387290e561fb43f787df0e9e1d043ae87890e722e7c3168f0316e22fbc7d28be5202a178c1de823907a20204124809716e92dc60b4816b030606fc799902d1ff63cec0d08185030e2dc40a38c1d08f6143c28d81ce96e32e2c5b88f8f20ad18b60c18be3030a061c5cc8b811f1e3f443168bf6973f40b47fd8f3b03420154054872b0fbe1ce45ee8bab028e407c7824237830603ac799821901761b6c322902917c6061c5c08f8f2039070e0758f33205a08647fd8f3b034201540b38b97046e070c7b8822d04e602a439387ed0e9e2e7c6278bb91f5a2faa627cb9f04323fec0758167205a08dc0e18f71045a09cc7998b971e76068436d84d5200a3c0c5f28c4f17654016075902d1ff63cec0d08be31762313e0a38c4e973f40b410c8ffb1e763ccc0758b97034201540b3823703863dc4116827301521ca43f7875d0db6060c0b59005173e315a802c16b030640b410c8ffb1e763ccc0758b97034201540b3823703863dc4116827301521cac3ef87390f021ca43f7875d0db613548028f0317ca2ecc0c2818717362e0c7c78fd104924082802c4d502d205ac0d080bb0dce1b8c36e8be31762314460e818707c2140420f853d14d93dc610c80eb01764064814822918b108de10c8f3301d62e5c7fd82369edb01548374b9781761b6c5cb901718ae40ac7f14b978db61904814865d18ae0fe4629423782ce06f411b8271205a3cec0d0805501521cb43e88771172d2e7e5f58f03030a061c6308b9f170e178c7e8824904712e5e802823690af1b6c42b42378db630f46228f0309aa30fa0b3cfc109aa309a075d02d1ff63cec0d080551ee2414c0758bd7178a2e5c13980a881d7059c36e8a6b02ce3db407581a100aa08dc81c81c11f4a40f45d750399eda414c7b8902d1ff63cec0d08055038608b481c80a904e6412c0748baaa07308dc81c80e920fd08de7b690531ee205a411b81c1209641da0b3c1671eda03ac8298f71205a3fec79d81a100aa421484380a921060d8c341868d094a070c83e822ca10f3db48168ffb1e76068402a87270e521fb43f787130e8205cc00180e9174a056c033508582ce3db407590531ee240b47fd8f3b034201540b790390152412c841c1c12103306c1398c48a0973fec81681a1017602cc02a86db038608b41398bdd1756309c24384d5183a308439d83cf0fa20c843c18366a07303ac0d087270e561fb43ef874f0e72412c27f81c1070b3e941c2814720723072825c72b0fbe1ce439387ed0e9e3db407581a120963eb483fcf6d20a6086405d80b701661b6c5dc84d503be2eca7b6c0eb20a63dc48168ffb1e76068402a8121037a0e1460d8c4904e602a439487ef0f1241fc7b68c3ea0ff40b410c8ffb1e76414c0d0805501d63dc46248c1b04e602a405d80b701661b6c0ef416782d6059c11b81c11ee208dc11681bd06c63fec341868d094a41dc83ec27320f72eac6139079890e2b4a83bc237037a3ccc0c180eb20a640b47fd8f3b03420154054872b0fbe1ce48258187174e30742439073970e3e3c10e8bfc974f2dc47c7821d174d412e0d0805520922e94243904a846f060c07590531ee23ccc8168ffb1e76068402a8c1b18922f841398185030e02a45ca8b7f0e523e3c7e887ef17ea092437f875d046d03ae8298f71205a3fec79d81a100aa408c05480eb172d41c636e8a6b05ce2eac61384870a1140868168ffb1e7608d411c81d518022ff42f19020a0df02a439687d10ee20c1a82ac2c703fd2e5e8298f71043202ec05b80b30db641940efd055079d03ae075902d1ff63cec82981a100aa3dc481180a90e5a1f443d587270fda1d3c0ef906f18462f745cb905b184e1494282506f83be40b47fd8f3b20a6068402a8f71204602a439487ef0e820b9c8388170972f077c075902d1ff63cec82981a100aa3dc481180a90e4e1fb43c9874f017602cc36d8c2317ba416c61384d50a4a308421283d10795077e81682191ff63cec82981a100aa3dc481180a90e521fbc3ae8741015e02dc059818303be41cc7e7907505ce41bc0bb800f01ce08d45cb82490096024283acbdd030a2e4a839c1df205a3fec79d9053034201547b8902301521ca43f7874120e60b9c0bb9071802241c2839c18301d640b47fd8f3b20a6068402a8f71204602a439387ed0f261c4c79980af0166308c5ee818716f63e3c023809317e60f440198425038a019a834c3d1084941760a08126a0af2eac5b88ba71fa218b60ea862c983b01540a3812683bf3dc4829902d1ff63cec0d08055204602a439687d10ee205ac0ef451f8a4a29b20efc2191ff6408c0d080b720d103ae8168ffb1e76414c0d080551ee2408c054872d0fa21eac39487ef0f121d0439387ed0e9e1b4c36e905720ca41cc6158b4118420c9c5ee905d03be416c61384d50782141453581730a12177c2ec851f05ca0b7c07583e5890a3b6a0efc3270e521fbc3c486ff0e4e1fb43bc90531e6640b47fd8f3b015e02cc02a8183030a3e3c5c98bf3008e00cc1f28093183a0f441dd834502d2077c00a50739ee2415c83282e7205a08647fd8f3b20a6068402a902301521cb43e88771016e3fec8119069a0d207fa838d02d04323fec79d90530342) (ReplayFast.packedGroup 6 0x6bc5cf806f00aa1b6c0e18c5d01d203341fc80a90e4e1ca439587ed0fde1f7c3c987410eba1e043ab8171012e190432286470aea40746289029181a0acc0eb81fc812f31741fc80b5017202c420c8c511f96025c11a462d89aa1b6c5cb862d00f6105401183ce8dfb1b6c37e840f200b190432e903097ff1b6c03d8bff07951bf602f8b9f01d61b9c37186e50db618b4138900500f63c0c20a83cb079e02f4320864507a20074190832d011b0fc404680d70cda164c2e181f10dfa404e605820d185d1bf637e8bfb0412303a802c4d5035e01bc02a86db18ba03341fc80a90e4e1cac3f687df0f261e0480986410c8a191c2ba901d18a240a42c89004a03b0fe40668055085614041b6501380de135462e80cd035e01541fc80a90e561f7c3c087290fde1d743a0805f01d602d4058841918a23f2c11a809702e2038c00883671fff11ec09b4fcb80aa004c0eb83690402303204bc1830dce1b941248fcb0122025c02583e69f971b9c37286dd07da2e0c0408a5c93f3060c05880b5030a061c5cd89f9170518b626a8ffb0c5a3f025cfc16b02de3ffc5cf8bb901d61b748098c4506260aa46168bea973f3f2c20780eb0db619045cf807b07960f3c21e8ffd804602f27e5c6e50db62e7c03d841507961b9c1e7832d07e2008c7e54b9f973e13547ff816f02d603ac36e81c3187e0c4c1548c2d17c92e7e26a86db0dba0b9c5cf801f004602e41238ffc9fff03ac36e8fff2026311418982bb0422304a809c6db0dba0b9c79f8c26a00b318c10a8c0c9fff017c5cf80eb09aa1b6c7b3807b082a02f432082871e653f2e07586e30c8202f43228f7181ae3f2a7b3c0eb0dba30fc18982bb17f12ffe21e80bc97f308446064b9f8db61b741738b9f1e7e059a5cfc2e70c5b100c26a806f00aa1b6c5cf841f081e3fec6108bdd0c5a01ec1e580c9005e0f447c5826b043219025cfc4d501d61b9c37286db0dba2e5c03d841507960f3c1e88321065a0fc403e8b9f0dfa2fce123862c8dfb01bc06686fc973f1b6c36e826b017a091c06b8c18972f1b6c36e8f3f184105a61048bf881d71b6c05d902d01d6032c06080cd02d22f1c5b98bd11e523fb48324b898db619048148c2f0cba314a4ffc68d0d060d8c252907a8e2b2e1c7948c668e032e247948c6a8c5b309c5bd8c2309aa3ca4610421998321974611416981d6033406080c91ff61b6c5ee8b7517ce3ca45f2816917de178c10c8303037a41245d284d5029a254210cc0eb019203045ba80cd17ce3ca410c8ffb17ba05a45f780b70d1e1a0c8218beb037e41520b4c0eb019202ec36d8bff0c8103ae10c902d01761b6c0758169179a3c0c8149064846f40fc61f417585ce05da0b4c16901d640b410c8ffb1e76068405d80550db61b745cb81c1037e1d7c11b862d0e023c0c38a81750e821fbc3948bf3015105d60b9817501d20b9c5d747158176086407581c10ebe40b47fd8f3b034201546278715015118b611b8b97038205a407580bb0db61b745cf862d13fe3c0c5f9cfa51fc127fe62d8be30e120fec0c383e08c5b2e7c11b80bb043203ac5cb81c10ebe06fc0b48f33205a3fec79d81a1015e015436d80a90e4e1ca43f687ef0e261d043ae878913fe18b47818bf301d205dc1738be1187e051c809905e97e72ebc5d9901520bd18b661e82e70c592e7e11b80bb043203ac5cb81c10ebe06fc7fd8c4f173d08de05d8219172e40a411b8700972f05a4075902d04323fec79d81a101763dc45cb875f037a08b41398bdd17563d9c0a38bf302e61d043f7902697e708647fd8b971ee202ec075875f045a09cc5ee8f33174f060c5f94b979ee2086479980eb172e05a48168ffb1e76068402a86db01521ca43f787410f123f940de822d174e05cc00880e917622eac781905f17652e9e36d90051e063ccc7ff902d1ff63cec0d0805501521ca43f787890e4e1fb43898169174e2e945f2814d2032417a5d3c6db1e06060c8168ffb1e76068402a80a90e521fbc3c487270fda1c4c0b48f33030e2e9c0a3901920be2e0c7c7821d17f1406602a9013800e019a802c18301d63ccc5f1818717023e3c10e8bf69fff060c7fd8bdd17e7061c5bd8f8f043a2fca7e8c6dd1f4b0b9c53549ff97de31244ff82e7049205dc007823498031cc4054438585ce075636d86dd2081070e5dc84d5176505a60758219034202ec36d81c3038206fc0b4875f070a2dc43808f0320523f841738f53180207527a9cbbd08022eca600c05520791c060df81c101d640b47fd8f3b034201545f18bb10e0203a40a3903a96e33fec60f9029189d1d7e3af827104e630f48148c488ebf3fec60d8c1f2052408a1c2c169038606fc0e080eb205a08647fd8f3b034202ec02a86db01521ca43f787410eba1c0478190290e2a0e140b8800f01d208ec7a98bbc870b070c0b487150e561f7c39c87270fda1d3c0e084ff034205bc17383848e2b1c9c3f6874f1ff6416c5ee47019762307c61e80e91ffd05a60e181bf16e208dc0b481d5a0262fba0b4cffb01d6313c053816b03063ccc8168f3b017602bc02a8185030e05a41fd840107c22ecc5cd8b83028e3e3c7e88bf9049200cc0ea82350ebe1f7c38a806682d3061c053816902d61b6c36e885713fe2e241fa83b70766092412d8c6b14b608e460087010ebe1f7c3814c4f9f8210046154b718386)) (q (ReplayFast.packedGroup 6 0x59c0e680c917d50cae2c18a72839b02340b38c7718c21004037816301d6015436e81cd188a3fec61382730422304c18982a905762fac0ad8f551eca070a0e6c08d02ce31dc7fd8385184d059e0758b9f0c5a3ccc046901700de06bc0b38b9f065629d4624827300aa02a439587df0e721e0439387ed0f2603ac36e8b2f039a147c620831307be0aa415d864982b63c145da451f81d62cbc36d8f030dce1b8c36e8a770a3e134e03d80550db6133c3158648899f01ec02a86db14f50736075806f035e09cc02a80a90e4e1fb43a784cf09a605ac17482e1039a407c1ef41cd80aa02a439387ed0e9e1b6c781870100aa02a439387ed0f261cac3ef878100f61b6c0e685810afa0f94324c42b084e14041e8836706420f321f2c67f0d061b4c37186db0c56192476d86990d3a2cdc3668ac2839b015405487270fda1d3c39587df0f021cbc3d687d30da60f941b68501039a2cf253ac1af00de0b9c030807b01d629d405f80c9019a02f42048be6968710e405e4a7b9ee20db4190850120d20f3253ad01704e23db2195cb9f01d60cac316c0c9019603345bb83df965e2f9a195c167011a18b462482730d061b6c5cf8f030d1616b403d9017035e01bc02a80a90e4e1cac3f687df0e361d5c5a29013065629ec79483df08120f2c1e783d106423d9c2c18c0917b50cae80b806f035e3124139805501521cbc3d687d30e561f7c3c087270fda1e4c26784d30da61b746028583203a29d4319820d0c020ba41708b43065530161118c04968b023480b806f035e059c3168c4904e60154054872b0fbe1d5c39387ed0f261a0c36d8b9f1e061a2c2d680eb0dce1b8c36e8b2f20722d1453a8a770c5640f428fcbe30a7a147a81ec58320362f6a5a2c06f035e09cc02a80a90e4e1fb43a784cf09a605ac17482e1168a40aa81dc15b039d40e653d8c52968b1c9c3f6874f168a1c0638090358a4a2f8a815cbdb203f056c0e44b458e5e1eb43e9872b0fbe1d5c3c0827301d6015436986dd03ae160c1f281fd168a3ff61548312965f01ec36d8b2e94f709cc07580550dba303c62081d70b060c4c15481fc8e0307345f1462d811a1a0c36d8b9f1e061a2c2d68167035e01bc07586dd05ce09c43808a7514ee18ac53d862d1ffa033480f4ffda02e3db2316c4090c593e1e19680d707e11c067c380c1019a1c027c3cc1704e2405c02a80a90e5a1f443b88f86965f102406f8ffd079d059e36d8b9f1e0603ac34186dd0d1a2cbc8158ffb02ce306c18982a905762eac2528bdd01d2121c616816b14c540ae5be8b9f204f01ec7a7501f981e160c6294c49845a31225bec21118052dde5be8f2918652cbe5cf808d16ee2cbc7fd8167099e134c5f9cffb202e01bc0d78055204602a439687d10ee22fcc183cffb20460c1a5f9cffb202e01bc0d78055204602a439787ad0fa61cb43e887710e561f7c3c08c2b16821b4c17282df07ca15d4030863184060aa418443e58c660f943184b7780f61b6c36e80c1019a2fca597c08d0db62e7c03d86dd16ee091c046901700de06bc18189e300aa02a439787ad0fa61cac3ef87810d061b6c5cf8f030d1616b426784d30da61b740b38b411806160c5978a750c620b9416f83e58c020cae02a8f7106da0cac1f24b7780f61b6c36e8b769f0f0aac1854b9f811a13546328ffb184209cc80b81af00de01545cf80a9186b03245f24b9f811a13547fd8c21035e03ac02a86dd0e561f7c39c8b9f186a30fa5cfc72d0fa21dc45cf4c3586260aa41088c0d05762e440e14b9f98ca09cc0d79034811b03ac36d808d173e01ec781841507960f3c62b83d1064230d46338bff80f6105436d83cf00462ffc3204c3587ee033436d86410c8a191c2ba84271dc63dc25cfcb9f081e023436d86410cba195c61a822718e52e7e0468c67173e3fec6138c4d0db619142ba808d18c203ac36e9021188a0c4c7c3901f1eeb0fd402a8f74a0431b6c322857507ea0334037805504e202a4394872b0fde1f7c3a0875d0f0240547b8901f98ae40a42c88c13042a31ca7b8c05506d12e7e0468c6118ce02d4058841918ae3dc46228f4f184e2e7c626c1a317d52e7e36e80eb06260234630832707ea03345cf806f00aa1b6c7c383690aea18fc3238c4d04ce30d47fbc659045231ca626c3f501521c9c39487ed0fde1e4c3ae8c4c9f0f0aa463083f5019a01bc02a87810f061f7c3e8872b0e7602a41378c1305762fac5d681c29ee3023420c8c57064e02c405a83f5019a2e7c03780550db606b47a78c2704e202a439387290e561fb43f787df0f261d743c083690aea18fc3238c4d884e0f441da83d307ae08e46268b8704923e1a5bec0cb01822df27b3c0551fed318e05487270fda30c63c98426811b135407586db011a103c320865d0cae18b4618822718c518b636d862c811b03ac37386e30dca1b6c7b386410c8a023403d83cb079e008c19680bd1ee20fc2046c6db1ece19143208b9f011a135407586e70dc61b7461f8c5d203e401429e8be50a4a220a80fc6e30dca19b46188593041a3032802cf391e213d9e5cf808d09aa106420a8c511ece419a37ec20d1861023604b808c8c5b01ec1e7802317fd025e20786db2009023607586e70dc61b9436d862d04e2025c03d8f03082a0f2c1e786410c8a0f44011801d06420cb404680bc812f18b413886fd09aa) (ReplayFast.packedGroup 6 0xf8238fcf9b1f050f8636e8a5c870b025c046841b18920fcc05880b9016a01bc075805502da05ac1f083850e3a0954601827717ba056c7a3471d9ff62dea1f0c08d08262e5a1c2c02f064e0f5c042871f0e3a1f7c3f787810f2a2e7a04bc08d01d61a3c34186db0dba0c0c04b80bf0192032c06080cd17be16441738b7500ea0e144fc867f07c22f945f18bdb00c63dbc19482cd174a2fbc15985e3146927e6206841718a50e1604b80c9018203345ba807501962f7c2c882e7017e03ac1c2867f06563ca45f3467f80c202f21c2c08d08260e12195c3630d161a0c36d86dd076616b45f28bef17b6178c195459197ba09545ba43b7970a095461143b38d161a0c36d8fee870b025c06680c1019602342068bff18ba30cc5c28255070a308a04bc08d01d6025c20985152062076603d86db079e0cb401183cb0dca2cbc05e80d71dd5025e0d6808d01d601540ec83f30a32145423d851b012e0ecc6288f6f09162ecc62f80e9029e049c39a87ed0e9e073c5f243b3811a2cf40ec809701d60fcc28a851b0a320b9c0d680650db61b7420083f507660edc52d867f0b221c2431e8f6f0916221e39a87ed17de2edc3a781ce8b232e2413d85908cff1b6c36e8889110e03ac1f983030d1e1a0c81883290e1219fc60b8f6f05660b3451a45918dc61b9436d86410c8a10ec62985910cd90ca634586830db619043228c091ecd025e1b183fd07ee1c2404b8c5c83b32cf413881ad011a01bc075805501521cac3ef873903b20ca41c28c511ede105c5d9851901d211ec2458127029e317a194c1d9167a09c403781ad00aa02a439587df0e721c9c3f68793011a03ac0ed851908f618f437e8f55065207346288f6f17651bf607585150a361b6c8148645085230bc2c9822718b118f607581db0a3211ec02a8c5b0cfe122c0748127029e31c2214c27b0db62e24320864708550ca604680eb03b6145428d851908f62cf4138806f035a0154054872b0fbe1ce439487ef0eba1c9c3f6879305ce13fc36d8f5503ae08ec1da81cd0cfe0ca437e863d0c8e10a421f88719f2a2ed237ec20d042a2f6233fcc5b1ede2ef20e6c1ad00de0732194c1db00aa02a439387ed0f260c0c075868f0d061b7419484d918b6018c7b78c09059a2ef4159887089b31b6c320865d0cb20854634432981d6076c28a82358a3610920edc4170836316a0eccb3d04e201bc0d6805501521cac3ef87810e521fbc173808d09fe03ac36986fd070a2d1c0ec851908f60d9c3ae874100de0044009832902e208ec11a84e505fe176c26c41d9967a09c403781ad00aa02a439487ef0eba1bf41c281d900c21cac3ef878105ce3f2c11a824900c201bc0d6805501521cb43e887710e561f7c3c087290fde1d0433f806f002205c44fc8be483b31bf459e827100de06b402a80a90e521fbc3c4875d0e822fe4314868306c61a2c2d682e704e206b403786d30db61b7426b84d1202a178c1de823b14e608e4309800f03ae076c0ec858102e22cfc81946fd811a1b8c37286db20261bf460c8c650836190404b86450b2619b237ed013189e1bf2809cb3d04e201bc0d6805501521c9c3f68793011a03ac36d90131832319420d8641012e14543238c5d0a3610aa60cc061167a09c403781ad00aa02a439587df0f021ca43f7875d0e82023480a8c19203f08047ba501386c6023434586830db6313c632841b1fdf19043228f678cb216a2627cb3d04e201bc0d6805501521cac3ef87810e521fbc3ae87410e4e1fb43c982e7011a405460c80eb00aa2e7c1b383b508f608ec28c81d70836305a60cc0eb00aa30645ffc40d083631aa5cfc05506ce40dc2124b3d835a023403786db0dba2cf403d8b9f048e01ec36d841301d614541e583b11f820fdc21a8c22973f01ec36d86dd048e03ac20985150a3601ec36d83cf06420f2c1e883b100aa3f047b6877d0f021fb43ef87930e5610940548c2317fe408a59ec08d167a2e7c7b384051ff6313a7b3cb9f04f206b4046806f01d60154054872b0e5a1f7c3e887810e721dc47b38ffb184218c460f8f6f082e2eac28c80e908f6122c093814f184918c619386311edb03ac02a8c188c633fec0308279081a308c7ba85750c613d9e5cf808d1ff62dda7aac0eb00aa302c7b7841717521464074847b0916049c0a78c108dfb1bf46064c198a3211ec1b34c098dce1b8c20b85190a2a02f424580df0a812dde13c806f035a0154054872b0fbe1e040758c211806301460f8f6f082e2ddc5d54c0581d60154193858306de3dd423d8c23081a14625cfc08d167a2d125bbc51901d20acc23d8fa6968b3fec6154b3d835a01bc07580550db6106c28a851b16ee3fec8148641183e2d143238b3d0efa1e043f687df0f261cac21580a904d608625bbc0eb14f63fec601820d18312d165a28ffb183d2d161fe8b96967b03ac20d851908f601547f78b9694f7106c53ac5190a2a1c06373868b0d061b8c36d86410c8a197432c85a90a3f122c2a041cd81d2059e1598fa6811b1b6c0468167039a3c0c62b851f0e021b346228c4d0e5f31dc139840500de03ac02a86dd01521cac3ef87390422304c18982a905761c565f58bad17711b36380806f035a0b9c36647018182033438a46cd8db63c0c63b8c57080a09cc02a80a90e5a1f443b883068cff41ac7b8451f82ce07348138c26839b)))) (q (q (q (ReplayFast.packedGroup 6 0x1e040b787290fde1e243a087270fda1e4c38981ad0d061a2c2d6807d0db628d41b2807b07960f3c1e88321084e3e447b84365883e1b8c373853d07ee0d8c03e806f06ca3dc47cd85830782304c5ed862b203528d620f86e30dce14f403e86dd18ee2fbc5a2852514c90d9603e806f00aa001c008832706ca019c0b98be5038a2bba0b7c36306ce0db419083270afa3e6c632409786c601f43458683012e311460381af02de3124380c5ad07c3160c57f416f87ee01f403780550db6105461f832702de3dd42ba857b0c7e1964623416f8efe1e043f787df0f121cac1dd80a907ae09bc5bf82551835025e1fb8363083e01bc02a81ad012e278c20e80a90e521fbc3a083e108f61c0405c807d01d605ba380c06f035a0154054872d0fa21eac05a807d1e9e41c21f0c72b0fbe1e0439487ef0e821c9c3f687930e2606b405a83f700fa01bc02a86db06ce0db4190800700220f34033817702e60f441738425168a07142c18bda812f10540d683f7083e01f403780550dce1b8c372853d012e02a41388275172e304c6018bdb04aa14941f68b7907ae2a2204bc41501720fdc03e80eb00aa1a3c34186db0e521cac3f787df0e821e0404683671ee211ec2ba863f0cb2025c1c2c3850af6304c2438ba8870b31cc2438bba82df1a3c3418097812e0b1409e4097835a02d403786db0dba038c076824702ee05cc1739074811b06b403e806f00220c9c0bb82e7172d01f6075808d012e01f405f80c9018203345f08b7500ea2f9c20683e080fb3ccc380838500fa0234075816f0a2a14640b180650dce1b7451a831305762cfc29980df176e19fc03a8809033605ac4004b3f8dce1b8c28f8c52946b09ec0b7807d0e020e145c480eb011a14540ec80971fc228d2380c7011e6529760748c1c8e031c0403e808d01d605bc28a851902c61b9c34786830dba296c29980df06263ce416480bd092a01d45f18c551702066c0ae818710011c06380862900fa025c36d8c3d14ba3c0c7f04701811a03ac0b785150a32025c62487011e652cf62a0848b183e2ec41398fd4946b1d7c51a4a7581d61a0c36e868d205230f418982bb14e713042504a5d93c628d252dc5150a321b9c34786830dc61b741898541091a0b2251ac07d011a03ac0b7851908f6025c0378055132730f47b7848b175e310c07481ab029e1cd60548f59024d1c7e0758a748b0302a4393872b0fda1f7c389878100ce001c1b343e5886a0f2a195c321064e15f462e407d9e660d8c04680eb02de145428c809700de015434186dd0d1a01f40ec83850656312438484d104e61c740548581187e0f9462e471d82c61b740d18f9f17c2164615d83128b030c9c23d80550e561f7c80444d19ff6145428c86830dba1a346118c1b07cb14cc18982bb09410cae37386e30db6190432e832a870b05bc04680eb0a32145420f86e70dc60cae260854082cb0fdc36d86410c8a191c2ba83e480fb0d8c0b78097011a01bc075805507663124202838509a20f143c087df0e5602a40d1807d07be2f9203ec09706c605bc1d98c49080a01bc075838509a2015404683c50f021f7c39580a902ca05b40d1877d0fda1c6c0b186e70db61b741d8832b0b2201f40178085076a066c4c943c5880a0d8c075851908f601541e28321064e15f47cd836c8afb1b6c26bc07b079d1346139827713c6300c607807901be0f8679c80bc878b10147b64385812e0d8c0b783b31892101404680eb0a2a146c28c847b00de01541f083c5070a160c26882730152068c5ed438580aa05bc04680eb0a3211ec28a851b012e0d8c1d98c4907c20f1420286830d1616b4037836d1f061df40b6816b0fda02a43a7838489a30d8c36d86dd1f36160c03d8fb087cb0db4771842a878b10141b186db0e4e1cac3f687df0f261e04212836706da0f4419083c51f350f8604b836302de0ecc6248405011a03ac28a851b0a3211ec0378055064e0d9c3be87810fda1f7c3a787930e5610941da8ee502da05ac054838584ee40aa0b7c0eb0dba025c046841702de30f418982a9083631241f9806f00aa2f8c0d1815b070a3fec15d8c1f07c22ec21c2c08d082e05bc1088c0a82df03ac36e8097011a10340b78c4106260aa420d8c4907e601bc02a8be70346056c1c28ffb0576308c5da83e184e63d921c2c16f011a10340eac211181d05be04b808d083631241c2827308260fcc037816301d6015436e83e102de30fc18982bb05523e7c5d9814d1ec905be0b78097011a106c62481d5070905be1f0808d0826025c07586dd02d605bc1f28c3f06260aa415d8be5185a2eca1f2c3f300de025c046841b18920e14139805502da02a439587df0f021c9c3f6879305c20ba426b84d1064e3dd41b3857d0b0211ec287851b07ca10aa1f0c08d070a104c1f08bf9011a106c04b81d518910f8604b808d083631241c2827308260fcc03780eb00aa1b740b6816b01521c9c39587ed0fbe1d3c3c087572056075c2c18f7503fa3ff461f43859e66023420983f3016202d404b80eb00aa1b741c28ffb1842306c193831305520aec5ee8fc7175605340748c2d024a060c0c390750e6a1cec5bd80470fda1f4404987930f060f445cf4385812e023420d8c490826105c20683f300de015434586830b5a0e1438f83e10e3a09546018277180a3f1c7bf43e18dce1b9403e83d707da) (ReplayFast.packedGroup 6 0x105404685750c7e19641148c2886cb413c5f041d5988a09c4613408d8e561f7c3c087290fde1d047ba8f71011a30fa04bc0eb0d1e1a0c36e809706260b240ea83f30cba221c1d98f6f06c9221e1169017080a10047ca8b2f0e123dbc630465d87e6107c1fb8a5b167d075604b80eb1e7201f436d81d50cba084460780df165e0f9405e8c0d045a01e445d85e3180519760ea809701d601f437386e3083e296c29e865c83ab221c0ea81a3118210345f341d5910e07541088c0f0816302a0eac887012e075411680eb0422303c5978c0d064e264c1398a46910f27e420f80970d061a3c36e80eb06260b2403e86e70dc608446058bdb1ede221a4fcc9f9034608445ed49f983aa025c116807d04222f6c0ad894f08263034193899304e6300c12a8b79030e2fa24c9c09717b603ac0ad81d5045a02c405a8f3900fa01bc02a80a91e8e1ca40c387ef16f21e2412a905f1805253e5ed841f0dce1b8c443c53d1826149457b41d5881e221c0ea48c1835e3132443c40f0dc61b9c20d853d00fa19761088c1317b614940ad894e878b2f740b7c5252075025e03e86db012e05bc62083c507e60f947f0865d17e10f1604b816f188201f403780eb00aa0f146228be1081a068c1f2851913c6197423d80a9187a1cac7b787df175e1ce452e43c5812e05bc62080df00fa03ac36d81af078a0f94624865d187a018c7818871987e1c0405e471f89e23b6a380c6db00f23ecc45d465d989228d460343e58db63fb21e2c09702de3104603806f00aa1024205840f187e30f44f18c49064e160c7bd416f812e01f4075868f0d061b6c0d6816f07e60f1428c851514f6146c1f283e11e063dbc24582cd1ea619747d582b31491197603288870c790f861f980eb0a2a1b6c38483e118a50f961f980eb0a2a1b6c1b184050e1231ac1f0c07b07c90f161f986db06ca405c63b840508023f8c5d4436587e61b6c1d986411e06197463383ff18b905be0d6809700de03ac02a836507c229ec4f180a90e561f7c3c0873902de0f147aa8365012e0f840d6806f00aa03ac53d89e301521cac3ef87810e7205bc1e287270fda1d3c28a851b0a3211ec27f8065039a21c429987011ede2e945db81ce8e032f8c62a815d039608240c1818717ee3e3c5c0416f81d6146423d805502de18f21f0c07d0d161a0c206841708362ffc4fc8701181d0d9604b807d01d60d941f08c0f01be22fc26cc8c101790f8604b836509b201f436e83e11f4a0d8c03180eb13261c7c7fd8fc09327319c613875d81be1dba38fc06300fa03ac46080bd02c61b9c06f80d7076e2f9c0cd818720b10f8603e80eb0d161a0c2d683e11751136636d86410cba13646074365812e01f436e871f13c61d741b2840b181e29ac1738c23048a08245fd475d835a01bc02a80a90e5a1f443d5807d0d161a0c1b185ad0eba304c6078c170a122bfc23e857718220e7460a475d80fa0f861f0807d0dba3e945a2471f835a025c0378055082a103c20c8c5d181e314c193827501521cac3ef878106d205a636d85750af618fc32c8c68812f025c0b483f307ee0fec1fa871f10ad05a60b48c07012e01f403780eb00aa1d7428c871f08f6278c6248993146b1a2c34183630e011d7603e806f082e106c2098c3d189230fc2c183271eea2d1c3bf851f8fde1e220b4c09701d605a41fb83fb07ea29ec42b4169812e107c07586e70dc605a428c851514f6278c28f875c8edf01e405e475d81d6146423d8a7b00de06b402a80a90e561f7c3c0876f0e521fbc3c4875d0e821c9c3f687930a2a146c36d8c0b18b610941e88a3518a2299603d83ca946b01f40378a6507ae417c5c08255183d1dbe02a816e82d306b404b807d00de015420b841b0826278c05487270e521cac3f687ef0fbe1e4c3c4878102d2302c6068c17064e28d45cf416980de06b402a80a90e521fbc3c4875d0e821a0c20d868b082e16b420980b900fa05a4628876f14ca0eea0b4c06f035a0154054872b0fbe1e0439487ef0e8201f407586dd02d20b9c0bb8a6701c60044074858306ce3ffc5de416980de06b402a80a90e561f7c3c08b4516ee160c1228f7502d1025e04b8b3f151208446034b3f8db60fe41fa8f6a951306b4544807d00de01545cb89e301521cb43e887ab04222cfa5ecc2ab03f92ea634586830db61b7462d85ad15fe29ac58288bf0c560b9c5848b7f183d2e5e03e80eb0db61b741d9864100c62dfc1088fa518052dfe36d86dd00f2090c142c28501792a2604b807d00de015436d80b507e62a246228c3d035e3c0c20c8c3f13c6312405487270e521fb43f7871b0f122d1c0038b7f207e306a5bfc6db0dba09541218b7f04920f5c0434b47a0be0eec60d83d704aa2dfa544c3f3012e01f40378055035a2a244f180a90e5a1f443d58211035a0fcc59fcc130a0a14945ed436580fa1b746058a6b05ce0d92544c1ad07e602d403786db0dba105420c8c51181609d405487270e521fb43f7871b0e821d743c4876f0776001c80a8c1f04aa090c5c08249010d1dbe13a80b1016a01bc1e883d307ae312c5c082550096307c3b7809494cb06b4037901506cb307c104824517ed025e03e868b0d060d8c04b83b30b5a0d9460383e118910d961b180970766278c1fb806f00aa06b41b280a8946b417c1eb8c0304aa2de21b2c05507ee0d8c1d9872b0fbe)) (q (ReplayFast.packedGroup 6 0x9cc7d341d58db619041f28659045231a20bac16f012e03ac36e831305760aa40468ffb00fa01bc02a8175045a080416f8a7b081a104c6118c5d04e6075216fc3630d061a3427f8219894a41e2100c16f012e03ac36e8313057602347fd807d00de01545da8bab165e09cc5d981d581522d1c28f872882eb0d8c03786830db61a3420d840f03be12946118bb514ce03a42438acf04663e9a0b7c08d1ff601f403780eb00aa05bc10c8b8b01521ca43f78789040205d403780551ff602340b782191716075210cc27b00aa1b6c320864507ca08642ba8c41065609c47bd416f811a3fec037805502de077c5c580a905be31042068c4485bf1ca43f78789011a077c04b8ffb00fa01bc4fc86cd081a104c5ff8b4718b9077e20d840f18cd05be0468ffb00fa01bc075805502de2e2c05487290fde1e240ef8201983631046248b2f168e30fa0efc06f00aa0756054807d0dba3e9439687d10f561ca43f78789011a3fec03e806f01d61b4c36d86dd168a308c5a08509165e29ac5828505090a120c61082e505be177c2ec8327077613a476d416f8dba103c6208fa51845023604b80eb146a075420f80971ff601bc07586e70dc61b74046830306260aa415d81df02de080411683c50a32145423d8b3c878b01bc02a8c27078a09cc7ae420181d640a462b851914ea14520efc08d012e03ac36e831305760754341868d06c62a240b781df0e5e1464539851483bf1b6c32081651fed05be0468a89012e03ac36e831305760aa418181d51ff601f436d816f1892299c3209005050622ec118884a811b075404b806100fa01bc07580550db602343af80a90e4e1cac3f687df0f261ce40ef8201085231246228c3d1e0630243808c3e88533fec030807d01d61b6c36e82370a32145431e81d908520b9c53488810bc63024628442988f6015460f849509162eac61280e9029e049a11bc6db0dba315c6138c771e060b9c8238c60840340a437e8c5683bf01bc02a81d5012e02343af80a90e4e1fb43c98ffb00fa1b6c0ef8201046d077e0ea8097205240d4214408d83aa3fec03e806f01d6015404681df171602a439487ef0f1205d460d8c49188a2d1c28a81d9187d05d639587df0f021ca43f787890e82025c7fd807d00de03ac02a86cd0a32145423d81d906ce18c400881748d9b01f40378c77184e1b345a38c6083bf0d8c7fd86db0c8219640b281df1889059607580550a32145423d851b02c9077e20f807d00ca1b6c36e8c2720420b9c38e8c60811b075404b8ffb00c201f403780550db602345c580a90e521fbc3c48201183631245a38c3f00f6077a100c72d0fa21eac7fd807d148d023603e808d04022f821b2c3d71121080627f8992811b075436d86450aea190432c86471ff613fc1b1841f00fa01bc02a80650dce1b8c36d86dd0a7a08041b28bdd01520b9c046871d91024142100c525203622d482641d5812e3fec03780eb00aa1b740ea830306261c7415482bb04022b2c116816f14ba09cc054872b0fbe1ce41e284170e2b2ec45d68be2878b015438a416f80de01541e2827301521c9c39587ed0fbe1d3c39c8b9102dd0f1602a83c517ba2eac7c087529597015420d841918ae2ec45f1814d0a4a3c1452dc915039d08060ea809701d61b7418982bb05520c0c38e8ffb00fa01bc02a8a5b045a080453d8413151209cc05487270e521cac3f687ef0fbe1d3c3c487810e722b2c23d850f0a362d1c5f28bb3028e073a5a3c32720bd2b2e1b38011064e04b45d94a89812e03ac36e831305760aa47fd8bdd1756051c0748ba7171929ee3978c2684030d8c03e806f00aa1a0c34684ff0402129413980a90e4e1fb43a78ad3090e05be0b78ba494b7075404b80eb0dba0c4c15d82a90836296c5f58bb9028e03a45c68183030e41ca52dc1d5012e03ac36e83130576106c181871d1ff601f403780550db6080452d80a914ce08cc5824a678dba29aa52dc41503aa025c07586dd06260aec181871d00aa1cac3ef873914b62f945d9814701d2121c0934a5b8e561f7c3c0809700c2407a32ec28301290806346868306c6129420f86e30dce14f45ee8bab0a4a121c56541d5840207540d6865d082e30f20eac2011ff6075403e86db14b608de60d8c3d18923c0c11b4a5b9ff607545c5806f00aa02a439687d10f56080403e86dd14b63e9452ecc27082e307a52dcffb148f1b74535850505ce14945ee4201812e03ac1008a35835a1c72100cffb03aa2e2c03e806f00aa02a410087290fde1e2451a8c451892104c61f8327168d28d604b8ffb03aa2e2c037805501521cb43e887710e561f7c3c087290fde1d04100806100fa27e41738177002241b24fccffb184e104c318c72d0fa21dc439587df0f023fec5a28631184108060ea80b5012e018403e806f13f228d4100805501521cac3ef87810e4e1fb438980611ee20874190800706462fd40338c3b00a2056401580ed172928d627f83630d061a342529079175d27e60378055015201f436e8fa50e5a1f443d5809700fa142428284830a3a2fca0eacffb00fa1b7420d84190cba075461e8fa5183d19760d681af1889075620d8ffb00de015432e80a903aa01bc02a865d0152106c7fd807d06ca264e20f86e70dc6149429e8af68cbb3fec36d8415011a15d431f86590cba221c1148c46910f01f47e8465d8db6) (ReplayFast.packedGroup 6 0x14045de8167182d081661585831805012e1b186830d1616b481180cd00aa077c038804a83bf300c5d5816f8566294a0b2c0cd07e601f415080550da62cec5eb82791ff63cec5e28fdb0bc2176c209823717a602a4393872b0e5a1fb43ef87d10f261e043b887ab09a60c1c282850905ba0b8c28e848509063b6a025c0a90e4e1cac3f687df0f261e04267403180fa03ac37386dd07ca05a40188bc900ee3cf40c0802101de05bc03e8fe717921b7403b80eb030203bc5ca8141032601541f984150836106461f8c45187a0c9c245403187ca01f407586e70dba012c194804b00620f9403e81df040a1b6c0b28640840b1b6c025864101d60ecc0318f1083bf1b9c372807700ea01ec5b983ed06ca2f3a0b2c06101d63c42025c03107ca01f4341868d083610640b2804b17a2077c50682191769059603e841b046e10641f980b9016a0f940b480eb00aa1b741ef8bcd00e209c4506818101522ec407180ef0e562e643ef81410e7204941dc82b31815012e03e841b0832105401886830d1a012c5e78c61141a08645d9404b82ca3fec03e841b046e0fcc05c80b507ca05a407580550dba012c506818101c603bc04d85751eea02343c182710fa2309c5d58b930e76121c82e409b8d1e1a0c163820480973fec03e841b046e0fcc05880b507ca05a436d8bc504e2026c04683d107a60f5c2ba8bcb16e618fc025865c82cb01f420d8237082a0fcc05a83e502d203ac36e8165181a0cac5e78c6104ea01c41db416580fa106c11b83f3016a1b6c36e8165141a091c1c2827104ea300a1c2c32700e60f940b480550db6023405485750e5618fc3ef86590f020e141b3416580fa106c11b83f307ca05a436d8bc304ea02342ba857b0c7e19645ea403187ca05a403e80eb0dce1b740188bc900ee3cf40c0802101de05bc03e8fe717921b7403b80eb030203bc5ca814103260a8402a83f3082a106c20c8c3f188a134461e403187ca05a403e80eb0dce1b74018816506532f44172c0771e7a060401080ef02df176405e416587ca05a4018807d01d61b9c36e816502de40a45e680771e7a060433f80ef0bb105be36d83e502d200c403e82a10dce1b941d98f0302de01dc03a8bcf07da0ed444e416f8db60f940b4803107663c0c03181650c8205bc138807100fa03ac02a8329046e2cfc05487270fda1e4c5fc864707ca05a403e82a1076a109a0b2c6db07ca05a401886410c8e19142ba816f04e201c403e805507ee059411b80a905ca1c9c39587ed0fbe1e4c3c0901d084e2f4c63083d100ee0f2a0b4c0c9019a2f9a018c07d083608dc20c841507e602e405a816f04e201c41f280eb00aa1b74054872b0fbe1ce401883b902d22f440ef8a0d03022ed407180ef090e41745ce43b980fa03ac02a86dd179a28340c08bb101c603bc5cc8141024a0aa40ff416980fa03ac02a86dd05ca2f3c6308a0d03022ecc07180ef090e41745cd403182de01c4138807d083608dc1f9805501521ca43f786ff0832105405a83e500620f14607816918b900c6038807d054203ac02a86dd179a302c628818103ae0ee407180ef002a00c45cc43c580fa106c11b841507e602d407586dd05ca2f3c6308c0d076f28340c08bb301c60acc7d4416f87ca01f407586e70dba0edc1e28ffb18462f140b780771e7a060407784d90cfe176606b819e89b301f45e28a0d17561b7403b80eb030203bc5c9814100620a8402a8415083610641958c2707be13461dc848b890e019c1b384298e0a1c4a1f2c40f07c90f8603e86db0dba2f2460d8077048d0f1607586db078a0ecc320806316fe2df21e2c3b700fa02d420a841b08320f141ef832b046e09d40b443b7818203341db416980e60fcc03e805501521cac3ef878105ca2f440ef8169141a3dcc5da43df8db61b741238c1e878b1b6c36e8fb086571b6c36e824718410b9603e82a1076a026a11bc1b1036a2ee45068bd2813701cc02a86db011a02a42ba87270c7e1fb43238c30811b01540398f7f1ee901f67998237011a033406080c9013e026c05f807d00de03ac02a86dd07be0c4c5f38be516ea0aa403a82551e7202f45ee840b081e2f8c1168b470f161f7c39c821117b60aec5c88ba4846f023411b80c917c10b7e2c18afc846f221c04680c91ff62f720eccf510efd025e7d78c16811b3ccc03e80eb04f6025c0308ffb011a0fcc0b7820116e22e2480b82371892100416f81d8846f405c03e80eb0dba08dc17383e111023022100c16f07e60d8c1fe840303b22cbc1f2870883b3319c62e81d90a2905be1f983f707f60fd459f88570a2a40a40ec8c50811b025c0758a35011a025c7fd806104f601f4037816301d6015437386db0dba05bc100831305520aec1958b89045a0f1413980a90e561f7c39c82e501be2cbc05e80751176066c2f1883917ca061c5c143c581d6308c5ee8bab01be051c07480bd171a01d40c38b7a865701bc02a81d502ea09cc054872b0fbe1ce4172840b0e290b9602a864917cd08060b7808d012e3fec030827b00fa03ac1008b8906563f44172432b9882312406f8b2f10e10b9661182df81be1362100c1d51fa231042058c3c82eb05d4635840b18b50756611840b183d05d6207841918a505be04680971ff601f403780eb0dba0d8c0b7830306260aa415d817503aa08b410080e905be29ec28c84d108f6))) (q (q (ReplayFast.packedGroup 6 0x18ac52b416981be102c05e41678db6290c52883b51471059606f8153881a02f2075c487150d032e801808681371494578407da0c20662025c031169e03445af40318dba03ac018804b02ca0c4c15482bb00fa3ccc7cf809b082605ba03ec6e3063e032c018816501d61b7418982bb05523fec0b7807d0136106c11640cb8062059407586dd06260aec7cf804a80fb012c03e82a11f8e178c7e4409b8dba01dc075818101c63cf40c18a0d0096026c61681b317d5026e5d281a91771019e20d83b280973ccc018804b0136059407586dd06260aec1548ffb00f6019c79e8181019605bc0c180e3082a059c139822c80cf03ac02580310136059459786dd06260aec1548ffb00c21b6c781807b00fa0a8402a8bcd1e762f145d18201029a019c054827304662f5c0ed8f110c81019e02a87270e561fb43ef87130e723d8c033409b81d618b2025c03100fa0a8407586dd02ca3fec18982a90576026c0b48c3502ea01dc79e81810096060c07183e502ce178c116409b8062059407586dd06260aec7fd81d51e661b7404d807701d606040718f3d030600c45048313055201f415086e70dc605bc0a98167033e09cc119822f045a248c48283e50836023c141853d1242249c7ec892481371b7401880eb00fa0a8436d809b178a099c119822f178e0f940ed8641200a0a0c42441db97a22efc5d186e70d061b8c36e868d083610645e984a50a7a29845e641d582ca1b8c0ea831f01971b7403b80eb0302038c79e818300620c4c15d82a91ff6018402a816f02a6059c05883f300e23d1c05480cb17490756018816501d61b7418982bb1ff601f45e7809b1e762e8c0a681d504462f1a0eac0eb00621b7418982a900fa01541f28bbf17a20fd405487270e561fb43ef874f0e72073c095851b0a4a28ba0c9ca0d05923f7a0bac0c900fa2efa0b2c03100fa03ac34786830dba0c4c1648a0d04222f0a0a0c0550152032e02a81fe818319342134097887e1502018c0311fb9012e06480cb17bd00c603e82a101d6015436d86dd0062012c5e48fe7189201dc0c08193005203bc5ca8141012e01c413985e3187e0f3c1f98409082605a462281b31415025e1f0804b806203ac37386e50db6012c04b8ffb02de059404d841f00f60f2c1e78f870cfd025e025807d01d61b6c36e80c1012e01ec78183cf179a00a40c040978062012c075816f012d030601889e3009601f407580550db61b74060851908f605d41d8807b07960f3c1e8802906420cb47928bcb17ae2f0c7cb8035080a0dbc3be877f0f0a1fb43f787ad0ef21bfc3ad83450686091c03e82a10c06151c59d80550da63cec5e281d71f7a005410a8209056a0ac42278f9282eb012c07580c10a3214541b180310d061a3404b8a0d14e5030634180310d160d8c2d689e3009601f407580550db608dc0ba83b100f60f3c01483211e4a2f5c7cb840506d223643c087df0e5602a406081691e522dca0bac031009603ac0ba816f0d061a2c1b185ad00fa03ac5e88bd71786026c06f858300f2235c05e4175806201f411b89e3009603ac0b780cd06c61c2403e8bd717862f3c2c1808c82df1b9c36e82e4813701f4831404b8096026c05c80311ff60594506868f0d0641520b3cbab185a2f720b2c07d054203ac5e88bd7165e3f6a04dc07d0096059c11b80b500620a8407586db0dba278c04d817502de28340c080e301de091c0ea85e302ca3c0c5978c5282cb05940b4840b18a105be5e8840b1799059e05a807d05421b6c36e840d17fe104c62e85e3048e308a04dc68300621a2c1b185ad009601f4075868d01362cbc6358bd1181e319c2c18a0d176a12942438ae4813701f411b803113c602d415080eb0d1e1a0c36d86dd012e28340c082cd01c603bc12381650192026c5f785e317c9026e341868b06c616b410281de812f01f41508bd71786148c7ed404b87e602e405a803100fa03ac02a86db0dba0334025816f046e059c7fd9023012e28340c080e301de026c0ed83b11e063f045d88b9900e2050405481ff83fe1cac1548f6883b7107c1bb841c82cf01f4025816f046e00c44f1816682df02e405a807d054203ac0ed8c0908260f7c2f18c5082cf03341f980b501d6015436d86dd012e28340c080e301de091c0b283b11e063f046058bb1173201c415981410ed105961f9807d054201540b2807101521cac3ef873902ce178c6068bb302de2e6a0b3c055177a2e840b78c1682cb0fcc05a805500ca0cac6018bab00e60acc0548f591f71025e06683f3016a01f415080550db61b745e68bd71e063f6c5e7824504aa090c0398bc116e60924054803307ae3e24043404b8d1e1a0c0188165141a012c05c905480971b7436d80b501d6060412380ef01c6283403e82a10d1e1a0c166804b0826025c0d88bbd1766178c5d54097a04603341f9807d054201540b3820500e202a439587df0e72025c02a8583177a2e840b7c2b31f6d059e1b186830d1616b406683f3011a30340b78bb2809728343478683059a0d8c34585ad0dba1b6c05a80eb0302091c81180e30052033420f83f300fa0a8402a8237083a0f341e88167009627fc03880a90e4e1fb43c98427084a149457f862b17dd059e1b186830d1616b463b8c131772160c0b7404ba046033403e82a100aa012c102807101521c9c39587ed0fbe1e4c3c0842509a6) (ReplayFast.packedGroup 6 0x4aa092c05702490eee03983ba877f01cc1df408580da0212232c69d08c9118e34e846288c31a7423043c180e60f0222fc69d08bd158e34d85628abb1a6c2ae455f8d36157a2fec05f1ec117ee3f387c68bf31f9c3de44d18fea13422fbc7f50e9500563ef801484431fb411045f58eee1d9a2f0c7b70f69177e3db87a48bb71f6c3e645d98fb61e422d2c7db0f7d11e63fe84788ae71ff43e445718ffa1f122b7c7750f5d15b63ba879a86031eb418045238f5a1f4a28ec7d10f5513663e8875489a71fec37044d18fe61b82267c7f10dc1122e3fc86e0890b1fdc37044798fba19ea180c76b06010056381801488ef0b9c0d68271060911d607480571e55114636b845088e71a8436744718d421b421e3c07b078d026603a8098812b01d404a444f8d4615ba152c6a705490f2603d83c8879b01ec1e6441d8db617da101c061040508fe03c823e85df1b7417743e58d421b221f0c6a508e50f7e36d85fa826b017c09a413b80be04ea09ec05f0279024e03a8092812301d4048413980be04e209bc05f026d0f3e351856c87971a8c2b943c58d4615c21dcc6a508f10ede352847487671a9423843858d4a11da1bec6db0bf10d9636d85fc86c71b6c2fa42a38d4e0a8a153c6a7054d0d0e35086ca85eb1b7417a42f18dba0bc2176c6dd05d905ee03b817a82f301dc0bc417f80ee05fa025c3b100950cae3538efa865300c45b3430b80622d8a183c03116c10b960188b5e85c700c45ae42df80622d6a16ec03116ad0b360188b54854300c45a9425580622d42123c031169d09160188b4a846f00c45a441df80622d320edc03116b1070e0188b648327092414d81ec8303155401541678fb61d92054c0a9030e061468c40a99a9a062c6c8409b807e01747e1407da01e0c2a034c06306f9019e3d6877280973f94347868303261b9c03482550336012c166819880973f9402586dd062602ec36d80691e5e0a0c3208073034206f40e0824504aa092403e81c3045a019c0ef407d80620a845a540679fca1b74025831301761b6c0348f2f050619041168255048a07040de80310a2606040e1816700ce2f0c1578ba280d3012c034807d01523f9436e8313037a1b6c522816f0382026c0e18afd03f62b5c4a7839f181d070e34586830b4a0e3c2d6416f80622d2c1578b52815301a40cc8fe50dba012c18981bd03821b6c0e184d517d6304c0a482af123901f6034819900961b9c36d819b160a3f9436e8313038206f436d81c309aa304c123816e80d33f9402586dd062602cc0d081bd00d201f401f87e51f85026e01f8fe50dba0c4c05d80b30fc21b9c37286db07ca0ecc3208383050608da03ecfe50dba012c189827b01362f0c03e82131f7d026e02586e71fca066c05486dd062602cc0d081bd00d202ec36d809b0bc63d34320828303b5026e04d8bdc848f2fac0c38b8683b7299c1188a0081533f9436e8313038206f437386e5076a070c26a8beb1826076c5c382af07ca061c1f6898a80d300c45a58b53055e091a025cffb0095019e26a8c13040e2ff2025c04b1fca3ce4034806701510b3636d8b051dca1b6c0b589c881531b9c0cd80db0db63d847fa40699fca3ce401f8fc280cf3f94341868f059206f479c86e70d161b940cd80691ede019c2d6822d00fa178c6018bdd16f6307c0c38583107e26cc0b283b507da267a034c6e71fca066c02580db1e721b8c3728069177e2f4c03e8b7307ca0fb45e8853d0a4a0f5c166899a80d31b9c7f2819b0096036c79c806901520b745f540a98dce066c06d80a905bb135441c82cd9ec23f3a054c0b50db6309c0ed82cd170d01a67f288c10096036c341868f059206f479c8073017a0fcc0348bdb17d62f745ba805904de13542f18f4d07ca10641028be717c602a41eb83270e620eec158c7750f1d01a67f2804b0d061a3c16481bd1e7201a415841df83be2c22158cfe51e72012c06d86e703361b9436e809b1ec23f3c4c8823112f6098c117c0431e0d026e37386e518062dec0c3821318520e8461183ed07ae2662034c0db017a0fcc03984d5076a304c6138b8700b209bc0618f8b005a01a2025c03116a6012c122820716a1012e0188b5300b22d347f28b4f03461a0c34782c9037a3ce4154807316aa09bc16e82b100ea035c11780bd045a0fcc04d81651812012c5ad80a91eae3ef204dcfe5045a00c45a9868b0d061b6c289809b02d22d6c2d682de813700c45b18b4f0dce1b8c36d8b5f0a7a026a158c031169e2d3437386e50db6066c5a482b1030e144c420816516be0fb41eb89a085bb00c45aa8b4d169e068c37386db048e178c03a80b516ce066c5a482cd8c82061c1418f4910510ad621b83e6856300c45a781990dce1b6c0cd8b49030e26d2150c031169a2d3c2898b51169203a401c81870186020c0b9871b0fda1cfa123c03116a62d5413785e3045e2d9a0c0c6e70dca06041f6424381ca04fc09241db83b6309a11dc02906c108e603b81bb02c908de1f38094845f01cc02c80310db61b741f28b5f00960fd4054872b0fbe1d5c11781fd03ae091c5aa422f80621b6c2ba863f0c8a196420c8b650af62d6a10cc379094108161028be7018e2dd2102c0d101862e12100cfc5047107fe7e2823a83bf18ac57f41db8bc631da0eac05917b106061ca83ee82eb1cb4054416f855e26320b3c1671f3a)) (q (ReplayFast.packedGroup 6 0x211e433884703c2079442743c58c4a07a41e28f0090bb217416882cf1009217640382d510b92dd6030805f051e0b225b9c05f00ba2dcc64f814919612dce0ad814d1b852dc62a585a896cf01845b38223043a396a5b3c06100ba332410b8cb896cb1c5c3c1901906cd2d8e2f885f30b452d8679f829505dd2d7e2a883648ec316542db474781621912391c32d078d05c60d38f44800b0b9c125800502e2000c0078722800b1d1c3a287610e42136c002808282ef13540bb472384ce1c8a5aec1ab01d204b2335c33b0d2d199e13781fc88db013c1b0846d075914de33386e90cd512762608537093a3b52430c19b0f3603bc7914833882a17b419d83c8901b1ffc4068109100920ae430882b020e20ca430c10502062182433c1e303c2219a5adc05f026e009405e419181020bfc0c84b598d561b125abc4530e131afc34b43af87561c241d74b5589923c7a59dc4f70a7908b636d863f045917662a58b3a87bb122c2ec83dc96a71afc24d45e58c5615242f24b5186960d6c015419183221d34231423b803608ea3aac07b00f21d525a7c5b911a92d3635a8b4b8dea0d0a131c07500f218940f48262969302d403d80790d0a1ad45674b4789de04145304b3b8b8a0f3a43dcb3b10f623a25a2cb451a5a0f4c6944b4587ae0f646f34b419a5e0abc6aa4b3f85120c7a59dc6f5167529ce26187f28feb1fd45394b3d89963c5221dc4f508752cee0598b2f86260c6a57ec5df08bd2bc630e86ee95af13f41f64a438c26290a567c3df06ca1854321487b85a621ea565c6931e0110ee30f843a951301ec03c860f0c0a21442ce8854950f13c4272889094a301d403c828314a1086635d82188fbf13cc25e87de94f736240c38d0a919716ec2df88ca887701ec03a843b07d929d62a3855e948f01e45238a75030e062c6c64a75948e01d403c8d0f030a351a521c07b00f2181c3088a4294e712dc534c44d08c1299e6b68d05030e35ba530c44b095a11823bec075004a006403b877d032d29762c5869694a318841304a4780ea01e403b8d391c0206346bf4a45899e179a521c8990b3a225246eca430c12180c46e4a43919a18044674a39804a02cc09a4a358dda066a517c07500ee3c4a387c70f08c11f1e0c681851a7d12163e38484941b1fd422f46778d321b143f187bb09a219dc2af4a0b831635421c8c3910249280606f844693ff160c1b649f981d21cd24f1c5210a0d26d6129823e934300a449184550231267e4cf8ce70422399a4cfc2250416088c66b499b8c1221c24ccc3730055127602f849c9327151c2b0499187ae0f4c68a442988520d9a0a7cd1d029e341224ec063093926361eb80848e47092c0418723171d262e2d0820292f706ac074817089a71784269494f81ca03a4683473580ae1cd2493c0e5031606ac0b8900b024d2496028802a9247154c48ec6bd0d2d23660588640827b06dc07a813c918306947ae812a913b035c04a4887861a0a541764765863e1d942a048718a8a157a42bc44b0952118229dc4f70a7520fe27986ee8ffb1ae42e6811f8de20d0a08dc11f0036046a2fbc5f70f611fee1d98691079d1fe637a86ee8fef1bc437743c58d260f123fac5df09a51fce35b8f148a57137c29547f185220bca3f7c79f0f76157433c845e8fdb173c1e747e785220a8a3f2c6bf09491f8635f82c6812f1bdc04b45db8916176c2f547df88a60f823eec4c507651f6e37d87d38d4e1bba3e8c54d06c51f3637d831a8a531ec429447c986ae3c2a3e3c7a108c11f1637c86ee8ae7153c01544cf8ae6133a3dfc283063d1ef67f986c48f6f0a4417647b58df61bba3d7c057090e197477f812c8e3700dc02b80c30f5a090c79b871a8f5b063404147ab8d4e1a8c0f947a58aa20d8a03ec26b00f91e6e27b819e8f2300d41b48429885240ba3c7c1b701ea05e23c5c62707dd18be02881f08a7f192c2bb862e8a7314fc37585388e63031c01d83db010d167630b87308b2f165c2ce86968f1313f404a4335866e0cd434b478180e209c479041ff80e209c417381fe8efb047427d819a8ef30a3c7804777882e01a23bac61907bd1dce2a683ce8ee307243a98fb5205d1dae18780bc8ecf0a8c0f946fd8dfa020a3b2c1c102c91d7e0e08eee8eb70c5437747578c8619043aac55107bd1d2e25f84531e3d1d0629384248e7f0c8c1b346378c6e02f239dc01306d11ce620d86428e6315341ef472f89f20f82396c52703951cae243812c8e531ba418f472785523e9a38ec57b0e2b0c8c1b44709881601a2381c0ed02691c0621f866c8dff3bd42b046fd8e4213640e446e18c360982197c331065e1a5a369c043142d0b2e0a3847485870b0c34482ca8da33ddc1b446cfa01a11da0a0c0610281032e03680ca811b0ff404644db80e2136a366c0cd08491b2e1fc901a8d9301cc82f468f80e62d1a284c4070a11073613a81cc8cf7016c7de465d87fe3dca324c06d1fd5171e37c85c684870694121416980c605a231ec1a5183918c61fb8f708a2700c4289462d8d423ba22f5c6d50bd5179e36a85e68bcb1b542f245618d3615820b8c06f02e1021e036808682e701bc0b9417780de05da1b5c05b06d50da602d8368810701b404143bd80e60ef21b3c05b06cd0dbe02d836e86db016c1b641fd80b207f2096c0570259049e02b81268253015c094412b80ae) (ReplayFast.packedGroup 6 0x27d64f989f5095a2442625c56d084d31163448f14988710fc1d64c2d86f213041d54b97985a2e5a620c0b10a312cf63798b3c987f132c1f24c3d9e621c9a56ac4fb07c125564aa84b315a9251e25784bb128d30ee3568ae0986b1aec34b8c338aa600aa15ac61f06a60ad23cec79d08c130c6259895a94eb180c53a4c2f88b2248a53ac6c51db229d24a2c4b909562512616cbdf10ad30266048ab69833306458e4c2b89ce137c55849d383c607944e94c298b5e2d323e1c4fd0f852986151810114c11fde27389ee8f87187c3fb45f58bea1f0a5a1c5490d6218ac2c3c1fb0b0d10be2178b4297d31a6c5f4456386822e5c5ef8562984f116476e4c2585b225ba611c2d912e5308613e8652983f116434b4c1d8812299260dc4ed151930663158b16982f152c5f847ed8c3a1fb25f8c37917e12fce30e8bf2982b18741e5491d8d46152c48e4bb38daa3052581cab70976250a57ac4e709c22bd2557c4df155d2c0609b82c293fb152431585e685e301dc03c82f085330a64015419d80ee01d40ce49e78dae1b5458149e588a62eca294c5010a523b4a302c9e50c0a181c30089e693f727ec580860713f927ee300860d13f5284650886070c0228525dac30d17692f763118bdc982b1b5c5824c138b962d32556c5cb08e52a6e3d087d6941b1b5c5064a11966a18345084a0f89ce137c55649e593ca2a6c3098a0e93cb182c30689e49823011c06b8090936f26dc57a84e5137d26de26f84eb136d1ef634c87bc981f18742a585c3079d2a3e54789a509d226fa547c4f109d62a3a548cc0f152213c44e04c0f89d213ac4d34c0d8ba6047a187c24105db0c3c17649ef93de137c4f846698c4219a257ecafd0f81302e27b817b05e52b46226844b15a1022e27e808a941b11345064c0989c2139c57b4c07820a2462602c6b90589300e35e82c8941b1a745064bff8482221a04cc04901312ff637c86628cd70ce43354bfb8b86169c5d4871097f30a5418682ee97ef173c2274bf58092024a541c9ad09e22a0a06cc0d90125155e19d855697e7152c2e1844e97e31aec2d14bef8dba0a544914beb874a01141d64acd889a112c5664be98daa151c301855f9dea157a294c7a90a512f9616c891897c711640154be1840e161a5efc5df0f812f761aa85d897b70b1c5ecc1b701ea05ea3d3ced30f4e18b25ebc4150c81032e02d80ca97ab094c18f4bd18212041c4804bcd80560a645e5c45b0d2d2f2607682c88fcb116c09887e4978f034c63147f78d421fda5e1c6f70a792e8e37c8ba28ff31a843fc4abf8c562afa334c2830cd1230602b88c0978318045944bbf8fc61b122edc69b0bb52e8e1418318926f12bc49b45db8daa180c2a385da96cb2cd43048b26832313bc0c8486189ee2182002c26b00091e060d6878083ff06b40ff455b882a156a5abc0cd16c9278e1fc89e28f5f06cc3d7453f880a14fa046c0cd0119063e17d818e82ef06bc0bb49ff8d4a2d5a3d6c40513fd1c0601b87ac8d971bdc38044db84e2136a364c0d10d951a3e20086c88a130ff434741b5836a142233dc2730cf5197602d865c8c9300bc32447dd89e61f725d0c05117452e1e1fa8ba0930b06ec4c2499b837605ea4c9c4fd170d1efe37c87be90af180c4c94591837a16422f2c6010bc91c9e2d8899a8c5b139c42b424380ae090a018c0311de515f6379862c85c701bc0388ffb178905f636e902d02f9012e36e86db1e7e008405b8f251e76017c02e824503be03a403182df004602e426b82e307fa012c03082a104d215f4185851908f606ac7f28fa10e4e0c4a3e8c6170fa12ef62c685b69513184c5444bb98db222325dbc4c50a812ed614a82c4976712fc1d94bb18b6a078c30888708b031604000800d08512e5634985a8964b1a541644a95808607b2531c41b03821452333c1d70ccd26c64d882fb14c52a4e54a8b250c1618245494b25952a2c943078a9a952b180430286031529282e5ca8a0b1c152ebe27983e0975b1abc3568b329757037c29c4ba98d7a152c2d14ba785e6094c7844ba58a4e10aa5d1c2530ad207c20c7c4e5031d19a637c866897430c941e983ba973f0bcc189455b8be2135a1a2c0fd1e4500f601e855b06892616209851492ff26144bb81e512fd26160f081e313092e4627b86f717212e6e03d805f05820ae434b833b00552b9e03780e903562b9a5ccc4ad096212cc55a455d8c1e15723c4c0ad002e1e240484b9789c2113422f44d389a614ba37ec0c30df92e560c681851a812e4e243812681073e6404148ad879e1a441c2457d89fe02e405b806300be017401180210d1a1a0c122857d1e4a1294243851311592e4631086ee8097017416e80b900c20174011857d00960b8a5c7ccf707b23222534c4e114d12e363c18f791dfa3df400481269717152c22745ab8d221a1425045a78b561a142d34b89971238140c58d4a971306340c28d3a970f189c04783f093f306ac4fc4b85970a323c63d818719192e165c28c7f0316329a5c2c18d030a31f2427c05f00ba213a5c0c1f30c4a1bba5bfc6b716952df635c8b748f230c8c3c84b7980c6017c22984a096ef018c02f805d19fa328c2408cf282a30544649484f82b2213c0aa88678292322a427c05f02b201740a1cc930286323a0acc15b02b205346b7473383fa1ccc096482b8d722d2a406c82b1019))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce38880b300f201dc4298b9e80ff1ad47a680b50c8a080c57b857b00fd214e3448b948d6b1ad43c0c0ab0032285a35ac6b5195616bc3c0882b11a91e0635a85af0b6a20ac46846b599561ad42d7887300fe15ec379cb4b11a901fe05a80b300f201dc03f864511b61a4c5cf86f280ff080c03d8ccf07fa01d46418077195201e4663805b0166327466c857711a60df41b2861b0c321a4c4298897173e2384040807f0f02332a470c077195202cc01280e9026a325a439c6850d1202cc03c8077173e21cc47088db816a01ec03c8ace90e728e410180b500f2175c3228873193a15ec46d4c9d998e178c66c4873840601ec6748c9d199e361c15988728397061c0e54cab985223a25a4c05b018e3dea3f8cf7906d11bce178887a8cbb01e403b87f083b319740ec81768d6b2d244748077195601e466e807b19e202d405985af0d6a0d0c37486f30de21d543ab8515199a33d25a4c8db169216d44684cf39cde0ea25a4c077195601e466e807b19e202d405985af16920d0c37486f30de21d5c28a8cf506fa333667985e311752d2605a8b490d7219141018af799ea15e466649bf8c460f3a4d6c9ad09ce26fa4dcc9b909d62bda7a6c07900f61672358c32b0fce01343584ec58dda198a2fac6a30d4e3b122b0c5250352073a128c61104a217d42b04ed9845e0c7a513ced90e4d280e072812893a3289c0f189d083c307940f08a029d8b096c0f7492d89d224b2285c23d110d1276285849c930f26b408389869d67110c33644418882150262ecc5d12b51ac611e81f08b0f1ac42c34eb18672135a5dfc0f10055093e17c824e8fdf1fbc5df45ad8d2e16b415b8710971718940f48b8a9aab35540154e6f898a0d826fcc1ab035e37e264dc1ab034606bc6e347df80aa015c02d8c9a8f671ab428087b286a313dc0bd403f807e0d4225ec7df09e612f402783b29cd7106c32046358aa218d26cac4fb070934de0c681851a6d363e15d87108c7b120431e4d8b9b0e39b475885831d89361e6c38e6b0aee39ba6c3c57b0af23aca6becd7d1a2d2cc65988d0c9b0334746c381871b2935f66c781871b012cc66be81871b152c8659885bb0b7e17045904b3196622ca42dc8b22966316d42de8b309e9300cc8174ca18292056c0af8ca099e733cc26a8cf08ee306940a387709e8f164c2db4db5834e36d27a2c17d03bd3cf619383fd06d10c5e1818316975f13145d7413b837e04ea433c15502b2219a79dc84f0ffd3ce615d83169ac30fec2028d609e5f06947974f31834a0524797ca5b02493cae02181f303da18941e74edf837e3b7a396c0d10e593ca60768ff10269339e07a8ce69e43104419980689e1707bc782c1f11df70a3c02682a29deb101c3194ef381da04e233bc1bd027514ae280852a884f0fd421346718d3619dc33986710abd27d60898f1a9217242c4fa49238d4e248a777c6db0c321fe2774c6891e013b9617d84d09db701446534c3f8de630fa269c6d9038a0bec26940c181a60302769c1ed0fce08fa01ec3d300793a5e201873e9cef0fdc240873e82a7037402e81c102a5399e1fe832706cd266e07a899a8e5706cc3954b778be21902458c717205d21be45882d710dd22c6458884f104522c64588021002e047426488e6916322c405c80b70a2e232402f88bf16ee208c258814d1be920de26f84eb106d396e43782d71cb621ba3b8c0c90ee1396e47386b9059e21da5bcc4bf16f1382e030805f1c0b1a4c34282c89bcf1af45ba4d8d8d7a16b264fc3570bb1315e2d085b6971b3c6c0f9463d827e18f231ac6150c692d5e0478c56856b13e415a49f98df62cea380c0c30e011da602b876880fb069c03e43eb80ae2e321f4c3eb0dda0fa231ec1a5193d10a60a38b571dfa18f4008800308511d3603789f885270a4c151444d89ca113408284610e9a063a6bfc0bb0c8135be03a807b07dd35b609882c89aab318c6384d5192f6121c3a18f5b16b90d4606a8094818b153c1a883ce800b03140024a0d89c228326a5c6930d0a0b1a6a0c59f0d2d307e35e85a8975b1afc60f46ab975a1aaa639c1eb18e534be0cf819b021a34ba491c28f1245093e118824e9a7f3f5c16e4d3b8db21b5453b452989be14a2535c6d70db229aa31ac63508392f2e35d8bca9a5f01dc0154d2980ee01e41794ca780f6329a680c40d0a2d339e0db8136999306e47914cb18336067c5048fe4994f0cb40154be585ae2f9264fc0e5024d0996141826499271a541514c7785920b140de8136984f1a8c38486a318e2309a620c0af1881286663b8a18991b3a5c73b820d1a01322e24389f88e130a3c3844c739dba319c6394c898d7a318c34b4c2b8c260942604cc2b181131fe1648c7d81f21a5a63bcb37046229f2639c10d054531c635f8bca95972b2c2274c6b821a00aa633c29300553196244869698c70a5c0154c618c8a14da45fc8c9117e14044584c5f8d7e116c14b869695af023c56b4c5d92a614044a6458180b616024cfc99f045208941098cc898b71ae462d40f181e203cc34b4c5b852e0b1262bc4fd0f15315647385bb11ad07fe0eb81fe8a1b02f40448860894b143409984a48d571aac5724c538c361b6c628c4f70f69313e044828104c1313600b802300ba018c1b083a6927f12cc49f49ed958a25c42568ae8921727b425584b9121527b64f684b31211) (ReplayFast.packedGroup 6 0xff41fb8d191a3601ec0a945eb835234222f4cd0901c2069c3af8d128bb7068c68441d183a216ce1098d2083a30e6c68a838f0742345c6b0858306461b4403882770b0619ec2028d0907363454191805905a20e841d18d1b1a3a0da429380d10f063de426c8f7d03a206a40d181831a3e266c683458f8b1e2972044c089033d14be47888f5096a23fa281cf011e360586026811882a30544659814d1b8905460b0815089c703247d644d38332250a267c4990d2d127e35f849e8917122c2678979020e25da267c103020a273a245c90911d60424481443b887636a41ec8d1a88770f6c1e98d1882570694240812a886f0fdc5d242b587f60ad2213c05106c1108e3ca851f07790fb61e98426856b03342159045205d093e33e8681059108ce39a83eb00220d9a0cec19d1cc208a465c419d843a087c66b419997a2301c4c4415989ce24b20a1c15910ce050a05ac113016905561aa89be816b13ec0ce40a9884214ba03fc44b0956118200cc0190f41007e3118894803301fc03c8199003222ec7a68635116e16cc45c401980fe02a400c8075003e009c0aa8d2f09ee066446184fd0cba2ee403b81970226040443d82b50d3202d47a682631112229440e87fd10aa0be43fa40b5846602d40aa419982aa066412780b5849202d2127c19904672944119419982aa1974446815504c6216c054801900ea007c01381551a5e13f413187fd09ee19745dc8077032e044c080887b056a01fc34c82f9049e0664405888f0fea224a127c2d91029066611882f90152006403a801f004e055469784fd04c61ff432e8bb910f60ad403f8699099e01ec03c83b500ea02a400c801f004e055469784fd04c61ff43758077146a16bc2f485eb0c52150c3328bf7045e08a466f41558efa02a205ac01910a602ce0f88778815321ec15a80b5015202cc0aa865d14a208cc0cc8839105e20f4418884104620be41da85da8333197411988730ec622dc4428199119908ce03f85bf10a10666118824e82ab01e431a881e816702a405a887b00fe009400c8079022e21a411985b30c6a21aa054c0b510f6009400c8f4d0152045c11940a9815218747a680b504c60554422865d00f601dc0cc89eb10aa200c42483b502d62f3c70381c5016621320ccc65d00f601d41f68423010206644048889076a35345c181c50166220a0ccc07500ee05ac11881991a6620740e280b31185108e43e823111310fb632e807900ee093c43e880b02d62f1470081c50166224a127c07b00ea01e403b80811ab234e41da816b1111055632e807500f2205441c8891109602041278d4716f6071445a80b38dee13cc3e940a99e9a02d443d802500320464119865d04c602a441c884b049e291a054c87b016a006401281190466197403d8079015220044178831108220a41da82311b42055471640a98cba01d403b8a470152228c05988a51132222442a8105010205ac68340b38cba02cc1da89ea8467218c416885f10da0ed405440b590f608cc3b18869086e02d2119c61f00fe01ec03a8025003210dc1f683e909f20cfc08c83550466225c468807f00f216cc40d8635119e180c32e8bb910f60ad434c84e30916169442b81dd054a0a3c429423380f601d421b83e906aa01fc11985bf116d08ce03d807507d20d5400c80250c3e0fb427c8119067e19745dc843b07a221ec15a864700fe1b0403b884509ba291c054837f099a1bcc23d83fd064e399c3bf8f790a3e1e5c1de85dd09c608cc40b889f08460414469423380fe1a6403a806b00ee134450687b1101e21fc4508f1d038a134c0b582330b66140c5a48d3289c7197417f82fb0f02212226eca0b1b010ad600f8075004e006426e88c509c634bc15a44e390c6216426f843b10c90ad603d8839106a138c15a8830906b20d427784f109d6223c21d889e906b20d427684e7106210ec41d48c589d61394543843b1169230e03f8079118e3d3431a88c30b662312451c07f00f2205440583b5103a3d3446a40a980f601d403b80a91196381c0c68d3c812f131404b481b903612e445148d5903218d42d9881a91a701d403b8d931b0a061c68d48d1900212e441a48cf914a12e440e48cb80f601d403b80a91b0522a62ff875511b9225e40c84b91141225627c835d1add222e1ab89e49103220444984df1121220627184e9116921ee16b807e90e701fc2df889490b3218c271885e903f232c03f47fd94862a244f547a180fe170416c881e8f0301fc52882630ec6170446747638b7e01fa05ac07b00ea0d541f4407f91d201fc05a80270b5e30a45bf80688eaf1ba43ab46ef8c361d5235ac07b00f22d7a32dc6890d26168a234ca7b1af5118e6a18dfd0316362203fc22900fd093e4408231117502ce1188881076a21f203fc0b300fe16bc12788e9023f1ae408f42f183163512127c5af105621ca059c07f0d6a16bc5d480b30d6a01fc2d78ba905e209ec3c08f4d0d46006403c80770c3a303c5f9865b067e077452881ed10562fe414788df10b2222c15186070462093c08082cd0ec61bbc48e87a109ba11a4224846311510bc63c080b317e629447a6801900f207b43fe865d11be222c42c8231044a336a059cf4d016a190203fc5af00fe21ec05982f080ff1e0403c80770b5e21ec03f82f290e72d3c47148538cba21ea379cb891af901fe03f86890de5)) (q (ReplayFast.packedGroup 6 0x347c0a4803d1a3a11fc093873d0ade278a01ec89918f619f4426400f8b66346c05d803d113231ec3328d090cfa345c10f8d0d00b2068413a817509b2003c68281bf1a3e14940e7838d10fa3472007c21f1a1a01642d98d1b017619940d082751efa3eec33e8d17056607f4007838d0ed21cce0a58d1c8ccb16cc68d80bb0cfa345c10f8d0d00de028468381b7037206ec6828d131a3e1ccc23f8848877b40940fcc3811a2902ee0688d08807b15d433e8d170b66346c10f8d0d017607e463d8d09071e0e0c1c68d211a2a34742bc85271a46199433e8d170b66346c10f8d0d00b2068401e83bd04421e4c3cac4250ef70f4425143bd8cfa345c199821f1a1a09bc2ad8d0e807b16cc68d821f1a1a01640d08d1908760c9421287970f2a1e4c3bd851f044200f41de826f04d2342c2eb8d0f1a221d36129824083f31d3410f81f91a191d3633e8d17043e34343a687ad1a2a0e0438e47ad90f6087c68680590342409438981fb1e6e088403780091a0e04940db8d048e9b19f468b821f1a1a0e2c38ec2151a41199603880731a1e199468c467d8b66346c10f8d0d00b2068405d83f70cfa34140de81b7037e344c6838d1f1a1209d403780d11efa3de438e8c7b1072191c3a6847d1a3a1eb469188730aea190a439c369042a0c8c69083971a291eb62d98d1b0e3a31ec10f8d0d00b219f46828d0901a20fdc0db8d0700de06840de8d1304ea3df47da8f7910e6160c817800706d11d3610f8d0d0cfa34140de8d1304ea06840db8d0700de16cc68d8d0901a206fc68f80591072191c1fb8f7d1ef202ec3a6471d8b66346c1fb867d1a0a06dc683806f0342087c68680591a1203440de8d1304ea3df47bc81bf1a3e02ec41c86470e3a347423e874d86da1eb42ba86431a4519f62d98d1b07ee087c68680590342224468e8d0901a219f42438d1f038206ec6898d07129e09d4159806f1efa1da47bc814718f61c761d183991a421c7468a467d8b66346c68480d107ee19f468981b91a0e22540a4874c912b22542d98d1b1a1219f468981c11a3e14941fb80d1085231ec4488d1d043e343405d827704de348c687839906da34547bc8797084a10ac21d864716ed225633e8d130372341c03781c11a3e16cc68d8d0907ee034410f8d0d029207e4645467d8b66346c68483f701a210a463d88911a3a087c68682750e6615ec33e48919a1216cc68d81a101a2149c0a58a5b112116ce10f8d0d114216ca448c14b043e343409588911129228644c83a118f5227e1c38d169133087c3fa48978192342244ac2b31a25224e0678d08912306840de81b9038234144a78b931a3d21ae0a68c7a8ffb052468443098066342a10fc71111221ff44358d05015e285c0218d0b043e0c2469048919a1202bc4398c7b142e010c685815f043e19f468e486b8e2221ac63d814d0ff9223e39e878706d921ae2db85751a1222342c985951a46345c435814b0d3121ae1cd8d150552342431a84050646034443583691a261e0c0dc81c11dfa253c3958d1e911b348442f8885844a3442441c4051a451ff63fe8d0890ff1cf43c3886c90fb057c684450788fa3a5c283851d0f0521ee68e815d1a1121ce0ad8d0890db121c1b647fd98f61ff42b0486b834209e4202886b090e347c0dd8d07129e01bc3b4486b87d62304006836f10d315d42db47fd90ce348463d80c90e221d842db8d170aea164c69184050f22345402887fc90cf08a463d486584a60a22431c41900d1217e06d8a171a42010c10f8d0a861318d41cd8d151a120aec6898841055216dc2ba85950b26345c69183f7064609e41b48783201a0c222b0c21d1a150336066815b0ac1117603082b90d2e0cbc07c845508b9216e32587611a4121661c78d2090af34842928680868b2ef415e8b6f16d60adc34b839b1a2a0c8c0a983690f063bf41a24855864e0da2428c2ad1a0921361c68d1690970e6c68a4849871a3472399c1b100ae0acc0058f7d1f4e3eec00781fc801700240058732908b19345e34841834a069c68282bb1a2520f607b8c7c90772dbc5b580fb10761a5c63886bb040520ee2cc85b690730fe477048359a3603741c38c7b1063089c690482f83821462416c0db1a2220a61c7881f844a348240dc5d71e7d205603d80191a3234841d08d1b10130e3c09e8d169007017406d80bc90030b6c0c181788ffb15a45c6426b834e09ac1104171834e01c4138817502e240340c18477060a341c16d81788feb0844686475d84d209bc688875d1a1d1e0620785338a66145a3a0c229177a3482368c32f124904f6068805b07ea01cc3688d110f4204f43cb8f7d034e06a40d281a31a26347c6828d0701ea1d0421b90071a391d063268d2317b21e6c53146d18da2347c1cd89911a2a036c06883f50746285c68e801b0e821e5c7bc8e671cee11ec68281bf026d1b461cd899101a20fd429284250f2e3de43688e66827b3de4733847b0f02069c0d281a31a263414683813d05761ec61058d0c8f031e8402d807307ea03441108793074603441fa8d1d0f021d023d0c26904da34347a38d228f030e6c4c8477d86d215ec690476387f6348a10dc21b1a21054e20181531a3d1b4623e869987463472340c0d30c9e10aa33ec3a31a4119962f886448cbb104c758434585520c441868d09068a06940a4894f024918d61d08d1a82a7) (ReplayFast.packedGroup 6 0x342c0f18a70814f01bc00a8f8d200210142008d171e063462052c2ef1e7d028e33386cf0eb1027607a8d0700de03e407b801516de2dac38882a905820aec34b8d13035a027468b805b0b6e074c2a88d2305023cfc2028d0f0146019e7f4806708ed028e00d80bf142e1d0463d409d81ea341c38882bb1a2606b407b80f916de2dac160869702620aa403780150052166c79080691a320fcc20584171a36347c05d84d5117a404201ec3c105b6206a00ac0150e220274691803d1a2e028c00a80a701c6003c5b78b6b05520a5c05285750b3218ec0e98c7101f2341428c8d1f10fe1caa052c5b70029027605180150c5209e41398d131a1e027438885b70f4a186c186823e813b005438880a304e6343c2f9826d1a2209e46898629007a345c00a80a7014a027407182a905760af468285b70aea168c0b4834518f505a60a68791024a345477e8ba10e2e3d24685403d814600545b78b6b03ea34640b48d2304f200f468941698052262c2d085ed052e0afa01ec0150e220094007826d1a2205a468d81f51a32104401e8015014e029404e80e305520aec6828143024a128c39e885b07a2312a0fac0a3002a0ec413a829704e2344c15d81f50612348c1398d0f047e186c3d285b6861300a42d0886308b620ec07f4271852e028c00a802916de2dac13c82711a46343c2d085ef057f31c443141f585b609d41548015014a038c15d8d0503ea31ec6848149024a1cdc7a882bf0832105c6918d1f04e605dc68782eb1a0d0afe0108025001e20b405e41f58042009400781f51a3605a42058d11106a02f20fac0a504ea005415d8d050552038c0a681251dfa1c5c3f383b103ea0a1662b8d2283eb028c00d862904e61f44687823d09b207d418442758e220052051c0150e22028c69182731a1e3cfc13c830d1a2504b615f812c8147005407180a30832106c20a8d171a3e346413a820305520a1468284870e560afe77f8e66850b005413a820301ea0aec6898b61086d0a0614b80f505760bba13ac0a30832345c20a8d19064e106c68f8015014e038c014801b004200945b78b6b0aea0da43bf8f5104ea0b6c14c817703a603f46834275814615d420a8d190836347c20c8d17002a038c0078f3f1a1e09c468983130b220aa43d78d0481470054012800f01463cfc68782671a22200c63d82698b6e07662c982291a41028e0128021002a00a400d8b6f16d60a6405185b703a716646a040a380520b6c00a80e3001e03e407e845b1a0a135c6838d190c8a15d42d08d1703b2146468f4015804200940078d0d04ee09a41378d231a22343c00a80a304820a1432040a39a1a09bc68782751a26028c1758029004a008400d8299002a09dc6918b6f16d617bc0e98d1f105e116c5e6849701fd074e686826f1a1e09dc69185f11a32175c13a8d1301460bac68382db04d234440078025002a200c63d80211a1215dc68d80a701c613540bb87430e923ed415883c1077e001c19389911a2e0dfc2d98d1c814734341348d11001e009400a8021017a09bc050cd0f050208fa00ac0211a1a15dc68d826f1a1e09d468982771a460274071800f16de2dac20d8d1f002a0c4c79f82a9052e34242f7852518fe0afc7988d04802b09dc69184151a32106468b83270836347c01085771a3609bc68782691a2209d468980a70146028407180290036009416d829905d6341c26a81770e861d247bc82b107822e1c2eb8d15174e342c0e98015006631ec1cd877c8aef09dc691800f081e1d72290c4150bda135a283c0550a420fe405d82210f261b343bd867c88470fec20f8d19087619f42f18325084511f61fd84050802346c68b8d1900f605a221bc2711a1d00460d880570176051c23e84d90e263ed43828f37024a002400884371a46315c68b88690c61136605d902e88fb06c402b80bb0002001c00181250e7a3d6c2db87870aea18c468b85a11a4610de1fd82791ef910b629281a91a2e0fdc21b8577085910de29281a91a2e0c8c1fb83691ef21e5c364864b085b34841d185071a3904ee03d800f0826200c03d813b1a46342468b8d1518f610b42ba8583043d10b61fb80bb02b61e4209dc4131a2e345420f800f10060ea41d38d090cb2003c209880318f60fdc05d8b6f16d61ce42ba8791028e341402f848d200e04ec00d802901f2162c64442b58f0e345405d82b51a2e0fdc21b83230e7e191c326836908fa348c2ba87391a3d0ad629380bb056a347c1fc8794856b3454293842d071e136463d8d23006a057432682b4885b149c05d8d210c9e1dec21644d98a4e02ec20f806304f60e3c1c08c7b1a2a057481287170e3213642b6867d00f617a40e7467d8176107c68c843b07ea1092332c419001e200c00c88588b6703240ae902e8adf101402d827300e2033605d8d0903523d0c06643eb85120fdc20981bf1a323dd43c28523077a343c13985e30c650ef61298560837f15d40df821f8b6e34320dfc5750b061ce469141bb87d60d9a01ec00f04da200c688400f8b66346c05d867d1a2e087c686800f07f2347c0df81c1037634146898d071a120acc01e8c7b028e0b2c10a8efd1a421c5c1de4127a04a345201ec67d1a2e212410f8d0d0b66346c00783f91a3e070468981bf1a0a0acc68481bb129e02ec293814b1e5d003e2d98d1b034234240078d13037a06e40e08d05129e))) (q (q (ReplayFast.packedGroup 6 0x34140d5806f013a345c02b80150042009400781f9200207340338f510a3e11ec2438d0f1a3e00f40ffcc41017907e604e8d170042009400783f307ee02f468d80dd03a9074604e8d1701ee34342c180131a0a074415781b483a3004c68280f71a1a0abc04e8d17080a004c68281ab002a01bc02b8c010f0e3fa461c80f71a1a160c0fa41b5813a345c0098d0501c60084012800f017e02ec05e8d1b081a102468f87af1a3103de07b85b682ef116c62040f782c6027468b80130042009400780f70e220aa414b80ff08b6053c1f98403017a310468f414f802634140d5806f002a038c093c7fd0ed103de2ba809d1a2e004c68280e30042009400780bf017602f468d840d08121c4468f8d1905521eba033c0131a0a01bc0d5801500ae019a04fc013055e341204ec09d0026341404f809d014f0aa4388409f855e343204ec0131a0a015c00a80e3013a0fcc20b84110816106468f8d191a36348c0d98073017630047d3856d08fe34741bf838b1a2a348432583ec813b004c07b8efd0e2e05dc63d809f1a1a029c688809d029e0e2c418409d91264094113809c814f003c053847d0509027e0bb8c7b01ee3bf438b820d024e344404f80a682ef03dc39e856d07120e0c1c68d091a36345468e85270cfa0ad468880a70cca1d8a093c013042a34841c58381029e049a07bc0131a0a03dc0bac1a51a1103de0098d0501c60494435838d0e663422053c0131a0a00540718021004a003c05e8803017e31ec6848147034a04943b48efd000222c2052c01310a102760fc8d20802700940078013013a34341058d1100b3200c0e34013813a343402c80f51a0e01bc00a80e316d22db41f980a70026343c0528d1703a2348c20d84151a3e34640d784d5064e05d47be8c010e8a3de4158817702e603dc73383c107760b84174857f0b0a06d20e8cd0f03a2071a052c09d1a1a029c0098d0f07e6016407a8d0700de005420b84110832347c68c8d23035e135460082b1014a1a3a0e3c21118f506d624185dd0e3d029e04e80f502d2029c44b8c7a814f341c05d8d1b081234642068d1f09aa102c6918197014e0e842d340a79a12343405d8d1b0816345c2c189b3038e10c4577401381ea341c2ed83f30026344c04e8d0d00b203d4683806f002a2dbc5b581751fd23df460087450a463de4158803d1a46029c20884130812345c68f8d1b0b0603dc1918d15041634440da85d70a7e34841cd80cd18f506d60148241079a189c1f1875a81ef0fcc1b440a781ea341c037801507e60274686805902ea1d1460082b1007a348c7be8f7901c634640538f3f05b605dc07b40a79a32348c1f9806f002a016460082b11efa3de42eb80a709aa03de68f84171a2e160c42a40a787e60f04052c327064a345c68a838307021c7463d403d87e6038c20c841b082a345c68f8d1909aa05dc193803c80270274686805901ea341c03780f7002a038c18181ad002605a40da8745014a0fcc20c841b082a300468b8d1f1a320ac426a8177064e0b9c05383c0814b004c04e8d0d01f203dc0128b6f16d602942c78d2103fb003c10782151a22200c63d40a58052004c052816901ea341c04e8d0d01ee03e40128021001e02f40fe864500b2003c5b78b6b0bae09c434b85ef03fd09c624b8518814b004c0b480f51a0e01bc00a81ad013a343402c802901ee03e40128021001e02f40fe8c01056206d43a2830301c62dbc5b58d1f04e2346426a817705ce343c05285ef0bae1a5c1e083271a2e126443142719a0e135c02c85d70be207fe0ff8d0e83fb2dbc5b581fd1a3e100c1ff8d171a32218c29084ce83fb003c5b78b6b03fa345c1fb8d1b04e20ff468c42718c8610f422288330d2e125c28b41fd892a218a0dac01302d203d468381ad013a343402c806f01f203dc00a8021004a003c5b78b6b02ea0fcc05e81b51a3e07f41fb83f51a2e346424a85971e4107f600980f51a0e06b40378015013a343402c816902ea0094010800f07e602f40da8d1f1a36059406e8d1103ab083463d41b587f2100c68d8d1701be20d468841698042009400780bf0176028e05e840f1a35004e07a8d07035a0c0c04e8d0d01ee00540718021004a003c6918013017e02ec05e8d1b081610342048d171a3e34642c184d501461f3c3c68ef50a12029e2eb80a51a1d028e05d8d1b081a347c2048d1909aa027c3a2851d02e614140e38d088027348c07a8d07035a0274686805900de005405381691fd205d47be8c390a3a3de4051847b036a345c2c1836f002607520dac47b01ea341c0d68021004a003c24a848f1a3e34740da89e309aa346c68c842f0945028e07a8d0700de00540d6809d1a1a01640b48c0105623fa429181fd1a3e028c2c185791a2e348479083871a320e0468d84d5170e3452051c0151dea175c05141fd813a343402c80f51a0e01bc00a81ad02d23df47bc8fe9187200a43bb8d170b060aac0fac73b03f905a607b80f5080e10142008d1f1a2e34642488f20814f348c04e8d0d00b203d40108025001e15d405386bb014605a41f9840707f6347c68d8ed50a2d05a62eb85751a46341c0d6806f002a3fa42918632814703d46838303013a343407b80a51a1e0aac05140a79a4603d468381ad06060274686805901f203dc00d8b6f16d61a5c2a8854b014a343c17a81d705ce029c26d824903e2) (ReplayFast.packedGroup 6 0x347468a80a30ede02f4687807b0846149c68440a3882e104468f8d1900e60332029c28910d234342ba80451a4200f463d8055001e028c68d80bb014e345c03183811a2a00d40298d0f00e209bc0eb80cd1a3e105c05e8077004e01ec68380691a3212541fa832515ce3412066c3811a2a0e2c68e803d18f617ac2834053808a34841c08063007a002c00782530ede014c1b88ef8814f01144348d0d0146346c01e8c7b07ee06fc0538d0f04a6082468540a79a3e00f463d805500e209bc06640a39a42019c6918583113d0116433803d807a15d409e80a3008a3442051c13d024e348c07b8d210032017400780a3027a00f42ba813b1a2e049c69180f71a42006402e800f07ee02f420a80a71a321e5c19387f0827b03dc69080db110900f607b8d21003216dc686803d016207f201ec13b1a2e03dc69085b71a1a15ec0938d230032342402e800f027a054c688803d029e346c05e8d1907ee106c1938d1f06d23b8c36441539a1a03dc1078d20827b04ec68b80f71a4216dc686857b024e348c00c805d001e0114688864f0145011609d8d17024e348c07b8d210032342402e800f007a053c68d80bd1a3202ec1fb841b064e347c1b485251ef21e5c2128991008a285a09dc0f7024e348c332881f1a21049e07b8d21024e15d42bc821e824f03dc690812704263432093c5b7024e03dc69086290032017400585a70276010c01585530b461af4388413b81ee3484685885f0435049e0938377024e03dc690840b1a36192c68484171a3e149409d8b15071a14e209dc629024e03dc2058d1b1052342420b8d1f0a4a104409d813d0dda188430e861f0c2a067c5028b0d15162c4c4dd82ff03c6151c21d8250827b18a45fe413b97861bdc762412781ee348444280f71a420064007880281ef049c09d8d110f4203dc68283a11a36342405d869901f70fdc0d2814b090203ec006823281f7052c07d413b9a12205409e813b1a4504f61d08d1b1a12003c332814f1a2e04f468c413b873634541d08d1b1a120e3c68b842d027a347c09d8d1881ef18d40a080f71a220e6c0b181531a3e125409d41639a12202468c415381ee34446848815001e053c691838f073634542168d08829f105440141418016003c09b40f781ee049e1c78d1681ef212c1d187b10f42342468e813d1a320c8c1fb80bb02be03ec68280f7042e342a07dc1a5090206ea07bc00b00ba01ec021802b06722dbc5b58b9b0e2103861fb8714814f34241fb84150836346468f813d10ad027e0ad80c905520154005800f013e34440b8847d014b09a4691409f84f60c5a04ec841039d00ce01985b31a11019e69080670b2634341d081c680cf103c69086570c85016638882bb1a0a053402c8d170b6e15d400781d91a4611f444b879080b31d84690885f10cd00f606f8fd2802b31ec01e8059001e059400a405980f6006468c8d2107fa227a01ec0610fe900566888013844631ea005c029013a345c01e8d0700160fcc20183fd07ee347c68c8d1b078e10d44c2400b8016347c02c8015007a341c04e8d170026341400d802100ce344411c8d1b1a1210a47838c7a80cf027c3d840158016347c02c80131a0a05d40098d05013e343415780131a0a11ec00a80e3014a348c0338126814b027c686809d1a2e004c6828057002a160c0528f7d1ef23eec0fa40a58016347c0108025001e01cc68c841303fd027e04f809d1a2e004c68280e3014a31ec2db857506da1e0c77e871105520534094409f8026341404f80a510d5027e04f8c7b014b00f468380fd0052006c010802516de2dac38885b719121634446409f8026341423d809f0016347c02c801501c602940ba8140814b002c68f8029001e01cc0008d19205e104c1e387190a220f442b68234813f002c68f8059013a345c0098d05004200940078d1b081a342405e81a501ba31ec0a3809f08f612042998d1c813f027468b80150b0101660108025001e02fc05d80bd081a346a005c00b1a1a029c0058d0d00b2004c68281b3013a345c243803d1a0e03f407d801501c62dbc5b5872b0e7a1e1c04f8fa700e201cc0068d0f1a320dbc17585751e7e080c2f982bd0d2d01660058d0d1a26029402c809f90d206d202ccd13013a345c07180131a0a0294395873d0f0e002c68681b3090e00f468380fb002a3e9c006836f0aea080c3f088b28017027c04e8d1700b2348c2c180131a0a06cc243801501c606d40058fa680b3019c02c8d0880cf00a403880731a1e156c68c405982d2004c68281b3013a345c243801501c6052439a403d813a345c0098d0500ae005403781ab00b2344403388930aea00f47fc8d1e807b00f468980591a2203dc686809d1a2e038401e8d13004a01646888021001e224c0a980bd0026058c014801b029e0aa4189829902ee03fa0a7c0591a22224c0a7403d80b2344407b8d0d00263414159803c80b3074469180f71a1a0094007816900b2054e0e88d23002634140d5806f013a345c02b801507e6105420d8c011a32347c3c38327090e0d9a033c0131a0a03dc68682af1a2203dc686809d1a2e00f4689806701c3054c0ea40679a2200f4689889303a2348c0098d05035601bc04e8d17002a038c0108025001e3e9c23d84870902347c68e841b0ebe1ce43a387810c2a145c0708535074619b201ec89303a2348c07b8d0d0026)) (q (ReplayFast.packedGroup 6 0xc9636c8a7c83632b6458d8ae909522b120d6c1ad035606940d88e02835b0c940d181ad1b810c966da8db086470c8c6e581a31b750c8e0d581a51c2108f611e86e0862f302c29e4309895624fa13bc277134613ac5464305882a1c8a17ac5c517510ba66fb85271be5010602e8041177d0b9e54184ef09da2692165c3fb10890afe73d8d6b04963a4215acac9096e2c7a159c1b7032d0ac66648196853301c41338f7c850b071425b844c8503108432a41038332134c4d78103144509e613c8987020a040c5104279928223fc084891684ef13a427889bc8397068c0e54275880621b207dc0d101f504ae0a5812a81830fec0604005835a00120fec4f303f909c637d853a84df010c0f842698d821aaa132c6170ee5094e22984bc836f06dc5094027804e2682128c29718fd08e63078562846b1a9c38442338d7e1292115c51b0fed089e026802a8397030c0e5400f84b6003a044c2eb199208fc077808884431a1c592421f8c720ddc5fd41778dea05da10dc4e9068212d43f740a989d202a209ac545026a16c45ef80a6842b172c415420f8df20a1c30e85cf1d6508363518af0841318840f98264831311440c4852a81ef182c07b41ff8d3a12120fec4c707c107e637d84f70eca1f3204fc69d013d07de1bc86bb08a6126a0fac5450b0d033635280cc83b32ccc59c862b166d075e35d84a083ab06f415d870283a3154479f41cd86aa1fb20e3caab097225320dfc64306c506ee27c83b2836b16e45a1418f8b6e0b220bdc18f0bee14aa0bbcc451e0105d61478c2682e713ac4bc413589520112093c135024d05c61fb842882db055c3964169893e2d4c098899882c70bfc17d89dc82bb33bc1eb8cec82a72d146f24039805e00e401d8cbc82a30f6c1ec8e88829f04440868c32828f1b647724051846201420a0c0f317c504f6491802a81b303bc0bd4047808e036209dc6a718ce3f9434b413584260672093c19d0422081c661401b803607c207bc4210ca103ae30f86f71dad033637b883e818f33542928cd081771be431082830cd9029e1a0855c814b3bec3bc40a3851e3c043f081e7026200aa050c37916e1027e2778105090902365cc808d097212ec552408d9732023456d409d886a3baa046cb99096e2aa2042c50115d501f603e8959128212a44a5407d80fa251449c407d896a24da033c0671b8e053465a406782b6052465140598d421ae44158f17180a0b1c5de8c6519cd014e650815080a318044fe404588960d04276845e807b070428b4033935a13bc2758ab4802b2bd45578ab48027189c56b40118d261a14162400f81ae012404a8f8f09fa1f14144400787f2031c1eb84d502e61d243a282b10e420eec00380848017135407540098e2216dc1448f0b181e014478d81ec800718fc321841507bd000601e8c7b0fea000401e8c7b0006344c13c80a4800700f463d871100061582000c00b1a2200f463d820d1a1a0024000400b8002011401e8c7b01be346c3fa800b1a2e0fec142400b807a0fdc2018d1b002a347a004c03d18f616dc0048d11044e34843b085931106345a004c045001e037c23e8d1b1a460fdc2d08d16800701142db86bd015a02ac01e8c7b00162dbc5b582b70da2088c68a80591a21000602280ad015600f463d800b16de2dac00080bb1a1a1c4415b82bd044608746888d0b0da2016468a40018026341402280bf007a31ec02a8d13036200246888d09028e000468682b3042a082469080031a15000600087108013000401e8c7b041a019a000cd1300663434008800900020aa40098d050362011405f803d18f634240a38391205d004615480131a0a06c402280bf007a31ec02a82211efa1d3c7ad8011002634140d88045017e00f463d80550016003c68d80df1a123444165807d1a0e20042714011807a31ec0098d0505520044684400380a608843b48713000640ba029c0450026341405f803d18f601c40048d0f024a2e8477e8d150e2e4092019c01303ee0b0a009c0a70282014c15480330eda01140098d0901be00f45b78b6b0b6e0aec15c88411a26023416d830504f2348c2d081d30b2612241d6408d807a31ec02280131a12014c15d8d13013e0282033c7111a19014e007800b026900ce05d8d0d0e22011400980df1a3634240a080331a3a123468f8525017634343a780bf007a31ec0ad809c80670504022803d18f602ec68685b70d761c4c68480bf015a02ac0058b6f16d6057401990251a16345438882b90da1004e0098d10808b0114009c03d0025011668880451a42014c05d87611a19014e053804500a6019c69180a3007a003c03085b70e2219fc3b786b5110e01dc03d8d0f1a0e34642f1888905ce344c15d81431039014e051800f00a6343c03c80cc80a700f463d87f50456345c029803d18f6346c07b8d191eea1dfc28f80a3008a34840078bbd0e223d1c33f8365110e348c03b82730bc61424683808d02da222207bc0a3001e01ec066c67f014d028e68b80a3014f02ec68640a3814e0a0c022805307e634842db85931a46033468d8d09007a31ec064815b0f22028a066c0a7007a31ec1f58d1f0ade0ef468740a7808a3484144803d18f602ec68680a70ac102ee01e81c6814f16dc38885c31e15028e1c98d1480a721a468680451a42003c02986590cc2348c68d82770b06345c031838b0702) (ReplayFast.packedGroup 6 0x8ec313826117f20742006c00d0902052c0968d90819f0514006408387ea0fdc6d18d5f1d5e38fc0c6816d122a090a03bc297051e2d440f9403f8c9e06c201bc0d50dce32c40be400d83960492003c185000d0016006800900320e641c18395008608bc3888a1701360aa435e80bf007e01ac01b8083035a01dc0d680e51c1239347208e351a9e38f40c5814509020014493812d1c5e0b6c7248b631e7d020e1c183990012003401f8043072a026c00c806b006e039450b80bf0e221af415487ab00ba0adc38586d101fe1a442d180db010638247268e411c9206ac1b24083834a01de121813f1eb61d4c3e381c8806f36dc6f88d2d1b86068c0ab803680d7010c38886bd0f5601746c782b91fca1b4407c891d171900fe04d81970e220aa41178395008601746c28d930002061c01f8f391ae900fe0d18da51b5604840748481029604b44798da903ae116c653400d872a00342db8b9d00861eac02e8711171a159406a400d801200641ca80430f560174006803f03e615941a58b5101fa1c445f38c890b6d00fe01f804303d201e201fc07515290036006826f152a0174004801916a203f41a585650706010c11787110b6e1af45d480770275003600480190706010c3d5805d0e22003418185b71fca1af401f859901aa07cc147806a807f2ea41b7400d8e220aa4124800d072a00fc117809b1bb61c6c6ad403f8e220aa4006800900320e641c1839504f600fc06d80771bc23a6474f8e9d01ca06941b240778b6e16642cf80430f56017415b8fcd00d71a5c07e86d0807f0e0c07d836e801b002400c804300ba020a004c399072a010c02e800d00d600246d68ec91be6393c0ab803f1c4601dc041c0f516a201e60f980759e361c4201fc3950086393c6c78ea1034e36b401b809b1ad500de0c280e7018600dc08581930df90026006871106de033c38885b70b3215d42cf822f039e0e0c1cc800d00d600241fb80430f5601741aa807500f23fec5a88c5f01aa11746bc8def1bbe36e442a80d30efe3e640418d3104ae00fa041c0370316263203ac5b70aea08bc0e7838307320034035800907ee099c03b8075025635e46f78ddf1bae36e4698885501a600dc125818b01061dfa133c34b019e1c442db8599045e073c1c18399001a01ac00480430f5601745a882671b1e03e47f28c8884cf2d442db85990aea0fdc02d8bbb1bde377c6eb8c5f01aa01cc42a80d304ce36e47bc8f7d034237e420d8518839f003406d80cf8e22033c2db40db8e220c141aa836e80130e5475b8ebb1b4e37ac6c78e451d3603440ab8527034e073c3a88f990256036c004825b04921c046b1412b9e721c42094c3fb0c9a10aa035c711001a0e641c1839500860aa40358dad1d923adc0a2848114062e3439e83550f0e399c75f830501f72ea42db406b8b6e01ac1cc857501f60fdc094873d0f0e04ac1b64129855201ac00683991b2e39540728145090204a2095c4811ca903ee03583831c8903561a5807716a203f4644406b801a0e641c180430f5601740d2806b0e220aa406a8ffb0b6e15d406785990256090c39e8f5b0f0e1d4c07d8ebb02da060c0c68d6304ae3e1207dc57500f20fdc07d827506da0cb42f8848119121974766412b9b5e369c1fb812b0397120444740d5845e1c4400680d51e362a5206ac711001a010c1b7856b01aa285a07dc3f704d5035606a8260819f1af400683990706010c5d483450b4607c437686270d22154c1f0836080d71c441ca83831d6e0e647648481001a36b431e873d0f0e399c75f82a9045e026c6b585b70e361af412482bf16c60902006c39907060e541bf871100d604840678149001a3b2475b848101de388c63480f3052e010c04d8d6b0b6e061c0eb891d11e604340f9400d819e03bc071837f00d6069438882a907320e0c0928f5b0ea6003475d8e1b0a4e072c04d8d62801b038c0d282a9024a1cf43c380d101e603bc14b80430f560fdc2db857506da0da4240800d18da03ec0e98ed1045e09b474a40cf80d61c44154837f07320e0c1ca805d1db6033c36e8c6d18d231647f28cc902960fdc2db85750531033e3888043019e285a14cc26b0f063bf409584751c4909ae1b6885509023b0a07dc1a507ee03ec3b480e91c49033e02187ab00ba02ac135837680d71c4402187ab00ba01ac06785fd01da0b0411780ab186e0dda067c22f1bbd01ae388837f07060e5402187ab00ba033c03582e9177637cc6f58de307ee016c2db82bd056e15d414c80ef01e636e448e81d300de068c0f88dfb049209b4383429980b62eec0678edb0da237bc03b807910aa36e46eb8f7903460a62174c0430f56017415d85fd01da0ae41608c4701561b42035c71100861eac02e830300d617f407682b9058202ac7f286d080d70e0c6f583951be60dfc388839900861eac02e805b07ee01ac135c6bd0b6d057e0768ff1026d01ae0d38303019e2eec6fb82e91a9603c40af8377039e01ac135874e86ff0e0c72283951c9e0fdc1cc8e5517da010c3d5805d045e1c4450b809b1c720aa405580bf1aa616dc03686bd06ee038c14b80ed01de03cc6e48e0f03a612040d58e5904da3e9a1bbc6d116a20a7c0f94345868a0dbe0218b8c86cb120409643459752152c1c183ce866b0c7c374826100f23cfc0e880410f4a0ccc2d143278d7a2ea42a583350081)))) (q (q (q (ReplayFast.packedGroup 6 0xd4427a81050126299a067c2d305a22082065c20d03e103062658f16817f012c05680170f362e44075809481571334089886e813b018c02e8c42812f183c10d408380c601741d685cf189901de0898c931b2901d626184cb10dd01ce02e8b67040e082c65d40718c421f4a037c6010c561942036c4e5028d015e279809680870be417d89828083398c1088ce28077188c1ae84f9115900de2e8835709920f9437486eb0ff50036342868709921f22005c1e113a100262348463031a061469a4007881e1902002c7110086285c2db86bd01ba02fc05880ab055201d47f8809b045e001c0048121000a1eac02e800d071e172c2e2858d0b26021c0f881f3053e0b1c7a585ad0082115419c8321004e060c0058c410a71002e12485930b1a15d4288807900160964036803700763a4c06a8e36807700ec75c8ecf1d521934069403b836631740a48e4300ae395a01bce4d01aa3b1a005c3e904c20d8c79f82db05d6033c005803b00e601bc01b8ecb00ae3ad2037ceab1d46015e136805a80773abc7608d511c3d00de02b83d3006e3cf475e826d00dd00de3bf8f791ea21e5c4bd80c11c4d002e7428e831d263a2c7478e1707a6002a006c043142e03740038005001a0e92003c075000a010c3d5805d07460e7c1c6822f0e22285c05585b700ee1af414f80e5013a07c40038537023e1884365859903a601f423384cc800f010c3d5800500ea1c4450b85b7074601dc14f838d045e1af40728009024202740f882490aea02fc05880ab05523fc404d839f00ba032c28d8c3f000e00dc070803b0c52168c2a98c33029e0f2407180e7010601c40d280e90e7a052409240e987f61e1c2b6842b0c963a1c79e8e8c80e338cc6a480711c61020e136808281cf039c79882251c9d039e71a8e151d02356c0a48151030e23ba070c6bd00ba154411e80e1008100ee004812100ea00141d18043142e16dc03b87110d7a032c61f80370f560a7c1c6822f01ca02740f8809b000e146c12480b101560aa41cf805d0c8200ea070c50d004d00ee2ba81210b460c8c2a98c330792038c07080e71c3a3a94723803b1ac9039e1fe8f3d0f063de477e8797024a05247288e3b0d023962070c12106463a9c7258d691c4200ee0a4803b030e1bf2065c0430f56001403a8711142e16dc1d18077053e0e3411786bd01ca002409082c7013a07c4055809b00ba032c13080db0d7a154403e869708ce20ac26640db861a3cfa06ac14918b9034e070877f1ef23e643cb873107da359a065c22f0e51027605583a30bb20c9c607861711b1021e35f84a10b561a3434a807c80eb01d42db407180760fd41eb84250e4a021a036c07100da01cc6ac408d898a13cc1dc407d975a355203cc08d00f901d602180750b8a01e2037ceb51c323af4742806f059501d6002807500ed016e02d84051ef5022614782c681071934094827f0f31002602187ab045e1c4450b809b015616dc35e80090572020c2e2858d03e21d9c7a5815f185e0102041c7110572010c50b85b70d7a02ac11780050f56017403b82a301da057c015837901ca30ba004c7110b6e08540044077808607cc2a58f2a80d70ce4491403f968a054c01f8d2a80131c440218a170b6e1af405780ab0f56017400480370b8a07cc14782a3058e03bc504802b004e065404488871e4500de3888005006e1a4c1478f2a806f1c440218a170b6e1af4055805d058e00dc2a58c3301de1d9a01bc043142e1c2c38885b70d7a037405880af015600143d5805d1e561a5c15180fd08aa01040a0811906ea0ce40ca83a50b4602247918c41099a0c5c5e1875680131c440218a170b6e1af406e80ab013608bc00287ab00ba00242c985a11f9a16641d28f2b051e074c22a82a301e2050408c8f1309990026004838f001900260048711008616dc04d822f000a1eac02e82f503e207cc124828f1e363ccc01b802703361bac18f403f87b637b201bc7110086285c2db86bd01ba02fc05880ab013608bc3d580410b1a15446f48df31bbe34c46e48db91bf637ac01b803b03460fec13680ca801316bc0068008806f0f445a283c91bca0f6c695400d8e22010c50b85b70d7a02ac11780050f5601742cd83751e56318c7998041054500262d78711008616dc35e822f01ca0bd432d81f10ece0b1c38880430b6e1af404d822f0f560c3419a40078c4e0272002c0430f5601741cd8383001200641178711013616dc35e807701ca1b44069800d0e22010c50b85b70d7a0e6c00480190f56017403b8383045e039436880e301360e641ca800500d611cc3b3856506ae2ea401b8c5f01b6065c62080831da63c6c05d80071bea35dc3618278800f14e401f81a9044a001a041c043142e167410788d8807f36fc01f8dc4800f349c6ee8dd91b66001c6b9400d8e22010c2db86bd0736002400c805d00ee0e0c11780e501aa00342a58766801b0e6c0218a170b6e0e0c1cc800900ba00643888077045e1af407280d5000a1eac36880e30552026c2d1869718be036c22b80fd1882033c041800c819f04840d28c9b03663832006c3950732010c50b8c410a720e6c239809b032e15d41178383001a08940678e851d161ebc74940cf811a14ba006c4dd0de6033c00640e58d163f342d140d58e22010c2db86bd013608bc00c87ab00ba1b44069c0f101de152c0f881f3021e) (ReplayFast.packedGroup 6 0x2a9c25c894883f307e44d584eb156507e627384ef137907ce534807f15a5074e5988d3705e237fa089c1d30225041e083891e831703843f64113831626a203bc11300ee0a8c1ac834901d507b678082a7022203aa0f0c0eb00e20a8a0ebc1d7135e13b44d341d789de13c454241d389de13b44ce41d185a60b6448f41619e020a8c00d816081431aec05041cf89e224c202fc6a500bd072e0a582a2839308ac4f784e113ed071e1a789be836703c408c41b18d26063a0d3c96b0c0e243a0bec17d156613a4540417d89ce306a062c5c1018a308a01dc9bf002200ea057c0af051100463428693031e03b409b81bd0021059606f8288819f280418f40bb887e02ea062cbe5019e03140b2416782ce1e8a0b2c5bb05b225a2062cf1b0c3a02940d680ed041e1af410f817d0622022200cc1a70b5e031400c83cf0d2205920d6c0190b5e038408583ce82db05b44318662826304c40c740118b6e00420d3c0190b5e0f2c227835f0215069678780f0834700141d54197803a07c20c9cce70585062e2788a7e828b0c4418d40cf819e0c440a28be517460612067c145019e05142d780bb17ca0616782877882fb006405e40cf803205f421986f90032033c18e4181815e02c428a412f8d7a04ba0bec31102e904be163812f16b505d621984430179009e00e802682db0eb45f58a1682d30a3c09b80ed0545052e08a814a82cb04f41c2415f838e12ac259894282bb057456e84bb129905762578c3082af2f5c792851282a7032c2a040b9852a0c3405c8bf882a303bc0bf414f852a0c345ed8bf8828b16fc0a2414b821e00aa04fc44b013d05162e08b2a8283094463b413f862202f2095c459025504ee077811880e702fc03940a9838a02a205bc4f5016d021e517813b04e1017e229812a807f00fc0a6805f171e0f4c1ed8c86802f005c043407d802e01f209ec017044d04ee00b81f88147005c051412d802e0502095c017186904a600b814e824b005c0b44123802e04f2090c0171ebd047e00b86d0822f005c644410b802e15ca082c0170c6d03fe00b8ca681fb005c63940fb802e05d207cc0170ed503ae00b8c6681d3005c63140e7802e1432072c017085d038600b8b50804f005c01340d3802e0592067c0171e21033600b8edc817b005c05e40cb802e3b52015c017005502fe00b84548173339c16340b78c4e1f4a056c5450d5e30f204bc4ed0682025c339867515fa1572053c4fd1ddd0276080879c81231a5c041c017030101d60538bdf008901ce1a681ba80e3005c0888c6a80c703b409b4061907a04da02fc15d1909005e00b806100ea017a030c01716fa21dc168882280bf3c5c42e405d994a056c6e44057829a052465b405386560c4a025c1e90c4a2b2a011c623004313d43ed40178042208400b80628043033400bc0170096018402f82211c1608d401088af05b22042010c8e700be005c0308e0b0096088411a8de71e36008c02b88c9095e040446b8c5516b21f8c3cf862d115613ec235846f00a5005e02b8e5b0042005c073886f16f20474427402380ae020c0118e5b16f221ba011c0730046017404e802300e60174031c2d101c901763bc8de7019e1752011c08300e61a9402b804b017202b4031806100be01740118017133e049c0f8807104ba1d6c161809106a6111c23680ca8123017c030805d133e012c04186a5024e005c03981f104ba1d6c1618057017202dc4f28517117e019c04e40738106012c1ab80730df2173c60a861d0fa602fa039c05701060d5c44580d3119202b4030805d002e0a24039899f0ace07b42d780770122014c1ce83f110462dcc472842105b2226a029c06300be017402983a7104220444098837083e12bc3d940d3878a21ba067c5cf00e31be40258017017e01c40f84093843a084472f40838126033c010801702323c6c04140cf8042024c00b81190195033616980e48197213c04e40bf802e03a40f640938126033a055c61b0839027606988208127015c02f805d01263c6c5ba86bf0156014c4114093802e008408e8083909e039a02bc04b0df6038402b8283010601c40748072810710fc05d85c90b9e188402580cd0cd20a0c05c80b7015a008400b84f709ea046404982091e362e8c189823d0c89015e070843f0042005c02b84f309ee13d40418119098214c404e80bf03da3c6c065884f01a70b4c40340cb90ea2084457812301a502fe2e7806100ba049a04ec02100ae13cc00b84f702321e2405b8351002e07c41538f3b108e002202bc0e100ae217407086fb0096005c35387d301d608340f8809d0cbe01ca04ec43f00c60174011801719e6027202bc6fb0096005c02b80cb0ef1015e030805d002e07b405f8127002e008408b81ed00c201742e7884700ae203407acc910422366205fc021002e015c08e80fb017d03a602580170f562e02070c0cf01ea02b407080fb0096008400b80f90f6a13cc27b81190ffe3c6c07440f980c2017400b862501f201cc4cf81f31bce175207dc06100be093a07cce0b0172018c030805d0c36097432081271b1a175207ac82300be033c0c1805d004203a41478503098a014a074c01700be017401081170285033e06780e481cf208416b880481cb21d416c880681c30a2406ac6fb063d01ce039821116cd034e45386fb016e02b402f8021002e27e429e88430232)) (q (ReplayFast.packedGroup 6 0x96c0d582cd046e091c1398149018500c63df85d4804b1afc147827f031d005e25f8453051e3c0402686a701d60d7c09283730302005c50b832680271efc06286c10ab2175402d8be50ef23c6c0f3806b0062009403d824f012e2d5c1c98012812f0b6404b40318ab21b042ea805b17ca3c6c3bc81e700d61a9c1bc812d02fe00c41d6810d01fe005c76f81248063189c3bc81e71e3604b414786a702c60de435e824f057a09fc3f280a30432300c27f8e6b072e0e8c1ce858d0b5a00c437383e682ff1de40f38f1b00d605fa036c01703aa3f92035c3790d7a12fc22981f7021e12840c081331dbe285c28a83a706923be202dc1f50ab21b042ea86bd17ca0a3c0f38f1b00b601e4266806d021a31dc002830702fe13f407f806b0c4e0e4c6b7417f818a01ce16c836280db0a3c35386bd04fe093c60180f30b1a0014183869680b72f9478d828f0d821a9c2ac85d50d7a27d40878c770b261d842c680050a1e016c31384f906a635bc0a58073004e0e74194830b05ca0fc4042864d1f1e0b7202dc1dd051e079c78d89f50d7a043c63b815d0a1e03142ac80b902fe016c44086ef115201b202dc6bd051e001408786a70aea052c1af80bf0642009c19e809105c63fec1948f4506160b7c1668c1d06a206bc13980b100b62fd4102406d8ce21a6c4d886ad14ea1b1403687e2806f13e401b834d0786095c1f743b38c3213f46b78b57078607b2182c50f0baa0c1476640459526011218bc3171605022e21c808a837f0dd40df43ad872e0e744c943a5944e2d621d0c6fb016e05821aec91f146e0a1452442258fce1ac41488224822f154408b431d8a8a17e42fd8be110e1097e47584f1120d07d63bc8be4839f073c47c419f8b6a07d200fc35d003d05a60de8168806f155418e400d801a00da01dc35d007504be14b812e813f12b404f40ad8d3602b20b4c1690ced003e2fa800e81df1bb412f819b033e03bc664439f8c1e182455041479382051c536406d960a27240368a76873717541d4427d84fa0a021cccc4117550e565fc85b717b20b0a1c8c61706590dde1bb860d0c16275218bc4b5062d0afe168897481231b6c048406b821a0a3c3538071023e01ac5ab41a7834e180415f4097902e203c405809710310e3e65f8cc10a4a32b20b1c61b02c5083610687d4871b03941d643898b7a272a04dc09b045e09821c2ca9715f20ed4593438389d2139c4ef43818b7a2cd21bfc5bd160d08363e584d10d3a19bc56082830bcd0126024820c854b0dfc4e1404f809e109c152437f961e2be455c828512c50dde4eb861314750dc653c85bd14dd0d662e28b8a811b0d64046409d83ba11e404e82a685df129c1d7418b8882285a085c10b031503761d283ab0812037208ac2ef13d2182c50a405f822a017a1b7cb650c062f021b4c69b0dfd0bbe309860d153d01ce08a80730295011636287e30f3e1eec53a887115c62a640228abc8327064c1774105820a1072135c26b07cd0d96118896c861f1b5c58540d99e120c3c06c4363926a250c04b895a86bf0d240a54209841227b217fc2ff142a1824503435b898208621acc115047908ee1a784e7183208ea141cac10506297a06ec0dd088d001e00383a886a319ac36d8a64869f2b1c55f8ac2860b0c1458b434b8dae2922199cab7155614a455841bf86660dc40df43458c12183c54f43398d361a7449d423d817e08f219ac69b0abd0cbe56881fe865b08fc00143279dbe0e9a191c1d91d9d0c761e18774836702fc0d943178972256a0d1c375065e068c2d442b5856a25d2184c6d914e10c1657f850115c90bfe306861116510be658f8b0b0a022bb2178c2ff05f223b20f6c1ed03ce07820b1c7550255010e0218163132d09e614786a7036609fc13c427785e208741088e5c843709dc10d87bc83a72e1410881d285e332fc1038cd0839702c4144408185fe0204615412b8db6154409541bb8c2a19b2095cbcb025600aa029c77900a500462a58010807f25b401f8a9c803f06ec00f80be81d703ac0e5424d9b9a37441268d2485db081c66a400380061072175c41d06fa01ec04142e98dea0c7a16bc1fb03a50b2e7748b4a85831a240b04171890e05c2061c0c31e81017602e820b0422339202eccd30446399202bc05700b90afe4b5860d121908e649e895f12a208e449942bd8052007408c42b785f6241214cc2bd0532084c15b42bd845208440208e790bc639b215cc2111cf10ade64e8cce853f33ec67b85e319c10a6667c8ce30bc6340a149c0b1167d02160428b1c850708c44f94085810a2c2213fcf010546013477642798b360b2213ac4ef0db20bec0ff4271863e0c6c057831284df2b84259896484db13b44f0426383d2098c1e28f0106960d6c075426b9e420e9a112c2f305da0362046c225011903fe4c980ff002501be2f283d500dd025e25a809682e303240b842678b8a305a050c5c5014100362e8800c838f153c0e342598daa2912127c28f0a0503f607e81ec82733bcc1498138849724cc27888fa84870cbc027c04f06c108f611287dc8477283c58c422b9576139c58842279372137c27289c0816b129c2a0807880ef02d403b422586b20d240a580bf175d08861d583a501ba285a10dc21b132a0be44c0421b85f60bfc4ed4215928e25520e0c1c10625083612d889c83ef12fc0fb42098612) (ReplayFast.packedGroup 6 0x11c35e8c770a1e0be40028cfd12ea056c729404793ea01e426685d501d500564fa8014806f000405c877903ba3c6c052828f0d4e004c2ac80370b5e0e2459086bd023a00cc127816104fe0af409d80f301ea300c04480f117f2001418880db07020dbc1b8854705f60da419f812306f21f941d480d301ca011c394826082471de4147827f1806001435e8f1b014a133403c83ab060e09e208ec55916421af41c48f1b014a043c0a7815106fe0dc40b5811d0a1e0be45e980bf0245047600b8f1a806f02e478d80a50002004c01b813b17f2047409a860912e22c6c53c89cb158a0a14583411d81723c6c052803702762fe408e4133826629f209ac559051e058407a8f1b006604043bc81dd014a1a9c5f483350a8619e409a807d0db62cda09ac03300f201ce0ff8ac8806f000405c8f1b014a1de40098111002e018408e8037136e01ca01bc5590bfe0d1401b836e823b0004009811d02670bec4e6411d8002004c53e4073814a1de405f8f1b01ea043c0ee828f17d20cd42a18073166e1b6c09185b6822302e4081c779014a15640f84073866a3bdc2a2833f00e631dc35e8b3281eb0c9428589e681bb0c341ca86bd029d035e1b289288173004c000806794660b544ba4061852a02e418686bd00b316dc0c940018d722cf400081331811000600080459e360a3c35c86f5105629cc2e58008800304cc000805914521ae460680591e2e129c37a8a73008a304c4158a23145a28945188a1d089604d43048a1f075a066413a898880b33c5c253882b0b5e1bd4539804518261ae460682d5128625344b9892b12d2112c30486d905ee151406e40458dba016201cc04513e213bc4be402d8b6e31da005c7791e3604440f840098b6e2f2463b40018ab2061441585d30012000478b813309861bd418f831b0512035c06f81cb0c8220ac78b83a317fe3cb40a281830ab207bc35c85170072172c0d889d304aa018400589130562047401685b700c609dc07a81370a4a331460c895680c3019c656814d1b79002e35c86a10b6e0942004c82b0ba60ba44158f17074600042ac81ef0dea1ae435081cb015e04cc08d800904aa172c539839d0716018428b81031ae236246cf8c911b3a05c46cd400982361564005897f0012078c10e81c50916323a099c4c91e2d000641585d30001049618881330585018e0498cc08003304c78b882b0002029c1ce85590dea05140c186db00b207bc35c86a114e613241d1839705d2072c28b85b7024a08fc14480d70072381412880630562047401680f500ce03d413b8913026e32f41c78c8107b624ba09bc7710422093207ace29042232b2033c14902b63252031c55903de002c0048067040e087413b8525195d00e603182b28013078c004400198260002004c1e51205000678b882b0992046c1cb83a30dea29cc36d805905d202bc07a8179026e050c14480d7020615640f78001122600e40f18c911b1200243b88d7081eb3c5c2ac882b0992046c1d186f514e61b6c02c86b90d420a5c2db82890282381406b878f020607bc0e9897f01e9051e14b8d6c80c30184787813680b30a54186805917f1049662d8b00822f18fc19140ff8c3206fc1e1833c81d7143c17c8ecc81bb0cd414e81fe81372a8c1a08ac8811f0e0c13689f080272f943bc855900263c12042c2f1056e23aa039c9ff0dce2792022c4e702e5009660180ed18ed004e04b807317ca1de400980c5004a189c37d80211db2070a012c08500e62f943bc8f1b051e1a9c00980c50ab21bec76c81c3008a1afc2608243010e30b40124045818a1de437d8ed903863c6c026828f0d4e156402286bd0172090c03d827f04f20b1c1d48311019501163df815f018a1de40ee855904d20114001c7790df616dc3df828f0d4e186c629827f1c0a2f54001408580e62f94041c7791e36013411e4073812e2f943bc8f1b009a0a3c3538013018a1b040398083010a026c08681e109fa03fc047834708721e2c50b833b1e06070c1d58bad0999026e0098be500e6020c04286270ef2077478d804d051e031413f813b057a2fe406e802501463cfc1bc831101360c5c07283a900ae0cfc4a9896f172e250a06ec08317ca0a3c13f801300e602143bc81dd1e36013436080c500f2133463680dd0d7a300c13c82c7000a0c441c640858f7e1de478d804d010a0784061c34707650216360877903ba3c6c02686a7018a156412782bd01e603c40128079099a143c1828ecd074a0212041c0730c4e2f94009877903ba3c6c026828f0d4e03144fa80eb021e00dc3a580c301b901ce062807317ca004c3df877903ba3c6c026828f0d4e03144fa80eb021e02fc00b835f0186037430d808281871af401380c318ed0376134815d14ea3092041c0c50db6142c0418091004e06fc354833d01ba129c36287e30fd617843d487bb0d362a441cf81470ce221c44d88aff0312271a078c6db022d00de01b80ea818700140e140138d821564009851b17ca1de40f386fb1db203c4260808701861304043877903ce1754528823d004903c65f2877900261bec78d8ed903ce1b0428d855900621af405c807b0187016c11e809785b2209a03dc4f701aa1f3407787db04b628240cd405b8d7a1de40f38f1b051e1a9c13f813b049e300c16385930b2a163418187df01e231247a28f33048a0b8c7fd82df080a))) (q (q (ReplayFast.packedGroup 6 0x51401880d5006701244304031899a39cc1088cfe80431de4004828f1e36043401686b900421ba430b85670b6e3b6431f81d90572340a010c01f051e3c6c086802d0d721a1434189f50d4e314419684cd0c7e07647968a191cf9006608680e1004603fc26680790a1e024a004c28f1e36043401686b900c5000e00c80c50062019c060800303d6026c004861d041e1be42e7810b0b6e03b418d8011003e3b64188823f020a015c4958f2712de08c4020400980ce0064062800900620304001809b004200cc37486170ace15ac12081d7110e34ec13482bd1db20bbc04240338042019c00c80090062000c13480c50136004400f832d1a76075c0af808480430064062800900ce030400181eb013608f400f80210c2e00fa010c2691a76057430286c5043602143f187e90f961c3416c80508033002401880670182000c0f58069013600641738039022a00cc253803b0dd21bb430b85670ad60c6c18680430042062c15e83ae807700e4019800900ce000c0348019006200ec01f89e703b2026c08a82e70022007c4858209079e010c2d7820d184100fe04d854d003e0cb201dc0390066129c00c80670182000c034809b0ad201e437d85b71db2267c1cc82888073006401880670182000c0f580690552187410786f90b9e042c2db831b0052038c07683111db205d40b684cd0a3600e41098229195e325c66880d11e6100e602b897480670024034801900ce000c01980308043076431f809b004100ce04d8033003e010a019c09b022a0b9c080830f065e2b22010c50f05f200ca00cc067000603040f58031021e042c0048069047a0d5c04d809900321ba430b85670b6e3b641498241019e0c6c31f83a902d23c8401f401980ce000c04d8069003e010c00c401f851e0c3402c401980ce000c060803100d200240f5823d151e043c085809b022a004428782f901ba0cb431f803a801300c403380c1000601a400c801f0c4607ac04d828f0012004409d8683039a09a4062802117f201e419686c51a761fa4042870d0dbe07e411d8c210071007e00c80030062019c0608069003d00ee0ec803398ea022200fc1eb051e0024008813b0d060734311809b00422fe42668079006604cc196863f14220764637805a8033000c1aa86230062019c06081eb00d2026c147823d003e043c01d814b017e13e400c80110012129c1ce83a3021603fc35483f11766036460885b70172089c042c2d9034e02143de40c18ef2019a04dc1e90ef101a603380310d720a3c00440319e36019a005cb23070a362a001c0671e3604040528779051e000400586fb018216dc18d8ed902d20c4418682c901961a0c354809b02c20af41d0803102260d8400187bf075e0ea431f8f3f1642129c790806901622fd401f80d30d8a2b34387403f853200fa04dc09b0015034e16c893a81870854362400b8002019c78d8061008a0404596826f001502ce05980e08057153c01540b98c7e143c0ec82f91919024e17c811680cf024c03385d1105500ae35f80e9026200aa059c5b700dd019e5f280668127000451582d512c901be35f814680a3097c0e7824b00a201bc490408981ba016a031c0011659016e59b8a191666152412c404f94c61f92009c013158d0056031809305d9004e1a78a8501ee2ada005c9c514e22c4457d896515c207140bd40018016000400988e88017005405c828f0d4e1564027805b0112002c0f68459185e0dec5f782330dc613dc24e80e68113016c027801501720a3c0448f1b0ef2079c0968083016502de3bc81e71e3604b414780b384fe0d6a044c05b002a02e4147855902c2094c059405b802a02e42ac805b001601ee78d877900c201ea02dc04f0d7a005428d80b9051e000400985590ef2029478d86fb1db2011c785823d00c2016c13f80890622032c05b81c31e8a0e241bf816b06e102de15e86bd016e09e421383a8817b1a9c1478697014a06cc78d404f802a02e402780bb8d7e0a3c37d85b709820494164808704fe13cc0a9404f802a02e414786a70002004c2ac87791e361bec76c85b706360c34188816901960b24341809b0176035403d8c51167626d40cb8777017a030c1d4804f01a6187c59040d380ae010406b89108187197c2ea40bd8c2a18bc1cd40bb81720a3c37d8779063605a476c8001002615640b080310176000c59089750c7e0764681814d1bf5026e37d831b0622032c2798bb680bf043c02f40278ef20a3c01280050d4e052c28782f90616009a012c6bd004901f63df81f0808f1efc78540378f7e061200ac01501721efc081401581723c6c0528779051e000435380130ab200dc0868047002a16bc590812900e62fc41bc8c1f06fe0014095807d1cd635fc0ab40739e3604a435e810d13ea1de414786a7099a01e463b800b000a07b418381a2808f156417f834506de030c0f6401581723c6c01b810d0026000418789f5030602943bc828f0d4e0a6c023847b002a01cc04d857502520de4088824903da04b4095807d17de1b943718f3f189e051476c82cd017a3c9416f81df07e60db417083010f09026e35f80b91e3604344fa8779014a0a3c00086a7002615642ea811103da04b4048863f03b231e408f866b1d5a2d5c04d40739e3604043bc81dd066a19e415a8072808f02e478d8037021a27d40008779051e004c2ac84cd00f2) (ReplayFast.packedGroup 6 0x10c3db40598b7a16e45264057804a00b60168918804b0b3c16a802480a3174400640358de2173401a40498ee238aa023c00114920b444a940459e361f9c3ec4031800200c201acee9068500c641282d110f100b616880308017002c2da85b912c1002e4ae85bd12cd00260588443050e0022002c6f51dce174c02486f51e2a1aa43428aad1dce1fcc78b8051008e214c0bb85d103ba01140058087011a04e476c804f0e4e1f042ef80051482263c48f8b47147d00160ee804f0e4e1ee42b88005036a067c168804312de18a4055400b9e2e002c52582d112b5002e37a8ee70ba23c5c027804702ee077437a8f151e2e0144024802d1dce16bc34387f30e4e1f043dd85df0faa002c1688035126a2d544a1862d129900d601a827b05d1002e2f085df148218b451f8f1f00ee247c005898f096202a2022c6f5008e05dc78a868905463b9c2e88f34800b080c0fd82d100ba00144a684810089013e52782d112c9011e02780471e2e286a023c04f008d014678b8a5705a225ca027c2cf1e2e0a6c018891e80932ab478b8a5305a225a2016c6f51e2a0404016868905460b3c023c2d1123100b637a8ee70ba61bd478a868902020a8c78b8a1b0d3e1fcc520868714ae01244c7810905fa28fc0fe872f076e2a445258a3d005a0d2c19f80470c160f740c6852c80931bd478a868902020a8c78b8a1b0d0e2b540838a3e808f14045244045808a082c1088c98808b325c1118dd2808726d4358874c80831514225809d015900fe2258727015a1f0414585df14c100ee2a280748073257447b82d7123500de5a587bf058100d63058280806707ac0854011802233ac1088e68804f00bc01a8d5c802f001c4ad82d1001b001c0008a4b0066003401280010056293c5a68b4b08e20b2c78c8a530d1213240ee8017054628fc080862d0f4616943938bb114ae1efc4ec400d8002009c01980010096214c0128b4d169600345bf82cb0d121a140f582a30202055401b810b0fda043419f8001147a005c4ec8a3f131e112c0e28190806f04040008377147a005c52b89d914a628fc2dc862d153609f2019c0250063000416a8a1a805b28f42108a56804b000448f4007800e00942be897480570004013c00714b1009600081d10afa0b440008a588047080c4cf40218b9a2d2c34281cc803f295c529862b14a9006608d8119009a0caa00bc00105a22902009c93512e610844ad4011842608a4665400b85a228f2004c1bb18c1001e00081d0800b16d42a285888007103c321400180ce0004022809711d1000603386a7051e000c002800705461de402680010dca0de405082670bb201b40708fe50982013a000c067051e000c00387790d1a0a8c026800b0db61b74002857508f60de416f8f3f059a0024008827f06b60002008c6e3055204340a280711e4a0c840ef836b0f061e1477e900d18722d7423b824503b60aec33382a08003019c0018005000e0a3c1518779009a304c00486dd00010026041806a800f00140018067000e152c07d8778800f019c3bc80a503e2019c0028003051e3c6c02f8c130d4e30bc0f680a3016e0c34000c00100260a94537400580ce000c0028009000d002e3858a1680131de414786bf01361b7436d8f2d0d161b8c23d82a90b6e3b64059806f058a0a8416687ed019a08b4190837305be10141b38f770cf5001e033800500061de4052802b01f500160018067000a1de43718f191db200dc2ea8b2103850016002803700cd001600186bf00ce0a3c35380010ef2029478d8f190baa02ec2db812500de0b245da8017049e001411a809103e204f41988557066e18fc5ab8013001500162498489036e00141218220800b3c3450b838c8007019c052877900060014023810b041e087c09f812e800b000c033828f1e3600943bc80050012043403883750022171407082f504ca001a008c0030d7a019c1478f1b004a1a9c0048129182627d400c8779000a04040008f0b00f61334039822b060e16bc34b8449165a034c23085df0fd630ec06140098006019c1478f1b004a1de4002810118261af40048359002217145ee80bd01ba29ac36d86e50dc61b9c79f81c3059a181464f8d3f018a0a0c1738165008602d4197400980020024009c2d912c90026033800100063c6c03083091826029435389c312c62b7c53782fb0012046415e8ab901e6027c078836e80133c6c60980a5047a009a001c00900ce000c78d8779009a0434085807c8013019c0018779051e3c6c086802d0012031435c86a90d0a1a0c3438101009a27d400c86c50fd21c3401080fd0136007c01183910c0a00c4009808f02fa08ec61040138d8a1fa438687e30f3e004a018c6fb01aa05140194013802601fc16c894c8047043407086c50fd21c343f1879f020213f40e38623004603fc04584cd142e09ac20f8387067a0ec41998a6913f607cc27381c90476308457940218012019c001828f1e36043401686a9018a27d435c80190d8a1f8c3cf81010002034c010807b045607ca010c18500cd00260338003051e3c6c086802d0d720004004826316590026001806713ea1de41478f1b021a00b435c8019009a0004004810b16590066253808700f10026033800313ea3c6c3bc804d051e043401686870d061a1435c800901fa006400f80e1004216bc0d682650dd218fc0ec85b71db2)) (q (ReplayFast.packedGroup 5 0x11a007c00b0002006c00682d305a225d400185d1002e04e400283a302de006400f801100123e8c32184cb038209241ce84c9094e214c2d78183075a07b4014801d18ba03bc00a800f05d607745a0823914ca1924009829e803f0014264832b0fce0a4402181e704ba0bcc3fc81950275006e00682d305a20ba44ba4019801a0b4c168897505d20034000800305a60b444ba80050992174437a885300160024057828904e2014c022801b032e01c400c4017801a0b4c1688f1912e9004600682d305a2304c4ba400b801a0b4c16889751e320094001802d000a129c37a800d05a2304c2e884c909960084604892b001a0a3436c8009001a0b444b9800d05a20ce44a6896912ca250c003c6b30081000e0068003055e081c10982d1004a000400381271b9e3ca41538918800f003400182ab0416084c02b8007002208bc73f4007800e06f400083130e061f9a003c00d00060abc108820b0426377c1178ca48007000c00682d305a20c6c37a89748007001c032899f033a08a4004800d05a238ac0118b4b002e007c73880df05120924001825b1aae00bc00540038062001c114800900ca267c0118b4d000206745a58017003e39c400182b901be219473182730512092428d86b70d1238ac064831500aa2cbc680812105b634a407c8e7505320fcc0d48200803f146c71585251de239d2005c1a103721bf40c38e12800f001c0058cd6800f001c005c00d05a60b444ba86f500ae3b641654007801a00040038011055a325c0118b4b0d6e04e402b4007801a0b4c168897516961adc342899f195e2d34004800d05a2009448c8007002e002c02581550396280401e80c6801300341688001003e015c37c80230b8e174c101800905961b4c4b481fb004e335c2da804e804f00ac006802300ae001426482d10b8e174c6068689054625a40fd800104060b2c37c8009003e01343df81970d0600dc3e18361012a060c1148027009100ae006802300ae3c6416885c70ba625a40fd82cb0df2002436980010272080c64b82291ba9008e00682d3057d008602d8318803f003416982d1004a000437c8975123200842e385cd006a30341318853002e00cc76c86890546008c080810d04f624040028c0d0d0a1fb419f84c902b2129c0ee8913128624d42328167010100360158001003e00342e98a56803f00ec32380570002304c002800d099613242e88a3f149628f401f801f014e263c112835c807f000400284cb1e32304c264800d0ba2015c5298a410d5e293c3048a3f123e30242d7831d0fae194c10b834b007d00ee00080511e32304c0028059094e132451f8a53149e00ec520405b8656) (ReplayFast.packedGroup 3 0x300021c42001c025005a002c001800d05a60b44000801712ea04e400285d10746132c0b780190036007c0e08007136a0022003c00b0002006c00682d305a225d400185d1002e04e400283a302de006400f84cb0382001c004cc5d0029001e007800d05a20b4c4ba80030ba2000400b8139000a0e8c0b780190036007c495828d0db2002c18981b90992132c6048339094e0044004825b002600e40e988f311e223e400388fc8027006400d825d03ce003c00880090016000400682d305a225d400185d1002e04e400283a302de007c7d186430996132436386a7020204640d2837d0762256c4a689430f4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30606 : (runProg 6 (evenMask 217) (s30606,get4 s30606 0) p30606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h81 h84 h87 h94 h96 h100 h109 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z966 u81 81) u84 84) u87 87),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R (R Z966 u81 81) u84 84) u87 87),(R (R (R Z966 u81 81) u84 84) u87 87)⟩,⟨(R u7 Z1993 7),Z6400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2774 62),(R Z7295 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z267,(R Z4392 u109 109),Z267,Z267⟩,⟨(R u96 Z1222 96),Z5714,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,Z6717,Z2198,Z2198⟩,⟨(R u121 Z2953 121),Z7707,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R (R (R Z4750 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R Z1521 u32 32),(R Z5832 u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2402,Z6882,Z2402,Z2402⟩,Z3320⟩,⟨⟨(R Z651 u109 109),Z4934,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u100 Z1847 100),Z6076,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2630,Z7061,Z2630,Z2630⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4042 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),Z5380,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2044,Z6472,Z2044,Z2044⟩,⟨(R u126 Z2813 126),Z7387,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4568,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5751 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2239,Z6760,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7789,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R Z4815 u76 76),Z493,Z493⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,⟨Z2459,Z6899,Z2459,Z2459⟩,Z3376⟩,⟨⟨Z705,Z5008,Z705,Z705⟩,⟨(R u100 Z1863 100),Z6168,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2658,Z7112,Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4108,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1072 u81 81) u87 87),(R (R Z5480 u63 63) u127 127),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R u100 Z2074 100),Z6584,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7469 u80 80),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,Z5784,Z1387,Z1387⟩,⟨(R u100 Z2273 100),Z6803,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3071,Z7837,Z3071,Z3071⟩⟩,⟨⟨Z548,(R Z4866 u76 76),Z548,Z548⟩,⟨Z1729,Z5906,Z1729,Z1729⟩,⟨(R Z2506 u80 80),Z6928,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3443⟩,⟨⟨(R u71 Z751 71),(R (R Z5041 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z6240,Z1897,Z1897⟩,⟨(R u20 Z2684 20),(R Z7193 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z5552,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2159,Z6664,Z2159,Z2159⟩,⟨Z2923,Z7499,Z2923,Z2923⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4720 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1455,(R (R Z5806 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u62 Z2354 62),Z6824,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u28 Z566 28),(R Z4891 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1763,Z6016,Z1763,Z1763⟩,⟨Z2585,Z7017,Z2585,Z2585⟩,Z3524⟩,⟨⟨(R u20 Z875 20),Z5261,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1954,(R Z6316 u80 80),Z1954,Z1954⟩,⟨Z2732,Z7260,Z2732,Z2732⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3996 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R (R Z5302 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2007 71),Z6420,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2783 62),(R Z7302 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z287,Z4408,Z287,Z287⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5725 u109 109),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2219,Z6726,Z2219,Z2219⟩,⟨(R u121 Z2957 121),Z7718,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R Z4774 u76 76),Z459,Z459⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),(R Z6886 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3328⟩,⟨⟨Z655,(R (R Z4951 u63 63) u127 127),Z655,Z655⟩,⟨(R u100 Z1851 100),Z6100,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2637,(R Z7068 u80 80),Z2637,Z2637⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z5402 u63 63) u127 127),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2054,Z6488,Z2054,Z2054⟩,⟨Z2825,(R Z7398 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4584,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5759,Z1341,Z1341⟩,⟨Z2243,Z6766,Z2243,Z2243⟩,⟨Z3018,Z7812,Z3018,Z3018⟩⟩,⟨⟨Z517,(R Z4824 u76 76),Z517,Z517⟩,⟨(R u1 Z1674 1),Z5860,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2475 u64 64),Z6909,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3384⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1867 100),Z6184,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2663,Z7158,Z2663,Z2663⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1076,Z1076⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z2881,(R Z7474 u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4670 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u92 92),(R (R Z5788 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2282 100),Z6807,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3118,Z7844,Z3118,Z3118⟩⟩,⟨⟨(R u28 Z552 28),(R Z4873 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1740 100),Z5956,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2518 57),(R Z6935 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3449⟩,⟨⟨(R Z779 u32 32),(R (R Z5053 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1920,Z6260,Z1920,Z1920⟩,⟨(R u100 Z2698 100),(R Z7200 u80 80),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4292,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5562 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2169,Z6684,Z2169,Z2169⟩,⟨Z2928,Z7603,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4732 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z5814,Z1464,Z1464⟩,⟨(R u62 Z2362 62),Z6850,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3201 126)⟩,⟨⟨Z606,(R (R (R Z4897 u63 63) u76 76) u127 127),Z606,Z606⟩,⟨(R Z1788 u36 36),Z6029,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2602,Z7026,Z2602,Z2602⟩,Z3550⟩,⟨⟨Z908,Z5266,Z908,Z908⟩,⟨Z1972,(R Z6336 u80 80),Z1972,Z1972⟩,⟨Z2743,Z7270,Z2743,Z2743⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4014 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5308,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u71 Z2016 71),Z6436,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),(R Z7306 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,(R Z4524 u109 109),Z294,Z294⟩,⟨(R u121 Z1268 121),(R (R Z5737 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6734,Z2226,Z2226⟩,⟨(R u121 Z2961 121),Z7725,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,(R Z4782 u76 76),Z483,Z483⟩,⟨(R u96 Z1585 96),(R (R Z5842 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2449 u109 109),Z6890,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3341⟩,⟨⟨Z678,(R Z4971 u109 109),Z678,Z678⟩,⟨(R u100 Z1855 100),Z6120,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2645,(R Z7076 u80 80),Z2645,Z2645⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5416 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u100 Z2061 100),Z6512,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2850 u63 63),(R Z7436 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4618 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1352,Z1352⟩,⟨Z2249,(R Z6788 u80 80),Z2249,Z2249⟩,⟨(R u57 Z3033 57),Z7821,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,(R Z4854 u76 76),Z535,Z535⟩,⟨(R u65 Z1695 65),Z5866,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2481,Z6915,Z2481,Z2481⟩,Z3390⟩,⟨⟨(R u7 Z722 7),(R (R Z5028 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z6208,Z1871,Z1871⟩,⟨Z2667,(R Z7173 u80 80),Z2667,Z2667⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z5499,Z1102,Z1102⟩,⟨(R u57 Z2095 57),Z6632,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2899 u64 64),(R Z7482 u80 80),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z5794 u109 109),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2304,Z6813,Z2304,Z2304⟩,⟨(R Z3123 u92 92),Z7851,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4879 u76 76) u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1746,Z5976,Z1746,Z1746⟩,⟨(R u121 Z2544 121),(R Z6942 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3470⟩,⟨⟨(R Z784 u32 32),Z5201,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨(R u100 Z2706 100),Z7215,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4316,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z6700,Z2183,Z2183⟩,⟨(R u57 Z2938 57),Z7625,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u94 94),(R Z5819 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2368 62),Z6863,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3301 126)⟩,⟨⟨Z620,(R Z4901 u76 76),Z620,Z620⟩,⟨(R u100 Z1792 100),Z6036,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2611,Z7039,Z2611,Z2611⟩,Z3610⟩,⟨⟨(R (R Z913 u81 81) u84 84),Z5270,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z1976,Z6352,Z1976,Z1976⟩,⟨Z2761,Z7283,Z2761,Z2761⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),(R (R Z5312 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2022 71),Z6452,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2806 126),Z7379,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z298,Z4540,Z298,Z298⟩,⟨(R u121 Z1280 121),Z5743,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6753,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7777,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4798 u63 63) u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5849 u63 63) u127 127),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6895,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3359⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5004 u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1859 100),Z6144,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2652,Z7082,Z2652,Z2652⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,Z5459,Z1047,Z1047⟩,⟨(R u100 Z2069 100),Z6532,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2857,(R Z7442 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R Z4632 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,Z5777,Z1381,Z1381⟩,⟨Z2258,Z6793,Z2258,Z2258⟩,⟨(R u121 Z3048 121),Z7827,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4861 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u80 80),Z6920,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3425⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1888,Z6224,Z1888,Z1888⟩,⟨(R u20 Z2673 20),Z7186,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R (R Z5508 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u121 Z2123 121),Z6648,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2911,(R Z7488 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4707 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5799,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2316,Z6817,Z2316,Z2316⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z560 28),(R Z4887 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1753 100),Z5996,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3503⟩,⟨⟨(R u1 Z828 1),(R (R Z5221 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1931,(R Z6296 u80 80),Z1931,Z1931⟩,⟨Z2722,Z7242,Z2722,Z2722⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4367 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5584,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z6712,Z2188,Z2188⟩,⟨(R u57 Z2945 57),Z7632,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4746 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),(R Z5826 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z6872,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z646,Z4927,Z646,Z646⟩,⟨(R u100 Z1799 100),Z6052,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2620,Z7051,Z2620,Z2620⟩,Z3632⟩,⟨⟨(R u20 Z924 20),(R Z5287 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1986 7),Z6380,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2769,Z7290,Z2769,Z2769⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3984 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5292,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1995 7),Z6404,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),(R Z7298 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,Z4396,Z268,Z268⟩,⟨(R u96 Z1223 96),Z5715,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2200,Z6718,Z2200,Z2200⟩,⟨(R u121 Z2954 121),Z7708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z452,(R Z4768 u76 76),Z452,Z452⟩,⟨Z1553,(R Z5833 u109 109),Z1553,Z1553⟩,⟨Z2405,Z6883,Z2405,Z2405⟩,Z3321⟩,⟨⟨Z652,Z4935,Z652,Z652⟩,⟨(R u100 Z1848 100),Z6080,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z5381 u63 63) u127 127),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z2051 u36 36),Z6476,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 Z2815 126),Z7390,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4572,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5752 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2240,Z6761,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7799,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z503,(R (R Z4818 u76 76) u109 109),Z503,Z503⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6900,Z2461,Z2461⟩,Z3378⟩,⟨⟨(R u7 Z707 7),Z5009,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1864 100),Z6172,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2660,Z7152,Z2660,Z2660⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u87 87),(R Z5483 u109 109),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u100 Z2075 100),Z6588,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7470 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4652,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1388 u92 92),(R (R Z5785 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2276 100),Z6804,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u28 Z3091 28),Z7838,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z549 28),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1734 u36 36),Z5910,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,(R Z6932 u80 80),Z2507,Z2507⟩,Z3445⟩,⟨⟨(R Z754 u80 80),Z5045,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1903,Z6244,Z1903,Z1903⟩,⟨Z2693,(R Z7197 u80 80),Z2693,Z2693⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4284 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5558 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2161,Z6668,Z2161,Z2161⟩,⟨Z2925,Z7576,Z2925,Z2925⟩⟩,⟨⟨Z387,Z4724,Z387,Z387⟩,⟨Z1458,Z5807,Z1458,Z1458⟩,⟨(R u62 Z2356 62),Z6827,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 Z3195 126)⟩,⟨⟨Z599,(R Z4892 u76 76),Z599,Z599⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨Z2586,Z7020,Z2586,Z2586⟩,Z3530⟩,⟨⟨(R u20 Z877 20),Z5263,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1955,(R Z6324 u80 80),Z1955,Z1955⟩,⟨Z2735,Z7263,Z2735,Z2735⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4008 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5303,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u71 Z2010 71),Z6424,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2786 62),(R Z7303 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z288,Z4416,Z288,Z288⟩,⟨Z1235,Z5733,Z1235,Z1235⟩,⟨Z2220,Z6731,Z2220,Z2220⟩,⟨(R u121 Z2958 121),Z7719,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z461,(R Z4775 u76 76),Z461,Z461⟩,⟨(R Z1579 u63 63),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2432,Z6887,Z2432,Z2432⟩,Z3333⟩,⟨⟨Z657,Z4955,Z657,Z657⟩,⟨(R u100 Z1852 100),Z6104,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2640,(R Z7069 u80 80),Z2640,Z2640⟩,Z3665⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4058,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,(R (R Z5407 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z6492,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,(R Z7421 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4586 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1346 28),(R (R Z5760 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z6772,Z2245,Z2245⟩,⟨(R u57 Z3020 57),Z7814,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,(R (R (R Z4825 u63 63) u76 76) u127 127),Z518,Z518⟩,⟨(R u1 Z1675 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2477 u64 64),Z6911,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3385⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1868 100),Z6188,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2664,Z7163,Z2664,Z2664⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4224 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5493 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,(R Z7478 u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z340 7),Z4676,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u92 92),(R Z5789 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2285 100),Z6809,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3119 u92 92),Z7845,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z553,(R Z4874 u76 76),Z553,Z553⟩,⟨(R u100 Z1741 100),Z5964,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2535 121),(R Z6939 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3452⟩,⟨⟨Z780,Z5054,Z780,Z780⟩,⟨(R Z1921 u109 109),Z6264,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u100 Z2700 100),(R Z7201 u80 80),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3803⟩⟩,⟨⟨⟨Z194,Z4296,Z194,Z194⟩,⟨(R u7 Z1137 7),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,Z6688,Z2175,Z2175⟩,⟨Z2929,Z7612,Z2929,Z2929⟩⟩,⟨⟨(R u1 Z405 1),(R Z4734 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,(R (R Z5815 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u62 Z2364 62),Z6854,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3202 126)⟩,⟨⟨Z609,(R Z4898 u76 76),Z609,Z609⟩,⟨(R Z1789 u36 36),Z6030,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2605,Z7029,Z2605,Z2605⟩,Z3603⟩,⟨⟨Z910,(R (R Z5267 u63 63) u127 127),Z910,Z910⟩,⟨Z1973,(R Z6340 u80 80),Z1973,Z1973⟩,⟨Z2744,Z7276,Z2744,Z2744⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4018 u76 76) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z5309 u63 63) u127 127),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u71 Z2018 71),Z6440,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),Z7330,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z295,Z4528,Z295,Z295⟩,⟨(R u121 Z1271 121),Z5739,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6749 u80 80),Z2230,Z2230⟩,⟨(R u121 Z2962 121),Z7727,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z485,(R (R (R Z4783 u63 63) u76 76) u127 127),Z485,Z485⟩,⟨(R (R Z1605 u87 87) u127 127),Z5843,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6892,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3351⟩,⟨⟨Z683,Z4975,Z683,Z683⟩,⟨(R u100 Z1856 100),Z6124,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2646,(R Z7077 u80 80),Z2646,Z2646⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R Z5417 u63 63) u127 127),Z1038,Z1038⟩,⟨(R u100 Z2062 100),Z6516,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2851 u63 63),(R Z7438 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4619 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5771,Z1358,Z1358⟩,⟨Z2252,(R Z6789 u80 80),Z2252,Z2252⟩,⟨(R u57 Z3034 57),Z7822,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,(R Z4855 u76 76),Z538,Z538⟩,⟨(R u65 Z1698 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R Z6917 u80 80),Z2485,Z2485⟩,Z3413⟩,⟨⟨(R u7 Z723 7),(R Z5031 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,Z6212,Z1873,Z1873⟩,⟨Z2668,Z7177,Z2668,Z2668⟩,Z3760⟩⟩,⟨⟨⟨Z87,Z4236,Z87,Z87⟩,⟨Z1103,(R (R Z5502 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2900 u64 64),(R Z7483 u80 80),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4696,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2308,Z6814,Z2308,Z2308⟩,Z3124⟩,⟨⟨Z557,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z557,Z557⟩,⟨(R u100 Z1749 100),Z5980,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2547 121),(R Z6944 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3471⟩,⟨⟨(R u1 Z814 1),(R (R Z5207 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,⟨(R u100 Z2709 100),Z7216,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4352,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5577,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z6704,Z2185,Z2185⟩,⟨(R u57 Z2939 57),Z7629,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4742 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u94 94),(R Z5820 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2386 126),Z6866,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3302 126)⟩,⟨⟨Z621,(R (R (R Z4902 u63 63) u76 76) u127 127),Z621,Z621⟩,⟨(R u100 Z1793 100),Z6040,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2612,Z7042,Z2612,Z2612⟩,Z3611⟩,⟨⟨(R (R Z914 u81 81) u84 84),Z5275,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1977,Z6356,Z1977,Z1977⟩,⟨Z2764,Z7285,Z2764,Z2764⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z983 20),(R (R Z5326 u63 63) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2023 71),Z6460,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2807 126),Z7381,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,Z5747,Z1288,Z1288⟩,⟨Z2236,Z6757,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7780,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4807 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5850,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,Z3372⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5005,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1860 100),Z6148,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2655,Z7088,Z2655,Z2655⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z5461,Z1049,Z1049⟩,⟨Z2070,Z6572,Z2070,Z2070⟩,⟨Z2863,(R Z7443 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),(R Z4636 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R (R Z5778 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2261,Z6795,Z2261,Z2261⟩,⟨(R u121 Z3058 121),Z7828,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4862 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1704 65),Z5890,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u80 80),Z6925,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3427⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,Z6228,Z1893,Z1893⟩,⟨(R u20 Z2675 20),Z7187,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5538,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6652,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2913,Z7490,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4708 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z5800,Z1447,Z1447⟩,⟨Z2318,Z6818,Z2318,Z2318⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1754 100),Z6004,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2576,Z6987,Z2576,Z2576⟩,Z3505⟩,⟨⟨(R u1 Z830 1),Z5232,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1937,(R Z6300 u80 80),Z1937,Z1937⟩,⟨Z2723,Z7243,Z2723,Z2723⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4368 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5585 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z7680,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4747 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1510 62),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z6877,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R Z647 u109 109),(R Z4929 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1805,Z6056,Z1805,Z1805⟩,⟨Z2623,Z7054,Z2623,Z2623⟩,Z3635⟩,⟨⟨(R u20 Z926 20),(R Z5288 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1987 7),Z6384,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2770,Z7292,Z2770,Z2770⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3986 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z969 u81 81) u87 87),Z5293,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R u7 Z1996 7),Z6408,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),(R Z7300 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,Z4400,Z269,Z269⟩,⟨Z1224,(R (R Z5716 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2206,Z6723,Z2206,Z2206⟩,⟨(R u121 Z2955 121),Z7714,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4770 u76 76),Z453,Z453⟩,⟨(R Z1574 u32 32),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2425 u63 63),Z6884,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3322⟩,⟨⟨Z653,Z4946,Z653,Z653⟩,⟨(R u100 Z1849 100),Z6084,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2633,Z7063,Z2633,Z2633⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u20 Z988 20) 28),(R (R Z5389 u63 63) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R Z2052 u36 36),Z6480,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2816 126),Z7393,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4576,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1339 u94 94),Z5754,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,Z6762,Z2241,Z2241⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7802,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,(R Z4819 u76 76),Z514,Z514⟩,⟨(R u1 Z1666 1),Z5857,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6904,Z2463,Z2463⟩,Z3380⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1865 100),(R Z6176 u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2661,Z7153,Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4120 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u81 81),(R Z5484 u109 109),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2076,Z6592,Z2076,Z2076⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7472 u80 80),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4656,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1389 u92 92),Z5786,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2279 100),Z6805,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3092 u64 64),Z7842,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z550,(R Z4869 u76 76),Z550,Z550⟩,⟨(R Z1735 u36 36),Z5918,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),(R Z6933 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3446⟩,⟨⟨Z771,(R (R Z5046 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1918 u109 109),Z6248,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u100 Z2695 100),(R Z7198 u80 80),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3784⟩⟩,⟨⟨⟨Z141,Z4288,Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z5559 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2162,Z6672,Z2162,Z2162⟩,⟨Z2926,Z7584,Z2926,Z2926⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4726 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,(R (R Z5810 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u62 Z2358 62),Z6835,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3197 126)⟩,⟨⟨Z603,(R (R (R Z4893 u63 63) u76 76) u127 127),Z603,Z603⟩,⟨Z1779,Z6024,Z1779,Z1779⟩,⟨Z2596,Z7021,Z2596,Z2596⟩,Z3531⟩,⟨⟨(R u20 Z879 20),Z5264,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1963,(R Z6328 u80 80),Z1963,Z1963⟩,⟨Z2740,Z7266,Z2740,Z2740⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4010 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),(R (R Z5306 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2012 71),Z6428,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2787 62),(R Z7304 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z289,(R (R Z4420 u63 63) u127 127),Z289,Z289⟩,⟨(R u57 Z1248 57),Z5735,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6732,Z2222,Z2222⟩,⟨(R u121 Z2959 121),Z7721,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,(R Z4780 u76 76),Z472,Z472⟩,⟨(R u96 Z1580 96),Z5838,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2434,Z6888,Z2434,Z2434⟩,Z3335⟩,⟨⟨Z663,Z4962,Z663,Z663⟩,⟨(R u100 Z1853 100),Z6108,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2643,(R Z7070 u80 80),Z2643,Z2643⟩,Z3666⟩⟩,⟨⟨⟨Z35,Z4060,Z35,Z35⟩,⟨Z1025,(R (R Z5411 u63 63) u127 127),Z1025,Z1025⟩,⟨(R Z2056 u36 36),Z6500,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2828,(R Z7428 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z319 71),(R Z4590 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1347 28),(R Z5764 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,(R Z6779 u80 80),Z2246,Z2246⟩,⟨(R u57 Z3021 57),Z7817,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4849 u76 76),Z519,Z519⟩,⟨(R u65 Z1692 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),Z6912,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3386⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1869 100),Z6192,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2665,Z7165,Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4228,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5494,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6620,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R Z7479 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4680,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5790 u109 109),Z1393,Z1393⟩,⟨(R Z2291 u76 76),Z6811,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3120 u92 92),Z7849,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1743,Z5968,Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z6940 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3454⟩,⟨⟨(R Z782 u32 32),(R (R Z5056 u63 63) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1922 u109 109),Z6268,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2703,Z7202,Z2703,Z2703⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4300,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z6696,Z2177,Z2177⟩,⟨Z2930,Z7621,Z2930,Z2930⟩⟩,⟨⟨(R u65 Z415 65),(R Z4737 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u94 94),(R (R Z5816 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2365 62),Z6857,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3207 126)⟩,⟨⟨Z615,(R Z4899 u76 76),Z615,Z615⟩,⟨(R Z1790 u36 36),Z6031,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2607,Z7037,Z2607,Z2607⟩,Z3606⟩,⟨⟨(R (R Z911 u81 81) u84 84),Z5268,(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨Z1974,(R Z6344 u80 80),Z1974,Z1974⟩,⟨Z2757,Z7278,Z2757,Z2757⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z980 20),Z5310,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2019 71),Z6444,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2800 126),Z7348,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z296,Z4532,Z296,Z296⟩,⟨(R u121 Z1274 121),Z5740,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z6750,Z2233,Z2233⟩,⟨(R u121 Z2963 121),Z7728,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z486,(R Z4795 u76 76),Z486,Z486⟩,⟨(R u96 Z1641 96),Z5844,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6893,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3353⟩,⟨⟨Z685,Z4976,Z685,Z685⟩,⟨(R u100 Z1857 100),Z6136,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2649,(R Z7078 u80 80),Z2649,Z2649⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5427,Z1044,Z1044⟩,⟨(R u100 Z2067 100),Z6524,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2852,(R Z7439 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R Z4624 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1359,Z5772,Z1359,Z1359⟩,⟨Z2254,(R Z6790 u80 80),Z2254,Z2254⟩,⟨(R u121 Z3046 121),Z7823,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),Z5869,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2486,Z6918,Z2486,Z2486⟩,Z3422⟩,⟨⟨(R u7 Z725 7),(R Z5032 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z6216,Z1879,Z1879⟩,⟨(R u20 Z2670 20),Z7179,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4240,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5505 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6640,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2904 u64 64),(R Z7484 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5796,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2310,Z6815,Z2310,Z2310⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u28 Z558 28),(R Z4883 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1750 100),Z5984,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2550 121),Z6968,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3472⟩,⟨⟨(R u1 Z817 1),Z5211,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1926,Z6288,Z1926,Z1926⟩,⟨(R Z2714 u84 84),Z7225,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4362,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z6705,Z2186,Z2186⟩,⟨(R u57 Z2940 57),Z7630,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4744 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R Z5821 u109 109),Z1499,Z1499⟩,⟨(R u126 Z2388 126),Z6868,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z623,(R (R (R Z4903 u63 63) u76 76) u127 127),Z623,Z623⟩,⟨(R u100 Z1794 100),(R Z6044 u80 80),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩,Z3613⟩,⟨⟨(R Z915 u81 81),Z5283,(R Z915 u81 81),(R Z915 u81 81)⟩,⟨(R u7 Z1981 7),Z6368,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2766,Z7287,Z2766,Z2766⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4036 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5339 u63 63) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2024,Z6464,Z2024,Z2024⟩,⟨(R u126 Z2809 126),Z7382,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4552 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1302 28),Z5748,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,Z6758,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7782,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4809 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z5851 u63 63) u127 127),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2456,Z6897,Z2456,Z2456⟩,Z3373⟩,⟨⟨(R Z703 u94 94),Z5006,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1861 100),Z6152,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2656,Z7090,Z2656,Z2656⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R (R Z5463 u63 63) u127 127),Z1058,Z1058⟩,⟨Z2072,Z6576,Z2072,Z2072⟩,⟨(R Z2872 u127 127),(R Z7456 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1385,Z5779,Z1385,Z1385⟩,⟨Z2269,Z6798,Z2269,Z2269⟩,⟨(R u121 Z3059 121),Z7829,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,(R Z4864 u76 76),Z545,Z545⟩,⟨Z1706,(R Z5894 u80 80),Z1706,Z1706⟩,⟨(R Z2504 u80 80),Z6926,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3430⟩,⟨⟨(R u71 Z748 71),Z5039,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z6232,Z1894,Z1894⟩,⟨(R u20 Z2679 20),(R Z7188 u80 80),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4254,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R (R Z5541 u63 63) u127 127),Z1115,Z1115⟩,⟨(R Z2131 u109 109),Z6656,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2914,Z7496,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),Z4712,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1449,(R (R Z5801 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2348,Z6822,Z2348,Z2348⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z564,(R Z4889 u76 76),Z564,Z564⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨Z2581,Z7014,Z2581,Z2581⟩,Z3519⟩,⟨⟨Z864,Z5233,Z864,Z864⟩,⟨Z1950,(R Z6304 u80 80),Z1950,Z1950⟩,⟨Z2729,Z7245,Z2729,Z2729⟩,Z3833⟩⟩,⟨⟨⟨Z247,Z4380,Z247,Z247⟩,⟨(R u20 Z1195 20),(R (R Z5586 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2194,Z6715,Z2194,Z2194⟩,⟨(R u121 Z2949 121),Z7684,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4748 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1519 62),(R Z5828 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2394 126),Z6878,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3318⟩,⟨⟨(R Z649 u109 109),Z4930,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1817,Z6060,Z1817,Z1817⟩,⟨Z2625,Z7055,Z2625,Z2625⟩,Z3642⟩,⟨⟨Z943,(R Z5289 u109 109),Z943,Z943⟩,⟨(R u7 Z1990 7),Z6392,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2771,(R Z7293 u80 80),Z2771,Z2771⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3990 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5301,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),(R Z7301 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,Z4406,Z270,Z270⟩,⟨(R u96 Z1228 96),(R Z5717 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨(R u121 Z2956 121),Z7716,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4773 u76 76),Z456,Z456⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5835 u109 109),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2426 u63 63),Z6885,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3326⟩,⟨⟨Z654,Z4950,Z654,Z654⟩,⟨(R u100 Z1850 100),Z6092,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2635,Z7064,Z2635,Z2635⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z989 20),Z5397,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2053 u36 36),Z6484,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2818 126),Z7394,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4582,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5758,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2242,(R Z6764 u80 80),Z2242,Z2242⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7807,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z515,(R Z4823 u76 76),Z515,Z515⟩,⟨(R u1 Z1672 1),Z5858,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6906,Z2472,Z2472⟩,Z3382⟩,⟨⟨(R u7 Z713 7),(R (R Z5011 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1866 100),Z6180,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2662,Z7156,Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4190,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z5485 u109 109),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2080,Z6596,Z2080,Z2080⟩,⟨Z2878,(R Z7473 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),Z4660,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1390 u92 92),(R (R Z5787 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2280,Z6806,Z2280,Z2280⟩,⟨Z3105,Z7843,Z3105,Z3105⟩⟩,⟨⟨Z551,(R Z4870 u76 76),Z551,Z551⟩,⟨(R u100 Z1739 100),Z5930,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2512 57),(R Z6934 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3447⟩,⟨⟨Z773,(R (R Z5050 u63 63) u127 127),Z773,Z773⟩,⟨(R Z1919 u109 109),Z6252,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2697,(R Z7199 u80 80),Z2697,Z2697⟩,Z3787⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4290,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R Z5561 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z6680,Z2166,Z2166⟩,⟨Z2927,Z7586,Z2927,Z2927⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5813 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z6837,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3198 126)⟩,⟨⟨Z605,(R Z4895 u76 76),Z605,Z605⟩,⟨(R Z1787 u36 36),Z6028,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2599,Z7024,Z2599,Z2599⟩,Z3534⟩,⟨⟨Z907,Z5265,Z907,Z907⟩,⟨Z1971,(R Z6332 u80 80),Z1971,Z1971⟩,⟨Z2741,Z7267,Z2741,Z2741⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4012 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),Z5307,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2013 71),Z6432,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),(R Z7305 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z293,Z4516,Z293,Z293⟩,⟨(R u121 Z1265 121),Z5736,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,(R Z6733 u80 80),Z2224,Z2224⟩,⟨(R u121 Z2960 121),Z7723,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z476,(R Z4781 u76 76),Z476,Z476⟩,⟨(R u96 Z1582 96),Z5841,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6889,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3337⟩,⟨⟨Z675,(R (R Z4965 u63 63) u127 127),Z675,Z675⟩,⟨(R u100 Z1854 100),(R Z6112 u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2644,(R Z7075 u80 80),Z2644,Z2644⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R Z5414 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u100 Z2057 100),Z6508,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2848,(R Z7429 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),Z4614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1349 28),(R Z5766 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2248,(R Z6780 u80 80),Z2248,Z2248⟩,⟨(R u57 Z3032 57),Z7819,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,(R Z4852 u76 76),Z531,Z531⟩,⟨(R u65 Z1694 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2480 u64 64),Z6914,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3388⟩,⟨⟨(R u7 Z720 7),(R (R Z5020 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1870 100),Z6200,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2666,Z7168,Z2666,Z2666⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4230,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R (R Z5498 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u57 Z2093 57),Z6628,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2897,(R Z7481 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z342 7),Z4684,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5792 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2299,Z6812,Z2299,Z2299⟩,⟨(R Z3121 u92 92),Z7850,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z555,(R (R Z4876 u76 76) u109 109),Z555,Z555⟩,⟨Z1744,(R Z5972 u80 80),Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z6941 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3469⟩,⟨⟨(R Z783 u32 32),Z5198,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1923 u109 109),Z6272,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u100 Z2704 100),Z7213,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4310 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5575,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z6697,Z2180,Z2180⟩,⟨(R u57 Z2935 57),Z7622,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4740 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),(R Z5818 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2367 62),Z6858,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z618,(R (R (R Z4900 u63 63) u76 76) u127 127),Z618,Z618⟩,⟨Z1791,Z6032,Z1791,Z1791⟩,⟨Z2608,(R Z7038 u80 80),Z2608,Z2608⟩,Z3609⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R Z5269 u109 109),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1975,(R Z6348 u80 80),Z1975,Z1975⟩,⟨Z2758,Z7281,Z2758,Z2758⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z5311 u63 63) u127 127),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u71 Z2021 71),Z6448,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2803 126),Z7349,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z297,Z4536,Z297,Z297⟩,⟨(R u121 Z1277 121),Z5741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,Z6751,Z2234,Z2234⟩,⟨(R u121 Z2964 121),Z7731,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4797 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R (R Z5846 u63 63) u127 127),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2452 u127 127),Z6894,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3355⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4977,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1858 100),Z6140,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2651,(R Z7080 u80 80),Z2651,Z2651⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4090 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5430 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u100 Z2068 100),Z6528,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2854,(R Z7440 u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z327 71),(R Z4628 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,(R (R Z5773 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2255,(R Z6791 u80 80),Z2255,Z2255⟩,⟨(R u121 Z3047 121),Z7825,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4859 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2501,Z6919,Z2501,Z2501⟩,Z3424⟩,⟨⟨(R u71 Z742 71),(R Z5034 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,Z6220,Z1885,Z1885⟩,⟨Z2671,Z7183,Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4244,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R Z5507 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6644,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2910,(R Z7485 u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4706 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5798,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2313,Z6816,Z2313,Z2313⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z559,(R Z4885 u76 76),Z559,Z559⟩,⟨(R u100 Z1752 100),Z5988,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2556 u81 81),Z6969,(R Z2556 u81 81),(R Z2556 u81 81)⟩,Z3501⟩,⟨⟨(R u1 Z823 1),Z5219,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6292,Z1928,Z1928⟩,⟨Z2719,Z7236,Z2719,Z2719⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4366 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5583 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z6708,Z2187,Z2187⟩,⟨(R u57 Z2942 57),Z7631,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4745 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1507 62),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2390 126),Z6869,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3304 126)⟩,⟨⟨Z625,Z4921,Z625,Z625⟩,⟨(R u100 Z1797 100),Z6048,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2619,Z7050,Z2619,Z2619⟩,Z3620⟩,⟨⟨Z917,(R Z5285 u109 109),Z917,Z917⟩,⟨(R u7 Z1984 7),Z6376,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2767,Z7288,Z2767,Z2767⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z5372 u63 63) u127 127),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2030,Z6468,Z2030,Z2030⟩,⟨(R u126 Z2812 126),Z7384,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4564,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1322,Z5750,Z1322,Z1322⟩,⟨Z2238,Z6759,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7787,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4812 u63 63) u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R Z5852 u63 63) u127 127),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2458,Z6898,Z2458,Z2458⟩,Z3375⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5007,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1862 100),Z6160,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2657,Z7092,Z2657,Z2657⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z5472 u63 63) u127 127),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R u100 Z2073 100),Z6580,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7468 u80 80),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z334,(R (R (R Z4646 u63 63) u109 109) u127 127),Z334,Z334⟩,⟨Z1386,(R (R Z5782 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u100 Z2270 100),Z6801,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3060 121),Z7835,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z547,(R Z4865 u76 76),Z547,Z547⟩,⟨Z1712,Z5902,Z1712,Z1712⟩,⟨(R Z2505 u80 80),Z6927,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3441⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1895,(R Z6236 u80 80),Z1895,Z1895⟩,⟨(R u20 Z2681 20),(R Z7191 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4272,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5549,Z1118,Z1118⟩,⟨Z2157,Z6660,Z2157,Z2157⟩,⟨Z2917,Z7498,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z370 71),Z4716,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1450,Z5805,Z1450,Z1450⟩,⟨(R u62 Z2351 62),Z6823,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u28 Z565 28),(R Z4890 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1758,Z6012,Z1758,Z1758⟩,⟨Z2582,Z7016,Z2582,Z2582⟩,Z3521⟩,⟨⟨(R u20 Z868 20),Z5258,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1951,(R Z6308 u80 80),Z1951,Z1951⟩,⟨Z2731,Z7246,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨Z263,Z4384,Z263,Z263⟩,⟨(R Z1206 u32 32),Z5711,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,(R Z6716 u80 80),Z2196,Z2196⟩,⟨(R u121 Z2950 121),Z7703,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,(R Z4749 u76 76),Z436,Z436⟩,⟨(R u62 Z1520 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,Z6880,Z2401,Z2401⟩,Z3319⟩,⟨⟨(R Z650 u109 109),Z4931,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1846 100),Z6068,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,Z7056,Z2629,Z2629⟩,Z3644⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u87 87),(R Z5290 u109 109),(R (R (R Z964 u81 81) u84 84) u87 87),(R (R (R Z964 u81 81) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z6396,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2772,(R Z7294 u80 80),Z2772,Z2772⟩,(R Z3974 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30606 ok30606)
