import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s44494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7305739406784581795878) (lf 90117)) (node (lf 14966579355) (lf 13691076684) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 1117010363385905238) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 675614716265152520) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 109960357789828) (lf 900805696709787676) (lf 107759119499332) (lf 109960357789828)) (node (lf 102815948431523) (lf 1026915279752134700) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 1130522262853320712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332567638062) (lf 8781623031379431981064) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715081) (lf 9329164378) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 1035940071326974006) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1130525562596212762) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 7969714097152671875092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972959241) (lf 85770363551772) (lf 5972959241) (lf 5972959241)) (node (lf 1548461) (lf 1117002666804461640) (lf 1548461) (lf 1548461)) (node (lf 8120901705) (lf 1130512370469748792) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 7305766419586253045782) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335429) (lf 3490135) (lf 972868785957175334) (lf 1335429)) (node (lf 6644097059) (lf 15435874394) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 126452293746778) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 8191075019440519381000) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 16107044871) (lf 1071975465952673872) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 7527172400960118521908) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1130514566540247052) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 8191020978444014092300) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 10469425180) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 8456503350) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1130494776941264932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523604031) (lf 7969822183543728963604) (lf 8523604031) (lf 8523604031))) (node (node (lf 87421711769747) (lf 136350985551916) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 1080973870188331080) (lf 105015844126878) (lf 105015844126878)) (node (lf 121510263619740) (lf 1130525565414785092) (lf 121510263619740) (lf 121510263619740)) (node (lf 3309863) (lf 8191264178321450680342) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 7453340390867895566392) (lf 2483101701)) (node (lf 99517413499043) (lf 131956831289446) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 8456585312) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7969759126551875895304) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 900822189384204346) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1080962874132348980) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 137998642053140) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7969714092754625363980) (lf 2007219) (lf 2007219))) (node (node (lf 810733704834072708) (lf 9150359765465805717532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772698647) (lf 8855355991966666555450) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1130500274633703462) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 999880488116797460) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 14362001462) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 1130525566756962392) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424565) (lf 828746999200677914) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 999900278654894136) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 837764094731173932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 1117024657439916144) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 882780299124572168) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 112159515197516) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1116991672091082804) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192777) (lf 1130522263792844822) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 972854491232206860) (lf 2023543) (lf 2023543))) (node (node (lf 2214780949) (lf 954848891365916700) (lf 2214780949) (lf 2214780949)) (node (lf 1414162721943142426) (lf 102263037968442) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106603593) (lf 1130512369530224682) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 8191093041535610290198) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 116555346870356) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 5682263782215928414216) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7969759141945038684196) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 8191183122324250886182) (lf 286727)) (node (lf 8191210140627843104918) (lf 117661971955796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 117656200757334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273482279) (lf 8781325793804024987656) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 106507) (lf 11543863340) (lf 972886377069412422) (lf 106507)) (node (lf 837764100167843978) (lf 94566456492076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113263389532298) (lf 1103463281961631756) (lf 113263389532298) (lf 113263389532298)) (node (lf 131957436235982) (lf 5903624713299868942348) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1204243) (lf 131950724382816) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 117653784674358) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522515988) (lf 1130494776672829472) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905573990584) (lf 6493992585651732906004) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1269787) (lf 11543167020) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1080973869248675912) (lf 12684992669) (lf 12684992669)) (node (lf 136903762026697) (lf 1130534360702631992) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326235) (lf 855766399552307222) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3473755) (lf 855777394668585002) (lf 1335431)) (node (lf 15235063971) (lf 1032282) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 136347898544218) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071983720075411622) (lf 7453223270889304653832) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95118293049477) (lf 1138814) (lf 1071975465952804952) (lf 95118293049477)) (node (lf 103915728511141) (lf 900818889976905780) (lf 103915728511141) (lf 103915728511141)) (node (lf 990904631520952460) (lf 1130534357749841932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990128) (lf 6272568601973985820684) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3557007381) (lf 116558702215196) (lf 3557007381) (lf 3557007381)) (node (lf 1387137825643986964) (lf 126452293746742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 1130504672546062372) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040497) (lf 7453367392674450538516) (lf 1040497) (lf 1040497))) (node (node (lf 711654513434574986) (lf 116560312827956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819243169) (lf 963882476886474828) (lf 12819243169) (lf 12819243169)) (node (lf 53332690001999) (lf 1130525565549002822) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 1071939182068891670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 855785091249979448) (lf 4630618117)) (node (lf 125906229502117) (lf 16643981418) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1035953267077333092) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 7305739390291907379208) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1187975) (lf 102261024309255) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 98963160825908) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1130488178931875862) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 8781388846397831544844) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 918820090991263772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 102261024571450) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631447) (lf 1130511269750145062) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 6272613643467817746454) (lf 3449251) (lf 3449251))) (node (node (lf 121506572230797) (lf 15435874358) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 1035940072937799756) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 138004682096744) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408183) (lf 84669375315994) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3506547) (lf 999900279326097464) (lf 581639)) (node (lf 1035923583015338118) (lf 8486403088396713525292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 1130488177992351752) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574827) (lf 891787498379329544) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 117654187327499) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 102260621656118) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 1130491477735243802) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 6789077440436839301140) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214780937) (lf 85769021243420) (lf 2214780937) (lf 2214780937)) (node (lf 105015911211163) (lf 918844281589432392) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 1130525563669954602) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 747680006884605974) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 117661166649416) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 1026937271729553492) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 7305577260705321746440) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 882795692287361060) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 7969849215037097885734) (lf 548875)) (node (lf 10625756950164884652048) (lf 14228111444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 126450683084890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 693629114774667272) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 13422878792) (lf 8191327255104513048646) (lf 1155211)) (node (lf 26941055131661) (lf 1080958476085968940) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1130491476795719692) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 6493920523659648335884) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134659219) (lf 126452897923174) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 126450683035702) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 1130507970812559392) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 7969732111551181389844) (lf 2056381) (lf 2056381))) (node (node (lf 50029725442067) (lf 116559775957036) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705583) (lf 1026930674659786824) (lf 69823216705583) (lf 69823216705583)) (node (lf 136354006204616) (lf 138001460625470) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 7969876227838769135638) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3277151) (lf 8781478938181588418608) (lf 1597579)) (node (lf 12013887651) (lf 16107044960) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1117018059967332448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 6789149491433807593480) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 102258474139655) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 918833288486420532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 1130493676355878932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974899) (lf 675616915288408076) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 136347898544182) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130514568150859812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 925793) (lf 7969885233938512265236) (lf 925793) (lf 925793))) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (node (lf 12416589985) (lf 1026932871938179148) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451407) (lf 1130522267282505802) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 999881587628425238) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 882806687403638840) (lf 10000343173)) (node (lf 1026919682631049378) (lf 16644030584) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 1117019159479009382) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545428901930) (lf 8191183105831576469512) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 918844284475113544) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1026919678201331764) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1130496975025029142) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 7969786150348663422988) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 837755298638151708) (lf 5838725143) (lf 5838725143)) (node (lf 8120639543) (lf 102263037837370) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 7969714098252183502870) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 1032246) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 1117004866230616140) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 6051162634893771505672) (lf 6510338129) (lf 6510338129)) (node (lf 3473723) (lf 8781478929385495396384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3187075) (lf 891820483728162884) (lf 1630343)) (node (lf 1400875) (lf 954857685445673004) (lf 1400875) (lf 1400875)) (node (lf 118760746287240) (lf 1130496974085505032) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438324327) (lf 909801896888844296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 9328918618) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497452) (lf 1080966172666970166) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1728595) (lf 1130500273828397082) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8191029990041315360788) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972877321) (lf 85769021292572) (lf 5972877321) (lf 5972877321)) (node (lf 9224227824150619963546) (lf 954873078608461896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769429) (lf 1130512369932877872) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 7969759134248457289750) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 117654187360342) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264581) (lf 666607518621007880) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293511) (lf 8191264186018032074788) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 891803992664358950) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 14362165334) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 8456503386) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 6789122469836043321352) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 786443) (lf 999910174259544138) (lf 1155085)) (node (lf 97318390292645) (lf 837768490630168628) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104516) (lf 1130500272888872972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584211025) (lf 7305577262904345001996) (lf 7584211025) (lf 7584211025))) (node (node (lf 10403111059) (lf 136348502573176) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 126450683084854) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 137999447359520) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 8191102047635353419796) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 125355869110316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070832476190) (lf 1080973869248757832) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558295504352788506) (lf 1130534361105285182) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 8191246163922941165590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 972874283515314224) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 131956697071716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1117019159478976608) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 7969741112153366380552) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647185) (lf 9060483126) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 963869282746941492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1130507970007253012) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 693631313797922828) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 6641602571436743295004) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8855337977568157040698) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1103503965503078436) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 7969903248337021779988) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 12482723894) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465954111648) (lf 1117004865827766348) (lf 104465954111648) (lf 104465954111648)) (node (lf 105785658228184424664121374) (lf 138003205521488) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 7969714100451206758426) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3260783) (lf 8191246182614638837816) (lf 11074117765)) (node (lf 1026919682631049348) (lf 94564040228908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 1117019159881777254) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177933) (lf 8191210127429340741640) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433735) (lf 109960223260744) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1116991671688314932) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 1130511268676403222) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 7969849200743446724620) (lf 2040053) (lf 2040053))) (node (node (lf 963857191810515078) (lf 900805695837372444) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 1035930175990972474) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 1130500274902138922) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 6272631657866327261206) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 12482986042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 116554675732564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7453115184498247565320) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 891800694129475616) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 909834882237677636) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 94564443177004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 1130511267736879112) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 999873890375827464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436219409) (lf 7114276871) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660481040) (lf 1117002666804314166) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430150867) (lf 1130512368456482842) (lf 14430150867) (lf 14430150867)) (node (lf 8121032761) (lf 7969687075554907602964) (lf 8121032761) (lf 8121032761))) (node (node (lf 5972959253) (lf 1026906485403975708) (lf 5972959253) (lf 5972959253)) (node (lf 12685107381) (lf 963880277863219272) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 1130525564072607792) (lf 8120901717) (lf 8120901717)) (node (lf 3326231) (lf 7969822184643240591382) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 116561923440716) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1026938369496318038) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 6789077433839769534472) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 6789194543922755797030) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7453313359374526644262) (lf 155653)) (node (lf 12819095703) (lf 131955086458956) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 117656200675414) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 7969669054559328321544) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 109960827576454) (lf 11543085063) (lf 8191327254005001420868) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 94565114314796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 999873891047030792) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456905) (lf 126452897726560) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 112158642372662) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 137999044902938) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 8191075026037589147668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5973155873) (lf 1080949680932519964) (lf 5973155873) (lf 5973155873)) (node (lf 1548445) (lf 109959619231816) (lf 1548445) (lf 1548445)) (node (lf 119311441764553) (lf 1130514569493037112) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244315) (lf 7453340372176197894166) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3539287) (lf 999890383721447462) (lf 1597573)) (node (lf 11208532131) (lf 868442) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 131948912394330) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805189808295) (lf 720650714149552136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 16107044875) (lf 122052770775120) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 900818887963639860) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 137998105182220) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107185) (lf 666609717644263436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869924) (lf 125352782102582) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002017000365523092) (lf 1130496975964553252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 7969849205141493235732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 102815008792731) (lf 11543756844) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819341473) (lf 1117002667207360584) (lf 12819341473) (lf 12819341473)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 972859988790345750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 855785089639366712) (lf 4630585349)) (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 1117024657037197408) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642313) (lf 7969786148149640167432) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647215) (lf 918836587893719098) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 98964502954036) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1130522263658627092) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 738667310071709708) (lf 2056439) (lf 2056439))) (node (node (lf 954848892909928580) (lf 6862999529118679597084) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 918836587021303866) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1103483074916057126) (lf 119311441649815) (lf 119311441649815)) (node (lf 3318163) (lf 7010456384819777716246) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682651) (lf 737334) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 1026932873683042380) (lf 5033746499) (lf 5033746499)) (node (lf 14967029918) (lf 1130534362850115672) (lf 14967029918) (lf 14967029918)) (node (lf 3473717) (lf 8191210137324945391642) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3359091) (lf 101162049732664) (lf 73735)) (node (lf 10847144912193109417990) (lf 837764095804915756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 1130480481410842632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994217999302828) (lf 7969876220142187741192) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 900822184887795766) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 1130525562327777302) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 8191327223218675843084) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675913) (lf 963856088607408156) (lf 1543675913) (lf 1543675913)) (node (lf 105016045559979) (lf 1080966173606936634) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882133) (lf 1130514568553513002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 6789149499130388987926) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 12483280954) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 1080980466318442580) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 5903624711100845686792) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 7969786163542802956324) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3260753) (lf 828753597881057318) (lf 548871)) (node (lf 1318945) (lf 14227816532) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 1080981566769725526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 5903651732698609958920) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 12080701492) (lf 999907975236288582) (lf 221195)) (node (lf 837765199679471754) (lf 1035922479409578028) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112163810721930) (lf 1130484879725854732) (lf 112163810721930) (lf 112163810721930)) (node (lf 131957436235950) (lf 6051198665889813790732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675923) (lf 136348502524000) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 117654187327542) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1130496975696117792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 6789140490831622602772) (lf 2056379) (lf 2056379))) (node (node (lf 32437673631771) (lf 102266124582956) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 1117002666804510792) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 1130511271360757822) (lf 119311374647496) (lf 119311374647496)) (node (lf 3440925) (lf 7305793441184017317910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3490139) (lf 8781532978078582079530) (lf 1597575)) (node (lf 11476983971) (lf 15301640288) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1035953265466703968) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 738665111048454152) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552966797) (lf 837764092583575559) (lf 1071978764487688286) (lf 112711552966797)) (node (lf 97318390243469) (lf 918833286473154612) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1130485979774369812) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175186096) (lf 6493929530858903093260) (lf 16175186096) (lf 16175186096))) (node (node (lf 5704491029) (lf 10469720092) (lf 5704491029) (lf 5704491029)) (node (lf 1387139475112755220) (lf 131948912394294) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040481) (lf 882786896194338836) (lf 1040481) (lf 1040481))) (node (node (lf 837756402579759242) (lf 117659824472116) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685090993) (lf 963882478899740748) (lf 12685090993) (lf 12685090993)) (node (lf 69825498701911) (lf 138001997692998) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 8191327228716233981974) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 8781505964177399201848) (lf 4630683653)) (node (lf 125905692565637) (lf 1032298) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 125352782151780) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 7453313342881852227592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 102263910301754) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1080962874132398132) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1130491477466808342) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 6789149493632830849036) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248516) (lf 1035913683047727132) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 1035930175722438714) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 6789122477532624715798) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 868406) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 112158642618444) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 5460866824533992112136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 6789149504627947126816) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1071957873766760504) (lf 1122439)) (node (lf 126455045701766) (lf 900814491930394668) (lf 126455045701766) (lf 126455045701766)) (node (lf 118760746303684) (lf 1130491476527284232) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856929871) (lf 7969885227341442498568) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 102261024309302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 1130493676758532122) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475607) (lf 1080949679992815644) (lf 3825475607) (lf 3825475607)) (node (lf 102816351084699) (lf 9150503904843137646664) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 138000118644778) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 13422510152) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 116556689129556) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 666607517010395144) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8191237164420267802660) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 8191210143922015158310) (lf 286739)) (node (lf 10805829789) (lf 14362034262) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167501956) (lf 7114326106) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 7969687068957837836296) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 14228185172) (lf 972886378143219782) (lf 1269899)) (node (lf 24741897609229) (lf 94566456573996) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1130493675819008012) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 126452293746699) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 7114276918) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 1130511269347491872) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 8191093040436098662420) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 117659287601196) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 1035937872572366920) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 1130522266477199422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 882787997316579350) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7969849220534656024624) (lf 1335443)) (node (lf 15235113123) (lf 16643981408) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 125352782102624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 7010510420318724866056) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980976582794) (lf 102263909990454) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 954862083492184116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7969669056758351577100) (lf 811059) (lf 811059))) (node (node (lf 99516339626131) (lf 10469851164) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 7527172404258653405242) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 134701180911652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 126455917625396) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222612656) (lf 1035940071327137868) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825364451359) (lf 1130525565817438282) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 1071939182069088278) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 8191237175415384080440) (lf 11074084997)) (node (lf 1026915284114751620) (lf 7822230229749414133804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 126452293779558) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 828737105206640648) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 963880280480464968) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1026919679543509044) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7231952416195958210572) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 837755299040804892) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 1080966172667281466) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 1130525563401519142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 8191075027137100775446) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 109963645616186) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 963886874932985940) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 6272523563778688778248) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 882793493264105504) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7969885260326791331908) (lf 1122313)) (node (lf 58827831877675) (lf 954857687458938924) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 7969903241739952013320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957257) (lf 126452897726554) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 102263037575222) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 1130504671874973722) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 675621314945531924) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155863) (lf 1080949679992864796) (lf 5973155863) (lf 5973155863)) (node (lf 9224218816401005428890) (lf 9150539933640156676168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288981) (lf 1130514568956166192) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 792716003158392854) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1035945568885227606) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 5682272789415183171592) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 90166933454884) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 999890383050244134) (lf 1106053)) (node (lf 2617548835) (lf 136353804124246) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 125352782102618) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 7305631303900850290696) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 24740152582149) (lf 1138784) (lf 111057654382666) (lf 24740152582149)) (node (lf 97318390292621) (lf 98962489393204) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495237412451287052) (lf 1130507969470382092) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210993) (lf 7453151215494289850380) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013723795) (lf 136348771008632) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 7114326070) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1130525562998865952) (lf 121510330671253) (lf 121510330671253)) (node (lf 1126034063100707004) (lf 6494019607249497178132) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719070564040734) (lf 1117002666804592712) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 891795196571336726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3375461) (lf 8781623053369664536624) (lf 1089541)) (node (lf 10773132750418740527108) (lf 136354743648356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 126452293746784) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 8191102041038283653128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 126452897726518) (lf 385035) (lf 385035)) (node (lf 8707709976289488486540) (lf 963869284760207412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1130511268542185492) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 7969687071156861091852) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 918836584605384762) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 1130525563267301412) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 81370840432660) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 13422362678) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103366442483872) (lf 112158642536524) (lf 103366442483872) (lf 103366442483872)) (node (lf 105785658228184424395685918) (lf 138003608223824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326257) (lf 6789149501329412243482) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 891813888269008952) (lf 13221601413)) (node (lf 1368103) (lf 94564442882092) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1117024657037197418) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177901) (lf 855758702970912776) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695879) (lf 109960491778120) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 98964503085108) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 1130512368188047382) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 7969876222341210996748) (lf 2007269) (lf 2007269))) (node (node (lf 117657878806662) (lf 8412634117704157593628) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638576050203) (lf 8855473085556978401338) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 1130504672948715562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 12483035194) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1080980466318393428) (lf 1613893) (lf 1613893)) (node (lf 12986944728738332016672) (lf 630578719991365640) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309887) (lf 87967910199328) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 909834883848290372) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 1035922479141044268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 1130512367248523272) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291503) (lf 74773770665992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 131950724382810) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 109959619084342) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 1130514567479771162) (lf 14295916739) (lf 14295916739)) (node (lf 66527500640313) (lf 6789122476433113088020) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825377289) (lf 1035913683316555804) (lf 3825377289) (lf 3825377289)) (node (lf 12685107373) (lf 9150548940839411433544) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769417) (lf 138000521297968) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408153) (lf 8191183113528157863958) (lf 3408153) (lf 3408153))) (node (node (lf 14966595743) (lf 13690994764) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 1035945568885276758) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 7010438362724686807048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 7969786164642314584102) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 828753596270444582) (lf 286725)) (node (lf 14966579351) (lf 136353133035596) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1026938371241181270) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 8191029983444245594120) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 109960827576452) (lf 11543830572) (lf 972885278631592004) (lf 109960827576452)) (node (lf 783720904639398026) (lf 1080958476085887020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 137997836943368) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058063) (lf 5534689831825006821388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 126450683084811) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 116554675683382) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 1130534358689366042) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 720657311219318804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5973155849) (lf 1116978477951549468) (lf 5973155849) (lf 5973155849)) (node (lf 12685058221) (lf 1026930672914923592) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043093) (lf 138001057972280) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 7969849206241004863510) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3359067) (lf 8781650069469870669862) (lf 1138823)) (node (lf 11476967587) (lf 16107044954) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 8456585306) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846534) (lf 6272631650169745866760) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 1106046) (lf 130849266532432) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 900818888634728500) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1130525561656688652) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175186156) (lf 8781316788803793485836) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 126450951569462) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002018649834291348) (lf 1130500274499485732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884494345342271550) (lf 8191210134026410508308) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 102814874558611) (lf 12080037940) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308721) (lf 954875277631717452) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034775) (lf 1130514570432561222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 999881586957221910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 7969849224932702535736) (lf 1409392645)) (node (lf 125906229436579) (lf 15436071014) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 131949851967584) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 7010591485112017682440) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723245044590002182) (lf 102263641817146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1026919677798645812) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130525562193559572) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7969732107153134878732) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248530) (lf 7527082315773431414812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 963872580879171642) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1130504672680280102) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 7969687076654419230742) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 786486) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 8855473095452583051340) (lf 6644392003) (lf 6644392003)) (node (lf 14966964382) (lf 138003608305758) (lf 14966964382) (lf 14966964382)) (node (lf 3506485) (lf 882790194729222170) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3424627) (lf 1071957873766563896) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8855274919476792344620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1130484879457419272) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 116557293273172) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 918836583665713206) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487368) (lf 137998776467478) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8523800679) (lf 972854492306014220) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825393685) (lf 963856090620674076) (lf 3825393685) (lf 3825393685)) (node (lf 105015911276715) (lf 7896125307828606435400) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401685) (lf 138000118448170) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 7010510428015306260502) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 112163608428616) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 1117009263874277460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 6789068426640514777096) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7305793448880598712356) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 8781478932684030279718) (lf 155659)) (node (lf 2214830097) (lf 14227865684) (lf 2214830097) (lf 2214830097)) (node (lf 8412634141899923931268) (lf 1117010363788755030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 6789095448238279049224) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 1105974) (lf 108858631127110) (lf 352267)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 113263322349706) (lf 1130485979237498892) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436039342) (lf 6124985642184786214924) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812111379) (lf 9060728928) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 117656200593462) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1130500274231050272) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 7305649324896429572116) (lf 2056429) (lf 2056429))) (node (node (lf 50029859676187) (lf 109962706092076) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148527) (lf 109959619280968) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117012018962530504) (lf 1130512370872401982) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522845) (lf 7453367393773962166294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3162463) (lf 828759093828583472) (lf 1204363)) (node (lf 12013854883) (lf 15435874400) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 125351439925344) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 8191093033839028895752) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6346382602072256233604) (lf 900814492802809900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 918833287144243252) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464460) (lf 1130488178797658132) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175169712) (lf 7231799293808627335180) (lf 16175169712) (lf 16175169712))) (node (node (lf 3556941829) (lf 10469769244) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740197) (lf 8456585270) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1130511269615927332) (lf 48934106488855) (lf 48934106488855)) (node (lf 991345) (lf 7969876226739257507860) (lf 991345) (lf 991345))) (node (node (lf 837755303000948874) (lf 12080332852) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685090977) (lf 112156629221452) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701855) (lf 1130534361642156102) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 972859989864153110) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 7305793459875714990136) (lf 4630814725)) (node (lf 125906229436549) (lf 136355548954736) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 1080989263351119972) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 828737103596027912) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 1035930177937129530) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1116991671688233012) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 7453250294686092181516) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 7527109337371195686940) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 102261695660090) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 1130514568285077542) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 7453205264187376533526) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 16107044918) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 9150666036628746534988) (lf 15235326147) (lf 15235326147)) (node (lf 6510338137) (lf 5682227753418909384712) (lf 6510338137) (lf 6510338137)) (node (lf 3359035) (lf 7969822190140798730272) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3449251) (lf 909831585313407038) (lf 1237127)) (node (lf 126455515504774) (lf 918828888023990316) (lf 126455515504774) (lf 126455515504774)) (node (lf 110514207752328) (lf 1130493675550572552) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574823) (lf 8191246156226359771144) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 1035945568885194763) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1035930175722176566) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1130494776270176282) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 675621313334919188) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 85770363420700) (lf 5972959255) (lf 5972959255)) (node (lf 9224227824150620029098) (lf 918844283602698312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901719) (lf 1130534359763107882) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 8191102048734865047574) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 13422559304) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 1080980467258097748) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 7969660047360073564168) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8781532974780047196196) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 891803991053746214) (lf 548883)) (node (lf 10805813393) (lf 14362083414) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 131948912312410) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 693629116385280008) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 14362402902) (lf 999907975907491910) (lf 1400971)) (node (lf 26941055082509) (lf 1080958477025542188) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1130494775330652172) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 7010429357724455305228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 131950456062064) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 8456454198) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 1130512368859136032) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 6789149498030877360148) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 11543461932) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672815) (lf 8855473093253559795784) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224275530) (lf 1130525565012131902) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 8781532967083465801750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7969876242132420296752) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1032288) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 126450951569504) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 7305658325498614562824) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046286980775231620) (lf 112159514787894) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 954862085505450036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1130496974890811412) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 7896107285733515526202) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 137999715794980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 891794097059708948) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 136351522422836) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222612640) (lf 112157300359244) (lf 104466222612640) (lf 104466222612640)) (node (lf 69825364418639) (lf 138002266128458) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 7305631313796454940698) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3539307) (lf 882806689014251576) (lf 13221568645)) (node (lf 1026919682161262724) (lf 810742497369554988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 9150666050922397696102) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355938164155175485482) (lf 8781478916191355863048) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 109960491647048) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1035926877456089140) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 1130504671606538262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 7453313345080875483148) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 837755299711893532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 1116994970223116346) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 137999850209318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 720658410730946582) (lf 3260681) (lf 3260681))) (node (node (lf 6936696433977169445004) (lf 112162668904506) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 9150548947436481200212) (lf 14161633475) (lf 14161633475)) (node (lf 6510338081) (lf 6493884492663606050824) (lf 6510338081) (lf 6510338081)) (node (lf 3162431) (lf 882793494874718240) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4899020805) (lf 3416479) (lf 8191246189211708604484) (lf 4899020805)) (node (lf 58827831894059) (lf 963864884700430380) (lf 58827831894059) (lf 58827831894059)) (node (lf 50032947060803) (lf 1130504670667014152) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 909801898499457032) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 126450683035659) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 918844280247222326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 7305604288900155785236) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214764553) (lf 1116978477548699676) (lf 2214764553) (lf 2214764553)) (node (lf 9224227823600260169882) (lf 954873080621727816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426865737) (lf 138000521101360) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 136352864600136) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 117654858448982) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339076) (lf 5903633718300100444168) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162443) (lf 8191327236412815376420) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 91266445082662) (lf 1138821)) (node (lf 2885984291) (lf 14362329174) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 126450951569498) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 720650712538939400) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 15436144742) (lf 999910174930747466) (lf 42334217805837)) (node (lf 130304007577771) (lf 98964502659124) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849541) (lf 1130511268005314572) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 666609716033650700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 131948912312374) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834406084) (lf 137999447556128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735135) (lf 7969759133148945661972) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590957989897477251082) (lf 11543593004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325103) (lf 109959619362888) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 1130514570298343492) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 909809593470238742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3424613) (lf 7231979461982978293816) (lf 872488965)) (node (lf 10773348923200854310916) (lf 15301853284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 131948912394336) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 747672311913824264) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385031) (lf 9329000502) (lf 385031) (lf 385031)) (node (lf 8707709974640019669132) (lf 98962489688116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 7822194192156302082076) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930791) (lf 8486421110491804434490) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653084887) (lf 1130534359360454692) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260675) (lf 8191327227616722354196) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305586188) (lf 13690830902) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 8486529206778466173004) (lf 1597507) (lf 1597507)) (node (lf 105785658223678075989245982) (lf 16845176912) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 7969786158045244817434) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 8781541992974418231352) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 7379535393577343860780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 131949851967594) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 7305793433487435923464) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 112159514902604) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 9150666023434607001652) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 1130514567211335702) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007253) (lf 8781532961585907662860) (lf 2007253) (lf 2007253))) (node (node (lf 117658348609670) (lf 918820093004709916) (lf 117658348609670) (lf 117658348609670)) (node (lf 1414164371814629418) (lf 1035930177333149754) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 1130507971483648042) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 6789140491931134230550) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 126456320278586) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 116556688998484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 7969624018563054534664) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 10469212167) (lf 972885277557784644) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 94565114265644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567834702) (lf 8191327221019652587528) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10805715085) (lf 8456454151) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 112156226453558) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 137999044706330) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543862660726840) (lf 7305631310497920057364) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972860937) (lf 8855473069064303984668) (lf 5972860937) (lf 5972860937)) (node (lf 12685107357) (lf 963880279876485192) (lf 12685107357) (lf 12685107357)) (node (lf 6510288969) (lf 1130534360165761072) (lf 6510288969) (lf 6510288969)) (node (lf 3522841) (lf 828744801788035094) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 117654858498134) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 7305586267904576503816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375437) (lf 7010591501604692099110) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 7969822193439333613606) (lf 548869)) (node (lf 14966841503) (lf 13691240524) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1035945570495938646) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 675614717875765256) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 11543085067) (lf 999906876395864132) (lf 1138699)) (node (lf 837765199746654346) (lf 1116987273641721900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 1130534357481406472) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058031) (lf 5682263784414951669772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 792721505079361672) (lf 131950455947360) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16174686353) (lf 116556688949302) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522516036) (lf 1130493677161185312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 6272631656766815633428) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573028833030750228) (lf 98967589650476) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12685058205) (lf 109958277103688) (lf 12685058205) (lf 12685058205)) (node (lf 136903762043081) (lf 1130525564609478712) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293467) (lf 8191210135125922136086) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3440987) (lf 7969786166841337839658) (lf 1204359)) (node (lf 12013838499) (lf 16643981402) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 131949851967578) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 6493992579054663139336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 1032203) (lf 999917871512141912) (lf 95118293082253)) (node (lf 130303739125901) (lf 8855337974269622157364) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464516) (lf 137998105378828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507124990128) (lf 6051207673089068548108) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3556941843) (lf 112160655638556) (lf 3556941843) (lf 3556941843)) (node (lf 11363446580124630417428) (lf 1080990361923141686) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 1103483074781839396) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 855765300040679444) (lf 1040505) (lf 1040505))) (node (node (lf 6862900449933387776138) (lf 112162266251316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819308705) (lf 954875279644983372) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701915) (lf 138001997496390) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 82470352060438) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 8191210153817619808312) (lf 2483134469)) (node (lf 99517413499013) (lf 16107044970) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 136347898544224) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 7231952413996934955016) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187979) (lf 102263910252602) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 1035926877187604532) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1130534358286712852) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 8191093036038052151308) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 810733703289798684) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 963872583295090746) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 1130507971215212582) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230805) (lf 15301640246) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 9150621000632472748108) (lf 13356277955) (lf 13356277955)) (node (lf 122609909481630) (lf 1130534363252768862) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522869) (lf 882790196339834906) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3473779) (lf 972878681561825336) (lf 319495)) (node (lf 95668720124038) (lf 7822320301741961707564) (lf 95668720124038) (lf 95668720124038)) (node (lf 119310502125705) (lf 1130485978969063432) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856929895) (lf 882780300735184904) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 117656804655190) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 963872580610506806) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 1130534358420930582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 5903633724897170210836) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972877333) (lf 1035913683048022044) (lf 5972877333) (lf 5972877333)) (node (lf 105015911276699) (lf 918844281186779208) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288983) (lf 1130522265135022122) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 7453232285785140805654) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 116556689047636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 7010429355525432049672) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7453367401470543560740) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7453340380972290916390) (lf 286731)) (node (lf 6509830173) (lf 125358553464916) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 125351037239386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 7231817306008113594376) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 442379) (lf 1071965570347958342) (lf 614411)) (node (lf 26941055131685) (lf 1035922480751755308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1130488178260787212) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 6272559594774731063308) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 9329164384) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 6443188278) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237843) (lf 1130504672277626912) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056413) (lf 738671708118220820) (lf 2056413) (lf 2056413))) (node (node (lf 32437539397651) (lf 112161729380396) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705591) (lf 9150611991234194735176) (lf 69823216705591) (lf 69823216705591)) (node (lf 136354006221000) (lf 1130514569895690302) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178785) (lf 882787995705966614) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3211615) (lf 828759095439196208) (lf 1335435)) (node (lf 15235080355) (lf 868448) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 1080989262411497568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 8781388844198808289288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 94564040146951) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 8855355988668131672116) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1130491477332590612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 5704687637) (lf 125354795368476) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740181) (lf 131949851967542) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1130512369127571492) (lf 52232641372183) (lf 52232641372183)) (node (lf 991329) (lf 891794095449096212) (lf 991329) (lf 991329))) (node (node (lf 837756402512576650) (lf 12080382004) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685025441) (lf 112158642487372) (lf 12685025441) (lf 12685025441)) (node (lf 69825364451415) (lf 138002265931850) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375405) (lf 8781623039076013375510) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 7453367412465659838520) (lf 9463472261)) (node (lf 810742502000967812) (lf 16107159664) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 1117018060370149476) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 7969822176946659196936) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 102263910383674) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 98964503003188) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1130494776001740822) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 7969759128750899150860) (lf 2056371) (lf 2056371))) (node (node (lf 3691241495) (lf 7822257242551085383708) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136309) (lf 1080966172667232314) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 137999850012710) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 720658409120333846) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 16643981366) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 1080976069211586636) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 5903588682303826657288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 828750299346173984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1071961172301643838) (lf 1368199)) (node (lf 1035923583015338118) (lf 918828890439909420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303624) (lf 1130494775062216712) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856897071) (lf 891787499989942280) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 117656804900950) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227842879504) (lf 102261695397942) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553901350691461164236816) (lf 1130496975293464602) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986667575) (lf 7969669061156398088212) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825393673) (lf 1026906483659112476) (lf 3825393673) (lf 3825393673)) (node (lf 9224227824150620029082) (lf 7896161336625625464904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332425) (lf 1130507971886301232) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1117009264277127252) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 8191020976244990836744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 8191246171619522560036) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 8191246172719034187814) (lf 548899)) (node (lf 88521290514576) (lf 125358687682646) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687899719) (lf 136347495694426) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 6125039683181291503624) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 1106016) (lf 8781650087062056714310) (lf 1663115)) (node (lf 1351106279510409228) (lf 1116987274044571692) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 1130496974353940492) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 131950724497520) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 125351037239350) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1130514567882424352) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941693) (lf 7969741118750436147220) (lf 1941693) (lf 1941693))) (node (node (lf 50031738707987) (lf 11543511084) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 1035937873914544200) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275482) (lf 138001460822078) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 7969885235038023893014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3440993) (lf 972874282441506864) (lf 1597603)) (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1080990361923141728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 747672310303211528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253969) (lf 9328869430) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 963869282344288308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 1130500273425743892) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7305604284502109274124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283283) (lf 10470015004) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 900822186095870010) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130522264732368932) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 909808493958610964) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 12080627764) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222547104) (lf 1080976068271931468) (lf 104466222547104) (lf 104466222547104)) (node (lf 105784551419033653416149022) (lf 1130534361910591562) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 720660608143589402) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 891813886658396216) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 810742499382820908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1080990362862747750) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 7969849198544423469064) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302663) (lf 109957605818375) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1035926878798266420) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 1130507970141470742) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056518695862450) (lf 828739302619283468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86871553228934) (lf 9150485866255372320796) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644513972) (lf 102263037886522) (lf 16644513972) (lf 16644513972)) (node (lf 9076770979996205891734) (lf 1130534359494672422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 8781370837496880168982) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 117660227125306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 963886876946251860) (lf 15235375299) (lf 15235375299)) (node (lf 6510288977) (lf 7231754255613330292744) (lf 6510288977) (lf 6510288977)) (node (lf 3244351) (lf 891800692518862880) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899086345) (lf 3383707) (lf 891820485338775620) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 963864886713696300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 972852292208951304) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 126453166162010) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660497424) (lf 109957605818422) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6107619411) (lf 1130511268944838682) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 693635711844433940) (lf 2039929) (lf 2039929))) (node (node (lf 3825475605) (lf 85770363469852) (lf 3825475605) (lf 3825475605)) (node (lf 1548475) (lf 963880277460566088) (lf 1548475) (lf 1548475)) (node (lf 5973385289) (lf 1130522265537675312) (lf 5973385289) (lf 5973385289)) (node (lf 3293463) (lf 7453313350578433622038) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 13422805064) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 117656200626262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727339044) (lf 6272568599774962565128) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195211) (lf 6789167522324991524902) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1071947978161913894) (lf 1204357)) (node (lf 2886000675) (lf 786522) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1080990361923141722) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 7969714090555602108424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 118754235842640) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 7822257255745224917044) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161873) (lf 7969660049559096819724) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 136347495694390) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1130534359092019232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 7969786154746709934100) (lf 8523735103) (lf 8523735103))) (node (node (lf 85232590957989897410068490) (lf 131952938975276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 9150666034429723279432) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 138001863278660) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 7969903249436533407766) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 7305766438277950718008) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 15435907174) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 136347495776352) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 6494019600652427411464) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385055) (lf 9060728886) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 1035926877187555380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1130514567077117972) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 720652911562194956) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 774704903854850076) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930775) (lf 918836585679126586) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881943) (lf 1130496976098770982) (lf 122610110881943) (lf 122610110881943)) (node (lf 3285391) (lf 972858890352525332) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397525) (lf 14227767350) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 8855464088253328293964) (lf 4765294659) (lf 4765294659)) (node (lf 14967029966) (lf 138004682096720) (lf 14967029966) (lf 14967029966)) (node (lf 3391797) (lf 7231952423892539605018) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 909828285167910968) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 7527109346167288709164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 136347898544234) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 7453367386077380771848) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 112159514951756) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1080962875072053300) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 137998776270870) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 7969885229540465754124) (lf 2007221) (lf 2007221))) (node (node (lf 963857191810515078) (lf 918820094346887196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814629402) (lf 1080966172667363386) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348821) (lf 1130511270018580522) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7969732112650693017622) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 12483117114) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1026937269984690260) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900799099506311300) (lf 10469212171) (lf 999906875724660804) (lf 900799099506311300)) (node (lf 102816082665643) (lf 94566456442924) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 137997836746760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 972852293282758664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456909) (lf 9060728922) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 112156629106742) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 1130522264061280282) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 720657309608706068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825475593) (lf 1035913684658733084) (lf 3825475593) (lf 3825475593)) (node (lf 1548469) (lf 109957605965896) (lf 1548469) (lf 1548469)) (node (lf 8120967257) (lf 1130507972423172152) (lf 8120967257) (lf 8120967257)) (node (lf 3162395) (lf 8781478923887937257494) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 126457528238156) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1080981565830070358) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 7453160220494521352200) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440973) (lf 7231952430489609371686) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p44494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x347c8ba806501ea460a8e6c0dd01ae458a8cbd1970f31472e0e091b8a34f471412c82ab1afa472c64380f100c6469c68f82a11ada0b0c146870b22e20e841d382e51b12355c10f82ef0f621ccc3cc825d0682339c0ab811102f6331a8e5d1c500b246d603591c8a34f46d406c91a72396321a8d3d1b501b2469a8e5d1c500b247268b5807aa38f21c43cc51b5a38a01648b591b521b2321a8e2c2590e221c348e28095238d471612c87110e1a47148e3c2bd04b246a41d48d1f074a36240bb817f198e321c02e8bc4a38b09648d482db0e160a641458021006646ac69e825923520ea438886cf0d760e946c483351952347c388870f1a0a07640da891f0642050466351a98e221c3438582bb057e0254170915aa34b0afc8adc225051509668c78d6d04b2456c1d48d7d052232a407e918f1ada456c1d48d7d04b20a446548091051e34f402c91a922e2362405681cb198e01640bd91a4a387123c5df849f1b5a368c6df83bf087646fc39f8dc6a38321c43f451bf896e01a40f680c50ece1dac399873b100a1fb427385a5083546f606291bb8f021fee43987688e7f132c2e2400b83361e043c287370e7e1da43fd80c5001611f28add1a91a3e45c46c4817702fe331c643805100f61c448ad51b98e1646de04981aaa2f345e40da8091195146be1d082db077546a68d4806b01b2321c1d391b51a3d46a61d391a9074a35f28d4d18f1ada09641478d3d052232a48d48d1f235e321c8dad1b3040646c28d9c70b074146c60b48ce6a35f01648d6c0fb00f546ae0ff9150a35309648c78d6d019a037416d8d7d051e0a4469e8ca900b20e9c68f91a5234f05d40b48cc7233e339a8d2c07b190d468e3ba91a190b61e7a8cbc8710e9d4656029807aa32721dc431518f8e1645f604a9194a1d7025c87548858e861e8212cc6cd0d86268c4ca888504b2081c0ff8dc71a0a16bc2c989931b6e2efc2ad4889809e01ea12cc88519ce2674385898b1112465c6b6827504b236248c7816b1a3d09664ce870b131622248cb8d6d04ea220c4438259074e0e9468f8d7d01ea460c259917c910b1c2c4c58889110a2654388870f040646146828193232624740eb919f8222055a8cec70b23370b6c1d051998f4203143a1876ea30b1c2c8c251939112465c8c98d6ca32f1c2c8cac2e1050d464e385898b133a09d48c751918b4e265a8c7c883110e09641d48d7d22f745fc6df42598e16077c8bd83a084a309440108258a31b11a48af518b83be1c2c0f081e31a0a339c8c4c0932309461e10f825ca2f7077c06980e122f61c2c0f881ed19ce34148c2c119035d460e17780c523031ec44388766a2ff03e417787b10e661d9c06284b5096e45ca8bec0f505de1ec43998767018a45d48bdc5c51b8d45e60d881b3036a331c654917780ae02b28bac4c3097e45ce6d68bbf1b6d45c638580d701b20e828b7c9a10e4e268a8b6d1631a7945ae38591698196459e06683a0a2cb01bc17291638446099a8b0c20302ad457e0358080a2bb14640a3515b82060eea8acc70d0d961aec02980550c05455e03883c7229545560118037049d454e080807aa2a31c2c8a7c093035d453626785c4a2971b3436184310866133c2aa51498d961b0c31347cb8dba0fdc2cd851c8e971d2c3e55139a2721f328a3c6dd0b0a1c128a2c22d045e1b5a8a1c6d90b121c0243ac19303751efe43a87bea2831bac20b8530a27f03842e3513da1e200e289dc6d909f2161409e851ea27321dc3de513789ea142289ac153068d219643286b68f171e2c409c86d102544ce36c87028e9b1d344128594a2630174129512f8db21bc438183a50d5544b6408912b90ee2092894c6d90e011d2640f85950e92209a893c6b7104e21b443251259022206e43b881aa2471c2c1b7837106320a12890c78b0f8321b43e0511f860e0bfc071511d84660b8c142511b8dde159c88cc1530a65445e1c1871aa22b0b84141511385be0a12888c6db0bfa1c5428e5035803e00d42054edb9db60a5481a510f844e0894882510d86de44145e6c095044a0b84142429f844a0a7c1414bc78a9a151c0914bc580d6040c03d4bc18e32085c0fc83b2890b0f3c2424bbf812e13241e7848c977b2ef45df86310c7a2f1a5dfcbcd0c662f125decbc1177e18dc5de510ba21639dc2228e6aa21743f473d84491cd1442617991078f3221c43d843738e160dec1b951058e160dca881c54d0b811f5643887d4a2030e0438d50ff819e037c10b50fd88b6110c73750fb80e210c437a842ea1f301ac080807ca1ef216c3ba50f586f20c4c19a50f381aa036c01c50f1844e08a436b50ef80e2132421750ed812e320c875c4cb091943a637985bea1cf0ccc0a050e589a6038a871c6c50da21552383c6f10e0d438625a84eaa1bf040486ec1f7042d436e08090d980d601ea86bc10100d64356234807ca1a721c441650d18222050a384c6d90e11433e035810300fd433627390cb8fd2432643888048ab30b743474485812e132424245538ab21b1c2a950c798fa164c64145c383f6085a2dfc5c301be16fa35fc4ff0a021b5435f8335218b09341228038a187167c1c4871aa1831b3435f8383217f167c38d50bd88ee166285dc621216142e609081a8a16f1b44363862b0c4a42d61738266a16713ec27e8038a16308ac16f826ea15f1694856c4f70b29) (q (ReplayFast.packedGroup 6 0x49d614a82911a4549c61d3806b00ce0b24937807b01f646a46488d19231e02248ff82911a1549be388870f003e013c0298051235646a464881d91a0e32bc67481b7052a2472499c70b04060e9c8b583a101a603841708932a4db2224648493380da24cc6858157003e044403d8cb502ea31c24b4c86b0ea524ce548893319d22a440368157003e044403d8cad02ea31a2499ca9100da1c44387870b02ae057400f8035022201ec24681d724da25a44998cbea4db1c2c68b89338c96277c5118193126525a60d9817502f231f4640864b0a7e431c4b4520f98fa2efc63d408784b2002c385808700da080c1d383a101a603841708d3f02ae2a446768d090e221c3c01a8111091a32cc0eb8d4d0366192c4b4859324e1021e005808724de333c93681e324f1021e3858087011602346768d3f03fe483a937c0e501e231bc035926ea4db002c667806504b249d416480c50ed61cec3f6926d24f30e9c684526d80ca49d40b4816102da31bc6598d5100d60144040846708d243646a58d490196033c6aa83bf24da182c21052778c96353293ac4c1098a49ce6a68bbf1a9549c62e28d52a3e3019406291f102a949be07880eb18de222464a526d8a4e14bc2e48d52a4d703e40625139864644e41af52698d3a1a5c6de52678c1a184c6d55265851a0a3c8c78d62a4c7037c1d05261977e369a92fc0f501e231aa92ec1e303d233a292dc7a70e6e0bca92cc28f19252cae5968b2b0cda2c9292bcd4d0c26369292ac8730eb9494e3858c2716c609cc0ca82f4a4a333b467d8613177e33e2927cda7248636ea8c9c6b7232620ea926c71d1849492e33686671849492602c80aca48f21cc3d351efa3de1e72922c0672429490e2679102a48319a4610523f9a9a31f490a80f122112a2e5458a8f0cd22a3291ec1e1036a0314050923b8ece21c43ad523980b602c291bc091009e02b291ac70b16ba19a45ac497d8e16307c5ad819312f948ce036807d24631c44387804f00a2076a917c03d0e8601e412f874f002e1ccc3f4841ca45b13042628da4a4571fcc3a2c0c50e8a1dc23a1c7990f421ccc3a1874f0fe247a2914c73b244f1dac0625225a3c60b2438591e519de35846b28c71098a1a7460f8b5b032a488e06287670ed61ccc39d874f0fda47a68f48078a443031420e876b243f21ac3f6521d85420a1a90dc7a110661fc290cc06700d2352a90bc2190515485610f825ea4270f0c2978420a423184c20e520fa2a20b84906c0330515482e170828aa413472c6865207898213148c2cd73177e35c254ac64b0786164c2414a9181264612546ca8d152219c454a5205811a0a440758008a4072efc6d4520199f22efc67d51fd8e1647f28cac101232947fe07c84bb23d90bd617a80c4a3ef12ec63f47b3813e0bbc3ae873790e61eca005c25900161cdc8fb51fd83f20e828fdc5270b7d4716028807a8e8f014487c4737a352463c172806f0e221c3c38583a70742099c06880df03be081c0ff80370432088c0ec848d238a1cdc6868cf1193234946ac8d791ae606d42c98293127d1cde03291f90e8e1cdc147829119251d1e0328746a3f31c4438781d9192e348c6778d0b1ac635a414a81b50b2624fa8e2c20301a2463c8e28cd080170b940379163001547de38891d723eb07e41dd51f390d61dca8f8c77323df21ac3b551ed818a1a7417ac76f05ea1ee63a187b8a3d747ac68081f1199147ae0f481ed19c547a6003841c8f4b1894134400985920bbc8c187b100120194034873319a2336c3d28bbf04f2479e3258cdca3cb022c0468ceea3c703e40788c7ea3c302440e59176a3bf013c8ed51dd8c96164c51151db80de01ea005c00b23b30b9453ec06f04cd1e1642d87848e6f0b3c04684c10c9629f413c87a70e6e1da406280f519d2164c68d51d785ca46ca8e2c033235600dc06f8207040612346698ccd19923374671828f0c96164c53e400b801609628d3c71101fa0eea457cd2d18da110469747cf8e1609cc4f1867113b90d164ce89a30ce2266a005c033235600dc01087110e1a0b9404891a7056e096c385838b22d60e8405880ad01be077c103820303f2123c0d8848d07760d2c0058cd319a2332c6718ccd19923374164808d01ea131c2c9828f115e460a005c7110e1a0adc032800b0e8e192c1a289ca8e8f0b3c0468d731a62345c6d9828f01ea131c8c143458e16192c4ce89df1446292c18886e9068a1f243a387cf06be164c69d828f1af1002e6858d5919de35a46b180f50592022c08784c70b26002a8d3c70b23b10966388870d0e1609648e28091234e462c17291d7056e4766115828aa3af462c172806f238a024412c870b07420c0c06f820703fe099c6e38d05006e12346db8593144a1ca451451d38c0e10828c5d1a704b21c44386870b23a6077c8c58d1f07520adc8eac2e10741474e6ab870b23a635f416d91d5074209648e2829b1ada0b2c0468067040e080c6e38ce722ea03143b5873b0f3a461c1a083a51b1147568e291d31afa0ea468f916b01de321c02790d8a3a7469c6ab91c50122096414687110e1a1c2c17682b705c20a2c01991ab1a0a022c8e991d101f236fa8e9c70b05c24714048828b005245ac259917501c6081c6e351d1858a473e0339182a34f471412c828d05420aac6b68d7d011a0b0c8d381df040e080c0fc8dc719ce) (ReplayFast.packedGroup 6 0x4ac60b192b0a59b04448b052cb86b60662964c03d007e32c464592a9196d4b1e4b4875ea58b0d6c13b52c38e5e2e32960c4f70b4a165a95fc06f22c54af60468276a5771a1438686a4a573454408981dca56f05f40b88caaa56b024c388870f0e16007c02e8059035a06bc0fa81dca5671c44386870b057e0af4952c2d70515221e38592a483571c44049870b03561c3c8a8811303ba0264548888719564ac60ba8ccaa51f01ac94752af901e4ab63ee8764a5571eb44198762a553024407f82ab24914a9e1d48cf08e8b1d1440752a584560b7c14552a399c61c8c67352a185b2099a94fc1dd03594a7606580d72389458e16c9162a5374a4c52552998ede031294bccf51522335a94ac3a923514a4e3958a2ea5230c3c192528f82064712945c48d1b1d4a0e1458d5ca4f31a745af527580ce1c2c8c3825d242e33ba938c60705ee1a4c344526f8d261a2a934cd8f098236628fac0930e160a24143803301ba45428dac219051146464ce83ba952307f454841c581261c2c08981c50359267607e91e0910f05a40b18caf2396322a043c2ed010e09640059278910733bc3258cfa90f7431c63445b3832a16cc68040878e160ba404383a090f31ab43454087810e0bb438891f4904b0b0c1628d3e8f9b134c2e2472587860062357c16918e10d7e26184bf24e50d1638582030741021e1768345010e0ba4385835f0d5e1ac60ff83a08d5f2654385898b074e1c4438781d7123a064c65686af01f648da1afc34505da021c35889950e16262c17483a70e221c3c2d8835f00a2015c35781d903262472358c2e90e16498a1afc9950e16262c1a282ed010e0ba42d892690d5e064c48e835f0d191abe1d3870b18d233a40b483a1040633222d8c11323550d7e1768345010e0ba41d3926924be04944418887133a2654385898b134619941a5838b0d861a4c1af8987026604f48b08991151613d43578509102e204441c887710f2464439286b10b611abe2ae8579225226822d8c7cd104a0d742ca82c308f20bd21afc30f064a1f1c3de87df10ee215443d87cd06ba0d7c161819505ea16c423c87250d5e193276dc0cb01a245da656cedb195a322c0d98c8e995b06e40da8cac9db732bc67481b719210d168da8edb068a0ba41d3918f05da1c4438786bb0d9a49a400f804f00a2015493791ab03b2148c07a91e5231e474448e8991025632d2934c06b0e1a01ec06792598d5a1a328dacedb068a0e9c8c7925f236a007c8d591e522c249628dad1b524d245860369160a4d3463c8da91ab23ca0d141d3925f1db649668e89258a4bb1a2c348869309660bd292ccc7123f31f3c68551d185d20b1403391d109661a4434686070d26442490a51b5868a0ba41d3925f1db60b1412d8067231e1b3c3668033005a00d492c80cb01be080c10386910d1a12343038693236a07fc05691e50246499492e91f8a4cb0ccc127525d932a267417a8479247d46d6016803501be1234162825b00ce06848f28995133a0bd423c91b4a4b30d148fbc2e9236546d691f8d629db70d14174870b03be0e821a2c08103be0d1403591b522a2007c8a98081068a46d40ef91510226007c049870b035601ac388870f1db5472668b81e319b946d603581df236a007c1d38157151544e618791389db746b40ee4345933a020412c918f074e0d144994a8d81c20e82545d25d19920784665493383be342c0f081e319de2a446684345858a096c03386cb0d86192c1a289a30c0e18bc3348bbf247d020617680808e6709e406287fb0f4d020612c808700ce0b2400586cb0d8649c407a89332506020404780c50ece1ccc4028a8b0c5e2a3402780532352463c1a28d37a4ea496464b4a8da36a24ca545c06b2392082c043800b04b21c44387801f009e01448d581dd15161c3436586c30d4e189c9348cfd1b7a18344be4a8b809e46a402a805301ea002c12c870d0d961b0c34e86a9151610e423384ed09d2189c2ec8491151a3b6c69b4a8b804601ac00586cb0d86020c067862708610206499806b24e2096404380670592002c5458bbf23ee4a2c041808101f6014c6509265011247fa945cbbf0d961b0c23386271b6a36c430685d914592a2e035808700160964387870d0d961b0c31786a915164a2c04b848d0912008c1e491ad09614a2e6d792570d3a2902545c06b0e1e1c3406780d500f6008c027805300aa46a4258848b24ce49945455283896612ec26084c7098a47dc6d49281840e17128fbcbbf1b5d24ce9388259010e24cc94091f704b2021c4999271250203d49418c71011a1cea941c70b012a0b84143828b051a00cc8d591d1011631a2940c0f50e164a0404a82e1051600cc01b91ab25064a14045816919914a0e25984bb098212346d75281a5064a0426084c525164a360b48cdca5172efc944c16919b54a1e6b18bbf1ac14a0e04687cea50303d439d87cf82d2334239dc067059203143b5873b0f3a1d9c39987b1242a474430387cf250149c6043806704b20b2400586cb0d8649c41d3925f2506345c5df862f1a2a1314309889f147e291494286691a161f3c17a528380ce0b2404784c1018a1d9c3b587330e761ec43ce92831a164a1604a82e10e160a1c14691d0a507019c164864b242a4a06525927f8cda0bda93ec86b0f3949ee07880eb18c549969328d30a4f31b2c36186270689))) (q (ReplayFast.packedGroup 6 0x21ac3b787770fae03140aa85b507354bde26084c525f549d61c5825b0412361c1d88d78a2f705a499191a106864924168806301e249d48bd930725ee371a983c3432656492297bc08b05a21c2c97b8d69260b0d6c4dc52f783be037c06e80d10e160a2c1438037051a12348c184c11b6545ee03182d1068603c493a92490116096c0ef80dd01a248148bd8723098e4bda8bdc70b22f64b941468286a4eb037c06e86910d1a181c349930504c54926168825b01ba034499492750f4220cc3b7875704b6077c0318cfd1a0603cc25c845f018a000403c4d2981ba48141ad8d250762356c9678d28a40b1c2c9938ae8a343096c8d08cf502d23444991814d01ba4cdc9989307068235fc12d8cf501164a0c0ef80cb01ba0344031870b04260ec48ad80f1058a4ce46cc84c723060a341438d5d240a0a3c64d92491a554ce616280df01ba1a4434686070d26097c982d10705ed468606e8169266e4cc499180df23fa468416282cb05a634346858d1f231e0c0c34651a184b633a404581df01be037406880630e1646841a08d0f074a343407893391a3e1a4434686070d260bdc3da886b0f3a097c90a9304a6770a2c68553399a1a131c942873b1a154cde0fd82071a214cd6218843900f14cce3068d96a60f4a0c08781df00c64c1c12e87a110661ddc0aa852f1b1a2efc6c78593162a16ac587530781be0374068870f0e1a1c2c16282cb1ade357414592dd006e326c2468d91095a363c24989bca343018c08791a11a2e12fc04581df260e1e84419876f263a03128d0c1df01be0374068870b177e123468a80370a5e0a2c0aa8d0b0eea0b2c8d09186a66336548fe8d1aa6570d0c168932aa65f087c1ad932d851a09da995c1fb021e077c03185bf0a4e05543ba885b0f3e4c1a994cd0103f633a2993c70b15e6169c575532382d234240fd8d5306be03748fe8d4704b633b404581df01be0344031870b2646355c3468693264e34fc143828d0606350407882c705e94c9e06e81691a1247f46a382cd01be4c8c6ab868d0d2607ec6a9835f04264c9c6a083b102de3512993c25b19da022c0ef80cb01a2018c07882f5051a0a441478c9524923482991c1691a1207ec6a980dd029a47f46a386c304b633b438586cd0e464c8c69f835b15e62d442c98d4d02a62efc2ad8b46a64705a468481fb1aa603748fe8d470e460b541af825b19da022c0ef80df01a2018c385828b050e00dc146848d1a9a164c58a833f1a8a0ec46a080f12305439e02e90e6a6430a3476d531b8b5628a298cc35b072d4a0e06e80d10e16086410f9282a61b00f498653118c0e1a42986c1b5013d47a66b692cf1a7932be3488d7c84b707d412d91e9262247a40fa82011522037c06e92d3263223a465784c70972130c8ba92b18d2218846d348e98d861b34046808f1a16358c9438bbf0a5e156c6b285d311d132be65791e903ea4b4c9864cafa3d207d40ff8a9103be0344031870b264205bc95881691a1e34449918caf059a00f408980c5035a1d9c0d888710eb6027c14682932636341a992c2cd058635ba991cc91038a32ba990c1f5263f03bc98ec0f31a314c6e11192b524c94c6610091e903ea4c0a98bc0df01ba12f42608da91b8e4c563108690a627192c6d9531182d23422987c2d51ad9474e6ae833f1ab522be06f80d100c601cc6988bbf091a34bc1de83c90a5e22bc20d426f81be037406b80d11b1e2efc2468d8d006e0ef429791d304dd4c360b48d0aa2db037406b916ca61705a468f51e984b64a6c0fa820103fe2a440ef8063199e332c66b8ce325a603bc9778cd1011a0b3406287670ed621c4435874f0fda4c2c66e864b23d2339a985c0df01ba035c0688063177e123466d8037077a0f241378cd90c0e4be6220841ca5e7181c13451e981be037403186910c42181c66d8ce5089a47a2976c5d309d9485e0ef92f884b707d410081ff1522077c06e806325da096c6658cd719c603bc16892ef26164bcc062876b10d61e7406e80d10e16461c12e921719a14c2e0ff81f526131c441db530781ba0344385918704ba4c1690b8d0a84b707d4100825b260705a468d5301a42e35a297fc163195d4bf6263917484b74bf497692ff02d2096c4e851efa3de098a12dd2ed0d86096c0fa80df01ba1b2c39185af0b4e347c3488d1d0c56346422f8b0b084e2bda97fd2ed13854bf60ff81f525d54bee68b8bbf1a294be6391839aa5ef03141cd876d25eb216c3ec52eda5da07d40ff8711076e2a441008ce325de07fc66b82d103ea332c07781df01be037406880630e164bcc062876710e21d6c97a8c8d007a4ac46558113035a06c4050848f091233742498cdea5eb2a440fa8ccb038a05d465552f3811a022466892f1a5ba3232977c4bf098633745df8cdaa5db07d40ff834325d705a4688515b9ade0d0c66946b18e160b6c35847fb803203143fd87348f5b1dbc13b88330f5934963858d251ab202548ad52e985ba1a42972d2e51a094b3e11292cea5cf01b4102853f02b14b961ad8d6ca5c712346b9478783d6022c3c347e590d61f92970c22505754b7e3ee87f2a5bb0244385829b050d1e1e1cb81990fb620cc3c352dba476031296cc05905424b5e112824ea3770d6c06291bb0331432606284ed21921d9a96acd5906b635ba969c095110d4b461f790c4a59f1c2c04a82990511) (q (ReplayFast.packedGroup 6 0xd7c062876710e2201406f80dd24221a343498d551a9e4c062e9845f09d916d698680df01ba484434886070f5207dc3b1825b00c616d46808d1b011603bc98080df01ba1a4436586c30c5636ec5df84b51b654c060ef80c50ed621ac3ce80dd01a21c2c8cc9215260116d698680df01ba484434886070f5207dc12d81df01a2018c38585b519d203bc900931d051600dc10c848d2332023c67d531da3ca33bc97dc21f2331480625f84c3240116d698680df01ba484434886070f5207dc0ef8063011616d4995931d233212fc26192faa6570374068870b0432087c99d45b5811616d498680df01ba4844348860703be034403186cb0d861c2c077862b082a2efc99582190026087c1459287097e164c06287690ed61db4439886b10b61e043ce8831033e066c131838f266b083c2dc532ba33212e4994c4bf1b5d46068c082f6a64f0d6c5a445b5a61a037c06e92110d22181c3d481f704061d8c2da81df00c64a5c68892831b2a022c0779199264712fc2618d8f177e3632986c0dd0f5207dc10187630b6a096c388870f261a0b4416282cb252e34446ca8d5d1ade4b740ec8c9b260e3642986c0dd0f5207dc101876304b61c443878ced1a12351c6a982cd058e34fc6a092dd03b232546a79307836a174c49652118f52080c9089249a4920b4c16a8d46a493355c1688d98a42349243d481f704061d8c12d81df01ba0344031870b2422355c6828d1f1b32371c8ba808b018a1d9c438874f0f264c1c6b6828b050e0864112828d1a7a01048cc8079047a18d46e4530784b6341404581df00c645d4062876910e61e9c3c080df019603441ad821f04ee0a348bc8199033a00542c98db7177e12242468dad091e0f246d18441237e36fa908d2490f52080c3b1825b2422354c6ca8d01260e35a41ad930d09821314901d2031b654c369838d69043e096c680808b03be037c0688063018a1da43b5887310d61e9c3f6827d0c9636cc5df848d1b520ef41e4861325f34be46d0530784b6340404581df01be037406b80d100c61c2c1458037043208942468d3b1b6601042609199018a181c30987671b5221c497752118f5207dc1018711076e131c924825b03be037c068806324224a6c676930723ca33bc44180c50c962efc246876b24a233e41de83c910d633dc3f692f8a60f096c0ef80df01ba035c06880630e160a2c96e80370432323c044803d018a46643b386070c2621c467c92ef8e9e4cd2908c4c724921ea40fb820303be037406b80d100c61c2c04580c50ed61db4435885b0fda20c490892ef260e344468b8d0b0e46164c14585bd0066149c0ad5307898e49240ef8063011603143b5886b0fda4844977876d10b620c43b388710eb61ea410180dd01a21c2c9918723260e164c6b1828725ba0a349868ca0a647022c06e80d10e16357414392dd051a4c3464d53078f5207dc0ef85b90ba6359412d80dd0e221c3c96e81d9041e25b2978cd5d1ac61c8c2c98c20a5df037c06e80d100c61c2c239848d006e0ef41e4828b1abe34fc93a9286a423492490852758c264be2908c0d101be1ea410181f7098e077c031808b018a1db442d87d925de12341de8bbf0ed621ac3f692751a12346468a8447242149d63d480d101be080c26381df00c6022c062876d10b61f649778489091e2efc3b38871100a49d46c88d8d0ba6111c27352ef83be49d48ee8d8ea4eb1c8c1ad8398a2f71c2c8bd8d10a49b192c5a652498f5207dc98f517b9a2e0d6c325859316991ea63b185b504b6077c06e80631992333c671808b0f524bbc8bd8cd12492339c169924d233203c407392f119a549363068ce4a49316d412d8cc90ec6338c06880df0e1603748bd8cd1051600dc2468cdd0b26333c97787a90116077c03186910c0e48148cc82d119ae47f46658cdf0ba6287a8ccd19904bd45ee2da876319c64bbc66787a904b6332404581df01be037403182cb22f6339c348860704be1e84419876f018a48160798cdea2f716d466782cb0ec6338c977825b199245ec8ee8cdca343192c926517b8f52096c664808b03be037c0688063177e12242468cdb091e00d401183bd0792184c66c8043088210743f487eb0fda21c4439886b0fc21cd43b583e500320314281810d01de039c6558ccb191a072c0a14d2999ce1b2c361870b04fa2d643d3862f10e62efc3b48cdd098203123b1c5b5040a333c3d4825b1992022c1038cd705a207ec66580ef03be037c06e80630ec6097c303917b0d22334c673861319b62efc66e84c1018a1d9c3b4887110e61d6c3d38d2919a20d6c325827ca2f71c4417683b68f530374068870b0432087c1458cd08ec7081c0fd8711076e08142da81fb199603bc12d8cc90116333c1038cd705a2077c03187a110661dbc062879d10d61f5c3d4876301be037436586c31a52334410f835b073209f433b8ce70d2218ac66f8bbf096a3372694c25b040a332404581fb199603bc06e80d10e160a1c96e828d261a32322dac169264646841a1924922f616d407393070716053412d82091a5205bc93a4d29821e0d0c16880dd01a2018c385920506b634a412e821904360a2c6928d23192e084c9544d2983be1e843ce883310d61ddc3eb8155073616ac2d78b0e8b6b0d0c924810f01160b441c5814d04b6077c031816f260e082493a8d29043609743d0879d1066) (ReplayFast.packedGroup 6 0x47941ca81df00c60e3494580c50ed221cc3d387810196037406b80d10362341c64e8cad22f60d6c9a9819f0026043413b8cbb051a016c056517b9a1606cc65a4c9d9a0e06c412d835f25a647941ca81df00c60e3494580c50ed221cc3d3878101960344964835b26aa067c8bd80150026327413b828d015a4d442238ca2a59306c412d835f25a647941ca81df00c60e3494580c50ece21c440280cb01a235946858447036a325c02b80af091e083c2734d078362096c1af92d323ca0e540ef8063071a4a2c062876910e61e9c00482ed03264d548bd8d07000a01049648d2319264c8413b4d13891e139a683c35f25a6096c8f2838d25160e540ef8063018a1da443987a703264d548bd81b11a260814683935725fe332a9abc1b302d232aa683c25b06be4b4c8f2935902d2324468593571a0d4d666688c8d199a4d5e76d932d843a4cb28bdc1b51a16341c10e829304ed344e1c6839504b60d7c96991e503be018c94580c5032606440d8876910e61e9c39a838b01be035c068870f0d761c3436682091a2606cc0da9359022232749ab917b21a214741f8848d007212b410c8edb00320a341e182771ac54d663858cc1198e33142e9872316ad4d5e1af80df01ba035c068870f0e1a044464e81430a3245ec13384a6a2f7037c06580d1091202bc6508593194932761af92d3071a4a2c1ca825b23ca077c06e80d700be015c9a98c9c9a270d7c969838d25160e2c1ca825b23ca077c06f80dd01ae034468f8d0b1a364d4c8bd8d13079212329aac35f082a037406b87a58d961b0c11187a4a6a3096c1af92d323ca0e540ef8063071a4a2c062876b10d61fb406e80d726a14d4e03180c50ed621ac3f68441077e4d4620e934f8c0e09b29a6cce3198a329408781b703314d2e1af92d304b64d2694d88831a094d1e32584828f9f0d7c96987cea68b1c8c2c9896ca61f077c0fb81fb19a235a429787230b2616f2945c2cd261d46c63b5886b0fda0ef401b806308824bcc20e46af828632b21cac38d098a130c6e381fb040a46c468f438d871a130c25b8dbb03f6081468c816919bd0e3606f80dd0d1a1a4c348860706be096c96991e503be0344031928b071a35ac6de82cd088e03149a1876b09d221ac24787ed091210741e18db4871b4a2c06f80dd0d1a1a4c348860704b60d7c96991e503be0344031844d26861abc9a2838d083e107429783bd0786123466e81f71a2d0e368f281df01be034438587ed0fde21ac42d876b0eea03141668d0b19de35940fb84e919a2123c087852f091205546b18395071a164c5a8534580c6037c0ef835f25a6096c8f280dd0d22181c945844d268e07ec9a28d68a68f1abc03180df03be0d7c969825b23ca03743488607251611346859345859a03143b892df25f11abe03180df03be0d7c969825b23ca03743488607251611349a292f90fda21ac3b580c5059a1aba3e7c2050f9d4be6031841f083a149c1e185bf25f14d1603180d101be077c1af92d304b6479406e86910c0e4a2c22693430d1a1a4c9768d65059a47329a1c809101e21ac3ee87ed0ee2107406283bd07860b349a0c48d1ac54cf62e990c8a5174a2c6cb81f9040634740b48ce4a5170024945933d1a2207dc66b816f267f0ec46bf533d80120e940fc82031a1f343c0b78ccaa6574cdc6ca81f91a354a2e94585a3040e4bde0b4930ca51700249458d95074a05fc6c3528b889a037c06e868d0d261a4430380632516080c0b492f6a517037c0688d910ba613b4404886b0fda10741de83c325154bde105800904b60824903c3a51a1b05fc66a4caf92d22022004c009195e35bc0fc82031a1a05a46694caf8012037c06e870d195e481c92c8d7c995f0d7c96980091ab2096c678835b01be03743858caf1ae22efc6b993151afa4b8e325871f16c135ee166835b002a005c0cf847b04f932be12d835f25a647940048d59059a077c03180c50ed621ac3f680df01a235ec2268caf083a0ef41e192e2995f037c06e86070c1632ba133c48d006e099a5a3c52f0e462d1a004c0df01ba1c3492c8008a44711348e6c063244545b6915841e80134cac12d835f25a64794031800b0ec6002499b8d1119ea36646ae8d9503ee335c8ee826e80130d7c969800b0ec64cac388916d22ea00241db517589824bda004c1fb26560d7c00592d30ec645b412d91e503be018c062876710e21ec400487231ad2473499e8d3a8013096c1af92d323ca002c3b181df00c603143b6885b0fb207dc1cc800919a20d6c664400984b60d7c96991e500161d8c0ef8063018a1db442d87d907321d9c43887b103ee4cac8b687110e1a00248e682b705de34dc0b1899d1969002612d835f25a647940ef929b04e600228b6c25b06be4b4c8f281df00c6347c6b681fb1b8e45d4062876710e21ec48b6933d851e0bba97cc0df01a2018c6d98bbf091a36a41de83c925f14bde97b84c7098a07ec9015323977e36ca137c1df264603143b5886b0fda09ba99dc52f23e14ce61af92d31aba096c8f280df01a2018c020821d003209e41de864b25154cae388820b06be037c06e87a90d1a002c1db522da45a36b425e8db6a61b36541028cd6a4231d9c06246af80e635a410286af19a11ea638686ac8ec74c941638d5c8b6b4604062435f8f5207dc2da8d0901de096c676808b261a077c03187631aa6)))) (q (q (ReplayFast.packedGroup 6 0x46c66e3859322e5099e6d4859304ce36928bac25b06be4b4c8f280dd01be063c45781f92512077c03181fb1a0e03143b38871100a034434693150d2636ac6d48da708be164c2748cbb1b4922be0c7835f01be03744578207040a4a248d88a95177e4c54946816922e94a3667384c119b92a561028a94a5134a2416682cf1b1a4c546cc5289a5a635746b09315251546c68d888af040a081c0c7825b06be4b4c8f281df01be037403180c50ed221cc3c087a725122efc98a87cf251a0664009810f04fa479c673528d915e1f3c10385a306b64bdc68847cf86be4b4c3e78d0aa513336c6b08d8d021e4b2a8d8c8af040a46c48b1928922eb45d468f5289831e4a2425d84c124c24a32944d173240f12d46df51f990d61ce28d8c8af040a081c1af92d322c646c46dcd28b1b7146c6457820522c6064c0d8818f0012096c1af92d323ca077c06580d100c603143b488730f021e9c3fb91b11db62efc8fc8d1f266e345c6bd864b08fe09ec247809d051a02cc64851f9832606c4102800904b60d7c96991e5036606d40b48cab191a4aa49ac4edb836234540d981b5197a327c9548edb265a34ba8d8c35f25a647e2457c8af23624c0c67151b1915e164c54a8bbf251a345a54ac18f1529458e1af818f01be037498a8a95a5123452457c35f031e341c969838d04b647940ef806304060e541ad82cd018a2a543b3876910e221cc40287810f4e19e40cc801304fa22bc6d48dc7177e4c4a457c25b06be4b4c8f281df00c603143b6885b0fb2063c4574d0781be037466c92fd1b524c5c9914cd9a62a36a425c8da6952b06c41af92d3031e0e341018395059a0d6c12d91e503be018c06287670ed21db4438887310b620143d387d90cf22a546d48dc71a362efc0d981b51b663314652864b1db60a3413d4a95872a0b341ad88af8b2645cc3d2c723073119e60c7835f01be037434693150d2636a468a8dab2602369a1cacd8d1b2a2efc2c98d8e871b4a1c2c98d68831f096c1af92d323ca077c031838d072a063c6828cef1a0e0b3c062418f8f4a0e341af92d30e1619e40c78cd9169a2a541038d5d1b3222bc687c64b1b1d2a5633c818f0e1633645a68b51152a0e3420a825b0d961b0c10482590ce218945a54cd9952a1e9466c8207266e05a466b4cd98cf22a541ca838d04b60d7c96991e503be018c66c8d0f0189336666c8679952a1e941c6841506be4b4c36186cd041607e40fd932b1aba36644578cd70ab614bc6c7864b0b262fd20c7c18f152a1e941ca838d04b60d7c96991e503be018c8d89207018a458c20a86c30d9a156c104867904b1481e54a87a50012096c1af92d323ca077c3b488730f02066c0878cd7240e332a8d8ca950f4a0e541c6825b06be4b4c8f281df00c633640628d0f22c7081c6dccd5d059e3662687c35f25a6096c1048d0d84b20b3c8fc4cd98f4a33642d1820725ee4cda66cca950012096c10483a51a1e05a454a839506be037c06e80d701a2338c2c98cdd091a46c41e48cd8952b1e941ca838d04b60d7c96991e503be018c0a68203261a35746cc82cf018a1da443987f7115e2a546c748af84b60d7c96991e5072a077c03187a5071a36646ae82cf018a037c06e80d701a209be24691b10792362a0c7c7a5071a105412d835f25a6479403186c30d9a064c0c788af041607dc0fc81fb2656335c2ad8d5d1b3214bc1678bf50c9609ba33cc2cf19a235a42978bf50cf22fda457c8af040600241d28c9d9a1e05a468648af83621e941ca838d0012096c1af92d323ca077c0318d5d1b32344416781b3036a031465c8c9b0ed24aa476d88731a560a3439a87a726711e961ca838d082a096c1af92d323ca077c06e80d700c64a2c06287690ed61db4439886b10b61e043d387ed1062341c64e81f703f62d1c4578db903324bfc009810d021e09dc655828d0f4a26746668293191936e60fd81f706be4b4c12d80df01a2018c972835b261e35946688d691ac6111c297848d077a106a5a3d1e50e162d1c5a8819f021e4a8a5a3d2e506b633446b487230a5e16f2457c1b104b60d7c96991e5072a077c031838d251603146838c9d03f607dc3b5886b0fda1da443987a70f02002406b819325fe36e497c9163168e4c841468277115e0874666532181be032c068870f0e1a02b4059802300b612342534b478d9a1b0c20a855b0e164d346548b4719194be636686c3082a156c3858099036e4d346638b47195522be12d835f25a6479413b827b043a34f469d864b115d36e606b80dd06be10541c6825b25a647941ca81df00c64a2c0628d07193a07dc0fd93530d9a1b0c2ad92f90872112c2238db91b3e14642c552f984b60d7c96991e5072a077c031838d251603143b6885b0fb21dac43587ed01ba035c13686070732107c2d792f8a5ff1b3436184150ab61c2c6b68cd1168e35a2683c395071a0d7c12d80df01ba035c068934b091a46c41e48cf6993b096c1af92d323ca0e540ef8063071a4a2c062876d10b620c464e8d6d1aca342c68387cf1ad21c8c2e985b8993b327412d835f25a647941ca81df00c60e3494580c50ed221cc3c0835b033200549a8844d088e36f2964c5190b21341e12d835f25a647941ca81df00c60e3494580c50ece21c440280df01a2359468584470f9e35a42c985d31ac6139c65dc48f0911327612d835f25a6) (q (ReplayFast.packedGroup 6 0xb3498f859303da00940458063254636bc08780f3097203143b387690ed621c4439886b100a1e043d387ed0f3a0664980868d0d221a4c303932d1b4a4c546a68343043e0992980cdaf097203cc06a80db019e13446d2844725e64c0413b52f78b2607b4045872525ee025c266802b09194c7e036802500121c3c38692f7059a4c7c04b84cd09121234071868d07924cd698784b0a63f164c0f6808b00c636bc07984b9018a1d9c3b5887110d620143f6879d263e1a3434886930c0e4cb46d29315242a3532996c4b901e6018c22384ed0b4a107a98fc08b0b2636bc07981ed00c612e4062876b10d61fb43b488730f4e1e043b38871100a01b400480d5019e13446d2844725e609dc98081990212005498bc41b2627149c0ac52f380c6086400b821f083a4bcc6a6530183621c3c386828d260202b4059805b094d4c066d784b90e1e1c3438584ad194202745a185a709cd45de0d880cf01aa06cc0da8cbf22ee328297bc59303da022c39292ff0cf319e494347258e1636bc6b184b9012a221c145835f04324bda012c195032e4c040128ce30e4a36540b48d1b074e05bc6c34d0f8d260bda59ac02b01c50096012808b166a025c2668489091a123c1de931305820ba46c88d0f07294c4e3868b35012e1334244870f091a0f24258802b2625360e1478086966b00942c993012546363c0b48d17074e05bc6c140258b261c2c1ad8b350052009401580d901b60a2c9a05301832e0654004870b26021c949818d948e4b022c385835b1ad2025444382e325fe0a2c6a98db3043208941688d3b008236ec03180f3096a466406286070ed21a4443984d10e6a1c946d4530180da2cd498b930107294c5e2c9806d166a4c2c04b84cd0912123424783bd262e0b0417491bf1b214c5e38685932616025c26684890e1e12341e484b100da4c4e004868d01c64c3e07f86aca61700243858d8f26070ba41d0530185d20d128d3c0ff234d2cd62c9819501161c2c1ad8b35071a025444382e30516086497b92ff8e164be604a82e3051600dc266848ca5ef018c6d28daf1a9a134407984b905a24a3634892058c0e466259ac35b032a19e633c84c30b26022c004870f0e1a0d7c04b84cd091212342478037077a0f242588b3501fa46fc07182e31ac90d7e031870b1ac636bc04a888705c603cc1af51d38c561a4233cc4c30b26022c004870f0e1a1c2c33c8097099a1224246848f006e0ef41e484b1166a46fc6b282e3051546fe0458d0f81e6111c8df4b358e160b0416380e3051603fc6ac467980c61c2c68b8d631b5e03bc04a888705c60d7e14584471a9a08941688d3104b70314020818f8ed625a403c400984b600240798cfd001203cc1af80df01ba1c2c0c781f903f619e49308b352562474c6878d951b66371c1ad924c9a1f474c59a800901e619e4930818f03f21c2c9028b4d16a24a343918d0ea5d72d142d58b48a51b0d7c06e80df001203cc33c92b11b7d48160c781f9001203cc8e9835b1b21474e1af800901e6341e9698d64966b19e400480f324c236bc0c78593001203cc0fd8dba952b371c2978ce6915f1b3436184150ab635746688d691ada14bc3918bf68cf31b340c781fb0d8607dc20a855b03f20024079835f25a648146b286790e1636446dd835b0a5e2d1233cc35f25a600240798d65031e07e46c8835b031e07dc00480df240a1b340fd86c3082a156c07980e701a201cc3858dbb194636f42c9852f089a36bc59a848904cf127c236418fa63e00261af825b01be03740c7800919f22efc98a934a8013063c004825b06be4b4c8f281df01be037403182670cf207dc0fc81fb2512341c06287690eda21cc42d87810f4e1fdc3ec88af262a22bc5df8a950f9e3b6c087819f06b634366ca8c9da342363a3e7cce70f9e366254acd5d19a235a46b6872307360ec48e948af99b635846c687cf821e0d6c0cf467984ce063c12d835f25a647940ef80df01ba018c3858679040e081494488af193a2a545df87cf1a1a1e044398769251a0312686c19b033a043c1ad8cd6993b22bc33c8205040e099c0c7870b193a34349758bbf251b4a34934835b16a22d3433b930aa5d736b491684bb24c1343664e88af01ba037c1af818f0cf2081c944820504ce002412d92d323ca077c0658063018a1da443987810f4e1fdc8b18d0d177e3b6c087819f06b64baa76dccd719ba35ec9a34d0d9b1a0d6c76d4c9d8f9e19e2457c0dd01be0d7c33c9315152919e60c7835f25a6037c06e8679115e4a241018d0c915f19e41af8009031e341c133825b25a647940ef8063018a22bc1d28203193922be3b6885b10621da443987f70f4e1e048f281df115e06740cd801525c60d6c6c68d99177e4d1c6c752e38eda216c4188d5d1a1635a46b687230b72174c6b248af83be032c06881b1115e458c9718d8d1a222efc0d981b51b1e32e464d864b00ae120424780aea5c71c2c1ad8edb16a22d345df91758e464c4a8b1cd1f1b3245e41ad828d033e004c13b48af9aba342c6b48d6d0e464cd233cc35f031e341c12d92d323ca077c06f80dd00c619e48b1880f04061f7494487718ee20312133c18f04b60d7c96991e503be037c06e80d701a2018c45781f903f60e54944838d1a0e03143b6885b0fb245d41338bbf23620d6c96587a51b654b2e1ad870b25c54a8e671859319b9) (ReplayFast.packedGroup 6 0x34240bf8d44a6c31dbc419885d059e184c9b0536d80121c2c1d08d90a6bb36341d482111a294d5e01286c30cf22efc365862f12fa07b4045870b06b60b349ae872316ba4d5c079936ca6af1c8c97e806326ad4dae1e480ff09614d7699c80f31b7d4ce616692fd00c603143b3876b10e221ac40287ed177e36b497e9307238636fa59acb350919470e031844723854c1e38589e2a387025c2d785a70836139c1de848f091525f6004870b238625f49698d5d237f0b941d0497d804a470c6cc8679012e4bf40f6808b237e25f407082c105c20b5c24683951a8e35bc1e4861301e24ce46c5497da37e00948e18d990cf20624388870f26b225f492482c905a635046a792dd075232540ec93071a1125f604b870b051600dc245848f050e0a343618bbf0d9618bc97e81ed0116018c38680c50ece21c43ad880526c64d7424f92dd01561aa49b985a726d625f4275936d9a9e184c6d3536b8cd219b491a819312f5366612c8d98a37f470c6ae936b004a35b469f82d3071a19e404b80e10912123424783bd237d4dae00491b2a38719e404b91c301c20b04244848d091e0ef49b692d326d54db633c809723860384246803705821c2c9b682d705124dd407880f31ae94dd601286c30cf22efc365862f012e12341e4848925fa07b40458063018a1d9c438874f26e21c8c9b9c70f0e1a1c2c25886a901564d7c0c98b6116ba199c5b1537180c636b46d1936f8086110403c536d8cf2025c8e180e1091a0ef4244848f05824dae1c691bfa37e35928e1c02526b24da48e14399a5a64a2c1cc5369a5a6359497e808b03da018c94580c50ede20cc42e8d6d0e464d849b3c60726cb01bc13653618d321a0a9acc0f101ce03cc6b28d7525ba328a8e1c025071649243618679177e1b2c317809725fa07b404580630e1a1c2c062876710e21d6c8e1872326b20a1c145828d006e122c247936103262d845ae866716c61aa496e935d26c700f40515361891e0a3403180c50ece21c43ad86c30d9618bc38680a526ba4b7405586a926bf260c4c0866712fd4d766518c95193e111c9adc61323994d66391802525fa022c0f6838b2492018c062876f106621741c68d3f0c261a0c34c8d64a387025c04580090e1635b4143828b051a00dc112848b1a7a123c8e18041014632a29abc0c50eda216c3ec8398a6ab149c0ae53019b6e1b2c361870b26ad19e601285931b6e4bf40f6808b00c636bc0798679058203143b6885b0fb24d546b193011b1e0b9416d8d4d0e7635ca9abc62f24ae2d729aad2fd011607b46d780f300c60b04062876710e21ec46db82d71ae6368634e82f68cf3164c6d780f3004a36dc97e81ed0116018c33c92ef1ac60b3c062876d10b61f646d053519b5e1c2c68b934b8ba62d5a6d0c0090e163684985c3a11b1d4bbe031870b012a221c1458d4d005200dc10c822505a634c406280410ece4664438860725de495a33cc5931b5e03cc0128db725fa07b4045800900c61c2c26a84150cf2358c16780c50eda216c3ec930107420e52980c5931b6e36861ad81ed059e1e9233cc0db01aa00942c98db725fa07b4045800900c61c2c443828b1a9a00cc10c82d3018a1dac435879d04ba055c1d092a30686363a012c679004a025c5df84cd091212346d4848f077a0f246d08043088236ec045806301e612dc98082c105d236540f5818ea60312dc079868d0d221a4c30384e92196248a97bc0f1097a488a012c6791b66022c0318dbb01e612d401280e105820b7417382e905c635e46a98d951ad2087c0f5930a84f74c043b340258cf236cc6dd84b500121c2c13d80251ad24d2c0f592f6a69b0bdc8839186a69719e46d980090e164cd497b418d896a018c1e1818ca66b1a4430384b501e6022c03182cd018a1da43b5887310d61e043d387ed0f3a35ec4918da9262a48546a9492380c60636223841c804b1a3434986791b7603cc012808b0012018c388870d0e16025444382870516354c1468029044a038c1828d79057e0b1417a80a7031a248a13dc6791b6636ec004870b04f64bde1d08d949a1f343c345427b8cf213446d484470786033c06a84b501e60094045806303d634ec6b482cd018a1d9c3b4876b10e221cc43588050f4e1fb420e86070d161a4c274848f08ee1244249827b1b42329491cc28d247134ee031870b110e0a2c6a9822505a2096c69d522980c6130c91492f6a63f03c40738c98a5ef018c3f6879d083a110490a8d489b3f03c4261860f244519e697b82e90582038406985930cf20e546c78d910912123424783bd237d19e697b82e705ba0b0407080d30b2607b404580630cf24c7c5df8489091a123c1de83c9266a181c3448693269635d46d38d9f01e2130c0218441031f063c062534b83da022c03180f3097246fc0628d9b0ece114c4389341900a13a299ac1ed01164cd46ba8da71b3e03c426193398882473299ac1ed0116018c07984b9237e4bec6a5531f80c636bc6b98d4d01e612e410f930b818a46643b38607260321c434487b11a1d19e697b82e301b2164c0f68678a5ef0024387870d26161a3497b809709124c0424652f7a6161a3401292f70b2600243858d8f1b5e1ea41d4931f1a2e232e2e988caa63f45c488f530ba5ee164c266930aa5ef0024387870d25ee025c2668489091a1a34980c02b07924cd407152f7a5ee))) (q (ReplayFast.packedGroup 6 0x181c1a1914b199a10e49294d779aee05c46695357812a1dac435879d0ece21c43d882d50012018c3858d7126ae0a341448033043209741a1815719b54d5e16a82eea2bb0254004870b050e0a348a6876710e21ec416a82ef1ae1352604a82d5011607ac03180c50ed621ac3ce87ed00121c2c20a8d2f1a9a495c12f82630432005c1a1828b0842337406c93549a5f022c03180c500120f0c23a8d2f01c21712697c0950ed221cc39a876710e21e4c3a7808b00c61c2c143828b051a00840198219044a34840208019047601e4086831f089611046598d5122ba352223ac3c3012a018c062876b10d61fb4004870b0c26108429385c901c20a2c10c9198832302540458063018a0094004870b05ae4b3c2da828705160a3410c8191229a36943b488730e6a1d9c438875b0116018c6978c9f008211d20c8c08b00c603143b488730e6a1d9c438875b26ae01043ec8d4d192a0f0c0c847d980c61f629abc76910e61cd43b388710eb6022c0318d3119260f0c01e81918322027a983c2d5011607ac03180c50ed621ac3f680091ac634fc9a58d612486133c9838cd0a697184c0c68d64a673009493a8db7240e35b404a88871aae0e2c92481eb0116002403180c50ece1dac438886b0e9e1fb490e8dad2486133c67393078b92043c1a1852723e148761e1921d088e36fa90ec0950012018c385841b00f2149c01e80410b9232a469e80e1243947a63b5886b0f3a35b404a88871aae0e2c924800900c61c2c8f482d704360a2c12e802900660d0c0ab8ce6a4eb00243e65229a446369425a8da6a44712f425b8daea39b0b1c1688d4093bb1c3417192588f4b018c3858d4b1ac20254171828b0432097a33cc10f0b670d0c8f840258d961b0c38580250cf2371c2d98bbf1b52473491483991b2a1e940f081951a360ea40058d530c5e184c4ee47a59b8e1e9416784c50116018c10f87d98c2646621ccd229011607ac1ad8dc7059e2efc6d484c5073235e43ec8dbb119b1c34385869d0d522d8c3388b5e8fb3488c6e24399977e49d46e38da9098a0b3c03180c50ece21c43b5886b0fda1e74466806f0eda216c3ec876910e61e9c40282d91b760e6496ed34f12450e661678097077a005c245827d091e0e6433484e8919b371c1678da9098a002403186cb0d861c2c6a9862f043e184c13288cd083e0d0c293815d19c5473601286791b8e16cc5df8da9098a025c0458d69110e354c169861325ba1a646ca81eb23994b7633c8d6901e24d6416b8d78a39b49d45df91cd1b5149d65df8da9088e36ea2d9c6790b6648a60798dbaa387182c5ac519d9aa6371c36586c30e1636a44efc62f12fb184c5ac45b585ae4b722d9c0250cf2371c6d984c10b6a365434c8d690c9616cc3d2cd5300160e941d48d8702fe346a2d9c0250cf2371c34c8d6901160624385869b1af2292c39d85b313bd1a6e004919c8d33002438591d48b6b009433c8dc70b6a4b4c9658d688b6b009433c8dc70982022c0f5806305aa03143b488730f4e354c2da8d690c960d6c10f827c8b6b19e40128dc70982022c0f5806305aa031434c8d790d360b542da4699812a1da443987350ece21c43ad86790116018c38582d725ba0a1c1458ca5051a086401e8475a6c6027c23a81918322006233cc0250cf225f491487a50d3203bc0798d9126c2002a34cc97d004a19e491487a51b320b3c97e81ed0116018c06287670ed61dbc438886b106620143f6885d0d32002c6b783951b221a068e1869d1b0a1a0234cc02525fa022c0f6897d0cf21e946cc82cf00c603143b5886b0fda1d9c43888050d321e3c5df870b26ea2d849a58d85812e018c2238d130cce49d2689c447012e018c6894699811607b416781930d321e3e6c883a526c205fc6c2469980c603143b388710f1e2efc9ae8063018a1d9c43888050ed621ac3f68097088e1a6493ac4ed09d21694247841b077a122a3d2c1ed01160d6c3d280f31b7e1c8c98347a5859a4bf403180c50eda216c3ec87a52671344e491841f077a1694689848aa4a7010403c522992fa19e4012925326ae48a407880f31b220b6c6ba5229804a19e44be925326ae366404b80e1091a0f241de82c1177e4bf40f6808b00c603143b3876b10e221ac3a787ed24ea0b6c9b992290c264dbc6a45275804a366403183951a8e49d46c55357812e038424683c9077a0b043618bbf0d9618bc97e81ed0116018c385835b26ae031407992611b7e1c8c5ae86131a9d4d5e38593570e46278a9bbcd4b0c1635529abc76b10d61fb497e80631b5a368c98384410b5e106a929d35724a64db607780f101e636446ba936187523462929c97d004a4d5c6cc82cf0cf22efc97e81ed0116018c06287670ed621c4435880526c24dcc9bb936d25fa022c0f68d99059e018c062876b10d61fb43b38871100a494c30986992659494e38686a91b320b3c04580631a821a749298c5ca6ef1fb48e1936ca6e736646a5873b1ae14d8601292fd011607b44be93571b320b3c03180c50ed621ac3f6876710e220143618679177e1b2c317870b26da4dd49b08b5d16c2199c9b9934b9b1a0ea49a58d14a6e7111c30992ed1a8e0ea46845361811607b41678063018a064c9b09372a6eb2efc8e18d819b1a0ea41d28d1502fe36029b0c76710e21e3c9b0935d9b1a4d741d485d31a294dce6a383a9074a) (q (ReplayFast.packedGroup 6 0x36dc9cbc72318414e5603184b7088e10549ba876b10d61fb4956876910e61fdc3c0876710e220140f586c30d9618bc0129327272a025c244848d091e0ef4274924b12454e5622384b7082a009404593951246495c30984831aa6342433392eca64f00943858dc71a3e47a42e99326a72b00940458015078610640cd8d17041e3042956c4150836107c1de83c31b02495c6db435f888e12dc20a80250116018c36586c306be36546a381ed255a3664924862f0c2603146108c1d0ece1dac334887110d620143f684ed0b56107a956c4b7004a022c03184cd1b1e0f0c956818d0c1e365a956c7eb0fda21cc43587f70ed611f4062849305961fce64d85b51ab90d7e22384b7082a022c004806303d60d7c92484d5018a4ab429387f3011607ac03180c50eda216c418876910e61e0407080d5004a06243858b47152a34ec145852f04321f6466752ad8ed621ac3f6876910e61e043b38871100a07ac06780d5088e12dc012808b0012018c20d841f077a0054245819f0336123c1ad81b109ce47a41078613042e34221afc1eb01c2036c06a84b701160024031870b06be149c95680c5059a0b446a98d3f0a5e0a2c667939380660562956c35f0a4e133425b80090ed21dac439886b0f021fb4666892319ca1fce06d815c86bf13340f580e101aa111c25b808b00c61c2c9c880c5059a0b441af8d3f078616d4143841b192a0a343f98493255a4d8a9c8c0630ed21dac439886b0f021fb4666841aa71f124c5d64ce599ca183c6a9852f199d33966e2852f19c94db606d815922f707ac07080d501161c2c019810902220a2c0cf819b06b645ea666c1eb004a022c00a83c3033e0d6c1af4025999a4db40124a478e1a1aa436586c3148e35c29c5c70d03230ba492c4025804a00240c885c4a3a710548e9534b877a0f0c6c08daea3a71b2c36191d2a6171c2c0f083a11a2148d61d48d909b03025c246478f8d261c2c5b0866d16b5064666680250d961b0c38684cf09a636640c88d8d270a1e3c6b886a90016291e34e862f1482291c3388a4e8f1f333401284cf1b020646666802509a6366426786cb0d861c340c88d910f1e1aa40058d4f147f18bc3098a3f148219a4522478f999a06443c752258e5613b28f6cb5b16c219b45af4d498ed621ac3f688cd888e018c4664191999a009426580e100121c2c9858d49199a00942698d990322133c386870b0c962d848f68b590cda1a945af51ed8d961b0c3124d49804a132c0708ccd00121c2c98584b30116333401284d31b3206441678063032a03143b5886b0fda111c466c3c31a91064601284d3199a064446692d300163572466c02509a61c340c886a9088e33346cc84cb099e12cc07080d503121b2c361870b0c5e2cfc143828d1a5e06545ad8613119a35025adc70b246a2d6a697cc910116018c69791ed1ae5324616482d31a812cfe03180731ab234fc30992248323038466680090e16064496983a11ab90646666802509a6366426584cf0966038406a808b00c61b2c361862f27162cfc9c681910b6a357469f83a905a64d2c499922a8323333464d819107520784648538d8e1e1c3404c8493095a2cf259fc70b1ac6495c143923506062d6a59ec70b167e2d0c3388b3ca717333401284b3011606540c9938b22ba06442da8d5d07520e94685817f1ab50646666802509a6366426584b3192e064464a538b999a00942698d99099612cc6b18d4d03230b4c0c8515d807a0f0c24980a10ebe21ac3f6915ca7130d0c9c3c64b15dd4e162678da6999b00940048ccd0b894e0e03782d901c5333601284cb1999277e6d78dbf0c96277a9c0cca30b6a35929bfcd6d0b6a32a29bac6cb0d864dd2666cccd01e6039c078802526de36bc6ba8ca30b6a4b2c6b249df882a1b2c361870b13be353a666c02500121cfc666517785ce4962666c025001245dc666531585ce4c529bec6cb0d860b74348914d0c554dee004917789661712666cccd004a00248bb937b2596369492184cf19ba172429d81711b614dee8bb937aa6e7002497985c91b5a4dcc29d81711b8536ae16c92b1262a1a3434984ed08be36aa9bdc02500124bcc2e2524fa49e337a9bcc06324094dce6d6924319cd19e60f5808b0cf14a36031928ca5e7133c2698daca2ef009400485c5199a0b3404581eb00c603143b488730f4e4dcc965937900de1dac43587ed06b603846d7844725e609dc14680e100de022c0f58063018a1dac43587ed0ed221cc3c092dd011600540cc81b122ee43fc68b5379a6e6105466682cd011607ac03192cb1a9a4bee92b92faa6e7009400493730f9a36da9bac2dd23a54dce66682cd011607ac03180c50ed621ac3f6876910e61e9c3c080251af6457400485c526df134c6df515d80c64572666c025199a4ce6004873e999b00940049275199a45349164ccda6720b540f580250116002403180c50ed621ac3f68ccd25a6358c9ab8d612486133c66885c90a764d760b88d66a6af4b4c03183c326ad4d6600485c4a6af35948aec4471a9347ec20d4ccda6720b540f58025260e06446a4802503d6022c6668d518012352c92184cf199e172429d81711aa1333604a82d500c603143b388710f620024385915d01b203842e49357248614ec6bb8ccd24a70a2414682ee999b1dac435879d0ece21c43a78063006e0864112825f04ba) (ReplayFast.packedGroup 6 0xd6c5a6917516a14bbe5df841503d6022c6dd9345250e0b5c977534580e20094004872312024d1407182d71ac94d160c487110e1e03fc08293811a320764956c1b526894a3603886cb0d860ef43138436a343009400486cb0d861c2c31788ff26b6184c4798c1d169630841ad87230cd235a48d08c1e8f2700249ba82dd0d1a01c49d08d4f1aca0b4410f928c847707ac1af80250116018c38580d501c24ab492480c50ece21c43ad87931b7636fc3918b5106b635949c092cf05160a1c01e8d35004200cc10c828d0476027c18f812903620504660535b804a1c2c6e391e926270d6c3908b50a55b07ac1af808b00c613342688daf1a9e369c1e182d1018a1dac43587ed083210742268dbc8833183c6de435f86be4dec20c8d4706be00242e280250116133c26984cb1b1a36646c786130786063499792058fd6366e43987f688330d7c0048419096612dc25d84b526fa45ca20cc35f001210642e24ca7812a0b5c0714c9f812e12225a3c063088e4ab2466c35b118d10660f5835f0116018c26784d309964924062876b10d61fb420c8d4b119a353220cc08b03d6018c062876910e61fdc3d3876710e21d6c26584cf01c20354012870b0832111c9798da5168e120423e864b000e327a20cc08b03d6018c062876910e61fdc3d3876710e21d3c36184d30d96133c31784cb01b600946538da5168e106423e4ca7811607ac03180c50ed621ac3f6876910e61e0401280090e16329c1ad819f1696042400a810f0c26106c9898ce6994f022c0f58063018a4d6c8f4435f804a022c031835f1b364e546538d951a8e36340f68071177e363c9d592491b3203143b3876910e221cc3a787f7265e0ef400b8419087248129d5c00905ba1a3434893a10c0e365c6ae845f05964e4a9cac4b9096a480a653c1eb1b360d7c012808b0012018c3858ca7249203143b6885b106223fc03893951aa6355c3918b51120216e41ad85d31a7e342416b93a9820a038a9cacbbf011607ac03180c50ed221cc3fb80250e164e5422e93a927560d6c5a893ad03d6022c012876910e61e041ad819f021201c400487cf1b86150c0ac53ab8eda216c418876910e61fdc0f5802501164eac8f453a9887201c404581eb00c60ef400b9205a40a10c29cac76910e61e043b388710e9e07ac012808b00c64e549d493b186b64ebe0cf800300f14eb69a393aca7532efc038876d10b620c43b488730fee07ac012808b001247a49d487230b722e0c2e593af05ae4bbc9d0847d09be309a9d7d2871ace11f423184911abd23fe36586c30e1636a46d6862f0e4630845a88c2511fe199c1ad8c271ac2468616b93a0994f07ac012808b0012018c385937505ba1a343488071177e1a4c30393a12342329c6a98d551a7e117c166835b018a2d4459b8767084e21c45a288050b5613b2653c1eb004a022c00480630e160b44062876910e61fdc9c9845f1b6a35ac23e849306b6329c46380ff01c54e4e03180c50ece21c43a78079000a46628d0c1eb0116018c00a91a11aa6355422f8d3f27260b3406253a18e1602541438305860a038a9c9c025011600243b3876910e221cc402878125da066c68481b1020a085a8d0c01703d6022c03182d12331366e1af80250116018c06a80e10966366c6ca8d8d03da2efc2688d8f2492366406287670ed221c4439875b0fee4cbc0039393234235729c9c70b0b6a0a1c64d828d0926028a997d34708fa357424985b51935366e259835f004a022c031870b03d6366c92480c50ed21db4439885b0fee20c49978bbf27424e8c9c993ab06b64d1c5a893ad8e4636ca9d5c70f0e1a4ea439185b909b611f45d792870b6a12b29d4cdb31ad211f42da849319494e4e1af8063004a366c259808b03d6492406293a3265e00243b488730f021db442d883127524e8422e84390ede20cc42e876b10d61e7406d83bd002a005c0cf835b2726149c219860704ca0e3c34184e118314e4e0f584b301c2036c06a870b0cf24e746718d691b820a2c2a19392a7471da443987a70f0207ac045917323d235ec9d153a983d612cc6a993a71aad4e865df876d10b620c43b488730fee07ac2598025272a4e8c9d093a78e464e962e885b8a74307ac25980e101aa009404593a0a7471da443987f70f0207ac25980cf01aa0094045917323d211f41ad848f0922124c0ce8da3195206c402d80aea74334ec6d993471ad14e7639185bca72b1d9c438874f08314cbe0128da91b5a1c8c5144d9b83d612cc07080d501161c2c26684d11b4a352c16880c50ece1da443888730eb61e043d387f7168e11f40038d7b193f35842da8287193e0a340514b4785a2033c06a808b091e12442498d9b193e16d402d8d61265e02c220cc063000e01e21afc0250116018c36586c3082a12dc223835f26ea492431784191b2a351c6cc81ed0c2603146108c1d0ece1dac334887110d620143f684ed0b564ab220cc41506be4dd49248447096e009404581890012018c0f580c50ed21dac3b6887310d6216c3c087ed10624ab42939395020a106404b848d005600d407182d702b22d1a20cc76b10d61fb43b488730fee1b0c20a86cb0c5e12dc012808b0832248c9ce92570c2611f49a38493273f34fc2da8c94a73b1dac43587ed096e009436184150d9618bc20c89232737355c9ccc60f1b9110661e184191b66))))) (q (q (q (ReplayFast.packedGroup 6 0xb64004815f031607ac91a930a831708ec16c80090e160e840c5815f04760b64969802504de4ac46c88ccd1aca1c2c381426fa70a09bc6b283991b222fd43bfc70b06b61c8c5a843999b7e09be2688da6831708ec16c80090e160e840af823b05b24b4c045806303160e646dc80c51b2220b4045806304764b4c16c815f03160e646dc80c5004a1c2c137870386b62d443918dbe8733018c3488d650c0e36449a58dbd059a1134910418b82be08ec969808b00c6062c1f58db9018a36443b488730fee057c1f5823b25a60094045877f0732132c9b787f91b5d0fae2698dba8317057c11d92d3004a062a137c76d10b620c411d92d3004a1aec36191e90e4616e42ea872f1a1630a41d8870283171c2c6c893131ac9057e11d82d900de009404580090e16057c13781eb03d24c2c1d481050906335c07185c90a9a024404b88c71b1a326c6c7818b22b909be137823b00120b648d9426f82be08ec004826f07d624046668d95229a3632666d2d3004a00242e28bf4993b35842a6853b26ba33425fac70b1b5235a46e38bbf06b649346d94901a62a4d646d443eb8116018c0af823b05b209bc94480c50ece21c440292d3004a0fac4808d5d1b3236345df8c9c87d7057c11d82d925a601bc01280090e164c546d58d8d1ac2174c1ad8d15118e4ea2137c15f04764b4c045800900c609bc1f58db9018a20b42e28d94905b1da443987f704764b4c00485c5073300940458dc71ad20e643fc8db287d7111c20a823b05b24b4c9ac8d95004a01cc3858d69266a0d6c1f58db284df057c11d82d925a601bc012808b00c620b46dc80c50ed221cc3fb89011aba36643fc8d8f012e09ba480c15f04760b64969806f004a0624004870b17ea041407188c712021c8c9724bf58eda216c41885a304764b4c012870b264e1c8c5a885b9166f0d6c2e98d0a905b111c0af823b05b24b4c037802501160024031870f0e1a1a34349882d166e344408280e30122025c64d84ad1b1e237624988dc966f45d499e482d84760b640af86910c0e1a3434992d300de0094045800900c61c2c416810501c6025c463890114f60e44062482d888e1054012808b00c601cc385882d25de342c062835b14f60fae4638b37091212341f5846c905b174c97688f12685057e11d82d900121c2c1d0815e8ff30f0c9a347898e164bac5a84275860602c20afc15f04ea07ac24184cf1b1909d60af823b25a609d401287891aba36346cc8bbf099e34323c4c23b25a609d46dc808b00c603143b6885b1062057c012870d0e164e8c9d3875306b62d345a886690d4a2d3a3a9cd69099e35820afc27504760094045800900c6111c3a981eb03d2120c6cc8cd70996363c1e1932f0ff221ac3f6815e8ea708ec96982751b7200940458063018a1d4c3b488730fee1e246ca8d990996363c1e1932e8f1308ec96982751b72022c03180c50ed621ac3f6876910e61e043a982d900de00943bf835b033e005496e477fa5a635a4265876b10d61fb496993571ac51d4e223827504760094045800900c603143b5886b0fda1d4c6cc815f0b46105436186cd0ab6335c2978bf5083e19c45fb47538116018c062876910e61e0420a85a309aa111c06a823b05b201bc012870b0ea60d6c5a89353166e06740cf87231b4606c4084810d0792331c245805f07ee050a3a9c23b05b24da20afc2d900de4a8413680330c0e057c293841e84eb08ec96980250e16134c268848304ea1c966c68d61262636a2241c1eb03da365213ac4d304764b4c045806323de03148d0808b00c647bc0628ccd088e133411d92d300de0094004917525de1c941668d8f1afe0f0c3a988710fd21dfc3fa841b0906149c297827519ae067c08481588ea7018c3a7807902f600f465c8c9b039643fa392c23b25a6022c03191ef018a00948ba92ef199a111c26682d91aba1c946ad83c31ace1a2c34987530f121d3c43887e926351e26031807902f600f487f8cb50396325a3a9c08b00c613b4404880f100a21ac3ee88710ea61e2441680790b72000c1c8819ea2eb174c8ba4d67888e4b4c0318607031a1fa4438874f00f205fc0b7818502f600ec01e804325de33446b38cb5192e357c0e5851921a147be22384cd09a608ec16c92d3004a022c03187670ed229ec43888730c0e1d3c40287810d161a4c27691ef1b2a4ec46b451ef899a1dac43587ed088e009403191ef2646363c1e1931ba636106a991c0250e164e441ad85ab16a147be2668447004a357498d9390999b1334269823b25a6022c03191ef199a03141d892ef9a220b3468551ef84764b4c012808b00c6333406291750ba646866ca82cd1ad145d63858b491832304c13a83911ab9333611d82d900de4d3c53dc76b10d61fb43b488730f0206344918ccd1b1d08ee004870b233608ea47fc4b3096e17149ca48f7a3de03121afc2cb230d08ee1af823b1b2123ce6cc8d470d961b0c38584150c2618bc47988f7183a2d2c61080e30cd20b5c60f8d5d05fa09cc53d423b86be0094004823b09661714259917525fa371c26284c1264623fa8bac4b326ea2efc9948dba847708ec1af9359004a1b2c361870b01aa038426784d309964dbc9c28d4f1b5e18bc3098c1d1842192c3349307183e1e4e181828684770d7c6a781eb0116018c1af823b0f26492406280250e1646845df8dbf25de) (q (ReplayFast.packedGroup 6 0x1a745df8d249a1b022c03180c50eda216c418876910e61fdc3d387810ece21c43a792d302be1c340c886a9031600940c4870b1a1a133c5fa93a70f4934363858dad1ac21a741ad8b4e984712040af870d03221aa40c580250b72133c2418025031606440af870d0d5212042dc8bbf2492038406a808b00c61c2c6868d991b1e1a7461182f50c960a341438d5c9a1b00940c5819102be1c3435485b9099e038406a870b110e0a1c666c28d1977022c53dc0632305221e0458063018a1da443987f70f4e1e043b388710e9e057c38681910d52062c01281890e162fd439287a5a2e635b49728d7b1a1a2d3c26e847c8e4b1a743918c268b731b2c3618dad0c5e3522240c15f0e1a0644354818b004a35bc6b88d7d199a2efc04a88871ae61c943d28d790e4612042dc47a5801217242a6853b1aed16e60f5808b00c60b54062876f106621743b6885b10621da443987f7032200949ce87230a4e16e434184df251a11f2392c15f012a221c6a082d503d6009404580630e160384267828b1af208643919199090330943338c268323002438593030316057c012870b03224b4c43c84d309a21c920c8c18b032200243d2848103d607a42418d8d105b440c66b4481831606443d2815f004a022c031882d1b1a351c5df89dd058a363c6ae80c5043e1da49bc88730d221a243c087f701a6033434982f5051a0a441478c9b1a56016405880ad091e06c42408273033920b60af870d0d5a022c031818b03220b1c062876910e61fdc3c0876710e21d3c3d280250e161a24416835b1a1a067c5a78015002613749bc847d24e520b60c581910f4a1a34171882d08be35aa3d2c08b00c6038426984d10906352c6c682d1018a1d9c3b5887110d61ec43ce87a50c0e343a3d2cd4b00c648543d2419182be022c3868d6f1ae207ac26889dd262a35646a091cd043e4de435686888317057c01286cb0d861c3420a81910d52062c005918b0c5e35246488d410c2623ee9208c1c8317062c0048a7b032234bc9698db9004a057c38686a9199a062c223808b00c603143b3876910e221cc40287f71a7636646ae869d0ff223ec2748cbb1b1d34ee0c88d2f25a636e40458063018a1da443987810ece21c43a7802502be1c343548ccd0316111c0048d3b06b6343269dcd6d0d3a309c39185c51ad134be0af870d03221aa40c58415004a022c03186cb0d8649243178d2f018a07ac6cc8d491add34be20a86c30d9618bc38686a900121dac43587ed168e149c2e48d2f1a922a540368d3a9a931a746484d3b8a4e00240ae8a949a5f105436186cb0c5e35bc6a08d7d1af2096e3918613184106460c5815f0e1a06440af818b10f2002412d8a7b8b8a120a43cc70d22ed096e0c5844702be022c004806304b64c9406287670ed21dac438887310d61d3c3c087ed0f3a34341ad8d472726461c03c8607000e1a4420d80d90a4e054c0ae8cd684b7057c12d8879239a0b146a3487984b6062c223808b00c6031441692ff05c64c4453d482d8116018c062876710e21ec469f92712725096e0af8d6f1ab24bfc1719275105a35e20c5c15f004a1c340c592d304b6002c3548ccd10f207ac2418d991aba132c34e8d259b1e192c6114879804a057c0c592d304b6002c38686a9199a36e4223808b00c603143b387690ed621c4439886b0e9e20143c087ed10f234341ad8d990d3a48946134d0d804a022c03193ae999b1c2c96a8d7d169a2d44480c669169d21e638686a91aba35646b6869d184e308c39186711ad206342658d6284b70384004870b09a6240407080090e160e8412d47d99af214bc669425b899a03840af808b00c61c343ec932504b51f66266818b25a603840af808b00c61c346ae8d59058e096e0628a7b0c0e21e20c5c41502be009436586c30e1a062c354862f0fb207ac6cc8c910d3a096c6b74c91984e308c3388c1e8fb30384004870b0742057c0c58b3f0fb209c40458063018a105436186cb0c5e1c343548447199a32446a98d471aae132c1ad8d4924ae2d6a666c27102be2cfc0128c911a8e1dfc6ab4c918116018c062876910e61e043b388710e9e00940c4939300f2184c0018d9925ca067a59fd2491922462a3ecc70d0e22057c07080d50e160624223818b167e0a1c1458225057e0a3401b84150116018c06287670ed621c4435874f100a1fb43ec8ccd09aa34bc90e8db6999b111c20a848b091e127c274869d26e12cfe20a86c30d9618bc38686a9167e35b23eccd411a4a35f410d87d883170384004870b09a6062c480c3a10905062e07080090e160e840c548ff8c0e49ba12dc00901c246ca0c5c4d301c20354223802501161c2c0c58d951a7635a411dc35b13b1062e26680e101aa111c0af808b00c61c2c11d818b051608944168d471ade34ac162825a905b111c0af808b00c64734062876714f621c430388050d161a4c381c5d109d908ee26680cf01c20354223815f0116018c99280c50ece29ec4388607100a1a2c34984ed09d24c8c2478d8f1ade124c24882f5193648e46c5418b899a033c070815f004a022c00480631ab2357469f82c7018a4e4c3b387692722181c43888730a4e14bc345874f0f621e04668869300f20bcc9b6803d007e0a3464b91e11969057e004823b05b2057c25988ff0e064ac497e818a8e0723fc25984c3031717146dd415f8476) (ReplayFast.packedGroup 6 0x1a6425980d505ba00243858d2f152206bc019828b19ca0b3469dc2d11a7d33961e1808f088e343c031815f018a1dac43587ed19ca106a697c02509a61a642598d0f19da0b440af8d258c1e340a20cc4191a3b0094666d29719ea1c2c0498009184706bc08981631971106668782dd004a0024388870f0e16333420c88fb99fa238604991b9035e009c0898c2301c510666878ccd004a0024388870f0e1623ec20c931519f2024c8dc81af2706044c611441985ba343c66686910c0e10641668271004a4a6c031870f0e1a1c2c9ba8bbf1a3a024c0488ced19f612b425a8477118623841c9931c9a3b343c6669375177e01c447d82dd0d1a1a443038419059a0234012800900c64df40718699272a0414062876710e2201468e8d4d1b6a117c9c94d1d8d26343c94d847721c213a422f8dc50ba6347247dc2dd1a1e333434686930d22181c20c82cd011a009403184b7088e4d6434c80c511f61d9c3b5887110d620143f6932d09d234046d9848f01261222687c025001203bc07380f31a32328c8e58cfc999b0094269869909a2133425980d508320b3416e80090e16343c6668cfd152206bc66f81131983058c6604d0f804a3436004870b1a0f33e454881af19b6044c65ec1631979333601280090e1623ec67d8a91035e33740898cbf82c632fa65dc02509a61a6426684b301aa002438588fb19f636cc6a68c9d952206bc66e8109183f0d0c99d441988324b4c60f4c2381fe04140ee4c1f804a33bc60eca9119a21c2c0498009035e044c59fc1631969288e8e0874e88332cfc16e8025001210649ba86910d1a01c420a860727424a1c6b28d3f1ad6023c25a82d108be453434c939288332cfc16e802501aa133426984d114462404510869905a2106259fc0e701e64e0220cc08f09660b740128063018a1dac43587ed11f633f41f584191522484c66f4901804a00243858cf912023582511c02500121c2c67689011a7d288601280090e1633ec6b18901a41a06ba47dd29b08ee16e234cc1ef03e6338c5488d008b73023c223806302be031430387670d1621c4349934082bf018c047922b031900960af80f101e635d4012815f01e603bc9b041919a8e366436586c30c5e36343098c1c804b057c07980e701e200943858d751b2208ec9c0415f82be23ea0c5c0632699057e0af818b0b72064434c84b301820094045870b1aea21e46a791d113b209cc5114191832223ea416c29114c1064641685b90966062c0af802500121c2c6c8887906b6353c4808da7177e36bc25f8191249d24062dc818b097a130c6d793391b7520b641688fb8b724bf40c5937b1b7520b62dc815f0f4a20b494384bf24ea35a2416c4c324464ce46b447a5896627722dcc15f004a1e942dc882d04b2002c59f88fb00c601cc36586c30e1627645148a230ce209cc3258669144248fc5df862e91f716e40c586998d323592416c5b90f9f00248fb45b9831636442dc87cf0316057c012835b1059221e29385c8905b1c2c5a88b4d0e1a1aa44808dbe8b7316e4969818b1ac91f3e0c588870116018c3d2815f0b724b4c3b180c50ed221cc3d387811a0e36440c5815f004a022c385835b118e067c0ce8013021a06c413b828d05220a3c6608ca31a6a21e402e80cf015916e60c588870f4a022c031882d249203143b387690ed621c4439886b0f621e043ce88fb0b723644012818b24921c2c1ad8b4d24c21f3c462d2771aad1f3e0c58887011600941ad819f02121c2c4628b510012018c90a927f02ae1f3a2dcc18b1b2223ec416815f004a1c3460f8d571aa216e46a94c1f8316221c0458063105a49243d2815f004a1c346b286a91b7e291c303924b1921291e04a80c50ece21c43d8870b2332086492948fb831620b40af802511f52896144828d05e923ee36186cb082a18bc3868d4f0d5236fc30988fb183d221e0f58d90905b20b40c580250e1608ec6c8482d8f4a062c3858d4f1aca3644168809505c60a1c0f58ccc8f4b062c0af8d748b731c8c3538c250d961b0c61386670c4e30820c5c18b096e12ec25a939524ea45ca240c35b03230d0c574418b82be009438681910d521204005918b03161a74512418b8316057c0c884810016462c52380090e1616e48ea8d588b732efc6b980250c96288a240c15f0e1a0644354818b004a00243858481184616e49698d0f0f4a1a743928b4f17ea0d6c64e85c88f4b06442dc92d31b72022c03180250316057c38686a90902343c0f580c50ed221cc3fb87a70f021d9c438874f03121c2c3d245b9984612040af870d03221aa40c58025001216e444381eb03d220b4241488783224924240815f0e1a1aa40c580250116018c38588871b32351c687869d1a92025430382f523320a348da4887832249240458063018a1d9c43887b1090236844438095032249240458063018a1d9c438874f004a062c0af870d0d5212042dc8071184645cc6ab8cbb00f210e422e84531b86368c1e3842f0a4e150c33c8ce69977022c03180c50ed221cc3fb8781004a00ec0038003007a11f40cd8cbb1952123c0d8828d0169221e0c892490116018c062876910e61fdc3d38781004a062c0af870d0d5212042dc8bbf1846002444385c91aa24dcc983854d0a4e19e476d4c238902057c38681910d52062c0128c2325a636e468781eb1a19343e6cc8d8d1aba))) (q (ReplayFast.packedGroup 6 0x2a44031821f003200fc6558343230d0e660af8275004a33ec43c8275004a33c400485c5004a33b404782c70d3234046cf8d0282bf09d4004870b01aa13440af8a91035e044c65e82750e16038406a800902be06bc019828b0ec6044c548802509a61a6406d839904d2181c2dc4763a64a1d8c6ac45b997e636f46b28daf1aea023497b43998e160354004827502be06bc0898a9109120e6445744899982337a1ccc3c3096609d48e6802509a61a6468780630e16038406a800902be06bc019828b1522044c672808d018a1dac43587ed0d861b34268855b25361c442238bf3197616e420d860709261f6492e83b704e6472c3c48ca482bf009426986991a1e134425980cf01c203540318cf119f633f467c82c7011e16e40af848f0922124c3038cf7191e016c058828d24b909d601280090e1609d467a92970126308a13ac27500121c3c3868399152a4b4c16c88e11106025c244848d26d64e0a54ac399004a00243858a95168e025c5df848d19f200d40d74b47952a09d4924839900122d1c47082d71a831c2c0498009035e044c5488c9d115e344e3858093001206bc0898a912536192c6724c9d8e16024c00481af02262a4468e4b47804a4a6c004806319f234146768cfb110601c404784c1259e16d416b93a1229a33ac64786991a02086c07387232332199c5274a95873200242e286c304ea1b2c20a862f24920e64012800900c61a6454a8473012e123401a83bd0792454467b8d051a02494422084c50e46107448987ed10d61dac68780c4952b1b0c13a86cb082a18bc924839925360024366922d168e354454888e10ab60b5c47d808d152a192c92b8db319ba1c8c64e4a958e16024c00481af02122a44012869919ce2a546ab834323e203bc0738d12968f09d420a922d004a1a64924839925360024031870b01e635040498a91035e238408982d711f616cc04680c50ed621ac3f68b471a3a14bc8f34d4181e6105491680251a0a33b467d861302bd2386388870f0e162382441c02526910e6694d88831a824b4c6b883991aca192c9308dae9ae3038406d82751aa21c2c06a8009035e00cc13486cb0d8610543124d51804a33f26a0c0251106359c07080d504ea00243858d5119fa2a440d7803302260a2c9308d409acf038406a802525360024385936f099633f46d781af0c9600cc1458d649aa31b0c13a86cb082a18bc44180250d9a36fc67e8d4f1b76184c548872319be156c64ec52f180d24061458d4091f71b0c36584150c5e35a46868c9c9107038406d80d504ea0094004870b11f6240434c8d6725a64a2c4418a91035e00cc08982691aa2181c969928b004a1a6407984b32536018c26a84251ae20234062876f1066217468e864b240636d439186950d0535c638686a51ada35a46b587230d2a117c5d04d67804a23ec480869904ea49246b3490181c2035494d800925e6453426589010c9636926b3c0e101aa00243858883152206bc0198113051635046a8cbbf197b32f466d4d41a536339468e864b115d220e07984b301c20354012929b00c61c2c67c8d05177e220c67d92cf0b6a0a1c0478ceb191e0a340628041092648ec05148fb84ea23ec1c880db0e16035400488c5835e00cc95043918e16038406a8009035e00cc145811315224a6c1c884cb118a07bc6738cdd1a5f192c66848c5a5164a6c5f98d0d118a184c68ecce7197f058c6634bf381e612cc0af88af997e33721c8ca910d861054365862f0e16038406a8009035e00cc145928b0226042401a91b90362111c07984b3004a4a6c03186cd0d3213542ad848b091e16cc1c888af011a03143b388710eb6201427484e70ba61e2413980a517e6199c689cd1f239632a25f9cc210b562fca2d9cce302c633121c8d28b088e03cc94d80630722343404680c50ece1dac438886b100a1fb42738d850b4a339c2d98d569a1b35b43098d3e8723105436186cb0c5e4a2c0798063193a02341c84c9d9ada34fc668872306862ca247dc0f30966009494d80631a0a0b5447d92d323ca220c26586991a02031439187670ed61db4438886b10b620143f688311b0a4e9247dc0251a0a0b54223841501e612cc94d86cb0d8618bc676861311f6220c2658d0108324e5a47dc02500c616d49178c8e883300946828ced0c26105436186cb0c5e0b5407984b300c61a6426a8d010e46244c1c8c0c50ece1dac438886b100a1fb468942759a3a0b7401280090e221c3c385827511f609d420c80251442327416e83910d19327616e82750d1a00249ba8071223d2886387870d0126024404b8c8f095a237467d439180de002488f42758832343c01280090d861c2c36680d50966133426984d10d32288413a8cfd07d636bc54881af011e337c2ad81090a5e2fdc5a283911939288601284d101aa343213ac02509a61a6426884cd0966035420c8d0f05ba0024361870b0d9a09d45108cfb1b6602341668a91035e33742ad81090a5e2fdc5a28c9d871e47c213acc9d25a6009426986990966036c06a8d0f05ba00243858275152206bc019811304d2181c0af82cd19cb2cfc6684275993a4b4c01284d30d3212cc06780d51a1e0b7467782cd0b72057c24784910926181c67b8c8f0d16016c13a4c9d804a134c34c84cd0966035468782dd00121c2c6728d4d144233ec6d982d1011a3272672c02509a6) (q (ReplayFast.packedGroup 6 0x357c64b8055235902fe05f82cd0596351a05fcd3b1ab902de268921909664794062876910e61e0426980cf00da002405b80bf18d102de067806d001202dc63b80bf80f6007c0ab40b7819e01b40048157003e45ec03d887a804b149c9b640098e1600240af91bf02be0024385827b012e00940d78035091a038426591fd083100960af802500121c2c05b91d519dd02de0128ced04f62efc67c84730356030405b80bf02be018c1c8825924a248543a1844719f90e463e7815e84f7057c004870b0722024c0d7803324160e440048a9104f6057c94d848904b20e642d991cb2352021c60e864b052232822d9c1ab253624cc32591c88913057c17491fd24ea106654881ab083205a40f88d1a8833332c0f38ce28723057c004870b23aa057c004870b07210e4e2699374835700240af8d0f23ae106404b80090e160e4c0d78035091a03840d54393883209ec5df815f004a018c36586c319da33e467882c50726096431784c50c264c7444f92848833057c20c800923ad10660af841909121ac454a448981e203bc0af8025254e33a220cc15f00121c2c20c82c1074110660af80090e16106404981af0066482c244827b02be4a6c03180730e1616cc12c8399098a1304339866b0cee4a1c4f18273247d16ce24484b302be09ec9c544898832057c0d582e1091202340478d6289134a6c13d815f083206ac17082e90732096460e864b0e7635320d5c00902be47f40d5441984f600946788cfb19da106425984bf26b2340220cc02519f6023c0af80090e164a141c8d303110509ee34d815f804a057c6664275896612f498a8d8c82bf09d4012800902be09ec03792d30ec60e4420c873f0d3110665df809708e6009400480630d861c3438586cd083245cc8c28cf9250e03c454881af011a00d4246848b0966132c24780c51b4e1aa4901855b0ece1a74392872310e2302c40285a509d5106604b800900c61c2c2d98419035e2a5401a8113091a122c25984cb091e23b468e8489018a02340448cd11ad2325c8e588e889131d9c43888050912111c2dcc69d09d11066012800900c633c466491e51a0a03c426280c50ece1dac3b7887110d620cc40287ed10ba10646c083bd079233dc220841b0a4e14bc2e48d008b6700940048063152233c48f28d0501e2131406287670ed61dbc438886b106620143f6885d0832360401a83bd079233dc22093168833009468284c519e203c438684cb19fa1aa468086810e490e46266887884f7057c012827b0d32132c5a3427b82be2efc04b802500121c2c683827502be47341c98bbf012e0024361870b0d9a09ec54881af006a12341c884cb19be353c6df8dbb0ab60d0c391852f161909ee8e6839308e600940318d0519e233b492884c501e24c7413d8d81079233dc22093930e86003c12f427b804a3414262847324a233b45df86c30d9618bc265827b19fa106447a4393977e00940048063099a4bfc6c080350792454467b8cf119f233b46778043088203c403c874f10e21e64692921482bf057c1c992d311061c2c0498009035e044c54888af02be0e4c96988830e16024c00481af02262a4494d92d30b650e4e1c9815f04ea0094004870b249216e40498a91035e044c3ec81ef0d32336c26785c90a764adc67047d984ea057c1c992490b721c2c0498009035e044c54888af02be492413a83930b7223843ec84c1240d1f668fa870b012600240d78113152a2a44476808f0fb123b66698163196d23863858093001206bc0898a911a2634722dcc025001234144418cf119f633e4676808f098216e40f78699248633222dcc0f1012a009494d80630e1603143b3876b10e221ac3d8879d0b7233241a188f704ba199c10c8a248b7303c404a870b0b7200cc92945b9801201c40ab439382be0e4c9698d41110516ce23a8b3f0c9632fa23acd2f19cd0e666b98d590c9635f21c9c15f04ea0094924839307321a645a383911acd0e6613a815f24920e4c3858093001206bc089803315220e642e2815f249209d41c9809315221c2c00481af022623840af827524920e4c54885b90e16024c00481af02122a5420a922d08ea16cc8fa87d9851a29ea2dcc6cd0d8610542ad86cb0c5e023c6db8cdd1b66495c29788ec8b6735cc8ad8cd30fb2023c8f8447587262a4454a8415245a018c2dc88fb193a023497d43998e1603844804393882a1b0c365862f245a00943868d05110633c467d8ced0c260e643548cfd16b61a741c98c568733184c047802519e203c423a8d010e46291213dc095004a018c38580e1051608648cc825f0d321d0c2238d6682bf09d40af887902be2d1c0af80090b8a09d40af839904f6024c54880090e1606bc08988e104ea057c1cc827b01262a440048a950e1606bc08989dd05c647346728bf30b6622ba5f9c7a90d1116ce10f808d26f212fc2d949dd8e1a496213dd1cd004a002467d8cf919da09ec2e4854d0a7633240b88cfe84f700944ee8cef043e023c67880f100c61a646809201018a4de413d439982be09d443c815f07322a445a38275152a1c2c0498009035e044c8e982e30b7222ba5a3c0250012171434c4a95801203bc0789209263d16e61e184bd011e47343858093001206bc0898a9100c603143b4876b10e621ac39a879d183a16e4470cccf02c632ca2dcc70b012600240d781130212) (ReplayFast.packedGroup 6 0x4d2436180090d961c2c317872118ee363c6a38d8d1b3201ac08186130c9619cc0c847218d860094365862f0cee4d24001870b06b61c846a68cdd1b6e495c1a18aec8e4319dc0129349000602fc8f2835b0e4a1c8436186cb0c5e1d4c6678763867e0ec46a247538e160d0c66d8ce708ea25f2392c35b0e421c9439dd2cb1aad1c9690c821f0686336c6658cdf19ce11d430980f71a511c8636186cb0c5e1c2c5778aed0c96355c9cc8dac8e3f00243858c6f18ce4e246434677804a4d240018d5d1a7e33446b6834300fa10548a684e28cd7129c232807e89c735a41c683eb8e462c5203ecd6d0d961b0c6b0862f1a1a1c7c594402580060024387870d05ba009494d8cf519f631a46768cc919fa01ac081834307d61344071809100fa28821f5cced19920d0c36186cd072633e42ad8d010a5e1c845864025800600941f58071082a13448a682dd0e1e1c34240810301c6024425684e31b1e0e546c888dd1935138e385835b1166231c46788c3254611dc1a18d4c87d71b0c05f91e50d9a0e4c2ad848107d6363c6c68d9519ae14bc2c98a1287d71b3436183930ab64dd4385835b07d619ac95184e31a9a36946d983430a5e2b9a335c70b15d22d141d88153199e0cf466a44e38d9a1b0c2ad870f0e1a1c2c95185931aa636a41a18aef15ce11dc2968ae51b8212b4253804f21ad0fae36686c30ab612cc90c84e325460fac0878d4d1b4a36cc2de8c1e89c71c2c57487891aa60d0c67143eb89661c2c2c992a31aa6346c1f5810f068603dc57580c50ed221cc3c0820f03311206004870b18de319c63b887b0901009616e80090e1e1c346388d5d1ac634fc668806b02060d0c01284d101c6024445e88b700fb12b423b88b4804b334436186cd072635842ad8d690a5e164c5844003804a01f49a480b70cee009403e93490006138c92184150cd6363c1ca8d990c961a6e6ca8d111b22174c609466ba48610549a4835b0d364b2c33592028d37490c20a91b108311a060da8ca8883310646e3467780da1232271c6c30d9618bc05b810300da1c2c2718d8f1a8e36346cc88f30c26192c339cb59032625ec918807a89c70d6c2718db726021c8c2e28db289c717141c8c35b0e160e443258b610e4646721c8c6c30d9618bc6d68dc70b260e4220cc4e31b7d000e03e80250006106405b44d58c9647b20cecd57067a3622001c02500fa09bc92180031b1e36dc1ad871f2601000e361807d0d96479401280b704de490c31792190b4612cc06780bf0e16000c6a38d8d0b6636641e18613018a192c3b5819116b221ac0c987ed12f6107421c92328007486425980cf029a1c2c1ad84d500062d343258d1f01ee03143b488730f021e9c8b1819c89ab277c927400386b6486496584b3019e01b46ab8d1f043e03dc062876910e61e043d3827704fa0a3423b91790332000c086923d198e32a402b91ac84df135420a826f1b1e36cc6db835b0cd71c8c9a8426f84de36542dbd2cb1b8d09be2c9826f09c634446cc85d30c96304a271c70b06b61dfc5a485d31a3d0e46385835b0efe4e6c5a540b780121b2c361870b18de31dc63e8c8706b6192c5a6887b248618bc4be8c7a80fb0094036800905ba02dc082839126ea1a440719243003a01f42718c6880fb0414036866b084e01f2271c0090e1621ec4668c76872302dc036800907221234634439189a602dc012806d017e1c4435d86cf0e16138c1c88d951aa60d6c1d88d8702ae0cf408481110f0e331419b81291531138e036800918fa12362db81568723134490c84b3016e009403680bf23ca123443987690fd620bc062839109c519ae03681590b6f007c8a944e38b26134490c84b300da00243858c7718fe31ec1ad83c316a2138c9aa85b689c716ac271448d8b261344259806d0fee19ac2468d911b1a0f0c23e84930356326a335c59300121c2c9898c76816f0b7403680bf00121c3c386866b253633ec6348cfd19d2040c07b80b726ea038c92180911442340425684770ba6237a335c2dd004a01b4004866b26ea490c3398c830206038c00e8009190601b403d4673a486105416e806d00121c2c339887b072a164c081835b1b5e345c46580e28ce70b7403680090ce60d6c63b8d911a22040c2e988f101c519ce16e806d00121c2c4638b490f12038c2a181031902172c63f466b804a02fc26980b70b6616f42468d1b01ee0faa2decdaf01ee345a271c4e3083516ce6c880f71a2112362c9870b262512260048c6b01ee31fa012c025001231c420cc06d0723454c91890de84f71a54593415f9ada1b2c3618d610c5e343497840259ac6057c6b684c11a7e019c0048c71020633bc03680bf23ca342c012827b018a03a44448c9684f735b42608d3f00ce1dac43587ed04f6490c2e48d610a4e0f0c686842084f735b42608d690b264b8a012cd0b1ac635b42608d3f00ce02fc01280c501ee3592012cd6d098234fc033800918e2040c3b5886b0fda00943a983c31a1a359420e84390876357c042c055010900963b6885b10621da44398781098235743918593004a16f20afc00918e2040c03682dd02be4dd434880e3003a00b403e842702b1057e6b18d65096a34fc033800918e202fc8f284d309a2057c06280ed192e06ae02791ac82bf358c6b083c319de35a42c984b5001231c48f2876910e61fdc23e84910926)))) (q (q (ReplayFast.packedGroup 6 0x11d620a86cb0d86189c23a419d89c60d6c0ce85b689c735b469f8cd10686138a20cc70b08320d6c3928bf50efe25443408d1e8e4b1c2c2c991b11a36329432581b512a916de3858aef15d2192c8d844199ada325c68592ad1ad1057e00487110e1e321c43d8c8318d61dfc63885b503b24ab4631414d800608140fb802500fa105406e80d10e16053433987250b6e164c3bf8418829b0024643887b190631fc63587230ba63062012c07d0116000c0ef80df01ba0344348868d0c0e1a4c0128d4d1b6a019c168814d19ba0d0c0af866b8e161e4c6b1414d9b5e10540ef80df01ae07dc1028d170b7a36cc9ca80c50ece21c440292ed0872114422d8d9d1b620f1c2a1842e804b000c06f80dd0d1a03443858793004a000c03e808b03be032c06b80d100121c3c38680bf029a07ec33b869b06b61cec6678c6f1a9e3424032810f009e12d407b80c50ed221cc3c08199036219ac057473b83f6032c06b80090e760d0c4448c668e77087c03380dd01be1a4430381df0e1e1c34385819115de2ba413284a708f21e8402d88330ede03142448465219d1a6e06580d70012222463846778e221c3c386870b095a076433b835b03221cd41a18d4f1a121a6c64a47358e16332c66f869b191919de6b28d0b1a7e325c6688493036a0d0c4a4414d804a01f420a8003041205341c6c0df01ba1a34109830326410536387870d0cee12b40a6835b03220d0c3b1414d9aca34fc64b838d09260d0c57e40258006037406580d701a21c2c0fb8205029a4b3c2da828b004201ec045800918de318c6418c7f18d61224636806705a212fc2498024829b000c10281f700fa10540a6872506b60e4406580d711111c963858d651a160e346b485d3161e30641c78b48829b081438781f701be037434884150196035c388870d095a07640a6835b07221c942c98789084e020a392c70b194a346c6dd869b836a124c4a6439180121c2c43d8c8318fe31ac2e98b4883231c2c5778ae908ee2b920afc21f04ca1e7443587d7263105366b28d0b192e0e346b485d3271d01f6045800303be037c90c9375245a492403e8d8f1a8e36646c692830786184c0a68cd7021e057c3258d5d0fe64b3c695804700321cd443987690fd6031490980e92655057e3618d4701be4dd46cc8d8d0c26002463b86cb0c5e1c44387870b03222d642c981931b2a25ec0fd929d03ad05366a380df26ea36646c686130d861b2c31787110e1e05340fb930d1a22164c0c8864b1aba1fcc2da81b503b2259a03ec6c30006037c9ba86cb0c5e0374068870b00fa35346db92570e7a037c9ba8db724ae1b0c365862f0e221c3c0fb82051b661c8c9808c2106b6064c6b1897f0b6a076203ec00301be4dd492486c30d9618bc91692190116077c06e80d10e221c3c385872502be07ec1c8807d04e24b3c2da82870516076414682190e761d4c6a58ccf1a124e7c69083c3021e06d402380e900321a6c04f47538686336c6658c8d0c2603a48cc473b8e764ddc933873b8e162bb45888193129501f636186cb0c5e1c2c03e873b1a9634fc6aa835b0c96470a1c8c6c30d9618bc388870f0e16355c6738dad068637243078aed16224b940c985b503b2252a0afc00301be4dd406580dd01ae0344385839104b6057c1c9828a8e7b33741a18aed164a2ca41ad86691ac61e4c593473b86861d4c1ad8cd080fb1c2c03e835b270d1c7e0048c7106b61c7a392c00301be4dd406e80d10e16081412d83910ce6057e0af8d68804b011c91e4003800600243928c688007000c004872518ed000e04580250e16000c04a82d7050e0a342da92cf03d61c9439d44758e1a1a9438784ad0cee1cf43908475068632446a786951aa91c863908b2b0ce2199c597473d9aae0d0c6df937f2362124c57e473b801209bc63e47258006025438582d70ce719cc145426f8012321c2608c6f00ce09ba390cb11164a11dc5804673820611ea12dc6c30d9618bc0048c6f190e31ec43d825b190500963858003012a0b5c14580090ce6033c012847b18d10096001867309a2033c385809505ae0a2c004802508f631da339c70b012a0b5c145802927421a32012c08b004a000c04a82d70e160a1c14685b5259e4864914867326ea033c385809505ae11ec145469ba3f21d7a33bc70d0e1e12b438592a319be32342498b3b175e0e3c57e4673801209bc63e447b80520e4e010807a84df00246378c7f18da318c1688047092603b404dd2db0145000e36586c30e16000c012934903d607a42418d8f1a8e35746cc8cd72486192c3178d8d0322184c0ca8b58804b026c67a81ef0d320094664409b83d607a42418cd7004b490c1c94003817e47940018025269219dc339809b1b1e351c6cc8cd70c9611ec1a08d7f076209bc2e285c9882a0e5434d426f899e09ba23dc10f043e019c20a8b13072a133c2e4852702aa1dd442d879f2666099204dc0bf0e160d6c04d8d4d19ba36dc033821f021e0d0c5798aef0e4619c46d98265099e17243d0852710661ddc0aa409b817e10541ad871f0206026c39d83432596339a0cec47517ea1dfc1d8819c88eb164c95183431aa5026e1ad870b116222cc5748aef08f2164c23a864b08f6043c6ab8dc725e6087c2e485270cf205543ba877310b621ac39e87ab0f06006413b81990076026c14681b1015a32a2339c677004a) (q (ReplayFast.packedGroup 6 0x1c346ae82b7051e26520a6c2e30d2102de035805300fd0096045800303d6473401280b71a9a35cc6db8daf00ce12ec07c869d018a1d9c43887b105ee35ca05bc003004a01f405b91cd03d6022c13784c104ee05341ca806b035602fc080806b012a1c44386870b0cd50e560048c6f23c631fc03382eb818a1a748c04277811607ac8e6871104de1c34354870b04ee09ec05f82b705d634fc6908d4f06b60a3c34e8a6485d709ec05f806b098207ac04581ab00ce34dc8ff8ca30c7234d213dc0090e1631c463f835b0c9649e213bc2eb0e1a1aa40fd80090d961b0c3858c7307324b540358101119e2d7c071878f099e18ba137c1fb0012321c6be8d571b7e02fc25a80f91a7a11e414782771ad9096e080806b012a1c2c05f826f00f502de03e8025000647340f5808b001202dc63e8d4d1ae636cc03580bf00ce4bf469886390356328205bc00300fa009400480b7072a096c6378d5300d6164c39188fd0356120212dc39500ce120413d800904b621ec641872307d607dc038809500121c4438786bb0d9e1c2c366815702ba00cc08885430512319428f82a117ba0ce40978ac2890313040a68095239a07ac04587110e1a1c2c0ce80d9019a037424080bf0cd70afc1c982888c730a54075918289af199c6104481801221ec641927b018a1db442d8831273a149c0ae83ea872b05348e681eb011600246438dc700d602fc97e8395035632a21cacd3d01d60a5423c414d812a00243858c73020202fc0a6826f8042013c9598288829b002486c8c72816f02dc001871100fa009438680cb03ee084c0a683eb017e0adc91b40b7804a01f413780b704f60faa05bc07d004a000c2408395016d120600484d684df000c03e8481001209bc26bc39518e11206004839518e511e68e78d5684ef171403380950e1603849b78287051a45fa0cec0950e221c3438591a5050d00960ce8003004a0b8c06f89dc833b1c343888003004a0254171870b050e0a2c11282bf00fa03f40148021239a07ac04587a501c6134490c819d235a1c2c1718095050e0a340048c6f23c6291c47f82f4833b00248d68c72804b009406f80dd0d1a000c3d4414d800605340ce8480829b1c4438682bb001231c46ac8d3f1ad233442c98343029a2962012c003239a07ac0458009004a31f46a68d6300ce087c1ad930904f6358c6b9800918fa1c44387870d0e160aec650829101d609dc3d388730ed203146d784ad096e297c6d284d7092e29742328d9c84df0d6c00191cd03d6022c388870d0e160aec31c826f052203ac53088ab14c6164c23c8d53018a087c3d6463980121c2c43d882d18c516de3b680c4804b000c012807d0f9a0e52271c4b524d5135623b8a5e872b067413dc04f21b50826027806b23590676388870f0e1a1c2c15d84ad033a0d6c13782091aea36ec148859314c109be388870d05761c2c64c8ca50b26053453042098e16124c52f8b3b0522164c6bc419d8e221c3415d8d59192e35a46b28593092629b40a6cd37017f014c86d407d80064c22012d1cd03d6022c0048c6f18fe31c4639806701f212d41ad821f018a1da443987810f4e09dc1468291051e318c636809100b200944ce80fd18ca02b408681b1033100961ad87cd0721000e385800301a203740ef802519ea33ec676808f00ce0b4403e93491a0a4b3c2da8287098233ac647828d008e02fc04d80ed19f902fe2498cfc80fb33b4168806719f6023c0ef80df01ba0344385869119fa181c25a807d0b6a0a2c6478219029901f667d8cfd096a037406f86910c0e33b40048c6903be01f4076819d191d01f616880672639009600181df011600946a38067250602fc9248d9924d201f43f98d970c1a05346c8407d8006009403e84151a8e363c05f8d990c9609bc3618209266e07ec93492492506019c0048c770116077c06f80cb01ae034438786cb0e1a16cc062876910e61e9c13c828d04f6013c05884a70c4e0f1c232843084f736446c787110e1e1c3464d84ad03b2124c0da895c8413335c104839516260d0499f426f83ee08142e440bf804a363c0048c7700fa000c06580dd01ae034438786bb0d961c343858d911b2e02fc13892cf0b6a0a2c3f98d2b0bfe12b4010849300fe27f423285f31b1506460298bc4817f02fc012800301ba037c34886071b22351c6c7800918ee064464d819d809e2f120c8c4b52506019c04581df029b03b48cc40258006037406886cb0d8600940a68d4d1b6e064466e8343033a189c6da860d0cd609ec6d7419d9b6e1b2c361870b06b62bcc57786710c4e2bb20c8c025029a36dc0048c7d00060374068870b03ee08146d9872303220d6c3398d6283234d446d9414d8e16000c06e80d103220a2c01b803300420a1c14687110e1e06740fd85b503b24b3c13886c3029a009403e808b03be037c06b86bb0d961c34366826f095a1a9431385ff0862119c23287010a3a135439084e30e6a0d0c6a7938d273d138e388870f03b20e3c357935e89ab1c343528dbf195237242498bbc8323000c0ce814d004a064403e4475a53a32b20c8c71f03f61b2c361870d0e1619dc35286270d360d6c26a86cb0d86189c38686a50e1e1c2c6ab8ce71b920d0c576819115e2129c31c846515c506760a6802500fa10540018209033a09c42da847487d700246378c67190e21ec641834307d5) (ReplayFast.packedGroup 6 0x24c004870b013607d40d78027003e454c63e8c77011e07d48dc81bf0362472c548800918e6319c93d8c6318ca0b1c03281ef008a057c04f875d10e61da42718c7e82bf0024146829123ea31c204dc711076e01ee04d806f0006024c385807b03ea231203dc09b00de000c004807b04b631da03dc09b00de000c94d92a1004200cc8a880cb00f6026c9698003001231f4638815f0c96321a12dc10304b508ee01a841082bf002463581e5011e0b64969806f01261c2c11d815f0c0e1a4413480df006606ba136c70b2549026e001809b0e16024c0fa81af003e009c8dc81bf020a2a441d8807b0012319c632816518e9026e001809b001209b463b409b8006026c136c10300d6096e04987110e1e1c2c03d8889003e014494f40c580ca019c667409ba5362a4404980090e1631bc63e8c6b18ce019c168808f03ca0d0c0128c870982192c63891f5259e16d416b828b051a31b4631803301d2011c04d915108ee080458a872319050096047806700121c2c16e8c7f091212d4062876b10d61e7401282650432087c1458c70804b0b7400486070d221344642860f18f5000e00192d3004a33ec9a4823b19f201a425e825b261233c467a800918d204049698cef059a479403780bf00f633ac00f803b009e01541478395191e33dc66480eb092a07bc04d425b804a33ec00192d3269208ec67c83c3097a0b9c67a8cef059a002463491e519fa340c222825b072233a212dc06903ca03dc06287670ed621c443588050fda1074303868b0d221a4c26992ed1a01009612d8003004a09d46b7800918ee04049698d5d1b1e01bc388870f0e1a02fc03d8d2b056e0144027923100aa0a3c65c8c9b04da362a13ac009072231da12dc02504ea0404001825b00de1c4435d86cf076602fc041807b0042014419c827700de1aec36586c306ae09ac38084670c490e56037827b83ee055a13bc275000601bc012810100f6008485a427584ea0d6c12d802500064b4c13d80030726008413b427b801231cc63e870d190e1aa413d4277a5a609dc07e8091001231cc03787110e1a1c2c1738393044631b415b828f015a298410990e510f50e4e1738a7c84ef00246398c7d0e221c3c386870b0576318c1488a6314c212b426a427584b6000c03792d3004a002463881011ac63564388870f0e1a02fc03d82b700a2013c9188055196a325c69b8d5f04db12bc0db84951275096e012800304da096c1c8800918fa4b2c643425b804a041400192d300de0024638888900064b4c64b800918e2358c01287110e1e1aec367870d0762356c13b8d23066a096c028923100aa32d46af84af036e0c8424a894484db0094001800904da0e4463e426d800600941368275072301bc12d802125410e360fb80e284ef01bc8ca427586b609d41ad809100120414385838d2706134c43d89d884eb002463f81050e1e1c343858c63095a124c4618b3b10f607ec269938284db000c01292d300121c3c3868c711aca09b40288053009e48c48ac8055196a348c2568c971abe124c0db8d6b0be6256a136c00925a631c412dc10523b500963888025076d01f61118252804b096c0018025001201f463b425b84b6002463e8003004a01f212dc003004a096c03ec70d0d4a01f212dd2d30012321c9658c70804b009400182d900de0024269823b0d1a1a44349860704b631dc6c78d1104ea36442d98d8d1b2e040c03483c3088a10743f48871100a13b427485d90922364c1368d8a84b7000c16c802509a61a44303823b25a647940f5825b1ac636bc2de8da51b6a0b3403484b7088a03143b5886b0fda47ec20f426d80aa435212dc00304764b4c8f282d9004a134c348860703d6057c0d5c10300de0e4c950415f801231c42448c7f18f6321416684b500d20f0c2229220804b000c96991e500de0024241802518ee363c6ae8d111b2a040c25f859302be36646dc864b11f217246c687f90fee21cc3b480c501d2222464d415f9b2a12fc0048c7702063444969806f047636442d98d8d22ea01a41e180c50ed221cc3fb847d0922362c02a807a804b000c96980251ac60d6c0048c7d020636cc68b806f0e1636bc2e9807b00a2013c9188cad12a50096001802502be040c16c92d300de1c4438786cb0d8606ac0ec8419082a18941c982688357040c8ef402580064b4c01292d3072209dc11d825b04da06aa1c8c2cd25de35a46b2859322e909de16c84b3097a3362136c10300de09b468c80e91112328a136c10300de03dc076926c84b71c2c0348d611b52369c68a835b0ba6232211dc4d1262906ae24192d323ca1c2c0d58dbb1aca164c11d41ab818a1dac43587ed0ed221cc3d3878125a61c2c0d5859313b22cdc50f41ab85b24b4c0378d691b8a35ec13686070c4236a4222841c80fb1c440c8810305b24b4c037870d0612222415e4025801231c41ad83908007009403e800304ee4d24004825b18d1000e03e802519f6023c0018cf519da473467a869919e2019c6809201001231a403580bf19d618e40d58c8e84df181c98e402580061c3404580251b1e351c6b7807d072a3664934826f03f6364435480f90d3a0e646cc8d470d961b0c0f48cd7248618bc6c68d490c2606545ad4399801231dc05f8d2b058a019c17a828f04b635721cac26f04ef07ec3e6426f9b2a164c0048c77017e096c6b78d2b0e22))) (q (ReplayFast.packedGroup 6 0x259e94c8259072d256e04d8f8292ab046413d495386860d04820495180c2094c1288037027a10424a5c11f0626069a4a4c1fd02ad251608981f5037e069a49fc251070e24ee1288253062a0cda499c0ed0092125c0514279851e087413c49278a56055230ec6170c3a1b5a1d7c3af076204144ce81cb00ae0abc15580af1192166c36e88f89247167438d490187a60f4436b48ff811a0b348dd48fd870e0cd247dd19704bd23e61d7871a91ef051c2ce81d891eb209c2ca48f389721f9a478c06d0406038a476c033028123a61d5871a91c31d643ca84ec91bf08140ab48dd803e43621c6c06d071923362ef85f891970e7c07148b1840e22c2464c1430296045419a48c78bb2139a462c3bf083522f60ac8035085d22de3d58498916b097c00b841c91670b1430686970cfd22c617490e4915f133c21748ab892e028244fc59b0a3d17ee2fd871a91130f1c2054883806e103243dc6d90e3521e6162860d0d2e442412f48778fce4d02439d10f049d21c629f815c90db0f1c12d486b86b20e82434c5270c0e096a0ccc3590331219e2cd871a90cb25a403c486389a20f1c21848618e821ef242fc60f10bb0efc20e42b989a2038a15ac2b90e2e0ad213cc2c324b609e242dc80509cd1f6e3ed86b690af1d5c3dc82ee839f073c0e8871a879b0f341e586d690a3016415984a501610ac615982b0909b07b43f3484b80a24362424c59d07060762422c0eb008e0a543d9483fa43610723d9c0890f6520f603391989073019c47b418b858a062a3a1c0690e8520ce04692c4906312e4976482f858e0bda33cc2d10cf120b6038914a9057167c5e048218e16443240fc4b71245205e0449362901f002443d480380ba4992400c45d21f91fe600490c680f3018c03c41998116066212ec06704b9028e04480a284f3023413c419b8116066a0cfc08b033d1076034841c813f022404f447f811e11fa20dc069083510860348420883f01a420f426180ce0982132c06704c9097e033825e84c7019c131415580ca055223ec08f08f9028604480a0814b0224052427d811a09f21c8c6d907211fde03691c48feb21b443247f390da21123f6c86d103d1fa6436883c8e7321ac39c479790d61e5a3f3c87124211f8e43888568fbf21c43fa47d38fbe1f4a3e3c7df0f8d1e363ef878c8efb1f7c3be47dd907220aa3edc83910411f6641c88168f9f20e440147ad90c221423d5c86110011e9e430883e8e8321dc3a047a190ee21323cec7dd10bd1e663ee884a8f2b1f7440747938fba1f9a3c8c83310b91e3e41988488f13216c418478790b61e423c0c8730fc51dfe43987948d6f21a435b477590ce1ada3a0c8630d6d00663a080188e731ce400c477386b607ac166839686bf019c1af476f80de4a823b6c6f122851dae2ce913a8ed31bcc8a34767812a44723b1c09522251d7604a91148e0f1b64383429f812a0a7a05ac091016902c604880b08bff1b6c2ff43398dbe0ce23a9c06f2175121e04b84868917025c245426b80de09aa134c06f04d10a2e04a828a850702541414285812a0a12143c095050d0a2604a828886df1c2c1b7451f8dba147a218c0710861055e036815682bb01b40ae408380d6020a057c091015d02b604880ac81670244059415b80da056a0acc06d02b117f636d85fc8c0b1b6c30246018db61802301c6db0c05149636e85248a431b74290451d8dba1472291c6dd0a4501fe035807e866f1b7c19b433b8dbe0cea19ac6df06691c1636c870486eb1c2c1ba43718e160dc21b6c70b06d91cf604990b88353024c0d441a78126069a0d6c093035910ce0388432886b01c421a442f80e210ba012c473004909b604a826c8d3307ac34c473b8012483a39bc6f122511cd636f90f48e4b0f3c877472180a6433a38fc05521ad1c0603790b08d63002464346af8012320a34dc00919011a060048c7e8cef002463e4673801231ea335c00918f118e60048c748b93002463945bd801231c22dac00918dd16ce0048c6c89c7002463544d78012319a26ac00918c912360048c62890300246344479801231da23ac00919090ac6158871a886f07dc20cc06d233d0fae1c082b6873306c410b43958cba1c6a13dc06d04f507561c181d48723161c379870084ef1cdc3d3427580da07dc246426f8cc2129a12dc071086d096641987da835f0b4403381eb2632461c0afc79d10d61f5a04dc09b1ece0cfc801409b86860cf47bb402580061ac494d800305b61c2c1d080df004a463c181868d229209640d7800305b61c2c1d080df004a463c181868d04b21c4438783a90b6a076410183a508ee026c8a48b3d0e42057c6768cc9068233ca0afc19304b5009694d800307520e9416d870b074203440ef8203004a057c02791712359057e00182db0e160e8410180c5040e077c06f83a902be33b46748d0119de4d2464782cb24021a44074826e82bf1c4438780030752076413a83a505b61c2c1d080d103be080c01280df02be192c8c5868d060611d44a88273127d057e0af8d0a84eb000c16d870b0742081c10183a507161c3c38684772546164c9988d531b0e32941a081b5095a2522012c00918ce31d463783410049096e23b8926835f324433484d682bf325c0da892a804b00246378c710596192c0128c8681371c3c38684ac80f702240758295008e027a001c07b0006) (q (ReplayFast.packedGroup 6 0x37e245cc8b902fe05a40ba8ee8917322e477d816f1dcd22e60b1817b1e9514f645c853d117d351e13291a302a9227670081611bd514f606d80d70b8e161429e913306aa22746a38890917f01b445f85851a923e926aec16f02fe3d4a6acc383042d22fe45c858b0de622fc899490380da01ac7288e0502d6388245fc8b90b161bcc038806d0ab61b44037862b1206009c00d8355028e356445f816302d23c0a6acc06d00d638146ac8e209207355c038806b004e006c1d38355028e35747368e831206356a6aec071117e058c7928f411e660d0c6adc60f117522fe038806d1f623e642268890917322e445f4d5982c237ba481c06d00d638141a18e58917f035c06d85870b8e335445f89029173161c2c4889586aa225444b88931172191c4454d5780de01b40358027003638ec7b6816f02c6402478c8355028d24464889023202e182c81249119222425430690969223183c30990aa917f01c403790a32116183c80d48b991721cac45f48ef91de1cac473490392221cac4814b4787122d1a6aac7bf0649354e0b481751dd9351e4458071004e006c4498147025e3cbc2268f3a913b2244038806f00da01ac015801b1cd239ec7008e37087e35243078e610b0a22746a3840e9aa304bc6f8488d911a0d54013801b02d2058c6a483430b0a051c78283a71e4d353e1bb83b69a9b04bc94887c50fb232a26a5c533224a141a6a4c89502a62232588c65f04922c4419a4d4780e201bc6a0c5e50c551dfe37587db2281191e2798261224a446a130c12f034d08fe10d87eb0fe21dfc442878f047e09841a786469a7f436469ec02114f934ee162883c8e871d0c12f4d3786f60dba69ac3bf087a106a697c21b1a570b4c12f4d298b3a1472692c4e710cb21944044d07809e341a690c0552319347e011802b006200dc85985209a3b43cc2184d1b89a210c268cc0cf019a1a4268bc3c9090d34568a28a7c9a270df485f419f8b26067a688c1e9021e0552687c3a7075a0db2686c11500420c540a04d0b859609922a5c11d0a960562684c1ef02a9341e07d807e90df1eb432646fd8f5a20a22f8c7bd0f8e1d0443785f10df9340e0378269005e038a0dec09d0379340638583770e3533fe028915e8f9716243e546b387c2143440a88190f4e1f1c2fc86b3064d17d62f085f499fb07e45b04cf78bca17f23e7c6350bbe17d424c87cf108133d618b8137067133ce2d3859499e30e2433080ab057533a61f783ff007106f60de878b0a1508ee00f823a99cf016c05a4ce59c623ffc220900099c717dc589cb131085337e04880950cbe092415e48fb91f601e266ec5a519a1336e0958ca899b30dfc19a4c998b0e326266bccd71d6212447564cd7892612547c74cd58de244ca669d0471f0e0d048094cd182a63dec7a9817f1c09333e18483ba999b1bcc8994ccb8d6e33263ec8506998f195c38d4cc58b3e12b2660c7a70f8532fe1868324997b1a0c3c8929899770e841db4cb981a6034404b88a98742000a44dc89b0e5622a265bc4770b2932d62b9913699671614657c6f3225132ae3779134995313cc2b28508994b13d42b9812f19471424650c325193b1f1c40c48f7812200b400e809311ee07523e8c7ad0fa12bbe36f8aee9937169c2cb4c998de61c1264bc1b903663ae264ac1b71d81324622c85f313dd323e16c8c82991b016c05849e7941e27e41ef89e6990f08c411986d6990b023416192989907088c1344c818c26107a63fc08f097e1f9a63ec2d103e6489a63cc05718f131ee2e585ba98f303fc14d80b098ef041463ac1f901c531ce0828c7183f6038a637c4d1086931b616b828498d70b5c14c8225050531a639687271741319e2f085f898cb124c2488e9698c73a7c0b88e84984703f474e497d896e111c4be841e84f3192c13c4c1f807a124c0504c1d8b2611f25fac45d08a63e425f9c05d028d2f0631082688ec31e143b080a0977b32bc2744b61812a0b84071410b8216043c743439b9c12192c6ff415f859a087c1a1826502be0e6a13bc2c305de09dc95e4b5f898a182c20e4b5b81c2033c134802100fd2d662a18b5183fa04640ac49138992244a5a6c3690eb90abe1578b4b81fe02c25a4c3b5039a1c6a5a3c59f01560772531c38b14c52d16803833f1ed52cfe2ef85f6834f13cc2af85088297044c0d341458296007c0a24b3d87ee149259dc6d10bf9244e1e78430920b244c3958904966f1b0c8944b2b8fd2213a593c6570d59104e2f482430bfd1026204802308252c9602d849f0792102a589c7c706452c46369860296130c4c8824b018802148a57ec4f90a410f2e36885ff0bfa01841e5840a95e313e428f4aef86fe1c6a576c37f066d1ebe3d087ae95d710043014ae787f64442572c5e900712b8e3c08806860b17a42f3803885fb0bf41824a9986f61c6a54ac13d067129ee18183b694db1eac4144a6586061aa21b0c30f06c1256e1718953844a0a1204dc95b0136254c8074a6384160ed2530c7dd0b31297e2f086528b3313d42cc4a5d80ce1fc490f8885244e003c12f4a59811e13043f34a47812203f40714a25803e093a511c7170e32129a510c3c708c610ba4efc05b015d2776199805d04a927664ee81e913b127764ee8f4303e23f0a4eec1ef03d607cc7a349d983da07ac7c34995883a25f6511807892f7010c078845900f1) (ReplayFast.packedGroup 6 0x205440887ad2256194480bc71d0b29404e5f98147057e008416b828aa01f00cc01a828b01c236027c1c0dd01be3e0a7e1c0350046051a06dcbf3229e076a015c02b01b53ee627f80389f6b29942668d81079222ea06dc0db1b013ec637985508cab178c37286549f4b4be43524f998fb221027c3c233051603846c083d7079217f2530ca6110a508ce11982250bfd3e0e14580371b013dde1fc8cf69ecf42bc89681a69ea713343464f478bca3cba793c5af1e4d3d0e6128beb165a30247a0c5a50c8d3cce53e86288b0f1bcc2c385509e5f1bc43124f27882e425a5cac6690ce22e52792c6690ce230da679c4f519e5240e2e984ea9003240c4004f1989ea166489685069e074364236487781f221da41ac5db225620d277dc5af19a11ae635c871a9ddb0c0c3564ee9899a1aa232aceb90bc619c432a4b99844a180a5c9cb9317313b6e20b8f309d831f1c1924ebd880a092c3014ebb861a3ae63fa884e95bb2b74394872d15c130be6198729185d3ade36c9100987b31043948c3c9d630c0415f4ead9ace143272cc6f30b1538ee11582df05152b7656f872715b9157e2b785710abe2dea71bcbe50e4e2f9a704c72712ed38163938ace9c030b8c3464d2581e6349247fc1eb11fd1ece07587b29bff13346c04df18202020a3e7c3df0f9d35ae07c8da098fb019c63e415f83de057a63dc4b918f525f6079897c831703c40c54d65808e35aa477c44d11dd26566b28994833f07b40cf492783e2249a640c4c5190122ae07688aa98ef0b6c63b4def83f6171a6e6c6590d5920ce1668832906303dc418482f81ea20ba6d1c22d04d535ee25a8da28e7f080439f4d05808a35ea45dc59f117533ee0fb81588c6318c459f4cf985ce2f024a4c1191291205e073881699df00248764ced8116023c67d8bbf19f2023467792d319da4bfc68286cb0d8637320d6c70b035a00d48db80df1b0207fc00148a98e16036406b802b01b636044544dbf862636fa14fc2e1053d337e1c28cde99731c2c65c4deb8cb619646f580cf0162008c2454deb8cb2327a6f0c6130e85376e06680cf050a00dc2434dcf89a60b8c0714dcd8c2618bc4824dc9899e14ec5104dc7844629f26e2c12f1951370e28e8dc18d8e44a26dfc37906d936f616c93649b77088c1354db98da618aa6dbc0f10e852246189837906dd1d0e44887429b6b134c9404d0b843e342a6bec3e318cd32566be8c951f71190e31f86429b67111c6a54b9797262e5c3338b9c972719b43348b928c6f27d431b89f09207240c8854d61a20a0a644104801920639ec4008e7e920735844814db19c46381c0b08df09b5f27bc321c643147536b61f183e113c936ae5cb83df179136a610d82d104b9369e02890d09b4b17b401c4da38782124423e476384561d8a6cfc04d08a217cc1f34d9d82324582588c38516211a2e48e892f0472247a344c68901c21a2a6ccc2c701f21a848644d9780b602b26cacded02de3bba6c9c44f092e012407684b7077e364c69a87eb243e1e0440483e50ae6139a6c9c44f092e012407685650ace0f9457184e69b2315942b3856d17c9363e041915f019e34ae011842e8f2f184c695423d8ebe1e5c11e4d8d8b36148a6c5c1c1015d362627a85069b0f0e943564d85843634ea14fc363053d360e12786029aff11048404d7d837206cc75d4d4b9a96114c22c908c9af706e407480a09af316745784d778bfa35d636885229ae7166c27c85229ae301c403786f50c5535be1628d6e91df11144774d6f859638fa6b6c6f50ab535ae14a80a29a97352c8384d698cae33da3a2c1691f2513ae3a284ea9acf20643e3832a932b2654839846120ed265622b89949acb1104226844b2109358e10f883c9ac3112c2268447213d357616592449a9335247354d5b9b0616f26abc0250ced354673884951bb5352e22f90769a93398c21f8e7e932b1164849490b92161c9c48649039206117422f909292074224230908c91df10fc73048eb8bca17fa316c6d10d8a155a314c62d0d8a18a2471c1e31d09234e4698fb5036e3af2469c1b903663ada45dc661015612c244ac3c308f9224e4498de31b9606d46f048939126373c0db8e0a912706e40d98dcc9123005c0028994911b195c2fe488b87020c0c1dd453d8e9e470420d401b91a601c4035801b0b0e162423683db112a234c2ae806d22661b8437888ef1aba355c29e888b0c1e3ec40b79068911722ec47188eb09e6054c6a5453d80da01ac7288e051d060d046ad401b91a614f4036806b004e006c44889031ac2223422384451c0e222c6a48585028e3544449488d911a01ac038806d1bfa009c00d888b1a9216140a38893025e37a2446c07100de01b422f9019111a3e6a6b0c53d00d644cc4778d5d088e11147414d5d80e201b403590591cda05bc7cc490391a614f406b80c900e201b41aa837f22661b2437988ef066e162c09e821712063574223905891b3197c38d48d391a601c40358d6091a7234c29e88d900e201ac73e844721213586237889091a701c403591290de611bc46948e790c20c8a46cc8ef225114f629e88ef1ac1234e46c88e70afa234a46cc5670ad62362477c0db01ae1bcc2e3453d8a7a01c4036855311de35247d548ef91de159c44b48ef80da14f4038855311dd358629e912882e737d40b98e189abf05ac6ef48bf82c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174437290df20261cac1f18a83186a09a411c8fdf1fda184c7f246e59e0625ba2e8cf0310a5161e0a4865909160f5c64f84cd177e0ac4797865b01c200dc14280230cae095c1e480cf1bd611cc2c385d10e561b947818775047225c41f18fed0e3a3faa4b8cbb316d219c41f08fec8dcb1cac6078c2b09ea178c37290911d762c5a2e8cabf10761cac6c18a551c6e42fc1f18d7d20560a4c76e45878cb2122c1eb8c9f099a2efc79786f70cb6038401b80230cae095c1e483d5019e11cc4b88a3d1e0609a453582390b0e0f8c7f28feb1fd23fb47ef85d10c2630ea2c3c12f0b0d25c6781829685632b840a4865b0cb2195c4b886f90e4e1cac52b8f872162305c58f85e107c608e427a830d0dd20ac2552c30d15fd2a5e53e862e92e3122c01b802304ae0f2437c827f12e2311c5e88a9707c608e47f585d11fd125c62f0872f151230645dd8b21047213d41f1830d0dc60ac68c98c6684ff2d5c627414984fe0ac436c8149155a2a944b84aad8db22604552ca8f19e525be5688ac9155a2b543e78aa490a7312c6208bcb18a61f3c5ce47dd8bd22e62158cae104ff09fc36c814908e633cc54782b1212a25bc2f086a50cca1934427885310261f7456b8d138e5624b256bc97712da2b5c857839112c92b5e4bb896d12b213d42b783e10a0d2b4e60c8baf17061f3c6104a8f8e16344a535ca8914d62a3c3e78a6e957f44ac3d08abe852f2b3c5698ab115ae1f3c554427f82920a5c36d827f16c6122c680859f0f5d0a5e0a4827f0f5e0df4679859f052d2cae5d1872b17150a5e385871b19e61be4239829704a22a648588a57047234e44378d3295331c9c540c72f14690a5e54090b1052e295a540c7270e5e30cc14b8a8890df174438e8c468df3381454c427f86063ba413f8c9e8b9b1ffc24c427f856209fc6784149a1ea425487a8149252611cc6128c4b15b613d40988fa50f7a1f1489587d90b2a14242e68c40829343d484a90f50df243b4787872b026206c45df847316561dd41288a2b0bc208e443784f50d4a1994266864d1b02213c429803500461f0440987dd02920ca485a85090b2a3c3418686f30a522c2a437cb0f0d4a0c3443747758e5629e452d8a8109ea0c3437485e10eea1fd43d68827202e1932595c72b026242c452b8c170bc208e427a8b2b07b60f845c586a50cca1934427881321761422787c1b121ea43b40988473134628f42f082390d4a1994266864d1b02213c01b803500461f0412b814906523c4c787830d0ba22c8237cd0ed21ea1be484acb63212a360287ac1b10562327c2668a64a1df03f405650ed8362381467982b10d4a1c2c2398665099a36041ea83d716c6360c2f0864d109e214c40987dd15321b64876872b15362af437484f50b2a1fd42d7830b15721bcc36b50ed95862b3c27a85950b9a04ac2844cf3a12a327a55fd091157e33cc56350e58a5e3a82870c1570ab509c61388a5e8d6715dc35950df8e5630b2650cca10a193ed63c787f096af1cbc6194b2b82622d5c633484390861f1c7da42978bc208e43268b2b052d435e18686ed0e812b9630285ff080a2b9286ac30d0645433e660832a9c134ba435649758da620823d7ce0912e90a5e2f08c6707b612c435286ad01321994176864d0f5e0a5a85ad0b5065543266508dc48df304c423987270e5e30cc2f08a8904721a94332864d109e1f043f4832b0df217da863c15310321df40c350bf959e19c4563486f8652199443787c2a177157423550b98f820c8c85ac34b226542c654b872b150d42ae11b88ea8b0f2f445e18bbb1f6a08e43e187c50f4e1f6463381a707c22eac2c38b6ca12f1b646805095899a1a925b1c03700462d8a848c5e30ce21932702c72f1c0929ce539872b14e125c6395897092df25e4395896e9c131cbc7045013976a1cac5e54fa595263e945964fb594de2c0c7d2c239061a0ca27c3cbb90e562f42618c4cd01c5295e627872b1861295652b872b14a938de558872b1555360e569872b15892f8e11c8d7c96c70f5c1e48d8296af210442187c70fb20ca435a850a96a738dc395872f17dd2b864c28c5f0e5630fa4c2c72f0e4e31024bac9850e5625d254ccae10e562b323e7c4db0f9d29ee26d849886f71bd431242b184fe0dec3858303056e0aec77484a105623604360803506e60db40ff81a894c308cc1454973870229ea42ac70b15311f4e0678d808c7718ec51b4651812e42cc28e851f079204d401c43618ce23c9a13fc27f0b3e0e2405583611f06403c8a7901303b50d861c4859f0e161c6c36c8fb520d109fe328828104fe19441388473203230f47c38a61185e297c42a87d312e61ca45ab8c1906c225da4b9cb5312e630541b0c19306c1298639587311306309c5b18c4d0326298452f46519f4a09fe13f8eed05030a04394872b17c50a065f6873117cd09fe140837b04fe1c2c1388eed20321944834d01b20b3409439487271885409680d8c450e5a311a80dc72b0e621cbc6304651987a3d4c5df847310f6127480d90590e5230544b984f502621944284855d204a2ffc2b0846b171141662398bbf1ea630f480d8a34a04b1bcc5df85510aa613fc2808d812047037c0ab501b8e561cc44c18c27026232d440a87ad0ca6178c7998c56987b30f462ec72b0e62317280ccadf15972b2c3948ace95bf1cac3988ade8ca3) (q (ReplayFast.packedGroup 6 0x20643a087c70bc60c8c8558c3a989313d423b856f07ba136c283849917671eac40a459997661664558847715b530d60eb81db01fa02c2615cbb30b322f4423b8c5e981b13d485e47dd8fba0a14010803708152f5600d8b5297932bc441085fe976713d464d4b9997760f745c64ad38bd2179c5694b91977e154257bc5730aee2e2a2bdcbe70af62dd2578c6d30bd217c22b4cc1709ea2f922b0c091012e12b2119c23315ed157e2b0855f0afe36445ea45618ad22bc42b04b878b56191a57bcb8715a515a65e98be50ad22dc2578c5630aea2de256ec093005e17c22b0cb8b0ac230022fdcf791c9e058c790401b86fa17ec5c2870b06fa16742fd8a57003640622fdcadd0b3a0df436d870b15ee0c4c09e85fb06712a8626f84e115412b761be8add15e22e16189813d06aa0cda578c01b0b3a2b74385837d14ae406255bcab71586169455d4ab78b56169c55b4add80362bc45c2813d15b92e1e06c8284970b21542ce837d0a46245c36a84fb09fa2bdc19c8337218a091412680c901b202c41428d0f03b92bde00d8add15e3167436d86571a012b661b78371012a25ba569c37d12de00e40d285f08adb15b42c08b7894d7033c2e0496f86320c6c01c4917812602440ed491581c2033c1844909977e327c811855a920f11dc7d046e5869a2c6a328c5e31d71101e1b687670dad00ae36d8cc6803716741be86db0e1600ac00d8407198e4092203c02b003616741be86db0e161ca439587270e36195c621401b8b7e1674328840707ea16fc27c85a30b3a43a400d85850a3e04d41ea803921e603442e243d58db61c2c18c85e90dad00ae015859d06fa1b6c38588550e36195c61e83d5204a1b941fd8a350e62245c48a8c27179e2e844b7847709b6302c2d290988dcb40942ce86510dca28d43988c27179e302c5d084770b4a29aa372c5891b850f5636d837d0e16167438d865710aa1ca43958727182a241c4848c43176e11dc58e86e90dca0fec4b78b8917fe16bc27b909d21321654222845b07a91b9658e8909120e16743288bff0b5e054c7d0815d02b6037406580df00660c6c3724a7b97a22e8c23b8a7a958f159c6044a6b89b6426252bc65710f526160c4836e92eb1b1c288912892df101c1fd83f50b3a1b6c38584f90bee1614578813512de1bcc01c83190dad25be2f485e51a39214e2fe89750c09194627c85850a3918563158627063f1344217402b86fa025c01584cb0e7e171406e8207224500ae0158bbf063e16740a4885310aa327c24580e1099a00dc01186510aba25bc80d872b0e6217dc7998589184e2cbc6058c570c2a2e824b7ca350e521c9c60a8c430bee3ccc2c48bff1e4a30dc7938b8890df19747bb48558db619745474853829230f2421d11b064620763df881c8fe7209c3f6911a8f9f09447b0477f8792122a2fbc4f914ad0f56298827f8fda209a0a4c7f3193e13342c3827f07aa1fcc24583c907ae327c2668bbf029211cc53285f715b23cbc4b7858908d50f563f98c9f099a161c3f9848b07920f5c1ea8023006e327c26680cf177e09fc0a4847314ca095c2fb877f15c23cbc781872b10a51dfe6098c3f150630b46208a571e5e3c0c11c8bfd186a2e1c2d784171fdd17de13f89848377083c0dd43618cb6215213fc1491086327c266827f052f1c54352427f829209fc421848b006a327c06f8bbf07aa295c1eb8159099a3cbc4b883c9004600dc36e84731a02147432d855d0b12095c1b082970bc2148c09285f70e5621bc3bf8827109e1934848871d182242b45fd477f861a2a5c2fc45f795a629ac11c877f0f9e17dc5e48dab09b63fa23e7cafb16fa16940a98f608bef17843e786350bed1dfe5dd8c3b18062e34590841707be054c7c543619b061dfc3958b8517f230ac1b08c0e8eff306c6028c4917222c8c61986158b4a13dc2f1830d0efd0a5e14b872b15462b1c30a8ab8952f08e44cb4a578b0a3ec2437cb191616185457b427f8df21fcc64f84cd0b0e1fcc24583d5004600dc64f84cd04fe00ac5df814908e62994437859d0ca2295c7c390b104722d8c54b85e117321cac62c8b310f9e0c345d185f90b06209c8578c0c9733178458f8aad061a17e44274b63982e1cac614486f8fe6122c0118a65006e095c64f80cf0162133413f8a571f0e1ebc858809d04723b1c764886f1d852d5e01a802302812b5e02b8abf81fe02b213fc27f0df12a5e355876f0c511fce42181488be344141b782e1050909fe0a48843091600dc64f84cd0b0e0f241ea8023108200ac3f9859d0ca2148c2ae81250e4e1cbc13f8bbb18322a245908239061a0d3c371832315a20f7c2f88b8d09ee160c60147f39086210464f84cd0b0e122c01b80e1050a0f5c01a80df06ee2efc0d4910506161b2454b87270e5e09fc61d8a891642178431982390fe5210e36e86590b3634023f9c34f19c517e63e087e906522afc2fc46158dce17843389091082e18d442787f30c2917de42185f695ab1bd436b4ad1a19e319a55fc3db024a148a556cc47212230e2532c65716c505260a48a5594221cac50649718cae1a923eec7dd0509210632b8c9f091613345328b628dcb0ddc07182850beb0e7c1b645d18bea332442045878cb61a92158c6c9226505260a4865b0cb2327c070848b006e008c32b825707920f5c26680cf177e11cc1588f2f0b0e) (ReplayFast.packedGroup 6 0x209c3f487ed0f7e13dc2d285308f7f2eac6be8bd68f5b302466e8b2c834f1eb42d292c1104e204c0d38cd1160d1eb65eb8c0b196a20543d3863119aa301a371c59f0bb9194e18691928bbb196443d45638202077227fc7bf0ef509fe13f8532857301c415c43d58c6a2cfa1a7c34d04724352119c56f07c204bc1a6823284e311dc1f18d891e3220540c487ad04e24412119c2391d59070e27b85a50fe64b0206cc6ad032211b200dc37d0e16006c42a81c301b208cc570831315ba30d41a78189034a4164485856307aa2d4c2ee8727177213fc5c545dd977613fc5c643d598321c9c5b1434f979241a206cc1c3003628341ea834f034606940c480d90386215400d86db02ae177432b8d0110820f2c0e38653145e2bc4097850709ea1b8c3798ab90aba1424408881922561f1c6068aa506491b8e28385bf18ae162c3e08eef1752054c57f45078a0e2eb2329caa31c6e2af456483dd189d177680c8c3d15be177427a812f104e204c42943d5869e070c00d8652869f0df400d88550386036448c86e305022b7c27a9019025e2bc41ea8715069e0c2c19287c50fb2214e284850b0aee2e643948b8887ab070c1be89190dc6406400d885501b20a0456f84f515e204bc48d85f10daa0c2c364831b10a60c941ea87c504261f640ab85090aba2ae2578c34d13892ae62aa914d0aad214e364830b18ae162c284870510320d2c76040d98386215400d86db072203640c48b510b7e194c42986571a0221040e38ab917c22e945828bd917a62f9c439c47710e52ae642083910b7e287c5788bcf1c6e2ea457f8ab917752f3e23b87c106961c24899855d0d8a3c641ed888c95e331045648b1b17fa2ae609781530b5e3bc23e0c4f508ee42f441387c114af2b3c54d8ab910e7054c2d78fa090a7406461e82810bba209c40987c11b8a0d3458545dd95be17746068729176d1f0609787c110260c946e2830d1615194e0c4885506fa1c2c1898355066e1c248998125038e15743788a57187a0a0456f84f50a12205440887ad22561774394865281b30df4578891901b21c5442985ff07fe21ca06cc37d1232246c2f880d90561246e0108033123503661be8af10be20c6c1ea83a706e2025414280d919d2180443980591006076a56fcc190e52305248cc31306aa30da283cb0f157a2dfc1a685770a0d17560978599861a13d46514507961e2af45bf830d025e0f7465043d583ae076402b81468387006c3958a110a0e2154119872b00360df40e185d50dc60f542cc86f322660d2c5148aa915be24645964adf994a0c345818ab798922bea554c72b1c6e2b6c6248aa8921f04bc756459983121cac487872b0b31243e5c18ac3162a30945d78bf7184215bc48745d58e621cac5e78c2718ba31245d041c38e56215436d837d07222b7c32b8d010dc606240e381c316a217542cccab7104e16643d58f42956f13d439588130fda191c54e8dc516192a76186834d1949191e55d8a9d156e446a2eac72b15862c545fb812f0c8e054c2ea8ee695bf1cc43958adf1816309c7a08b2e998f0b9c68a4919861a3292472c5fd00c2093a203c70b080d141e395801b0a0e0a045a988e50ac630aa283c7310e5e1cac42a8cc71f0e31845b189190ac6141a663c3130e621cac42a801b06fa1c2c1aa8c2b066a0cdc1c88821024a071c52b8bcf1816309c62e8c9b88ee3d9a5b7c57d0ace2dba62bc5770aca2de2629c57d16e52f2632b8bc895a704740ad482984fe42ba2b1c37d06262b7461a8ad30cae158c44688290bfd2ab62658c9e9053069496844ff88ee0f746068f19105215d42af87ad09fe2ab261bc821066913fe2f286db0dea35c436b84ff186d313e23b85771e3130de20590c50c0130d609c824d067130ae1aa8a7ba2663964384491b828e30d21eac6570de235a41ea88ea921f0c3427986ef0bc60f74665490d986a016c0ed48b789ee169488d47dd825e3d9a3d5d2c1175630345eb46ed825e4322371caf10cae214c62985fe8ca730545db8c3708ee4242328c2230c5517765dd8c0d1831175e2658486869f44141b782e10fb908ce37c823316c61c9c3978c1884672154328834f0465158e32b8bc910a60c6418d8ce88467006c1be8b5315c23e1c27a847714661cac80d89191236195c598830d0ac60f6c1ff83ef046625bc882818918563c6441485d7116d158e32b8d69189e1bb462c434f8e5e1c9c00d88550ca20df45a98ae1204a24344878a89177613d432b847716420c34371834f189e0f6c1ff83ef0f56194c4b782330ac617742f1836d180617fc61d91650dea29ea627c8530bfa06242ee91272179310e1128c6c97ab17943004bb38cae23aa58fc6570c0929ee213862a8ca31be442a8bd50ca21cbc5b18b1f0a0f13d4395872f15c22e8c2b783dd14f62ecc2834b1f8e5e3e1a328cbd510aa006c6278b1f0ad2305c61f830d0ca1194e3a087f50f7a1ff4427832309360a4c3294651977211dc5c583dd06fa311c37487291886195c62b855f0ca235a447586f507ab01841e583d5049d194661c86511559315e32b84770a0e3c6440a81890f5a2ab46b488eb18a701844394c4f8e4e313c60c47ab86fa362478c8815103206243d587c715e2126c19283230132049411b81db0e2a17fa627c4f50e4e2b845908b8d1732409418686e3069e15d46c486571022))) (q (ReplayFast.packedGroup 6 0x71e95784e6834f1f7c3ad401b838e32cc00d81a71456006c0e387c5034e360c3958b2304662fa20e3c1a700360df438581c70a660c6c2df8261185a2c5c5fc8c33185e303c371814902a616bc4838bb084c30df4385872b0e6230145918c4b183631340a985a50dc605247d084771785071e0d3801b06fa1c2c0e38c2d162e2fe46198c2f17be098427986e3176209c45628c0f08ee16bc2ca882710263712138c4f3034e006c58b837d123206240a98565181e16bc13f41c7834e006c1be870b0e561cc46028b2317d231343718bc3038e360c119ca9d1835071e625837d06260d5419b81251936306a0d3c1c71966071c29981a700360df418d85bf04662a0c5fe8ac91636304c620823902a616bc3e74233838e16fc1be831b0a6616740d3801b0e16178411986e3029209c42cb832309e21ad427b8a7518062ea411c84770bf2213c326871d14ed0c8e1918aff14b62c845858477047216bc53b43238bc22a5c1a742718bc229e45878abd04720c341a6834f064613c43e187a70fea319a119d01915be09c411c823309ee0d3c590872916390d3e186834d04c2239a119c233180509c654487291509098637486ef1805071e0d381c70f8a0d3c1308a8317c22ed45648b1b0dca304c11c84f507c60c340978323193a142a130c01b038e1f141a781a706fa09841c8840904e228bc24c84f50aee141c57f457788ee1f6c11c87751511141e1868b69069a15da24ccba514e22c1411c834d061a2c4c35942718a0e2f62130c2610502406427a812f04e21ca45db8a85163a0f8c11c834d15a10d3e1be870b0b3e177461e870b06fa167c2ee81c70f8a069c2f082610502406427a812f04e21ca45428b1d04721ba41868861065109c662285d107222e32130c63f14f1071e0d381c704c22f845fe8ac916360c3437286ec84c3069c13081c704e212641a78aff14b62a6c5858b0508ee0f8c11c85af09ee1d34633434f834e09840e3849904e216fc1a7814906fa1ba42f0831b0b2e0c3432384f50e8220ec4088dc514ea2f8c5d44647974a21cc5e94597955611dc52b44998bc229e45f88bd9161e2af447a86ef09e6194a138cc03188230645678be709ee09c21a7cacb187a0a0456f85e109ea09c43948bb717fe2c7423b859684e317846018a8916422eec3778239061a464c6be41c784c2069c36c801b06fa0c4c1aa891906360cd419b8189037e071c1da83bb1a02198c351870922662544897855d0dc20d3c1388be117fa2c6c60984f5093109c648d864715fe09c458246478c8e13d41388ba9093316bc24c464797a616bc27b849982a609fa1a7c90b188109860d3837d0e16167c2ee8c3d0502178456f84f50932406413088190fb21f1c3238729150a0d3c58e464798062c84377830d0d6d12660d3870b06fa167c2ee8adf0b7e0c4c1aa891906360cd419b81bf046e04941dd881503221ca45ff8efb1639098680c828110a63714119c72917fd069e0d38cb3034e14cc2ce872b00360df4385831b04661b8c13086470fba12645498b2d181208e4186834d0b4a13dc42144998e5612645818b0d15f611dc53644998bc21cac1868a7309320d3442a4499861a1784395847709b60f7c3df84990fd21ffa42ac30d14de21545d54a738e562db45518b7c8fbb450c2c486c70e12147428f825106960f6c09287ad15a22cb45638c0902a63d7a3d6c2391345191e5d78bf7162a309453f86ef061a0d342f0823906461f0c3de87a70e82319c27883db07be14742e6c5891705098656d8647158508ce398872b203231746058b2f184e178437785a509ee0c343d541a78e560df438581a70de61f1413086e307221eb411985cd153a2c0c55b8b2c8b9b1cac5838a7317d62e9c5ba830d047211dc26d83df21721732119cb1514fe2f741198b828f5b1cac55a8aa915850986398872b20322fb45978a9d184d069e1be870b034e0984371872b0f5a2acc3238aa516062c3458384770fb92ace7a18ada954b1cac3d685e10c8e0c3454e872b17ae2e9c551c4770f7d1eb65618bf7162a2f74298c30d069a1bb2130c7310e56406462e8c0b17da2cbc18685e10dde13cc3a0881104c1069e395801b06fa1c2c189835512320c6c19a8337031208dc09281bf02720eec2df8191034e1b8c1838951185644cc3848f030dc2157420a8aa30a621eb2551cbf7175e30945ee8ca91f3235f20d3c7310e56069c6134577825e15dc65147db89ea0f8c23b8c67107644ac2ca85a302921f6a359cd7d0d651f6e1f1847704a23f9a2cbc5af0fb509fe13f859694ef09447f84a6d89b60f7c857881d94da12623dfc6ef09ee1efa3a6c74d107514ce1be8b84864b0c9440e8532945f17845558ab3159e2a6c55183e309ea1ba42bb8ccb061609c247acabd17c62eb2359cc6707be2dc231fc391157a2c3c5bf8bd904720d3409786b28ba318fc1f085770ba11f6e3ed88f48feb0f6c3fa85890a39246e5f88b0f175a2f64608815307c619c47ca490b98322eec1388be6902b300c6228be7195220543d3863119aa30ea42ac4f70dde08e4473485397ce300c6e28ace8feb2eb41ef8b7e8fe7025c59a47e994ee2c3411c830d21721b1c2fc47db861a1bbc3fa47c58de61f061aa913286372d440ad8033063617c23dfd127215d1eae3ed911a8c8f2aec55884f708ee20a432345318f56) (q (ReplayFast.packedGroup 6 0x1b6c19080d71a021c6c2a88249060646a415d80031f06403c06d45518a16084c2c88551017e1a6c2e4848d0af20a442de82250511154636186cd0e420c1c17f83a900061a6c5df87f30abe132c2a8450b870607640ee88150b62200c1da40d786420e0c0e486570a16035c1818243057605ee14582e30b0d035e32b86ad01ae164419080bf039a084c1c183b10ade17ec19b831702f517ee2b786b30b2205ee0ab817b0bf5089e369822711c9142e32b8eed0035102e189833682f736540bd81651c05035e19083830392195c32a80d70606090c43982ba81af15bc0e486550dd20c84126915f0ffe0e0c1da83bb05fe167c2c8865711360e8406b80df040e080c3e385e71532142c20585fd078e20045cd863f170120b63958a328fff164419981d5129209ea3fac1ff229d1ba619086b317e60c843598655039207548a780cb03fa02dc2c8827a8817195c1e586a50d2235a437a806108160f1c2ad46b38066289232ac321003609241ab888a86430e0c0e486570db6074c1908d010e361b2c3018569042a1644041869b091a16cc2bc8295052617242de82ff050d15a645481d903ba024c40a81130b62017c0018345879200e2190c65707060d140e6832106721b4c2ff43218b3e07241c183210cae074c32b88eb0ad10d160e486570706074c00d834512e115a62b48a810a1515a63958727187e2d545438acd0ad22ee461c8c1704e60c3c32a450b97de1ba462343458cae23ac2cf85ff0c0a1ab42f3903505fe102c34880df00be1aca190c65703920e0c0e9801a84f71ffc7808ded02d23bba0e9c303057d07261c183210392195c36d859d027a1c6c36686cf0a4630d419c840104924c3c05841c983920c841c18d070cae1b6c0e9805904920d1410a8213039607442c880b10e361a6c86086c30d9e157c19b8ab9074e0ec413d8003006a3ba46c04345849201641c186570db60d1438d84e30b221a6c28581830c71142e36d865707061c6c199817909a90d161c1859f0162033406580ff1975074e0e48321068a07440e943458706195c36d871b109e1b3c28541d38cae23ac19083831a0e1a4c2cf81d306721b5436486d3062e368c301859100b62c9420587f5078e0a3418185f90abe16fc0ad87ff1e723cc425e834483930c841c186570db60c4c68081d303920cdc6c388908fff1be470181751ea11be60b081631c3d0c8632b86db064234040e883571116006a374cc5f17462f446248c288cab11dc32a43459e2e3c0478f8f391e7a019c16281e701ea023c17a43218db6195c1c186e90b3a1c6c36587ff15d621040018d070b660d141d381cb0c72135419086f8868b1b6c32b83830b3a1c6c365860300b62bac1a2888b234e02c21a2c6db0cae0e0c2ce871b1a0e19dc04780030d96180c1fa85b311d61a4c1d285c924be215414682b71196210c3808815068a16d441d8a8b018a20b4162922905e91ffe36d865707061ba42ce871b1a0e1ffc1a588e7234e240c1d486ac92074b642de808d00b21a4c271888b0776093c05880370446205424785b51aae120403382cb1b0233bc0f08681091212cc48148e78db6195c1c1859d0e361b341da800303962c0442047ff8dd2341c3ff483b89c61b0c366859d0902075c0f08519259a163c0408d690fba36d4268855a8fff167441d46e98706195c3ff834b11ce1ba42cf81d111160eec07f8c8d0c0923d636d871b0d9617fa473c7ff06960e0c02c86e90b3e07444458b4b07751ba636d865707061c6c3ff8d070b221a6c37486fb08e91ffe32b87ff109e167c58f805b11bf102c2f385fe8feb195c3fa8c8c91970c0c15b8873876e214e170828a8adf15bc39386e8909f195c47583831a0e1b6c38d86cb0c7216cc3018b2500060e941d385c9109e075c966885290ab45f46ad48538d861b34964869b0abe455c2ab484f964a000c8d58815206a02ac1448d5a8fff016468386570ffe213c2cf840b006e3bb4127484f964a0e0c32b86db0e3618e46c380028fff35a468386571076167c77687fe90870ba42c347ff8cae1ffa41dc3830cae1b6c38d83570c71205601b8033229e46ac06f88139b02000a3ffc05901621fd607f87408fd3032c53547c7870e1f1a3eec2e90d211f6e2678430834306840eb81f702451f667748c9e8f9f1cac4f646e18dc23c8a3e3d0c50e9204cc19b457f878e1d222b6c57f0ad91efe08e86d68f57111422f8e488eeb17fc36983348e9b04cc01c4749862a0c5c01c47419a321aa22bcc5790dd11c7634886aa8dfb0b9c13446e995ee314c5f246e599ea0ce418a80388af704f419d45718b3a42cc01c81350a3d15be2b785710af515d60558cc48adf2e8c5f7856f188d15c62ba857117191b867c281631cad1ade2b98b6e8d6b045408b86d68d67453c0ea46378c6e27ca329c38f19a5191e55784db154d16061ce88ca8af315e42c08a668c7f2dec57c8b6b0c7b1bbc27b84770b5e1d2429945f98aae237c2a845d1878e10ca2cbc4cd0fe51656320863d13e514ce2d785328aef054c7bc453389ee44621f0c3e307c1142e1a583348a0f0d541da43e187c22daa278c59d0a3d126637e90bc869f2ab448443238dde169427b87aa863717ac6d242618cb20fdc253401b80361c9c1308a3484ff01842068271806e094a130c72f0037006c519801b0e562942119c6590961) (ReplayFast.packedGroup 6 0x49f43da8c171d3a1a8425a82f31d360a3c5ba87251d16153405f8c631b95305e0fd84cf084e171a60ac46500fd152e0ac854b023618724cacea30baf2654305844505921a7407c84b70f6a1ec43dd921f0fc61e545af841f0d0616e427683bd078616ac2478e9b0bae3a82224c20302ba14fc74f84491d45304e25b8e9c98230e9c74a44e585aa12ec39185cb0d061f8c40284e5091e121c5f84c0f85aa12ec21784310a4e15342a186071d423a7c39181f310b31a0c63d878910b1303634a8e9c980b184c1df84c508412ff65fe8e63088e41f25fec43b088239da5fcc05d028515062a085370dad05ce0b98e1f1f9a05bc7a8417382e605c40c28f4a94a705c40be81811dcd24f649e8293051e3aaa49ecea705223d6a49cca53127a04bc49c4a53825204ac5294bf798ca3caa5f8cbf11e6e125474e4bf1892e124474d486581e621945174bef896e176422184ec97db008c2184beb892228bc3258a9b900e366c23f4a2f89222a6a4a3c2d3272522e61a58a2f19a51236097812b128d05de57783830289059645c848d02ee378c0b28df497d305a47d34be7888e10ec7334be5820602125f1c10301052f860b08dfc95ab13e456a4bdf827a0e1c2ce89169153197445448cf84e6025c0488095012602747668eb508ee064c4674b07992a2c1a424c09101262122454c59b080222a25eec29305223c225ecc66121852f5e36486d30c492f3e01e87b2936b11346a548d391a626d25dacbb5179e37441478dd4979f0a441498e2697931b246dc4bc39d1617cc74b439b873637da5dcd21f08392ede04a809306e30ddc1b84b09812a024c1bc8b08976b374c71282951c7d2b9632e8ae4967b162459e4bb1806e00d418e4bad8cba17f25d2c65b10f52e8e1bf8cf49737166c2008d7512312e6607f80ae972306441dd4a97952e28aa5c2c6d920d12e068e087e094db4334537404b809629b2175c0f905d5248e36e838912452dd629d8724910700844414b6f80ae00e409a80b496d30c5419a4b638cbe17fa5aac101042d2d4e2cd84010a39239626988e496971c4438682b70aa12d260f481e11be92cfe07886a1158d08462e98210966b14e468a4b2f8e2a1c5c0ec4b2584462772591c7150e320aea542c59d15092c8640983c900052c7e27b8cb6963b19743024b1b8b3a148a58bd03f0c1e3ff258ac4c51bc12c4e0738078961f0b8c1454b0d8b3614924dac9b51d312c2e011807e960f3a7c77c81b51e0126d677e81b51de920fe262883e934328ec4da8239134108f60238295047a242a582c2e90d19060e582818302da05ac7274183960a37e40c18e02960b06040bf81691ef12c06018840c95ef00f404f4af1990e0a0a575c1691de52b8606e830895bf06b42404add86aa1c22567c01f159d2b46102815c82ef05dc5684adb93fe02744cd4ad1841622e46af848c84af018401c83f504ad0bae16482ea84ef08741478276959f00d42064acd806e00d418e83cc959705840b58e9295930234161828f23052b1e16182f68f271e4c3b24ac584560b7c53e4ac382224a740ab4abd80a2051a55dc15d02b6032c00f807e957313241e7825a8f33183469787a30f32191211fc60f047e107255bca5d083a2ace0088aaf802e20f2463c443118d2aae1e485d687d7196c1f54aa98222056a553c2e726c92a96101815c954704bc6aa4a9b896a13a212bc06104ad2a4e1bc8338951717ac215862a95131b543648554950f166c2584a85a1661472541d0eb172129fe309860d20b529e61628db694ef0df41b786c106e202545478661224516e607c85b8831f018c0c74149a5f222440a44a758922367a539c4b70a5a34d2538c09505be038a537c4bd0786106a1d1c3a30e3529b61df843d0a0a0f92535c3432089299e078807894cb1f941f34a5b825e3bba52bc59d222d28be19f833d1ed928960b181611c4526561648d6a84c3166c130491b8cc23af248cc65d15d5242e0758d648827197c209440b86f2102a484c11119f520563858814920f0b5490b44ab87062d22254c4ab0e2a12a241fc613107e1e5a481c30105f6038a473c05f206a050a43ac3850e351e2e18b83368a1321d4890929089eb13d409585090f1621d2472c2dd18e5237e70486a4917f0afc15e82fb0515029e0538eb09157037406f868c9153024404b84ae90e726546a448558fb61552427c42d0d0a0dea421c2e70d4d210636386c9024520ee2f383f50bf91ffe46f86048fe70ea400147c789fa453a374c48b000519560fa914e8c7f017c0a345fb83f207522cbc0df193e000a2c3c5e901b5069601c81a515b115e612687c6891b22e470c88bf1bc9021e2e4808709190d1604b83448ad315a48138ed105263f8a2b4c569051e0a5476745699d8a0a447f045518b92000c42a85b28a170b5c14342438e364ae40ec41c980aa457a06dc6570bfd035e1c181c90cae1a4c36d80d70b3a340438d80db051a0c0c0e991a90576092c121800325a60a2c97f900f22be11cc5df8f831dd2486416086b1229e172423c873b0b8a1314676927b0d320bd206dc6db0cae0e0c2ce871b0d9a036c10a82130106123428585c9010e000c3ec8ee908023604291813d14c9021e8c78087052216f2285c65705fe0ea400185970d490c8602488aa81b71b6c1c1871b0d9634042b4850b0c05035e1c181c90cae)))) (q (q (ReplayFast.packedGroup 6 0x1394303860d04d23a32131ce9f18c606040fb8e88845f3a8c1318e8903ee08bc631426383023a7c117c75d0cca03741318e8d04ea3a1453e93650cfa08bc2a1837a84c7183416981df04c63a140fb8e8901de1e844a3426385a605a474481fb03f23a8474a834304c61e7c97a890684eb05a4744816f1d26019413a80f31d392166297841e84eb07e474a82d503f63a8426381f51d0e022c0ef87710f3a3a8c0fc8e9505aa07ec7508723098e2164341869704e9216606e93668ffb2b140468e8e8fc701c444d80e316c20b9416d8e8f1d1a21e474847a188be3a722d6c2d30966133c26486831d423a7474d845f01e6309c2d684ec8f3303cc0c7470384563a3c2938037005e00a41678ea50e0622c4750852f1d3218843c0c4d104b51c0e1618d391d211a7e2658ea08cfb29f4019815a8c8b4afc745438d820a0e3224dc4b70082117c61787590f2a1d5c3c7874f0fc64704079869f1d4a1a543058b5f09da13a4322897d031a0efc74d849b09961ff475087a10b5619f434182cf14bd1a7e25b804108be30bc3ac879501e6134c750869f0e051bee34a8ea2847f08fc37d8e9884eb0ec4748423f84ea3a8c085806b020208fc75081fb1136133c07182e71d4a4e0c748869714e23a3c05f8e8b056a0a3c355899e847f1e0411f8607021611ec1354781821611ec67c423f9d4a131c0858d111d2a1c8c16a8e8503de3a8c11f8e9f0a563a7434a8858835731ec74e410b9d1a3a8c080810b1d4a06ac748819101064364745843900aa2f0c606879883571bec74c8ea30d2e040404180bf087211947458bc30f31042e7468ea3020206ac74886fb1d32042c7478083017e11947458bc3056a3a7414787810d42181432b899e8df708fc6228e9e847f3a8c0808083017e3a742338e8b047e3a620d5cea302021bec0418e9d08ce06ac74c46fb9d1a3a7c75183b10e120ea47498e95067a1bec4e7423f847e311461b4d1185ca34f486d4cfd8872116421883c71d2d249e29d8dee82171344080806b012a33f41718e9501c60e3416881fb03ea3a147508e870686042c4938777110a35ac10d825c924f344449385271d3e119c87c8d7180460c7a6b5c0bf1d15357e30382df1d1e0b6474882e71d4a01941608c850f22357c3418d658d2e3a8a6afc0e101ba357a6b1c2df1d1e023416c8e9105ce3a9403282c101c2037407c84bb0d3a1dc43ce86831abf1c8c6a44c0f9d4a1a7425d80f90c0e0b040708527084e303c742806503de351c74682df1d1e321433fc7910cfd351e0f780650686003491391f124fa004c132400d801a003c6a34c0f8856303a6adc5270c0e10e42138e9900d245b243bc69d10ed35563508e9c8f7f056408d87be9a9705a46e54d498b8e3a8269cc1031a67372c680c10519eb05a47444cf39d2633be1d28e9499db05a4671c1571d0929d6293852f14e925560f881ed03ce3a1474389551d1133768e087530e023a643038cd1883e332e2268ea2999315347504cc589724cf265bc2070b8d32d61d28e92994b45947454ca3820232867448467192b05b474f4c678c1a3a8a62ecbe31d21314e035810301c5313e04682cd244d305e05c80c1096e12d425c84bb1d323a6c7508ea5012e2ae44728c171d2131369738e9e989708140ac4c2188763a5c02a8c209893107461ac60f1d4530ce0808c231b9630e4571c041185d29d60ac8e84933312ec752447b84463a2c38f847a8f033a3c7458e91056a0a3c4cc471f9912322c0108037045e08b438f822b046e04040818e91056a08ac747828f1d3e3a7474485d9132d1c7e2338541085e033c03f423f877e30e425b889b186606ac2f98e9101f21a8411f860f1d1a0b9c38f841b0f02133474d8a2f15c629d23c0c10100d60e340718e8503f6439238fc5f3009a0efc3f5878114ea367c74d848f25be1d643f8878f187230bc6e58c330356133474886a10e3e1912617c0f300f11c7e3058ea50c1e3a34173806f25be1d6490f889b096e01a407c897b186a372c08080e303be07e491382c71d2908fe617841c8357311474f871f1d2e0efc61c84b703223a2c5e1804d07623a4c11f81ab1d1930ce6228e9f0e3e3a5c1df8ea50bae1a5474881911865311608084150aba31142358082988b015486d4c3f81f21a842764c39888e110c21d8dcb186f3a7c38f8e96986b023c74d85d71d4a133464f4c338c163a5c5e1843f16be30be7da8644985b02346b14c2b8c26131490f927d083a005c3cb4c218872457a60cc0f905a6111c58a48fb81ea079c14f48b391663a3c6ae87a30f3a19fe33f864b177e3a6a459c4cf040e01ac5b081011d12078c742854d16a121e63068d5d0f461e7443c864b11f63a6a43cc8b30ebb12ec74e429f8d2e183414f808d0116003c7478e8710f20da4170828d050d0a7e1628067107a361417a8219043e3a2c1468e8f053e2d343ae83650be1251e3068001128d23ee74e85d7177e3a622a5ce9d0c0e0b140008c8b19124e4c25b84bb09723a647528ea1182e3a240b48e85040a15342a587248003000400788fa982f181c0fd84cf00e218847468ea3058a226c60c80e31d3a04046e5845f184e3a6c60b8c20984f023c25a93928a97109c2a54c21899e07ec038889b1832038c0808dcb16ea1c9460dc54d18c5306675186211d1a0b1430382e31d1e023410f8d5d107a) (q (ReplayFast.packedGroup 6 0x372c21c807e8e73042401984d3099a3a8474d867f033d06ae08c8e8702360424019838b03561e243c2873909a613344838ea08e7306ac31181191d0e0e2c1658e8d023a046c0198c8b1912251c303861d1d321ce44cfc1eb017600d4616898b897a25f66c08e9a928f1a440d549079d36067c1ad873890d715343c047898356188c08c8e8703d60b2c74680670116047408d80bb191632242db87731d423a7425b84b51d323a6c2a6861d15711dce25c8e9c8357188c0d547398df63a3a0d5cea502323a1c0f582cb1d1a019c04580bb0e721dcc2db92270f12487c3ce852703563a646028c811d2e10e40e48ccb1b9506ae29381191d0e07ac2a685431d423a7c39181aa8f3b02dc0ae47738236046426384c509823a8474c8e9b178e2ae239cc6071d4a046474381eb07160b2c746811b017600cc37d8e8f0eba30b237dc28b1a6e0a1212cd29904b21dca311c22f1d39186e30d86230dad19fe1ac828a85fb352c74440bb81760b04165c03314f902f62238c211b9502ee1608027005a00cc05b8e8d05a60b141658ea51d223a3c05d828505fa1a3205dce8d05963a3c160803305160b4c75284cd1d36134474c83c309a63a840138e9d05963a3c1628e9105a23a5406180bd0176042401a801f005a0d644b7836906c63a1c0cf8783243e3584745821b0e7201046e58c21189119e6435819e8b5b12ec74d8bf1045a192c1e08a9a84cb079c662402f8c1a0b4c12f87a30f2a1e742d64029806602dc67184bb045e181c032867900523a341158e8f1d46023416786950cfe4a62014c679005e00a405b8265011a023c7478e9b05ae132433ecc531a66038a132c2d300ca12ec1178219244e49f41328341068633ca33cc02f005207c40f181ef1d423a2474a84cf18ed173e25d82d5244d156674c85590c163a8a2acce99077e12dc21c841d243e202437d883089cb3a5c74c83bf096e01a404b8439045e02dc26584e51d4a1564744846d00d6040c6299383194e0b6c7468e8f1d2a184c0f28bb9189d156674c84b7087208bc05b823f020a372c9c18e8d0c260b4c3a144e5899602dc16e8c5308d909d696f8e9704ea3a6425b8a731a6a3a14293852915a23a8215acc3f1d4509d621c85d9045e3a8c35084ef091e1212116c22f1d362fc425a84e6841b134405b82dd1136314a102c0b705820b246298e90816f08146e580b70872241a102c0b71d3a080622f8ea2816f3a7405b84b91d4208042728dca84033a7405b84b51d3612e475082751d32080474f846716e9080674e80b709723a841028e8503f6042e0b68e88816f19e40858e89056a372c1068e9504063a141008e9d045e09d474c822d1d1a077c065816d1d3e119c05b8be31d163614748420d8cf20ad46e5810b1d1209d474c80df0196173c742820d08ce150c2ac420d9d3e08141068ea08b9f08b47468e9d045e0b4413a8e991a8e149c2e78c9484033a7411782751d3208b474680df011e022c05d8e9b1d0e0f3c0fe81ff04023a1474a8ea11a8e149c295842f08ce3a7a15ac10b1d1219f40458e8703fa0ad233ece9d045e19e41168e8d03be19f49c9410b9d3a08bc33c822d1d1a077c08581f503f2372c7438e9501160b449c9422f81e603dc11746798c0e08b474680df01ba3a8c30686911d4909d61168e8d0cf23a141018e9505a23a740fb8e8901ee09d46e58447096e25f43a1427584ea241a498c43b118909d674e84b70cf23a140fe8e870116077c1168e8d00ce07dc74480f704063a541689227243e081475080df01ba10e4662869310be3a7c294841f1902181c3478ea4841b083413a8ea48cf33a7425b822d1d1a019c0ef89311d3e19e474480f7128e14bc750820704023a5474382d10116489c90f81691b96241c42fc43908d23a8c42f8e96928f3a7433c8e8901ee12dc1168e8d00ce077c06581691b96251c74a81ff1d0e022c4be898b244e487c20f84390105262e4be8e9d0cf23a244a38e95040e3a842e984b701ee08b474680df05a60b2c1628ea51d1e3a444c58439083e487c40484ed0d2638024c5c6791d1205a45f18dca92fb08b461a8e8c928f3a7433c8e89096e03dc1168e8d05a230d46a346799d3a12dc1168e8d021607d40fd81f91b963a1c7508e9501e614bc33c49319d3a12dc1168e8d0a5a05b4744810b03ea07e46e58e871d2a03cc33c49078196020a33ec2d10cfa3a5243cc2d3128d1e86643828a89cb08140fd84e48cfb07e410184e5856a3a22131c45f0f4103d607a80f1045f3a2411f8dca845b08b42728dca845b08b406e8c8b191208bc1318ea526ca19f430f8b34845b037453e80cb004243647428dcb045a372c15ac1691d0908b6111822b1d1e08b474481f503f205bc74383751d2a3a4c1ad83b105691e8625c818e856b3a3c7458e91056a0a3c4c545cf81be032c23385599a5601fa272c0cb01ba34fa1bdc3b11d11083606580dd04c6372c86c8021041a29f4746420d9d3e098c6e5823f1d1205b474281fd1d0e022c0ea80cb21b2014c745805503be0b4410d8ea317860dec41e820d125e2f54498437b84c6372c0658e9f047e3a240b68e8503fa3a1c1688ea300ce022c04184390b9e077c06f86071d3a03dc6cc8cc51d221a4c2ac42758196081475081f71d12080c74a8ea30302372c06f80dd0106436421c80210046015474b8e9d0d2a) (ReplayFast.packedGroup 6 0x78c1168e9506863a340d58a7d084e358c74e422d83560474742823f1d12078c0cf80b9004e00b405b842519463a7475180e3045e0ba416d82e51d4a3a4414f8e8c8357007c8af419f823a3a1400f819f1b9611248af419f800a0474742803302de05a43ae8e931d123a9467c819e817300d405c8431023a3a140d584491b9506ae002811d1d0a05bc0b48e931d1205540cfce8d068630420aac03304d502e6002811d1d0a007c01980e1019e12cc26784d104d23a8474e8ea51d1a07c4117834306823a5474980b900fe042e1d382fc81733a1421c84490cf2372a002c11d1d0a019405d8109006a001425984cf099213447508e9b1d3a3a940f8808f045e1dc48f887950a4e14ac74f80b9086610e42318e971d461a5451740b9800a133c750811d1d0a12cc0f88e9d045e042405d84c91d36023c8f880650ee21e5494c879109a23a94067801f0c0e109403f8dcb1d46117c34a84ed0b561a0a002ce9d006a0014217811d1d0a02e4750853b1d3e042c3c28dca821708fc08540b9845e00d400284310c0e10bc2808527023a3a1405d8109191632240f884b923e2022c0068e871d1a047c30d4005823a055487b8755045a372c0028e8d01723a446318463033e3a5a05cc03303560b641ba4005845a372c0aa90f70eaa1ddc44284390176171c0028e91017206aa116c1550ef21e5421c823f08ca119c7448e9d1d2e3a7c2ec822d04ea3a440d5820d1331001621c80bb000a01e22e3ca67000b001412e4155823a3a140aa81f103c63a84744823f1b961e142e3428b85163a923c2c11d0e7314ec63145c7816e171a0aac7851d2a10e408e8e850176042401a8027005a0554293844904b6372c3038c6302d228847448e971d3a3a8c63b8043045e305c39c47858872047474280bb021200d401381ef1a12149c12d86070892372c631816914423a2474b8e9d1d46305c021822f03561ce62db8e911d1a1a84310818f0d56228a2dbc0011071112611f8ca08357047474280650176042401a844905b20b6c16b8e8d1d2a3a3c0f7808d0356188c9134449823a3a14013802d016e19f21bac75d17823a9213ec2d9059506ae8f9927d02aa21a4685419f92f63a8a08ec0bb021200d408c8e87011606ac224827d1d4a0b7417482e305ce3a4474a8e8f1d1a03d41ad8067023a0dd474c886b1d4237fc74d819f097e46f21bac1ab04fa3a941738e8d06ea0b8c747821f017630d412f4375835609f475282e71d1a019c08c8e8705ba3a4407a844901c2022c05d803524fa262c913411d835609f475282e71d1a0b8c74782dd1d2203d41748e9501c20464743811d0236322c64486070c3a267c74c427d835616dc74882d705b23a3c746827d0f360dd43038d5c86eb09f43cd81ab0b6e3a4416c8e8d05ae3a3c10f83750f2e3a621bac1ab0b6e3a4416c8e8d02323a1c16d8e9505ae3a3c1ad811b06ea038401a825b178e3a8475187230c1a2d7213ec1191d0e06ac2db8e9105b63a5416b8e8f06b60b64746821f01c202ec01a924704fa192c4be45b7823a046c0198c8b191216dc74687391d32186c135473982323a1c224808b0e72372c03184c505d63a7239cc1ab019a23722dbc0f5089206ac08c8e87011602ec2db8ea1098e1e146e58c67047e3a2403380f525321ee46168e8f05c21ce474a47858892019c08c8e87011602ec913921f2532221405b87851d32184c3cb80170842149c0ae4785889206ac07080b70cf210e445e8ea30a86118474f467990f23a8a2dbc75d00ce03d422481191d0e022c05d92990f7216dc74a86791b9608fc74487399aca20ba33cc44900ce0464743808b0176489c0d580e1006a02dc33c8e991856112c4388e9e8cf3153412d842f0c0e10e49c945b781ea0a7c75144498356038406681191d0e009c01681ed03c207ac7508e891d2a22c411f8c7705ca3a946e58e911d1a112474c849d98323a72224c0b705171f8c75141ab83563a6c1458363806a36020d5c49d1d4a13040168027016e0a2c07180e503563a541658e8d00ce0464743808b023602ec08484491d320d8c5e383a11d420d640f691bd033d0d8e24e8ea5098200b401380b70516038c07281ab1d2a0b2c74681191d0e02ec08483631a91112624e8ea505963a343098448893b0a2c0d58e95023a046c01a8c8b19121f74303861d1d3225f4224c02d004e02dc14580e301ca06ac74a82cb1d1a046474380bb021212f41b18ea108920784744823f184630e43a18dca8893112455b436380ce022c24e428b8c460a2c74781191d0e0d8c74c84cf099213447508e9b23ba3a921b1ce9d05963a34311828b1d1e12cc0d58e9500ce0464743808b0176042405b83631d4a134c2668ea11d3612760f685b70f0a19e21b1c21f0966046474380bb003e1e5c30987a3185a4b7c0f687891d420f0c2658e9a851712cc1658e8d02323a1c05d828b03da07847508e8909a6133c11f8ea51d323a746e5861318721d0a145c4b303563a541658e8d00ce0464743808b0176007c6458c890b6e489c3c2921f0e723a9448384c91d323a743098789077e3a5c01a803305160a141b1848b0cc2127438d47898966033c20e881f0f11241e08c8e87011602ec25982cb1d1a019c2db87850e723a94913921f019e042400f80331d360a2c1ac819f1d42133c74c8e9d0c260f0c0c6841d0f13))) (q (ReplayFast.packedGroup 6 0x132474d8e9d019e3a8c2128721010a2f0c2548c6517aa27f2165c2b509923a6c047823f1d12133c75081e71d3a174c7518695045e12cc067866505da0b243558a4111421094275808518c90ad644d80b7056a3a341658e9102064e0a165c2b51d1a11ec11f8e8923b23a540f28e9d09763a8c34b82ed0cca3a7435588a311420baa15acea31136081411f8e89056a3a840f382d91d2a0bdc74880f50d2e0b2c41742f7856a3a8411f8e8903ce131c44d820500d602dc0818ca71d1e188c61642d9898e3a8c44d823f1d1202dc47d8e9105b6314a15acea31136081411f8e89056a03040f281e11d2a3a1c60688b2856b3a8c44d8205056a3a4407a8697053e0b2e033889b00d600143da87b124fa296412f8d2f1d36086474583cf00a600e215ac89b040a01ac05b8103194e314c74782db1d2a0ad41a180271d090ad66ae879f25ea001405b81af072e3a1c1ac914e853f03d417b427d858a12dc222860f187e202490f927d116909e626682dd18a5048674480b703ce04847504275847e3a2400285d30bb23134750425980a6457a115c4b7087621720d5c23f1d1212dc2698ea11842174c15a40bd9d323a34162822f0966265475284d31d4202f44aa8c35156d062675284cd1d36134c75080bd0786023c034822f0966001405b822b1d1e0b0c4aa9227243e29d420d41559d221a8407a84d109923a9474d8269044608ac74582791d1d047605b84cf02aa0b6408e8d0282ab05542678e910312306c12d418982aa3a7c22e822f006e0ef41e383cf1d2e3a6c25a87010dfa3a3c752869d17d505562678dc9040214ec74b825b1572010c0188e9b1d46055474886a110c9055605b9383023b001405b8105021733b474440bb800a02dc0ab8c6281730b1407a8607184e152c74d4027800a02dc0ab400d83ce31fa002c0051d3202e4743800d098612f4750873f1d35003674e800d01763a22006c0051d3205547468c39005a009c0858ea5001a3a844728e91047e372c61a8a788177042c75282590c46055474680051d32047474280650176007c0f18169244e372c0b6921f0311042e08e8e85003e042c74881ab1d1205a45e28dca8357042c74881ab023a3a140aa8e8d0c4602ec0028e990c26351c13a410b800a3a640aa8e8d0c26188c0d5811d1d0a02ec08581e31d1208fc24e8dca8357188c0028e99023a3a1429381551d1a003475081ab03c607bc7448e95047e048c6e58ea51d3a30641d48e908357055474680051d3206ac74a827d05b60b841748e911d1e3a94046821f0c2634ea13ec52704fa055474681ab1d2a001474c8c3502aa3a3405c8e87023a3a1403280bb006630b441e8e8f04360da45a68e8b18d60a348c18e908357001474c811d1d0a149c0aa8e8d068606ac7528259186a02ec0aa88391d1906ae0d581551d1a001474c80bb0c2620e413ec00d1d42009c01680b7011e3a6c26587e901c506ae0068ea1016e44fa0aac00d1d4202dc16580e1110e06ac744823f1b960554303811d1d0a019416582d91d2203d405d82df1d1e02341728e9503de489c90f800519a23a620d5c2cb02aa0b7c747808d01760b6474880f5023a3a141728e9503de007c0b48d5f1b96356c8af412389a637ba090c4cb0b810036019800d1d1a476474a800d1d1a09f474880f5023a3a140f880050b4602e47438121006609ac53e8d6d1abd003608e8e85001a0d0c0918e94801b001474c81ab1d4a184c08e8e8503e214bc05d81090c4600348f8412382463a4408e8e85068232d20d5c1231d22047474281f1000a3a6429780bb0212188c12c91f103560d0c744827587523a5212cc035011e37fc74d41ab82463a44311811d1d0a07c40028e990a5e02ec08491f1053e2b2a0c4ce9f10be457a091c0f5023a3a140f880051d3214bc05d8c350217297455984208173001474c811d1d0a019405d808b03d202e474682751d2206ac07a860702163a8429784c30ee24b7c55784208217042c74a802d04ea3a4417e8027016e03d41ba80e3023a062401a801f074225bc12c8122821709d474880b91d1a04747428343021509d613a8ea5023a3a14013802d016e0b74311867d06eb09d4752811d1d0a07a404580051d32019405d84b3099a134c3b88e9b1d423a7496f8448835709d4752811d1d0a07a404580051d32019405d8e9101ea0dd43b892df035613342698e9b1d423a74224c3c30a5e02f420d41ab816e09d47528e9105fa00b401381aa86eb3a4417e82751d4a009c01680b7096606ae68c80e282170bf407a803306ea042c0d5867f1d1d0dd60028c131d310bf607a82751d4a02e4746811d1d0a001474c80b705d20b8c74a8e8f0686042c26187cd1d4109d631180051d32131405c8e8d0c26047474281e90116019405d92990ee2221496f82750f2e005c0a98420853f0d0c6774275800a3a64262811d1d0a07a405d808b01723a343098838817302e40aa42598a021fa2116c3a91d1106ae08e8e85011607a405d806512cd042e08e8e85011607a405d806504b102e608e8005031202e417382ca817321045eb86250da2048a002c0b91d1a0474742800506823a4c1a18e950356042a0cfc3a719e902e60cf80b9023a3a1403280330c421dbc5628a7d1d4a3a8c7488e8f05ca1a5c07a8e9503de32143dc8ac6835702e43038005023a3a14019823f1d12) (q (ReplayFast.packedGroup 6 0x1ac6e580f5088e12dc61a8742823b047409082e71d4a00a474e869d05da01ac6e58ea30d56117c4f9411d82420b9c75280291d3a1a7425d82df1d1e02341728e950582034c03780f500d6372c00280b7087205547458223132a3a6475181891d420474303842702b23a140f78d62831301ac6e58063000a07cc13187e70076201415a415580820a3c42b807882433a74037802905da02dc751889b01c604840aa8e990bae0624134412180d6372c751845f00521a8417681211d32188421281ab8d5627ca090c60700d6372c01486a101ea175c75284cd1d3606343f887b9167e0be4747828d0ec500a674880291d4502f674a834319c50216021845310c901b62238c2e805f11742e588e1185d00a60148607035600a444d80b70c1a183c7528e9905ba0ae2014c02900d6372c0368e85000a02dc0b78ced06f63a4a014c0851d4a226c0358dcb016e02f40148e8d0c520b4c0178ca701c63a3c31182db011a357474a927d0242009c74281ef06861d742db412180d6372c22c84611d2e3a7c6e4875d18fa3a82014c0bd010a3a9444d80b7270600a474c81210c8900a62598005099e10a421684251d3a3a840f2803b005243ca0f2c06b1b963a7422f8695045e30bc3ab87590f1e1e5432484ed0dee172c2c78e9e817b02f40d5cdbd1d1904860358dcb09363a7205ec0851d4a01ac6e580b705a600bc6538e8f0c4635748e3874f02423a6426280bc824301ac6e58cfd00d6372c03c8043004e3a5c63183c708c610c2017c2d300d6372c2598623017a3a6426784c91d3a3a8474d869508be309c01781ed03e6087c7438e951d1e0da4635821b1d1502f62268742810b226c05b82dd01c63a740358dcb099a3a6c2688e99031a4b7c3ac921f011e134c75084b308be08bc0428e8d185e01ac6e580410c8902160358dcb000a02dc63e8e9519da08b2035c1e50c0e08fc035820d1d2101ae74e823f03ca181c0908e99010a3a94751889b00d602dc25b84450d4202f417380e3099a06ac74d880907862ee211fc1e5010a3a9413e8e8d0c3e186475181031d223a740908e99088a12dc30380b71916322411f8e8504ea30fc404921f083e149c3df423f84fa3a3475181031d223a7435081211d32111425b80e503ca181c034823f1d1201ac00281e3053e30fc404880d100a487c3dc841d0456107c417801107863a5c74a87e71d3601543818344853f079413e8e8d1d3a040c74880e50c0e048474c8ea3047e3a2414f82c3158a3a3a14fc1e3088a12dc034829f23821f9c008841c853f1a8422288470e5e192213ec1211d323a8c74e8445096e040c74880e503ca181c11f8e89058a0b2c13e41e582423a64751823f1d120794746860f053e03940818e911d3a09f416284b7088a0b2e13a88e3156d0a7e0908e991d460794746860f010a3a9444d823f1d1201ac05b829f017a3a4416e82791d3a038c74d84b7088a134c1e18ea1083a432c41840bd9d1a048444d806b016e0b2c07180bd1d390b2e75181211d32183c0428ea5047e3a2417182e91d1e3a546ae9107105d0a7e0908e991d460794746860f041a3554748420d82423a640428ea51d46226c11f8e8900d602dc16e82791d3a038c74d822f096e111426983c31d4210742e9921f1012139c632820580aa43620f2c085154e3a92090c0851d4a04840f2829f1d160814746871f0df9081675180851d4a08347488e9d0d42081214fc1e51d460214752820d1d22048474e86a1019a320c7468205858a081440687b9053d08160f28ea3010a3a941068e9102423a7435080f509a208fc744820508621e0421c8ca3106208666648e8483cb3a8c0428ea5041a3a4474e86a101ea226c03580050c0e188474682c503ca1ed43dd927d0f2a097c10c821b1d16014c15ac039040b0f1c1e78e971d36114451741e5810a3a941068e911d46188474682c51d3a1a8414f4121810a3a941068e9109a23a8c44d823f1d1201ac05b80e305820b9c17182e91d1a3a3c74a821f0242181c12f927d0f6a35544174121847e3a240428ea505d23a540f282e31d1e02341068e911d460b9c7468067058203d474e86a1105e1ed43d8927d0fce0d7c25a84b906863a6c7508e85079e21aa042cea3113601ac00280850c0e18343058e8d1d321c047478e9d045e12ec34a82051d16014c1118c83007203341de83c7079e048474b8e9b08722faa102cea3010a182c74c860d1d1a181c10280cd0e3e09a2102cea3010a181c3058e991d3a1a5425d822f0c1a3a343808e8f059e226c11f8e89016e048421c846508ce3a5c74f85d909da16b440684c90f724e0c748828f05e5048603f8b5b17d9021674e80851d323a8c2eb8e9117c6048474f80851d323a8c2eb8e91088a1a54117823f1d1211a474b822b0ab2487c750880909ca0b2a090c2b5120a021474c8ea3088a1a5411784c500d2226c11f8e8917de20243ca921f083a107c1e185270a523a6c7508121099608143b842b5810a3a6475185d71d22040c2228695045e1314332889b047e3a2405b862927060ad416c8e9708d23a7c5f78809243e107420f83c30a521a7c74d42d9810a3a643328629056a3a8c44d80b70bae3a440819383088a1a54117823f1d1208ac2ac921f1d42202426582cb945e3a6a15acea30bae3172042c2b505963a4411f8e89099e3a8474e85d3145a) (ReplayFast.packedGroup 6 0xc0c1f545b7807a2c4a2d6c6f51515074e32d81d283cb072c0f2421b837e086a2d1c1fd231115fe36186cb0d1218ac2688bbf160a000a1bec65b119506961be81a48aeb0e0445f45338dce14ca2acc1670df11546385855083a70e040e9454b8c8218ea1e8c3c707a2148a29ecb77170616ac5bf452b86ee2b62294c0fd13bd143607e8d8a8897017489e444385222bda21ec05b0792127c20641f383e61c8c65e4107820e2ff42258443087a3982083c1070a1a115c2278e688a1b41c422e8e5c820f041c839420d8d8a1b4c365820c8a0f04ec09a831a85cb0b949b245018cb6248a27fc01b0cc22a3a17bc65b06060bdc0e944e58de23d1c6a088eb05ce371a269c3891749132e3be8822820f041c844411d8702047224ec1310a19126e24d8c550ce2316a24dc6690cda314224ccc5918c2199c62f447b9fa23dfc0b48e5488930fe444644278d6e315c5b8856b17a510962cd851c884302343994099813224f4754441d97622402201c557022217e210cc15304310f768678630879f0d541588cd886f73f2c7b181691c610dd61bf8355066a1b24382435f88ee1264326435d896e13a21acc04907ca1e4c05042fda23e01aa17bc25104aa196c97042f38a7e2d42176c72914a10bae37b906885c71a8c38d42df8a7e2b4216cc37f0a0d0b2e1fc8b1c80e301c42bf42b99cc2124c72f42b599ae3e3213bc277051627f204cc099127a3d6414a8f6e853f2404217428f804200cc0a1428b93ce09dc1ee89ee84fb0ccc5f942779b5a279a13ac0fd016509a66c084a884c70d6c13b425d897e307211fc06d096e14f208bc1171f7108be32787d106b905360a687dd06d908b608981a88437044c100c1f50351079607e8057015d03d65408a5101ea161450e40f5950203d428b859b0aba07945d78bd11776083c58181c302a6064c10c8b4315620d5420541e583ca2a04100821b08ee13dc1168c470b4a42bc41387ed22362cc2116c4f70b122e342d290af104e1fb488d8afa84371734614421982520d340c384ff197d083648084328403079407a855d146a136c1078a2908ee169441a90ae83cb2a0407a859b0aba31045e58c2518be16242c28b9d1812136c10785a509ee176c41b87ed22362cb207ac9810f5e166c4af896d08ee25dc28a855d0b1216144ac896509b613dc2d290af01ea1cc441383df13061fb44bc8d69228225fa0cdc6df0e92204c36b40e9809203a40da87610335067e019801f04a5062e2cd85dc8313388c2e98e828307196c776417388063632037c09700de0b9c6184155812e132c638414f8e2e0eca091c1f516a9048636d88d8823b0c0c1d9410b9cfa3a043918e56820f2ff42298e6a81eb11dc40e8b1e8193060c0b940c38dbe21d205ec387152902e63308574816f0ba463a4075893e1dfa035c383076d009e0ff85fa800b03dc4794001804e3a140358dcb19ea001400081051d220b0c74782c91d4a0b1474680c3004e3a140358dcb00ea3a6405b874f19ba149c29781231d4102de00081051d2201d474c8005058e3a541628e8d1866329203ac00505863a3c1648ea5058a1d4c7464005804e3a14000806b1b9634040028e9d09723a846098e99004e0004064806b1b96041c39c8c1680270c4c5494005800a01ac6e580271d0a05bc0cf8e92800b009c742800100d6372c05c800101ca01ac6e58063004e3a1474a81ef01ea489c93e91f30fce1d3c067810b1d2e001474683431072171c08e8e9d0c0e01d4009806d1a123a64293886c800b01ac6e5800500823a2c1118001019a29f2002c0271d0a3a540f7806b1b96018c00080e501ea1f9c3a78005016e33b474480bd184504761a1825c821700040358dcb000a02dc0608c23021503d60138e851d2a1ff47468343111d02f60358dcb0002039410080788173340474840298ba616ea007c607083d000600280b702423a64000800f099e3a840f88e8502b200040908e99001e133c75081f101723a12007c0011d3a048474c8071023a3a34014806b1b9602dc0078e8503de07a40f88e951d0e3a845b0809311623a3c752869d029e062a007c00f0f3902ee1e3842e801f003c74a800102423a6403880b701723a140f481f11d0e3a8404988b1051502e60908e9900d6372c2a180ba801f00040908e9903de07cc10c40019d3a02e40908e9900e200a408e8e8d058a01ac6e580f5000a02dc0c48e8f00023a5c02184530182063c3a7808f001e471c74d825d09922d8405e400183123a3c04a8e9d0172048474c80710052047474682c500d6372c07a8063016e0f1c0aa9227011e3a6c2648b6101c63a541718ea503ca181c607800108721c920f2c11d1d1a319c482415583123a3c04a8e9d02423a640388029016e05540f2843116c2038c2178e9505c6303a0f2c06b1b96018c01480f5023a3a3416281211d32132474d84cf1d4231fc3d88e9d09a2368475241899d3a02e40908e990052047474682c500d6372c07a8063011a30b4913860712d2030474b83c702aa346c1758ea482ab01ac6e58e9d12d2030474b81211d32118c05d40c18086114c61740b980d6372c0c48c6302aa048474c8dc90a763a5c74e806b1b9603040908e990052047474684b508a63a6c05c8ab88313048474c8005016e05642a681558ee63a820a7c005016e053c67141219d3a00a408e8e8d058a))))) (q (q (q (ReplayFast.packedGroup 6 0xa4a3c8c59d0f210fce2f383f28e7f0d9439f4965809e48c24b1c7110e1a0afc13682bc809f007c0d687110e1e1c2c027805103b500be079802e8d3f0b2434f437d87020df211fc447047d0a2e247828a800b079c002402983ce00a24b0c3d71b012076048881c92bf0b4c58a48c7896e231a108c1e7042115e62bc88ee92b32aa40ad831715d9255609e8d788af707941dd441180be10421c3c3870af505ce18a886502e61d2233fc0bf1721127624e867e928f081c8cd493d86a2273233cc15d154a19e2435c65d10d52136385884c92631b543648d150c9d1e5e1c287968ea71b043a9492787060ecc1da82130f69241e3698315062e1f8e3f1888c920b2efc23647858e6a0c4c3c24789806e00d401182530f11240e32b86db222d23ee33e83b5040e156a479c6d5062e17e2477c38711fa0cec09c87488e9b0e1c3a68749066d239610382030aa5131e95f862885fb033406580cf042a0e8417e41f3898e07ca471c335066e067c5fc4827862a209a328c65109bd238633086b691b30fd418a8864919726d44778e5d08a239a23d5c7ab1c9a113482b48bd91560e823e7c7cf13ed04c61878130916b26dc39589ae9167044462548b182262cba1f9c3f31759229635a81429147016402e81dc914317946a08897878e185244ac4011759221e2f384fb222121e60978d671b8921de2f385e910c921d606e80cb0611217e5a8885e90e31e0435242278da6089a436c25903921812435c40116762d4a113c2270bfd21a62d28c3a8c5b179c31647cd8f9a1a921f6c3ed0ae1152e01b802304a5065e2a581970a9627ba433c72f0c850bde1c082f68e271c4c3564865827e04dc01c485f82222c1a42dc85b165521760fc9167042d216e39392c290b314f42d385af16f1215e055859f03b11b7636e8a56909b140400d47858f0a208210cc20f0ace0862423c351137521061c285230ef213f427d8247048200e241ec1f702b920e602d82ae897b164c25e483793e61cc44f643258dde0d341924835856a0ae40b786558caa20d424984911da520d682784971da90ae615c8d510922125c6ec46559dae417c24a905083b719540ed48339cfe05bc7d6472d93e61cb44fa482f959a10323a1c32d0e8520b65d8829e904f0a3c19c4785835208b40cf8012816703fc05946e78f0a1b9a225c785089514ae3c2852a8a0f1e1428341558f0a055208bc785022d0c6e3c2831a83371e140cd42fd8f0a0bf205bc785016d0c163c28304903b1e145b742578f0a095a406c78515091ff63c289028ff71e1447241a58f0a06921a2c785068915e63c285788b031e142c045718f0a15c23a4c7850e911b963c286e48fe31e144b747ed8f0a2b923f1c78519d11f463c28c728f7f1e1452347bb8f0a22c23dac785223d1ebe3c290c48d7f1e1435f40e38f0a038a01cc78500711eb63c290b289bf1e1485b43e1973e2dac1f084df17151e8e3308eb689bf137c83e463387061b8a0cbc63313e106560ca81970ff51e7e843907b0b263f1a333c0b519ce015c29143e196e60f845c7449b8936199a0bbc71702ed195632a81dc85270da48db4047808e0a4c10e809f255620ca3a6c78502721d320acc11102b10ae615c8dd68f3b381c0bf8f548f3705bc0b58e2287cb0efc1f247978492197c3ba47938cb21ada193c30d064d1de63bc8338817b04f405e86d516351e4609e80bd0daa147a3c7c65915dd1e260a18338864b054c18683248f0b225c39588a48efb04f458d47798daa148a0eac0b103a91dde7c0860f1f111dce1c480ab0cc20afa3b1c13d070e2c6c3b0c6d5066d030e32d80c286d71b5c1b58af08ebb27d451d86351485186630c8e7b1afe42320c9c5af0b4e064c4b1475586fe0eea3a9c6d30d921b3c36a862b198e2f5a3a1c06112751cfe17086208c3336cc30c8e6e8e731ce459984df16711ce626d84e116811cce32e84010b3635da391c59d0a491c8636286c70b122b9a38fd06f20da192c81442238bd2088c2ff471b8926205a382cfcf1efa05a47294643952e26ba2cac595036e06d477f4595800206cc75f449d8d2a1a8481d4329865216546d78a388653293432189f48017002c0014131893a04c41944703892e012421d83bf04562e041f3400d8ba60032262c4c5083d0ad666b82b51d5e125c7ce46fd89761a7427646f99692382c0f18df28def133424346e7812a373a25ac08b1099003625a80f7001a216a35ec5a70b4a2df235bc6dd10cd0db61bb836c8c5b18b487146a38f5a26da34fc4bb10ed1a0e5ee80008cff428434b90368cfb080c33cc1f7076919b63fa81d48937149c2b685671715126624d8498897b12f49028a6e8ccf15b45bd857d1801193e36486d30c4d19362568d97094d0d7e27b819306bd15ce5a986d1123113d6107857309e9192600e8b008c8b379c0b88eea8c8305b46ef448d891a25840948ab48c5b1f6c316426381e2098a0f4c1eb03d23e1231dc12902562a7a318cf05144a3d52166c2d1059a3fda311c82d14a10ca664e83288c431b2436086cf0daa1e8230fc6d30d921b3c36a8c871c762c3c31340f58b3a03d230dc4c310b118662228be68bf71b7456a45db8e162d2a2dcc4bb0b71029e1c180a6897b12f444a45d788be2b8a106c6bd0419173625b89308b8f133c4934279812e09e2043d1a9010d16ee2cd8b3c87d7) (q (ReplayFast.packedGroup 6 0x257a212c60507d7126c29e85bf214d0f661bf858f22663adc3648517066d0c0618083eb06060f621f5c37f015a09041238097095a0f243d684250b1e0fac0af870d029e07e438a849c884b109464f90ff077512b63a4898a87b30bec3928f53098d0c060c1830107b212b412382490cc210341e384af100220da257c3ff0b1d12b61238241049202b41bf83eb0e0e0ca4256840b066e187c3a982bb012201c2256c707048e090412484ad081a0f1c4ac880118d2126c4198576895b146c1f8856110c90f6618080ad06fe0f643868715029e0eec0fc849d848e090436f8217018e17ac42087ad0662147436b86f10b1d0f661808247048202b41bf83eb0be20f6404887ad084a15ea1ecc2490e0e0ca423a837f0be20cc412382410dbe12bc15d809510ca17ac3d683d912b218744f588370cd225e42b6849d12790fae056837f0b1e057c37883b3130643fc0fc87bf05764a544bb88528603090412480ad06fe0c0c14c82ad05f60c049548cd50b1e0fac256833714fa1b2436988970ea512b615682470492146c256840d0ca70f1c46a43eb815a33542c78329255212bc53e8959019220d41d485c31b7e0fac302c2eb0afb15b42be45f18ec21482257c59b095d06167318ddd092e39da0b8c185200e05c47b14185830a05bc7b5458d88160e822b4c799031e039c76b43eb95ea2db459983eb0ca50fbe1f7860d0c1e41721f7d0010c1640321f5cb6d16ce16bc5b2437da002111c802432d87de28120bdc39b10b5057e1bf8355077502b60af832d015a341c0e9837f104e277c67f808306aa0ce400980cb060e04042c6855f12960a24583856915322502056c37f065a209c0af837d015a0c4c39a8d0f0306260c14240ad82be02b4593815f065a0f3c056855f0b1a280442d40ad82be0cb41bf882706fa05ec1d880ad0cae1dd20bdc17b07d50df619683cf0b1a157c1bf882702be0df418987350026060c2f8878902260edc0a1836900ae23021bec37f02be0cb441383cf0abe16341be89350c0a216c0568a018d5a1964204895784ee2782056c32d079e057c18380ac8c0b0d2c19683cf0b1a057c32b8bb30c0a17444008a9912ad02b62af858d10b620040568409078e19644fbc31f0d4902b6400872513c209dc32c84a90d4a35c405649e1a10a41f422f8e62926b2564064478985fe0e94142836c8ccb1dbc8ec83b68c9f017c20745e187d6047439f8cd8865b09640af837f0bc219942c58add0c9e0cb41d886ab164e1e2446dc31f11ab200442d464f8bc219942c58add02be0dfc46a865711c60c54129885b0046193c40048d592b21784332858b15ba157c0af837f0d5a1a941d488d5257e27dc46d880115322be246dc31f18de0f1c6b448d591c60c54129885b00460c7c40046658306057a327d0ff085d178632783550abe16341a585e104f6056c0ae803501be2a64217880112ad193e2f0895902c9178619989590b1603221afc64f0cca2a6451d8a1b126a29244f08a05144e17841af48d182d23d8a467ca2d0e562912460c56922dd22b602e90f10dae112c2f382529103236c46888c1115a220446788d493ef27dc5008a6b1ef128061a0833d1f0927de5a290108f3b22e46698f7b068640223cdc79b0f3927ce4ac883320cd27ae41a8a0084e309c420749e98962327a4ddc3c710010bb601a802302850bae73f908508a6427a0afc2eb05d9042e7208e391c06395c085815e9307033406e82168853193c5e484290d19240614c8c42820f43fc217810691972b8410b48bd920243cc14f48599c5238bc3258e248d7b0ba445e463d937627dc4f489eb0c7a279229ec8590a7a1af45c64619972e260a1cdc8cb0c3105ae1cd816b0682385a4f8c05f00c20cea4f7c3bb10ba0eca328c6d10d8e19424e7c663157e12a2334ca4d1436273c52881530cd23eca4f6c0e11b8d279e340866b087619ca4bcc97913ce117c2288e4693cf394c229905492db14641f8896c8afb15f42b58c008dcb0dfc44d86e493bf33fc12c833a8d6f197435b49cd99fe09640e483390daa148224ec49d215240e434e909e936b03844da498193022e224dac0cf21fe333a4cfc731180526661bf92bf0ede3364686833a92ef1b7c4bb47ab8f56394c831844720b525de5848313081617ac4bb499597fe1cac60545eb8da617ac2f6898b90ca0cda2bbcb7b12b215dc57c4477940a11dc51342ed85da262a4abc42716f6255c5b98b8b15f2083c66d812b218d0bb61aa8a4d06aa0bb24c5d0690b161c224c1cb95174126063958ba092ff0384931497d840e2a3465b497b866a0cdc02e90d08547102c39a8313045a0a8c3c24373a0ba4034307906a85470a8c1b94979a0c6393422c905092ef144c36b496f97262e721ffc35519a90fbe3938a06805f12e401742bd812a024415e43858492337c1c28b11066a0fbc1ff87488f5f0fcc3d787ec92db05cc19b4967885624fe2c885f892331b24479c59111e522ee3b18bdf07ea15e22b1c0831a0e33fc2b14877827604d4182475d91760d1405c46fd870e04f43b18061127d07560ae8b511552032c0fb81d48343056c0ae811b03411b0648c88a910ee2e6a0b9c6d502e518b62f2862c832f065c3ae40f981f21bf230fc6c10c3d110e0738442805312e401441778e2205da463c0f7118d084607b82108fdb0fcc3f6429383fe) (ReplayFast.packedGroup 6 0xeec0fc898303c60e82213c4370f16055a0f1cb2704a60dfc1d983bb03f21ab432d878483c307840f184811522135a212c9550ade1a6a206c9bb081d0f861f083eb8b2209fa069c0d307c313e43be43d98cd610fc23a437d977e17e401a8a82869f0d3c01a848a86eb1464473431b863636c21afc3c710c610c435289148687164c73a432f9fb6111c7ec431b8c6205d457543159002222413fc27f016a118422a845b1cc10bae18a8e06817b102405e429797e22fdc794427f816a09fc22b844f1cf509fe733845d2101034e2c8856f01a505fe0bf8e7b1e76058c7d3425386aa08a654c8622830b39ec5f48fda82ff05fc26d84e1140505fe51884dd13f5042e37a85ad0636066a083cfd50e8a399a056c735074101f6056807d06fe096467f915f0106341c009801f042a040c33683b6815b01f40568355020e162c0bf8762820f2b7405640e99f462fd470140ad815a41a2069c0b510b502f605a8c6907c102d64f080b508a2114c73f40b59cee116484f40ad80fa02d42c78355015a22ec53d40ad815a01f405a858f0b1602f41aa837f17be04f41c3896d066e09fc36784d2816b2b7405a40bd8b3a167c20440b5815a01f41bf80b501ae02f409e879106fa147a05ec07d01ae02b42af84090d361e3a05ac0ad00fa16742cf80d7081102b6056807d0b1e0d543b1858a815b02b403e8add017a1d8c2af869b15de196406b80b4817b01f40568add01ae02f419987230abe1a6c061819f0a96056c42d887305d60c7c219842f13c2034c30384cf003611641d292bf18d6042a05ec07d15ba02f42af80ad01ae1a6c577885b0abe19644ab40ad80fa16742c5807d015a2b7406b40ad83062b7405687150a96061205ac95710b502b61ba807d0b3a109c2cf895707d501f61bf80ad00fa0d5405a858f139902d603e83550b1e02d4074806100fa0ccc1af80ad06fe041c28f86cd09f61e4c015840c820f01f407480ad016a0d7c1aa87150b3608a41fa824913ee339c4008107068508a60c1827e81d302b403e80b506be226c1aa837f0b1e041c34d83d904a603a428f865310c903a603e835f016a0d542c7871510b620041e389f6816b01f405a833306be0d54056858f1a3e148429286d10e2a22344fb8651084902d603e8355020e01f41aa858f00fa0dfc05682970ef20cbc09f835f0dbe2e8c0ad889b04520d5434d851d0f26030c27d80b509160fac363869b10e60bac14f80df099e43fc4f0873d08b203a214bc37f015a01f444d835f04520d5436f87150e1e163c21283eb10e627dc14b84fb1a3e0cbc30e43eb8b7e163c29e83eb21063fd46488e7c86fb1b3427d80610f261032114c37d04510f661bf8793004200dc44186e50a3600aa1bec6570bd2180a114c6570c061b4c2f3822886bf01f41aa9068868716fc29e8ee313ca263404e8924862b3e9c2298f928603381c1a18e3c84a71b5427d822990ca0ce203ec37f13be01f20bfc37f22661c243648519066d05ae0b5816f02fe3d347a4864b1ead053e1be8e3081cf211c4fa40d387360c7c355407d815a0dfc03e8cd906760c5444d813f095a034c28c83c706ea2352069c07d19b21b3c1bf80ad01a61e4c39a83150da61b5418083750a3a041c38a860310b621cc35686a50ede0d7c63740d5906a26f2069c37f015a01f466c8315067604fc073889b095a1b3c06988d90a360fc43318aee81a701f466c86d30daa02b406983750a3a041c38a860310b60ca417540d3860201f6069837f015a03542c781070d361e4c073807d00c209fc122849c80fb034c1bf80ad01aa163c07385f1029e04fc6b4807d04a6152c11486150d8e147438a818591b61a92074ce131c0639cc6ee8e631cfa061437c8e1f0b26043c07440d58e12034c07380ad06fe157489986c30d921b144ac818b066e04fc28c80b5111a152c66a8433073644cc361818b091618f44f540d381aa02b424d80d301ce0dfc0a780610ba20f64122886b07ea12b44008b0911010f660cb83d8829f0dfc2f88425027e0914443814e89371c2406ac0ad06fe0354122824d093612761fa814e8937034c1bf80e7136a10d424e414f913612b206ac37f015a163c07380d3029e44cc3648337027e094c01b84330939034e05684af0e0e041c073837f01a6018424d824507ea100425680d5161210bc400888089371c1c19489f2820f15f424d40d3895e039c056837f0dbe17c409f81370662041c12285e50bfa444438686c709f61eb445e90f301a61a343124107815a0dfc2f8813f0e0e0ca412983eb006e041c49a44af99aa163a0a7c0610a3224ea073c0e7029e0c041ba8797084a216c2e88800829f02b41bf80e7067604fc66c814f0e2a197c33084af0daa147432480710ea510a64fd872b140d0c061e7858e829f336418a86c90d9e1b5439a837f0dbe15d40a782b70e7e1e844c183b8829f0dfc66c8315067604fc04884ad0bc20bec3b7842881cf0c041238241015a0dfc0a780e7012e1c9425683c9093b0e6c41b414f8606196c445811d03f21d0410b40e786020924073814f15ba10940cb85d107b3200424d868921520a8e30c896e829f02b41bf858f07b2057c0a781f905462172212cadd032e10921ecc58f07b21b0c89940e7815a092418082ad2552323c6ab83d915ba065c21285d11002126c3448ee51cfe408484990a901ce))) (q (ReplayFast.packedGroup 6 0x285219acdc10a410cb677f8e1d02c63d3a180c8930602111c4694329886a10cc0678b0a862f100458e4315a002130c804430f882e027476f43018b2a3edc2ca8c971ded0b8e18082e2860b104c01c824b0fd90b8e1718a3286031cac3978a5085c70d4c4d7420d841a17442fe42d98b4e27ea15cc59f072909fe13f81f28003000434182951e350ad62d38a1c852f1cac4db428996ae0f4213fc7310e5228d2138c729133d07ce0f98a4e84d3037406f869084cb0fb44064259a35e0ed2129c4a903963632123cf530171090636186b8840f4b346ce81d683e71cac51841e3899a25820bbc71902ed067e3909142809f43644b2820900a600844b187110d9e014419c870f0d9a01542918cb112721c2c1448d231a5a008c38684b1091634c46498495009e33ac0db895d04e625320cac08b0329065e8fa836a82ff0b540f9417b81ee09920b9c7b10faa0e5a0b5c1d903ba044c3fa413f861a0c3c4dc413d85d20eda09cc239133504de3688877163504ce32f88ea822f0c0472d410b9b7a01aa073c26b1b762da206bcaa502ba07dc4b940d5848a0c143f1407d83b601f4486406d9aa62272020c04100d9034e3418f0680fb016c03e40c98cb20fdc54340c3852e0ae40b182b4813302640b18bb4816b31bc352407d83b602c4065914e80e30334067868e80b31214235402b8f361c12013d169076d004e013825919fe004c04180cb06fe040c08080cd1975009e015825300fa0dfc01386cf066e04f466685910849009e0158253004e01c43cb805880e3030c181888b023a07340e88b2304260b842c6405984a601f4666802b00fa016400e803117be216c20783e080b3094c0158027017a016405a8070817b23bc12082470e9902d61bf82530056084c213885b004e00dc01a80230eba0ca405e813d02fd01c6129875480b3009c01582530dbe2f6405e8387055a248a013c02b04a601f40138059199a035a02cc25300fa333444d802b04a6009c2bc803506fe01f435f87af004600ac12988bb00fa15bc2c88059062a042a02cc0350dea259a013c89b0056094c1bf802700b20ecc1dd8215003625fc05b86aa80b300ac1bf825300b20cdc09c813d00fa33342c8885b081a09fa02cc3170d921b5444d802b04a601f41bf8059199a24fc42d807107c10166015807d0ed641a2013c02b04a601f41bf80b50192009c19b813904e23334069402784a600ac44d80d5016a0cc42a5874900b2009c06f86d30d921b540cf80c900fa055c4278ccd0b22215449f40278f6a009c49340d5816a0324015825300fa0dfc06a8337027209c466683290ade16441f080e681ab02d4364833106fe1d0c015825300fa44cc06940c98056094c37e40b584a600ac47e86c906fe0cec099889b070e01f489986c90daa216c2b78591127e01c405a40b38e1e1c340018b2113d100ae1bf825300561b3c19b833500ba1c2c03e89ef257e355c059876901aa0d8c0a140b386fe094c01586cf066a1c2c4f792a9066e01f438786c30e1a1b34056834f06fa164428c84b0815b000c33b8087257e0092015c25300fa3334015409b9422278c51a8a2909ea24da015c02b20d2196435680ad0056094c1bf889b0136244c059833b066e4aa403884a88167026c8348303005619640568ad712260d7c254409ba0d2226c17f80ad026e094c03e837f0dea10b43da867d01660cdc04d86d5076a16443e88554816741a4129837f0606226c056807d0dea04dc0158ad701920cc405940c980fa10ac216889b06fe33640388268816705cc47140ad826e00ac129807d06fe045c05683bb076602cc064813e816719646da86a8815b04dc129807d06fe04fc1298137022e226c0b5833100fa0c1c1bf8591015a170c1da88e50f6a02cc8cd417386621b7c35f88ad0dae04442c8862c82d701f448c8cd8827f246419b4117826e226c08b82530b2215bc400810a822f01f409b825306fe04fc19b833500ba0a3c08b413f80fa1bd447941178dea045c2c88402826f00ac129807d06fe166c3c7816b113605cc4898197026e0cdc0388d72826f0dfc03e81731226166c3c7813f026e1ebc0bd84311a3a09044da417b8b360fc40bd41978b36226c1bf833b19b21b0409f807102f7129c2548661139e46420b9c42b0bd605cc2fd416b9136094c015859b0f1e1cb41bf880112da0e6a015c25300fa333401541658e622712015c02b20d1042e31b80e781ce419a05ec5910ade02f2015c02b04a6333403e40d592fe43fc16c40c9886e16442a940ad8b2225ec2a9409b840e1644544402b81360dfc2d0802b10b610241f5409b83c60bfc129837f0136037c87f83b5233602b4189840b0167037c1168d608137078c129807d09f20c1c44d82ff06fe038c33e80c9066e1b24085848500e201f41298303133213e42918afd01ea059405980d52536026c393847682cb0ea40b2407193e201c2085c67d11f61f442ad40c983c6094c1bf830305fe0c1c44d80e30cfa266403e84f901661b7c09f813701920ed40fa87d11122327c0b5828702f60dd428b802b05c6216c4bc810b032e035494d82eb067e1c7a0bdc4f90aaa43ec1e3832c82d7154c1ba817a8193078c129837f06060bfc183889b01c619f44cc80b30dbe0ea42c08c9f22fa03241ba851705c6216c4bc80d502d64a6a196c8350659078e1bf82530766) (q (ReplayFast.packedGroup 6 0x4024182900501fe03f47fc8fcb000a400c0478011201a0b2434e817a80234024801808f01fa3f2c07f8ff900d2401418280111fee0b0c0bd80718d42402a008d00301f638c480280cd002201041508952808338c40208fdc8023401425c830501ca1d3c3ac91c10f2a063427686070d2601c2002c0ff1ff2401425c830501ca00143a7875923821e5400884e701f20ef424786f72019001607f8ff9200a12e4182800507810046182900501fe3fe407c900d09720394276869301f638c440f860700e1001607e8fcb01f601a480284b9060a03944048805243e030400284b500220dec7dd841b0a4e2d42060c0ff1ff203ec7189005019e0b24161900d1fee03042438ddb006e0ef41528b0f103e181c0a640c181f638c4802849f01823ffa03cd00900f2092c5df900287b320241c6c9690b6d0d960c09006852706d47dd424ba00a12e406583651012201c4b48d9b24aa092c7fc80ff020a040c7658fcb1c62124c6828f1503020dec803854302b1092e18290051a86351416382c905863ff48068ff7071a3b2c249890b1fba08941498fff00c216dc718810107b2092c7e542939af60c842c981b105263eea1ecc0cf018e0f1c2328039086243ec30b86b4871b3fdc80280fb1c62402c2eb8fdd05422f321b2c305200a039427384931d9603fc1e08ff880f3401480484b9060a01e476580fb01fe03f47fc83c11c62018c7e590050972039440284b503020dec7dd8b59200d0d1618283c1200901e6802900909720c14072808900f23d8c03281f106c901e6802900909720c1407280cf019a031c1a28fcb02020e347188ff9007a01e43ac8795078330fc80543939c6200f480284b9060a124c6924389851a0a541488fdd12a63fda1a2d00903ce022480284b9060a03941a283658fce201419784e6868b0c140318e3111ae119c19ed00702f22b0c78a4305a00a0c14803845b20150ca61758f14860b10e480280cf1a863514182900b08be11447188fff020603ec08083c7144237247fc8ecb1f9610c42a1853720121a842e981e71ec6019419e82c705920b0c7fe900d1fee18741b28328867b401425c808901ca13ac197c48f092612148014329858e45a47fe4305887240140a79001087607247ff42eb836206d4174c22d1f750b864ad8ff6857305647b142a386f605d429f88b31e29093e0ac8f148497341478a42479f9638c41bd817508323c52111c223072507861aa8241226506764948129135104c60c1827e80ff1b2c48d80b9035a1c2c32f83f316c622542fe823704920f6c1fc807f255201d46838b270b921a0423a86a11302111422d86730d3637244078bdb169e25ac0988ac080ff1c440f0807f17ca03340ce82ba83c31b2c3618475015a11cc5df8d810e761a0426684450d4a189415186b0834b078427140b98172167c1c4865f034a23d205cc097017106961f98389060a06945a3811310ad06962cf86db0cbe084c05f81a519e20c0c17d88f907621ff412386c30d961ac43f991330992189412741a581560fcc12584130b3e1b6c1c4865f0532069407082e110260ae20d2c6db033a29841d181a4834f0f0424a825d034e0282173c5190c7d02660a9809881a710e419485d1086600d40ad80e8813310e404c83290ba210cc01a815b05d502667cd883d15522aec7ec8f3502ea39ba000c0990002034a169c02111d909b6197826d089a111470e426d9fae117c70d424f9532126205bc67508fd023610a80e28063228c1274009804600d401880370e160024206826d05a61a4c04685b500ce0b9c00186771aae45ac4bf88530fea023c2e480131ade176c8aa828d067a0ba43dd80b711e21abc8f5925f097e0bd219ec70d0d4d0b9e0118035006e103a046c6930e1a4b4c13591d90ede29f42de860708f2000c2e48ee901ba0b9c046847323c61ac439d80690b8a05fc35742d38e2200dc169833d23b21dbc1d9433d8046103416986390b6a0cf4358870b006e0d14001867710a616f43258c3c868b1ac42da86cb0d8611cc5df8a3f0e750cf63858035006e1af458788ab08f216f48a8833d260a1202169c4250afe10941368023081a00d401b82d31aae00941a283d90e750b4e011840d084a16d435882d300ce1c2c01b85c9084e000c33b8853074e130400985bd0bb6138c92f821f0c9645540f0828d0841109e35885b50d961b0c5df862f074211d2212c26d0046103401a803723b2000c207cbbf068a279a136c023081a00dc13689810d961b0c23a840f0afe1ac43138b96881f1dbc53e85c905ce1a5c358426d8e16274c011840d006e103c21285b50d961b0c3d4826d1aae00942de8bbf0e7618ac3078303253609cc53444258e1a1dbc4218a7c881f008c23a840d8e16341c03f80cf22d202ca201c5e50de218546e380e105ce10bc7a3438f99ee3724272422f871e08ba197c32f1c450fc63958afe87db1cac50e43eb8cae237a1f0c10307710e8634b860d14810e560ee81d902262af21c3c54302b501f62ce84f10e4613f403e428780360a1a1bec50716350dd67258e510b2638321b5c87108d90d9e68d86a486c708e4466435f905a10ba115c497219a08aa1aec36706390d4e21d835c84f709ec52983530ab205e46fa435394a619046f1434f8aca159c506433f9e3a39040b18f7086771b84322817d02ce37ea19cc9c502a6) (ReplayFast.packedGroup 6 0x4c0a340159f763ff400a8fff00be14640a3833106263f7402386211fed00567dd8ffd007a02248048063000a069c46290030fd6487c92a8c4f244e027c7fb82c705aa0a347fc900d02920c22006c6d30d9201cc1058181200e029480481e702ea3c541bd811101de018c6a18d4500ae091c10181fd1f762aa41c3800d114a14642c185f719ca216a006c3152002149c0458ffd01ba015c04881b1000e08c401c83bd029e106c90f9227058e3fe414d8284800f40047fb88ff189e005490f814f083500160658005000e3b2c07d8246800f001c80480051f9640142e984b9060a039400684e710161e1c10880291e2a00147e580cb05d500368028497001a3ffa014d005000e40240028fcb0ba612e418280e5008a06e40218fff001a071c050400da00a033c24784931a2e400a002c0072012001406780cb019a1efc0828ecb1ff2023c78a800d0f0600a4146829100823fdc7dd81ed04620a0c0db810d033100a6006875f0196033406787bf1d960404718803d200a0394499871b01463ffc07c9002801b023c78a80cb019a033c3df8ecb020238c40039009000a0c1490f816302fa3d8c803811b19f601542939001001a29bc014408f800e402410d8fbb03da001406580cd019e1efc7658089020238c401e81051ff24014003900909720c142b482c705863ff439f8ff680ab046c2a18cfa805300a48014043892e071c1904007800e1fa2020c0050da61b2436a80cd1a860a341488054800f01040808fcb000e400429d854d200e05b47b14007800e3ffc07d8ecb0092401424b85270b9a1fac92a808e8083149c0038fff200a38c4008900100860efc11f40118a7615340b84007a00a001c25b90011b9215340088041020604041dc4055832e3fda008d005000e12dc800854d1b92401c008804182e238c2003c007200e14fc7b18d21000a38c405281631e2a045402f8519042a050a003c0070aba0044718818102e205f47e584371e2900462ae80050d921b5406380550022155c1e387f122d1004600286c90daa046c2a685f8800f033c06680c71ffa004476580071f9604043e88ff9058e0104025c1eb03de3eec4a48f62808338c401e8089060a03940c740078416001c1f08e30802303ec07e8e311f96001e05b8364800b004480380071c62001476580fd03023f2a002c0071c6200448038005200a032c0208fff02e205f46c98f15200215340ac40418182031c0678005019a012c7e587d1000e38c40089007200a032c6a18d4502e205f478a81590222153c2a68549079a112c020900081830014802848f0299012e0038e3100220d92003c0cb01f604047658fcb000e06c40dc81b505d23c52003c0fb1d9640140038fff092e004480381011f9617640818ff9060a039419087650f2a01c42774007800e40040818ff9000a0c1480280cf1a8635141e384650fb610bc2a3900b0c3a1a840d5400781f63b2c0089007000a40140258fff000e123c2498aab2005001e80284b702023f2c07d8ecb0022401c18280cb118e2024403921f24aa341478a808f000e106c293852d0571023e07d8ecb020203fc7e5404b82023f2c07d8ecb060a401407284970092231c4048807243e1f9492a8a7307ca012c0508f630a063c540d88da680234014072801120020304765808f020604047fc8fcb02323ffc24b804920161a841a9880724aa03fa08ccd21011f030476590050022400425b8005019e03340638e3102323f2c3e88ff902f6023a020cff91fba0104963890a82f7123c00280c11d9640140a6c4932006125c5558ffe8233082c05240ff81ca032c68283290141030600280fb01fa029205bc53f11a102967e582a31c610046002853b0fd2001680280cf0196033480484b9000a174c7e581010f7e04147188ecb1ff20044047c305200a039480585b70d422ef2008c005001a400406580cd019e401480485d31f961efc1978eca801b032c06680cf200a40242e98fcb0f7e3b2c00690030022032c06680cf200a174c7e587bf1d9604147fc83890196033406790050ba63f2c3df8ecb020238c4182881700f30e343af400da00a174c7e581051ff2032c06680cf0f7e3b2c0808e3109720c141e18493001a1c6c3af875b243e1f7c53785a508f900360668388800b402403c9001000a3b2c0068fcb020200a41c9900280530404718803d200a12e41828d25200a033c008c48f092e345c7ff400d811201a48028305001a05ec0088e31020601c47fc400d801a401425c8305002238c40818ff9058e0b0c7fe8ff7068a2024403921f1b36495401490030786124c537825d0a5e3eec7b183690b4500a680280e5019a00a44858fdd044a254c587828d06d20a4c0524029891e125c37b83c91ffd0046039820b0196091a006c069200a12e418280e5201a00447fc810502063f2c718802920060f0c24984e7001a202440380c11b3602da014d00d00223fe40818e31020a3f2c0348305200a032c04780ff1062202440280c121a619ec014837b02ea149c12740ff80223fe40828fcb020638c480284b9060a0394067866f04563ffc060880909ce03e62478d1681830c14065921f098a186c2938f6302ea093a047cfcb201a0224802830502f61a548054011811201a480284b9060a039406582c901f220143f384b503e23eec7b1811902ad001603c900100d2)))) (q (q (ReplayFast.packedGroup 6 0x287a029c9c500971cac4e8404989e6083c0de4047912a10044548136801b1cd420583791042044c0064045a2661c2436286f3089222542c54043964e064432b888d01b20f4c1b540418e56271201fccf711d6139403088888073039c00240298bc619c4014402f88c61392016c867134100a61398311045d005600a8004803b407485286132119005e80f860f211d005653f837280232c5c824400f84722642006c1450286017439a4007870a0c22002d005001a08240089001000e3f2c0028015042e07dc7b181fb201214bc0fa8fbb011607e47fe81df21fe260c25b8069001a3514718814f01e6058c78a81e5133a0ebc247811d1ff21a7c163900d244e1a3c90f800e802b004480084b700d200340038fcb039607040e88f151f760054718814f02c605f401f8f63200e007400b8fff077e0b7c804803f0052149c11f402988da14f200ec1ed05be402200bce3101e6022c6a18d45002e0e8c47c8ffd1ff20b1c3cc401780b6001442884a51fba323415782a71ff22b247fb401584120032008c00d041200340038fcb002a3c540e5800521ba00340038fcb002a3c540f2899d0cc238c400880051a8635140b880170942440200bc99d00ae072c0f28a2304de145c41592a9119100560038fcb002a38c2008c00d000e3f2c6a18d4500223c5400ac16302fa3d8c80381f70a860572008c1e5133a128c2529100801b001c7e58d431a8a005c7ff80151ec6003406880df03f20074718817102c63c5402f851900220f1c2318a210c9e43ec21885370bca066c35a82e680233b2c0038fcb001a07d47dd81fb2012400400e814f002a3d8c29780112006005c7ff8e3102e2058c78a851901be084c1768d80803b005c7ff80050409004624984bc801b00547b18011002e3ffc76580071f960074803817102ce38c478a8747201610e4232800d07523ff2006d0010a5a226c006806501da02240f7802920121fec80683ef0b9e487c2624029a00203b404485cb005209e4801849314d900a680683ef0d2a05fa00ec011000e3f2c00a8f631a86001400b8fff1a4238c40b18f1507523ff40f780651d9603b46a28217036206fc2558fbb021e007480484b911fe3fdc16b829d050d00760768089000a372480084b711fe3fdc16b86e702aa403480182d525b6307a00ac0071f9620f40038fcb03ee005c7ff800502ae106400f8f15002a150c803817d182a38c200acecb000e3f2c0fb801102ae00b400680ed200201a40038fcb03ee106478a804512923eec0db8157021200d400f803307523ff40f588ff1fee0b5c29580148023001400b8fff040a38c4008845f2015004600881b11d96001400b8fff040a38c401e8ff9003a3f7403d92c7185d007600881b11d96001400b8fff040a38c401e8ff901da018400e9003012e0f242db875124aa110c04f8ff7051a00a200ec0071f9600bc7b181f71d96001400b8fff040a38c4249801c805f00440d88ecb000a005c7ff82051c6200f47fc80ed02c63c5402f900b1136117c617875124aa01ec60f8443013e3f748018ff7051a0f24014c2250e9a4b5a008cff900e2402c00280171ffe08147188ff91d9603b40038fcb0022117c2db89250eae1d643dc87950b86402425c84e9013a0be2008c4391ff2005c7ff8ecb0112001c7e580051c6200f400885c308c60c5410b81df03f215a41638ffc802338c40038fcb200e05c4237817d005e3c5480480111211007601e8c2f0ea2495407683990141005e00280170872114c0418e30802f3b2c24b83db000e3f2c00b801d00720ea401440399c6200e41468079126500e60038fcb07523ff40068e3100c6125c0768089000a00e40d883210eb61d943ca84e90d260c24160804b0fcd00e60038fcb001a38c424b80ed000a0f642748693119500a67fe8093012a025c5db8fbb1fee12a41ad88c2803b005c7188ff91d960e3424b875f1012205c48585b9051a0a447ee82e12019005e7658497009200e400e801f00a601447ee8f15201617cc01480411ff2242c11e875f002e2992020c4970092010402190010fca119c1f48505200d010e0038fcb0ebe0c840d881b702463eea020c4970092001c7e58415077e1c0c1f383ef0fc21fec8e090090b9a14bc2938cfb1ec5003625d84b9201a1fec8044007800a001c718800d1ec605844258f148073001486c400da01600340038e31008200e48024041800e0cf4718403981ee2d4429381fd16b2348417990011ffe402418a843f0b9a174c90f8809187e20c42738ff90d2a12448068279200500360038e31000a003478a8179200e23746908fff1f763c5497390090052119c802900102b606cc29385cd0fde1e1c1084029800a020a006c0071c6200143fb4007841601cc0ba818106f63c548038111070e0034039820b0302401c05281751e2a0dec08880ef200200a47dd8039000e010428185191ffe33941df80430282015c76581b506b2125c802404386fe19f2020c14502ee25ea003c2030362037480481e7022203bc0ad80731ffa3eec18a80631a86351429385390a8a001c64386fa807301cc1058246805301cc105894906f500560448283161e0a34806809f05aa4b6a006c00d1d9601cc1058181200e029480481e702ea3c541bd811101de091c966894915520e1c06e8fbb0a4e400418a81b5002a10e4672805f0a32) (q (ReplayFast.packedGroup 6 0x1ee384810100d600642938aa906aa00ec1698b57100601e4092834b134a26244e3806306561f0c3d3807b0eda27241b183db04fe11c4077884a80f71c241aa89a5024a00ec1a5810100d600642938aa905a62d5c401807900c60cac3e187a7138e1f3c1ea8737139101e609285270e6e067c2b987cf0866207403c89bd13120c3c4e440798a4e054c0698adb1d65006601d8709125a0404490801906aa049448f892b09ee169419240198e1200ec1aa891f12420c34080806b125601e40968127125a054c377887f10fa149c1a588b7064601f441183c50e9632ac1a482d104420064442825f0c0e177c3088609125e02640514079925624840a985271dde2b4479e85a5125901ae01d870902020d540358921123e24b44948b87126d01ae0808709069e0d5401d80a5028a0d2c0358079137e27146e28d4d0dda083c40c89b906163c043c68377074e26140484079843214c4506406b8a4e26944d78153041e3bbc41e8f00807b0404293815b107a01e442f403b820200ec1a7859d007a030428f403d820200ec2b587cf0eda00f4425928f019a033c02ec71d04fd00f6080803b0ad61f3c3b68567145a017401e87090202149c1c1859d00be135c36e803b0ad61f3c0cf856706aa0d2c4d7806b09ee287a035ca2b0bbe049486b827f0f7a196c321832680bb040401d8567138900f6080803b0ace149c19c403b870600ec01e859d033e03b4481827e807b1c241aa88b5007a295202ccfad15523cfa01ec70902021cdc02b8383069613cc3768dc5027e0c3440880fd139202c440d803d0a6a3dac3078fac807b0404384803d06961bb4186812f0a4e0ce44e18c9b1395015e37586ef139100f60848428807704241c187090202149c1aa834b0076269c01e8ad3154a2d44554809f06de13c44ea8d4d13f100f613f870906aa042401e803b00ba338406b80570a02016202ec9fd134e09444c782391ebd01664d3814714b627e202bc1090e1200ec39b89ff01ae00f46708355134e014c08085270046015c4fc812f1dde034c55e841108e21f3a01dc03d02120404293827f01163384035803b00af140409d807a807701ac13f80d70202149c084808b007a00ec02b828b08123e4202bc7090202149c045873706aa44a436280ef00b2017455e805701ed016613d8209040a3acc7c8849500b23e7a035c27f01ae1c2408085270212022c39b803b06aa031c035863f04f603bc102406b807a1c2408085270212022c670803b0e6e03e40298355070623dc280825100f63d7c09291290d921b1402487cf04ca006c03582348093149c069804901d704e451b40c784fe035c08085270212022c01d80c71b8234a2063c7370e120d540a380c704f5035e38481010a4e04240458737007a0d541c1803b11ee00cc00f80350ae208ec7c8827708e2031e07790d88117056c06b808a8163149c1a58ad3154a2d44554809f06de13c44dc8d4d137d022e00f81d4807b042c080403b8e120d5408481010a4e1b641d383b1107a084c10a803b0116054c0a88339007a02c410481d10d36134c13f40b183a609fa01ec9bd111e019414681b10db202fc34d80b1018e00f46ee8ed901e20b1c8c184d91dc1031e05f80c71e3e40cc0df8b2513ba3ef47fd8225035e409a01ec03d05820b141638dc7202100f607587b3230600f426c8e7681170a340d88ce11f0a3dd4163808b1ebe02fc70180b1179e3aca058c2b3039d022e1638ce1036221147598209039607040e782a71c063d14131833e8077149c41e81b104a2042c7af8f851eea190c16388451d6608240e881cb038232340588e031e8a14947c8803b01e2022c0f482770872063c25985a90b823eaa085c52702a6012e025833880d745f4285806a82132cdc319827e820709447778f1102a6018a080ccaf143a1cac50a40ff958a343a03cc15b00f2007c5cc40fd8e02368c172836c81f710cc2e88d1e81f30b9408540f79f8611c4208863f116217fa077c0cd019e0c1c38e40ed8e1e158c34d40d382a6105c2b580d31f2e2aa479840e78c861cac03040e58e56301a06cc271132903561728dbd07650346144842e8013002440940c79eea058c72140c192ea1c8a05bcc9f101d023e2f2808e814b0674095812f123d01264d889b30c6a105c04c89a4807f012413f402f8cae35a4017803e809302dc0cf807f014a0f3c1aa889b012a0924122824d2266241c01a874d0d8a2bb4446812507b61cac50389a31422012449b40a58e5626dc39589d1016e1cac0528f41145102960cf8a10808b029402240b78e56149c32b803f041a1f3c4e88a45082e004c4db852710da162c10c86730dba24da052c3170e66060c35990e68147067c3e740a1823e0d7204fc11b02b501ce35d81ad0e1a1c44387881500620aac12181ff256a09540398596812f0c0c3c44095849a0352049c0c705f9024609481ba81130024374403f8cae02446b4808907ea00fa048cbb307e6100a03fc39100fe0b2a047c6f111421802044c40311d501fe1fc886f008501f641488b680f70e0c00d807c80f320f455283b680e70aa403f812080e30e7c6a74063934a262411c89c680c31a8c51e405f95522b4c0d0405580a601541a88a3280ab01541a6805280ab26bc1a58053146a44cc384801306fe1f14364855d0b12285419b8a0d024a32a4408881b0a66) (ReplayFast.packedGroup 6 0xc0c17d801d0d9e02ac104829b0b7a010c1d8863919b2016a021c209020616cc2718043038a2a4426a816109ad010e27186af043a01643858481101e164c64f80751ea6122c39d84b30d02122433586b1077a01a42e9804d059e06544ed40258e1e1c3438588bf102a076200ec01d03221c3c3858383017e0edc1048042803b007431c8cb9007e0bec18182ab05324afc02d80ad0b7a16d40128013017a3d4c10f873b08720ef441f86b0807f0164385838307760ecc043897f015202ac2869281016d00761c1801d007e11e40018bbf00e601443e78049087a279a024c0730706000c387870d0e16012415d900f13ba076a039c70f07060ec415581d903ba0ccc039405188e61cec034828d0b920b1c8f18051193e2ab434084b3099a1a64058869d0d610146387870b00a202ac678900f04fa076a01fc70f0e1a1c2c1468383074e010c1d29165040e069405582a10b920314412808124be36d4357857f0d261f6405884bf0ced007611b81830172092400e803f00060e9c1d29165034a17242bf8080807f12143bf846c803b1c2c340801d013a02241a5805907060e2c1d383a5227206942e48081007e36d47a987f88213016c31c41038e162ab44a380028203414c82785931f7d03f626880f081f708e419540f99c1e164c72f402d805a20ba01dc02d007503de016841c81e300b41af40ef805a22f2076c02d126103ae016829e81d300b456640e5805a2bc206dc02d0485034e0168406819300b41b040c7805a451205ac02d1a29026e01690f0813300b436b40978c76253c097894280a3014404b83f7120a0982028c05120d1025e0288209019241a2028c3f70b761f2c27d809700a2082486c87d30951025e1fb858908e1003e0078a0e80ff25e43e7407b805a13fa02cc0591451008e0118bc480b31cac50f4045941a04bc4d7402d970a1c4c0228b850db21b7c1ab86db0dbe0c0c12886d90059011636c86df05c500b60168d26803b02644d74017802e0072021c38302d500fe16e813c805f00bc32b8019071e00fc06f83ea807f00bc32b87cc805f195c022802f06aa0f3c1bf889b012a078401a857900fd00be0c18657044e2c9c01780db0b0e1b14899834b012e01141c8819f0032157401f80c701a6175403d402f808a0e44017804307b6067c11b80190aba031c069805b121d01163e780450cae0164436801300b600642c2802f016a1eaa022c059002600640228657164e21b402d809b0b0a00bc05a86db11d214541cd409b8c720e9404440598306195c009822701ca006459386db14f6162c1d280590bca139442788130a81016632b8183002603941b38b2714f60bfc1d880190dfe0e942c5886d0db625c41cd869104d2133400188e901d2101431984a3028a01644a4852b0602344c04d40e9879640d4870404780b21f3a022c047008900be017873681cb008c8aa883b07e61ffa00bc0170c1a182c80a407f833e01fc2d040d381a626ba042c0851c89035e0728bfa807f270401f89c481a700fc4d540c7941a00fc504405980ae0c6c136845f088a2f846f440018002261c4c4891d00b2264a036c06d0ee103060369226816301b417a40a380da460a04ec73913b50266550864681230dfc33f83ce80fb0dfc1d98735120236fa03dc9ad1416284c2988d4d15d100e61bf835507fe00e203cc07920621a8483240798d2a1a5c8164071870603741cf81a300e2075c0ec8a7718f20dc203bc717094a2cbc0ee811305cd01b6453872b113101ae1ce89831a9d016e029834d052e015202bc06d0659012697082be801b006c006403d8c86083c345403b95a6027c36b40198e12040400c856706aa26bc384810100d600642b587cf0eda015c0cf856700760d2c029830d125a287c5168a2b025232fc27b85df10c1006600c870906aa00f409281010696014c0248219197e287c3de881b0a6628d2024c153135a26bc10788b70996061a01ec04907020064035803b0202149c02d8ad3113e00f202dc06b00920e0400c803b0e1204041aa805b02a601f47778ce1025223844d680770f9e37c403c81b71d6614a40744079838626ba03bc1010e120d54035801900b6054c024838119c2238403e803b033e0cd41fe852905ee09fa02dc01900d61c24080852706aa26940948eef02a201dc3b6805b1e02083c19c405b8e122724080806b00320d544d2812900b6271c4e18049051a0d2c10583a7076214247918f1f13720b1c07e83971e2e1f5c97a927d0f6e36a41ee82f080ef1c24080806b00320d544d2812900b6271c0248381198623844de8eef02a2270c146834b0f9e0f7c79681c904f637b410583a7076201dc284833b1e3e0b1c0b982ee80b7149c03c4049803201ac01d87090202149c1aa804900f6016c4d28129020601e639b819f13921f3c07d8eda80b71c240808527007601ac00c804900f60d540a980791dde04a403e83b1075a3dd40488eb304ea43bc02d8b0c8123338404e8295134e3d7c35b825080fb3bbc0948f51041e26ba03dcad302b620f442f8521113e339a03cc98700b308644cb4049803201ac01d87090202149c1aa812515520b4c5ab880300f201ec0a98f5f00b21f3c39b804880b30b4c40185271552054c7af8b5700f21db402c80eb136501662938aa902a60b4c3b6826b1ed62d5c09280590c1e18347cb87811f5d))) (q (ReplayFast.packedGroup 6 0x104033c10b0e4a014c07e80f701e222bc21980e100b2010c02487c70049014e23a866b00e61a02014c22900560e9c44d8215003216242ce83830ac61bfc006810b00b216fc01480530ea6015401286d10c563cbc562806f06da1f1c0214055817211d2029c2290052042c02c85bf003216242ce83830ac6003439280430452006401586ff001a16742c4810b037e148c1e886d10daa1f1c07f86148087010c025805300aa01a40848e1080ab41e42c98fc480a7020403980f88097012c04080731cc9012e73c806920fd00a6114810b00560ec400c8589005231bc355827e808703143cf8087021900a602c80290083213413f403f810e025483b4029845200ac1d380190b1200fc044810b001a16741c185630b7e004413f8229021602c42ce8383174a0484014403f845200342ce8383007e148c36686e304fd00fe2ce81cb046609fa015c229001a16741c180190b12004c085913319aa1b1c015807b01f6010412c8253157200fa020c229001a167400c858901f63354009810b01be10d401fc05b020500ae114859d001a44cc363852302760e0c120802b04260ed41dd81ff055e0762015c3830056096400dc131003500ae114859d001a44cc363852300321624009810b0e8e01642df805b0452042c2c481030e4a06fc0808110802300447328e79014e39b2008c011010e025483a4011a0fe0274845400d845216741c1800d10f6425c00c85890216158c23a80b90e4a28844bf8002801b09fc1148011001a1c342ce83830032146448b8ba50bba21340498c8d03ba1aac342868701190046114802b04521c342ce838304fe177401f400d8452004400c85190b3a0e0c2c480130762003201fc229003216244418acf00221bfc3868511002621340748042805700bc13f4015802a3922008c229021600642c48cd50ba216741c1805f0026016c2b180d50022005603a905b0102415a008c075023d00360ee80771071001e11486ef02a60c34002805b003215740978aa30ef61f240c38a63068d00161148005000e0dfc3e283ff01aa25640068041119e004400a877704521f141a0804a802b3d940b78e32802308a400c837f076a1f142e3806700b1003613f8229002600642c4837f005e44cc0c186c911c6006c114801306fe060c1e783ff113600fc002805501aa1f144bf897d04b61f7402c81230e5624445224005824a233c00982291932014c3039365000a046c00882290236014c2c48691045244cc364897f02620032008c607000e005434980111572118c2339041207a021482140158c0e001c34784d1002100164ac822900a6181c9b280150e1200140038467005601b4825860d209101b600280790c1a3f3c83183a90d5601b48174079a0d63f441d486ab00f207ca015c20b0056183423d402b841600aa00ac0530c0e4d9400a406d8d3a07ca029c05900a601b409140538452014c06e80e10b8a033403e8d590f8a19e47bd815307da0ce203ec229000e411c16d815e80db1f141144041812208a2003c00700822744003c2290f8a0e2c1bf83b507660414003811500b219e41ff80d502461e7201cc0d7163216ac59440078452004c00c838b06fe0ed401c8983000e1624036828f079e04c4898406d84520ac4576403984520e2c1bf83b300721f1408982ff0cf20ffc06a805903e6048c3ce8164807308a41c5837f076a084c1ff889b0f8a004c00c867901aa0ecc08280e3096601f409384cf08c6108c23383cf226602f463586c906122bb434989450396016401c806780a6048c45c403984521f14009837f0cf20e2c4ec83ff01aa00e4166865506ea02fc03380f300da1e5405641278452001c1c5837f076a000c1d981050026049c18486330f821b241e7809108da2544576412784520e2c00182b104520e2c1bf83b3076a336457682ad039a21ea003c22907160dfc1d983b5020a004c0178006824b3354114412382420ad450a41218b4a16bc51a411f9c9238d46fe834100a504762f78c6d0c2e0a74352411b8e1208a208cc6d50bea1cf4882411582aa044e06e913e822306fc05f8058821f042c87f80d08203040404383748207043c08140b181ae16bc4344075816201d40518e4c816302c4729410f821e391c04a904c821f029c0438e48821b3f2485185932135042e6598228821339c42c98e7882074144726809d20ad03ee1c18562816f04bc05b408d8426023205fc0bf20bd03b600980a4818b3a0c1a18e14817f41842c98fc0817319cc0518680801725d41fa83fb017232cc37888a1001610bc4f68132801710bc392831f1142038448a800b016902e63788d411e8e17943a982230e1a25d404c40b781f633041b140b1812a418a056c43909d102ae21c841a815310e420f40a788761f3a051c4450f9d027622087ce812b111c3e7408788a61f3a040c45f0f9d01d622687ce80e711443e74071887e1f3a034c4590f9d01461098070809b0dfc0f040498d9e03b2014c99313ae28744e080291431010e18e85ef013100fe01a80950a9500961be8098803b00743868383004a0afc104801d0e1a0e0c01282b725a60afc0548773051a172401f85b500ce0b1402181a5076e497c04087a50145010e1d3850d0006120464f8aad23c6120c25980a2804b1c3400e80a707060af43858043117e009401080370762436405e81088087) (q (ReplayFast.packedGroup 6 0x242ae89c50b320162001c229000a09fc017818300b6000c00080a5028a09440738f0a8007006c002805b045244cc379800301b200040018281001235341c1800913b6001c3958af2800708a40008a7b04520e0c1c880030116002c114818319aa00bc00480050002016c00680d71326282450b83e3016d0036114800500b6060c0178009000200340318879137d0036002825100b60024000800702a6003c7ae400b801200040058bab1606001c5d3400b87e2002c3958ba880170024000800713f1000e11480030c65002645a800584520d54002400384520004385870d0e1e01640268009072216fc005814500061abc56f84d5012e064c24640038452002c0d686c322661c3c386804d0002051400c80090d9611a410485fd096200346568003074a45ac8d4868b009d000e3888003076e008c245400d874e43fc059400b84521c3c386804d0e220004005820912ca436c1ca400b84521c3c00483910e221b0c899805f00b216fc386804d000211d426b800b09c6058426a8fc3001a000c2d8880e801b1c44387870d1b02122c06f84c904ce036a005c229072216fc35781f100ca0e9c1d8847900061724163847323c61cec261852f0182487c05580a9077a182c40984cd0d610026114870f0e1a0134388870b001a002c0048054801700040a2800a801b2f8c0418df1004d002e00080ed09a90026114870d0e1e0134361913300121c442b18052801308a420a80590e221c3c00c81c91b921cec35784730b26203c0018adf102a0e941d3801d00621542000c1310452005c00c80150dfe004428a8511001a1624009810b00022d4404f815b02ba2a94019801f006a1acc06e80cb01be002453e852b011e02ec04c8629005a1a340f186590c9900061148017002200642c4801503921bfc28a85190a220034009810b00160e9c1d890ff13060eb4087889b00121d4c01480b5013218a434687670316199c000400b8452005c00880190b1200540e486ff0a32144400680130216011c18d805714420f1c6e48081001609440108e2d007a3882010c25101c2011c268804902161c9402c831b00ae020413f92bb0d56026402085ed023a018442c8a4a801708a4017800a802f04c4114810b0032162400885d1002a072428c801700aa00841d583b110ea062c0178acf02b6011a010c01701ba037c02e4017802e08a400c858900220054085815d0ba2072428c8021001a01ac1148019021605742c480110ba2072428c800d008e43fc02e40178452005400c810b02ba162400885d103921bfc28a85190a220034009889b002e199c02a80250052011c000898301c900a6359809b04ad00961148015003200442c481c9021617440ae85190041005e1148015003200442c481c90216174428c815d002e00861d88046802f373413f40158452006400885890026016c0e48229002200642c4810b19aa01d42e88014802308a400c85890216004467f915f01062f8c6c78021019a033c00b852309be017200bc229003216240088be30e2a1ab413f4011845200642c4801300221bfc02d807e802308a400c8589001a004c89980110e320ddc1d6802b021600fc01b80df0e4a133c02c91b7008500461149133021600642c4800d00a6009438a850f00b200e41d890ff130620f46f786ad016a00ec0148017002100ee392842f008600d41004039804a08a42cd8059021600642c480530072012c01b8b5105be00ec02183d7090d012e08585bf045200e408580190b12014c075809f0a2e016402b80f50082012c7418087210d01062d385af142900e611480190a2e166c02c800d0b12042c06780df02ba00dc39284cf008603d40d4801f015e0c6c06182d900950096114800d00321624009810b0056009401b872501a2133c02c80df0082010c1168522804b08a40128019226600ac0858589001a014c00983a7076243fc4c1810f005237bc0088039002e0324355871d0ea618ac36880d280732b1408c80b4802f1a3431480170072035c0a98fa71ee63da41d08fa8804b08a400c800d004a43fc06f802b0b12042c0208523029600dc39284cf00860162020c2290032003487f80df0216162402c85130e7a16fc02187250052015a012c229003200ac0858589001a014c43d8013004a00fc6f7804100b2148c27d84fd090e0804021404196ae251402c8487008500ae0858aa915a6148a012c22900321624085800d0026034401480530cba1e8c12880e71fe638ac0348fe8801b08a400c85890026042c1c1859d001a017c01586ff0ac6009406f821300a200fe02980f1006f00a401b8041210100de037806900e239a2014c029010201cc0518e5c805300fc73380a71cdd009611480190b1216741c185630216017c0068029006e041c0128041014e021c7374041a11a027473d4025845200dc01480190b1216741c185630216017c0c2822900321624009800d00561bfc2ce83830ac600a4424806700f6042c392805f006e041c02980871cea0c6c24881350276144c03b802501de16fc02c80430312028408b8afe806f08a40148849003216242ce83830056158c37f810b00be0034009806d00de020405180411cb900960858037063200942194077818e1992037ce611f1e05a47e9406d845200642c4800d0b3a0e0c01585630052212437f801300d201c40398e690083) (ReplayFast.packedGroup 1 0x2400080030e56274454e80588007000c000c00114a9000e11480010006001402280190696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44494 : (runProg 6 (evenMask 217) (s44494,get4 s44494 0) p44494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s44494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7590,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R Z5800 u112 112),Z1755,Z1755⟩,⟨(R Z2610 u116 116),(R Z6759 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4076,(R (R Z7810 u104 104) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1054,(R Z5292 u112 112),Z1054,Z1054⟩,⟨Z1895,Z6016,Z1895,Z1895⟩,⟨Z2849,Z6880,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4648 u109 109) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),(R Z5459 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z6284,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7078,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5053 u117 117) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5685 u109 109),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u12 Z2262 12),Z6544,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3443,Z7258,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3722,(R Z7628 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R (R Z5831 u109 109) u127 127),Z1791,Z1791⟩,⟨Z2658,Z6790,Z2658,Z2658⟩⟩,⟨⟨Z269,(R (R Z4177 u20 20) u84 84),(R Z7845 u104 104),Z269⟩,⟨Z1108,Z5352,Z1108,Z1108⟩,⟨Z1959,Z6080,Z1959,Z1959⟩,⟨Z2897,Z6898,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1302,Z1302⟩,⟨Z2186,Z6352,Z2186,Z2186⟩,⟨(R u64 Z3221 64),Z7133,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z626,(R (R Z5071 u20 20) u84 84),Z626,Z626⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5706 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6620,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3505,Z7280,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,Z7735,(R u1 Z38 1)⟩,⟨Z895,(R (R Z5184 u20 20) u84 84),Z895,Z895⟩,⟨Z1822,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1822,Z1822⟩,⟨Z2680,Z6825,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),Z4376,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5394 u109 109),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6152 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6942,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4935,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1349,Z5539,Z1349,Z1349⟩,⟨Z2223,Z6408,Z2223,Z2223⟩,⟨Z3325,(R Z7170 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z680,(R (R (R Z5093 u20 20) u84 84) u91 91),Z680,Z680⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6692,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3566,(R Z7357 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7760 u104 104),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z5227 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,(R Z5872 u127 127),Z1838,Z1838⟩,⟨(R u126 Z2818 126),(R Z6858 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4552 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5417 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2047,Z6220,Z2047,Z2047⟩,⟨Z3018,(R Z7027 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z547 12),(R Z5020 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5583 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2244,Z6468,Z2244,Z2244⟩,⟨Z3376,Z7212,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R (R Z5770 u112 112) u117 117),Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6732,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7508,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,Z7594,(R u1 Z10 1)⟩,⟨Z754,(R (R Z5148 u20 20) u84 84),Z754,Z754⟩,⟨Z1759,(R (R Z5813 u117 117) u127 127),Z1759,Z1759⟩,⟨Z2617,Z6763,Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4124 u20 20) u84 84),(R Z7823 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5297 u112 112) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6030,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6886,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R Z4664 u112 112),Z387,Z387⟩,⟨(R Z1231 u84 84),(R (R Z5473 u91 91) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6300,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7084,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z5058 u20 20) u84 84) u91 91),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5690 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2282,Z6568,Z2282,Z2282⟩,⟨Z3449,(R Z7263 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7658 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,(R (R Z5837 u109 109) u127 127),Z1803,Z1803⟩,⟨(R Z2662 u116 116),Z6800,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z290,(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7851 u116 116),Z290⟩,⟨Z1113,(R Z5362 u127 127),Z1113,Z1113⟩,⟨(R Z1972 u104 104),Z6100,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6905,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4911 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5502 u91 91) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2194,Z6364,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7146,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5078 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u96 Z1640 96),(R Z5718 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2406,Z6644,Z2406,Z2406⟩,⟨Z3521,(R Z7286 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7739 u116 116),(R u1 Z42 1)⟩,⟨Z908,(R (R (R Z5188 u20 20) u84 84) u117 117),Z908,Z908⟩,⟨Z1826,(R Z5856 u127 127),Z1826,Z1826⟩,⟨(R Z2691 u20 20),Z6841,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4393 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5399 u112 112) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6172,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6958,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R Z4955 u91 91),Z491,Z491⟩,⟨Z1365,(R (R Z5559 u109 109) u112 112),Z1365,Z1365⟩,⟨Z2228,Z6420,Z2228,Z2228⟩,⟨Z3333,Z7190,Z3333,Z3333⟩⟩,⟨⟨Z687,(R (R (R Z5097 u20 20) u84 84) u91 91),Z687,Z687⟩,⟨(R u65 Z1692 65),(R Z5746 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6712 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3574,(R (R Z7390 u104 104) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7766 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z5253,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨Z2827,(R Z6864 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),(R Z4595 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5423 u91 91) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,Z6236,Z2053,Z2053⟩,⟨(R u57 Z3031 57),Z7043,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5032 u109 109) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1487,(R Z5656 u112 112),Z1487,Z1487⟩,⟨Z2250,Z6484,Z2250,Z2250⟩,⟨Z3384,(R Z7222 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5129 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,(R Z5778 u127 127),Z1738,Z1738⟩,⟨(R u121 Z2542 121),Z6741,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7541 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z7601,(R u1 Z14 1)⟩,⟨(R Z782 u32 32),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1763,(R (R Z5818 u109 109) u112 112),Z1763,Z1763⟩,⟨Z2629,(R Z6774 u104 104),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4142 u20 20) u84 84),Z7827,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5307 u117 117),Z1079,Z1079⟩,⟨Z1925,Z6044,Z1925,Z1925⟩,⟨(R (R Z2877 u117 117) u127 127),Z6890,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4706 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5483 u91 91) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6316,Z2164,Z2164⟩,⟨(R u126 Z3199 126),Z7091,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z606,(R (R Z5063 u20 20) u84 84),Z606,Z606⟩,⟨Z1568,(R Z5697 u127 127),Z1568,Z1568⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6584 u104 104),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3472,Z7268,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7696,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5841 u112 112),Z1814,Z1814⟩,⟨Z2667,Z6808,Z2667,Z2667⟩⟩,⟨⟨Z296,(R Z4313 u91 91),Z296,Z296⟩,⟨Z1119,(R Z5372 u127 127),Z1119,Z1119⟩,⟨(R Z1976 u104 104),Z6116,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6912 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,(R (R Z4916 u20 20) u84 84),Z459,Z459⟩,⟨Z1322,(R (R Z5508 u91 91) u127 127),Z1322,Z1322⟩,⟨Z2210,Z6380,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7154,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z652,(R (R Z5082 u20 20) u84 84),Z652,Z652⟩,⟨(R u96 Z1649 96),(R Z5732 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2415,Z6660,Z2415,Z2415⟩,⟨Z3545,(R Z7290 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R Z7743 u104 104),(R u65 Z63 65)⟩,⟨(R Z912 u84 84),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1830,(R Z5864 u117 117),Z1830,Z1830⟩,⟨(R (R Z2743 u54 54) u61 61),Z6845,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4472,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5404 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6188,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6988,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4971 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u12 Z1404 12),(R (R Z5565 u109 109) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2236,Z6436,Z2236,Z2236⟩,⟨Z3352,Z7198,Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5752 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2462 64),Z6717,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3594,Z7452,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R Z7798 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5270 u112 112),Z1023,Z1023⟩,⟨(R (R Z1870 u104 104) u116 116),Z5984,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2836,(R Z6869 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4624 u109 109) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5428 u91 91),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7050,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5038 u112 112) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1497,(R Z5665 u112 112),Z1497,Z1497⟩,⟨Z2254,Z6508,Z2254,Z2254⟩,⟨Z3390,Z7234,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5133 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R (R Z5789 u109 109) u112 112),Z1743,Z1743⟩,⟨Z2563,(R Z6746 u116 116),Z2563,Z2563⟩,⟨Z3649,Z7554,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7616 u116 116),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z5161 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨Z1779,(R (R (R Z5822 u109 109) u112 112) u127 127),Z1779,Z1779⟩,⟨Z2652,Z6783,Z2652,Z2652⟩⟩,⟨⟨Z247,(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z7834 u104 104),Z247⟩,⟨Z1103,(R Z5313 u91 91),Z1103,Z1103⟩,⟨(R (R Z1945 u46 46) u54 54),Z6060,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),Z6894,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4730 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5489 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z6332 u104 104),Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z7104,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,(R (R Z5067 u20 20) u84 84),Z620,Z620⟩,⟨(R Z1577 u32 32),(R Z5702 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6600,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,Z7275,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7728 u116 116),(R u65 Z34 65)⟩,⟨Z882,(R (R Z5180 u20 20) u84 84),Z882,Z882⟩,⟨Z1818,(R Z5845 u112 112),Z1818,Z1818⟩,⟨Z2672,Z6814,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4342 u91 91) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,(R Z5383 u112 112),Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z6136,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6927 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,Z4921,Z483,Z483⟩,⟨Z1339,Z5529,Z1339,Z1339⟩,⟨Z2219,Z6390,Z2219,Z2219⟩,⟨Z3321,Z7159,Z3321,Z3321⟩⟩,⟨⟨Z663,(R (R (R Z5088 u20 20) u84 84) u91 91),Z663,Z663⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5736 u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2425,(R Z6676 u104 104),Z2425,Z2425⟩,⟨Z3550,Z7303,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,Z7751,(R u65 Z67 65)⟩,⟨(R Z916 u84 84),(R (R Z5214 u91 91) u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1834,(R Z5868 u127 127),Z1834,Z1834⟩,⟨(R u126 Z2812 126),Z6853,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4486 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5413 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,Z6204,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7005,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z5001 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1447,(R Z5577 u117 117),Z1447,Z1447⟩,⟨Z2240,Z6452,Z2240,Z2240⟩,⟨Z3359,Z7203,Z3359,Z3359⟩⟩,⟨⟨Z702,(R (R (R Z5107 u20 20) u84 84) u109 109),Z702,Z702⟩,⟨Z1706,(R (R Z5761 u109 109) u112 112),Z1706,Z1706⟩,⟨Z2472,Z6725,Z2472,Z2472⟩,⟨Z3610,(R Z7472 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,(R Z7803 u104 104),(R Z164 u20 20)⟩,⟨Z1046,(R (R Z5285 u109 109) u112 112),Z1046,Z1046⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨Z2840,(R Z6875 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4633 u109 109) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5452 u91 91),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2112 121),Z6268,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3089 64),Z7064,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5046 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1533 126),(R Z5673 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u12 Z2258 12),Z6524,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3430,Z7253,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5138 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,(R Z5796 u112 112),Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),Z6754,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7578,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7591,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z5145 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R (R Z5801 u112 112) u127 127),Z1756,Z1756⟩,⟨Z2611,Z6760,Z2611,Z2611⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4121 u20 20) u84 84),Z7812,(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,(R (R Z5294 u112 112) u117 117),Z1070,Z1070⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨Z2850,(R Z6881 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z366 71),(R Z4654 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1223 96),(R (R Z5463 u91 91) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2136,(R Z6288 u116 116),Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),Z7079,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z565 12),(R Z5055 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5686 u109 109) u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2270,Z6548,Z2270,Z2270⟩,⟨Z3445,Z7259,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3724,(R Z7630 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R (R Z5832 u109 109) u117 117),Z1792,Z1792⟩,⟨Z2659,(R Z6791 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z270,(R (R Z4179 u20 20) u84 84),(R (R Z7846 u104 104) u116 116),Z270⟩,⟨Z1109,(R Z5356 u112 112),Z1109,Z1109⟩,⟨Z1968,(R Z6084 u104 104),Z1968,Z1968⟩,⟨Z2908,(R Z6899 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z436,(R (R Z4907 u20 20) u84 84),Z436,Z436⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5498 u91 91) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,⟨Z3231,Z7141,Z3231,Z3231⟩⟩,⟨⟨Z628,(R (R (R Z5072 u20 20) u84 84) u127 127),Z628,Z628⟩,⟨(R u96 Z1635 96),(R Z5707 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨Z3506,(R Z7283 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R Z7736 u104 104),(R u1 Z39 1)⟩,⟨Z897,(R (R Z5185 u20 20) u84 84),Z897,Z897⟩,⟨Z1823,(R Z5850 u112 112),Z1823,Z1823⟩,⟨Z2683,Z6835,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z316 7),Z4380,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6156,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6954 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4938,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R Z5541 u127 127),Z1358,Z1358⟩,⟨Z2224,Z6410,Z2224,Z2224⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨Z682,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z5742 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6700,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3568,Z7367,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R (R Z7761 u104 104) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z5231 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,Z5956,Z1846,Z1846⟩,⟨(R Z2821 u117 117),Z6859,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4570,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5419 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,Z6224,Z2048,Z2048⟩,⟨(R u57 Z3022 57),Z7031,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5022 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1475,(R Z5585 u127 127),Z1475,Z1475⟩,⟨Z2245,Z6472,Z2245,Z2245⟩,⟨Z3378,Z7217,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5771 u112 112),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R Z7595 u116 116),(R u1 Z11 1)⟩,⟨Z758,(R (R (R Z5149 u20 20) u84 84) u109 109),Z758,Z758⟩,⟨Z1760,(R Z5815 u127 127),Z1760,Z1760⟩,⟨Z2619,Z6764,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4126 u20 20) u84 84),(R Z7824 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5303 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6032,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6887,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4666 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5474 u91 91) u112 112),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6304,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7085,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z602,(R (R Z5059 u20 20) u84 84),Z602,Z602⟩,⟨Z1553,(R Z5691 u112 112),Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u112 112),Z6572,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3454,Z7265,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7666,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5838 u112 112),Z1805,Z1805⟩,⟨(R Z2663 u116 116),(R Z6801 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z293,Z4197,(R Z7852 u116 116),Z293⟩,⟨Z1114,(R Z5366 u112 112),Z1114,Z1114⟩,⟨(R Z1973 u104 104),Z6104,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6906,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5503 u91 91) u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7147 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5079 u20 20) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u96 Z1643 96),(R Z5724 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2407,(R Z6648 u116 116),Z2407,Z2407⟩,⟨Z3522,Z7287,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7740,(R u1 Z44 1)⟩,⟨Z909,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z909,Z909⟩,⟨Z1827,(R (R Z5859 u117 117) u127 127),Z1827,Z1827⟩,⟨Z2735,Z6842,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4396 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5400 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6176,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6961,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4961 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1394,(R Z5561 u109 109),Z1394,Z1394⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨Z3339,Z7192,Z3339,Z3339⟩⟩,⟨⟨Z689,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z689,Z689⟩,⟨(R u65 Z1694 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6713,Z2459,Z2459⟩,⟨Z3579,Z7413,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7768 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5257 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5972,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2828,Z6865,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),Z4602,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R (R Z5424 u91 91) u112 112),Z1177,Z1177⟩,⟨Z2054,Z6240,Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z7044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5033 u109 109),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1490,Z5661,Z1490,Z1490⟩,⟨(R u12 Z2251 12),(R Z6488 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3385,Z7223,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R (R Z5785 u117 117) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2547 121),(R Z6743 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7543,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7602,(R u1 Z15 1)⟩,⟨(R u96 Z787 96),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1764,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1764,Z1764⟩,⟨Z2632,Z6775,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4150 u20 20) u84 84),(R Z7828 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5309 u117 117) u127 127),Z1082,Z1082⟩,⟨Z1928,Z6048,Z1928,Z1928⟩,⟨Z2878,Z6891,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4707 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,Z6320,Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z7092,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,(R (R Z5064 u20 20) u84 84),Z609,Z609⟩,⟨Z1569,(R Z5698 u117 117),Z1569,Z1569⟩,⟨Z2310,Z6588,Z2310,Z2310⟩,⟨Z3488,(R Z7270 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7701,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,(R (R Z5842 u112 112) u127 127),Z1815,Z1815⟩,⟨Z2668,Z6809,Z2668,Z2668⟩⟩,⟨⟨Z297,(R Z4316 u91 91),Z297,Z297⟩,⟨Z1121,(R Z5375 u112 112),Z1121,Z1121⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6913,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z472,(R (R (R Z4917 u20 20) u84 84) u117 117),Z472,Z472⟩,⟨Z1328,Z5521,Z1328,Z1328⟩,⟨Z2212,(R Z6382 u104 104),Z2212,Z2212⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨Z653,(R (R Z5083 u20 20) u84 84),Z653,Z653⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5733 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2417,Z6664,Z2417,Z2417⟩,⟨Z3546,(R Z7292 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,Z7745,(R u65 Z64 65)⟩,⟨(R Z913 u84 84),Z5198,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,(R (R Z5865 u117 117) u127 127),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6846 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4478,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5407 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6993,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4972 u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1410 12),(R Z5569 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2237,Z6440,Z2237,Z2237⟩,⟨Z3353,Z7199,Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R Z5103 u20 20) u84 84),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z5754 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z6719,Z2463,Z2463⟩,⟨Z3596,(R Z7463 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7799,Z141⟩,⟨Z1032,(R Z5276 u127 127),Z1032,Z1032⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨Z2837,Z6870,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z341 7),(R Z4630 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R Z5430 u91 91) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z6256,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z7051 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5039 u112 112),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1498,Z5670,Z1498,Z1498⟩,⟨(R u12 Z2255 12),Z6512,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3425,(R Z7243 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5135 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z5791 u109 109),Z1744,Z1744⟩,⟨Z2576,Z6748,Z2576,Z2576⟩,⟨Z3651,(R (R Z7559 u104 104) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7624 u104 104),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5163 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5827 u109 109) u127 127),Z1787,Z1787⟩,⟨Z2655,Z6786,Z2655,Z2655⟩⟩,⟨⟨Z259,(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R Z7835 u104 104) u116 116),Z259⟩,⟨Z1105,(R (R Z5320 u91 91) u112 112),Z1105,Z1105⟩,⟨(R (R Z1949 u46 46) u54 54),Z6068,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z6895,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4732 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z6340,Z2180,Z2180⟩,⟨(R (R u126 Z3210 126) u128 128),Z7107,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z621,(R (R Z5068 u20 20) u84 84),Z621,Z621⟩,⟨(R Z1578 u32 32),(R Z5703 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2391 126),Z6604,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z7276 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7729,Z35⟩,⟨(R Z885 u20 20),(R (R Z5181 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,(R (R Z5846 u112 112) u127 127),Z1819,Z1819⟩,⟨Z2674,Z6815,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),(R Z4350 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1126,(R Z5389 u127 127),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6140,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6928,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,Z4926,Z484,Z484⟩,⟨Z1340,(R Z5534 u109 109),Z1340,Z1340⟩,⟨Z2220,Z6392,Z2220,Z2220⟩,⟨Z3322,(R (R Z7165 u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5737 u112 112) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2426,(R Z6680 u104 104),Z2426,Z2426⟩,⟨Z3551,Z7322,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7752 u116 116),(R u65 Z68 65)⟩,⟨Z917,(R (R Z5215 u91 91) u112 112),Z917,Z917⟩,⟨Z1835,(R Z5869 u117 117),Z1835,Z1835⟩,⟨(R u126 Z2813 126),(R Z6854 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4500 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z6208,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7012,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5006,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1461,Z5578,Z1461,Z1461⟩,⟨Z2241,Z6456,Z2241,Z2241⟩,⟨Z3372,Z7204,Z3372,Z3372⟩⟩,⟨⟨Z703,(R (R (R Z5108 u20 20) u84 84) u112 112),Z703,Z703⟩,⟨Z1712,(R Z5765 u109 109),Z1712,Z1712⟩,⟨(R Z2476 u46 46),(R Z6726 u104 104),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3611,(R (R Z7481 u104 104) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3886,(R Z7806 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1047,(R Z5287 u109 109),Z1047,Z1047⟩,⟨Z1888,Z6004,Z1888,Z1888⟩,⟨Z2843,(R (R Z6876 u104 104) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),(R Z4640 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1210 96),(R (R Z5453 u91 91) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2117 121),Z6272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3091,Z7072,Z3091,Z3091⟩⟩,⟨⟨(R u12 Z560 12),(R Z5047 u117 117),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u126 Z1535 126),Z5678,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2259,(R Z6528 u116 116),Z2259,Z2259⟩,⟨Z3433,Z7254,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R Z5797 u112 112),Z1752,Z1752⟩,⟨Z2605,Z6755,Z2605,Z2605⟩,⟨Z3666,Z7584,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7592 u104 104),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5146 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z5806 u127 127),Z1757,Z1757⟩,⟨(R Z2612 u116 116),Z6761,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),(R Z7813 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R Z5295 u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1919 u109 109),(R Z6024 u116 116),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2857,Z6884,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),(R Z4655 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,(R (R Z5466 u91 91) u112 112),Z1224,Z1224⟩,⟨Z2151,Z6292,Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R Z7080 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z566 12),(R Z5056 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u126 Z1544 126),(R Z5687 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2271,(R Z6552 u104 104),Z2271,Z2271⟩,⟨Z3446,Z7261,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,Z7631,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1797,Z1797⟩,⟨(R Z2660 u116 116),Z6794,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R Z7848 u104 104) u116 116),Z271⟩,⟨Z1110,(R Z5359 u117 117),Z1110,Z1110⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6900,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4909 u20 20) u84 84),Z440,Z440⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5499 u91 91) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2188,Z6360,Z2188,Z2188⟩,⟨(R Z3237 u61 61),Z7142,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z631,(R (R (R Z5073 u20 20) u84 84) u91 91),Z631,Z631⟩,⟨(R u96 Z1637 96),(R Z5710 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2402,Z6632,Z2402,Z2402⟩,⟨Z3517,(R Z7284 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,Z7737,(R u1 Z40 1)⟩,⟨Z899,(R (R (R Z5186 u20 20) u84 84) u127 127),Z899,Z899⟩,⟨Z1824,(R (R Z5851 u112 112) u127 127),Z1824,Z1824⟩,⟨(R Z2689 u20 20),Z6839,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4390 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5397 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6160,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6955,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4941,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1363,(R Z5551 u109 109),Z1363,Z1363⟩,⟨Z2225,Z6412,Z2225,Z2225⟩,⟨Z3328,Z7184,Z3328,Z3328⟩⟩,⟨⟨Z683,(R (R (R (R Z5095 u20 20) u84 84) u91 91) u112 112),Z683,Z683⟩,⟨(R u1 Z1678 1),Z5744,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6704 u116 116),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3569,(R Z7372 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7762 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5232,Z943,Z943⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨Z2825,Z6860,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4586 u127 127),Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5420 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2051,(R Z6228 u116 116),Z2051,Z2051⟩,⟨(R u57 Z3029 57),(R Z7032 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z5028 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1484,Z5654,Z1484,Z1484⟩,⟨(R u12 Z2246 12),(R Z6476 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3380,Z7218,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5127 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5772 u112 112),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6738,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7539,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z7596,(R u1 Z12 1)⟩,⟨(R u12 Z769 12),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1761,(R Z5816 u127 127),Z1761,Z1761⟩,⟨Z2620,Z6769,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7825 u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨(R (R Z1923 u109 109) u117 117),Z6036,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6888,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4670 u112 112) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z5480 u91 91) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6308,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7088,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z603,(R (R Z5061 u20 20) u84 84),Z603,Z603⟩,⟨Z1564,(R (R Z5692 u112 112) u127 127),Z1564,Z1564⟩,⟨(R Z2292 u76 76),Z6576,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3458,Z7266,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R Z7692 u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z5839 u112 112) u117 117),Z1808,Z1808⟩,⟨(R Z2664 u116 116),Z6803,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z294,Z4208,Z294,Z294⟩,⟨Z1115,(R Z5369 u117 117),Z1115,Z1115⟩,⟨(R Z1974 u104 104),Z6108,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6909,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z454 12),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1316,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1316,Z1316⟩,⟨Z2198,Z6372,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7148,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5080 u20 20) u84 84) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1644 96),(R (R Z5725 u109 109) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2411,Z6652,Z2411,Z2411⟩,⟨Z3524,(R Z7288 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7741,(R u1 Z45 1)⟩,⟨Z910,(R (R Z5190 u20 20) u84 84),Z910,Z910⟩,⟨Z1828,(R Z5861 u127 127),Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6843 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4402,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5401 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6976,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,Z4968,Z493,Z493⟩,⟨(R u12 Z1397 12),(R (R Z5562 u109 109) u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨Z3341,Z7196,Z3341,Z3341⟩⟩,⟨⟨Z691,(R (R (R Z5099 u20 20) u84 84) u91 91),Z691,Z691⟩,⟨(R u65 Z1695 65),Z5750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2460 64),Z6715,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3589,Z7449,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7785 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5260 u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5976,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2830,Z6866,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),Z4603,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5426 u91 91),Z1182,Z1182⟩,⟨Z2055,Z6244,Z2055,Z2055⟩,⟨(R u57 Z3033 57),(R Z7048 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5035 u109 109) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1495,(R Z5662 u127 127),Z1495,Z1495⟩,⟨(R u12 Z2252 12),Z6492,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,Z7224,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5131 u20 20) u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z5787 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z6744,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7545,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R Z7613 u104 104),(R u1 Z16 1)⟩,⟨(R u96 Z798 96),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1765,(R (R Z5820 u109 109) u112 112),Z1765,Z1765⟩,⟨Z2634,(R Z6777 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u20 20) u84 84),(R Z7830 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5311 u127 127),Z1088,Z1088⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨Z2884,Z6892,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),(R Z4726 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6324,Z2173,Z2173⟩,⟨(R u126 Z3207 126),Z7097,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,(R (R (R Z5065 u20 20) u84 84) u109 109),Z615,Z615⟩,⟨Z1571,Z5699,Z1571,Z1571⟩,⟨(R (R Z2316 u46 46) u61 61),Z6592,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z7271,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7708,(R u65 Z32 65)⟩,⟨Z859,(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),Z859,Z859⟩,⟨Z1816,(R (R Z5843 u112 112) u117 117),Z1816,Z1816⟩,⟨Z2669,Z6811,Z2669,Z2669⟩⟩,⟨⟨Z298,(R Z4328 u91 91),Z298,Z298⟩,⟨Z1123,(R Z5381 u127 127),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6124,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R (R Z4919 u20 20) u84 84),Z473,Z473⟩,⟨Z1336,Z5523,Z1336,Z1336⟩,⟨Z2213,(R Z6384 u104 104),Z2213,Z2213⟩,⟨Z3319,(R Z7156 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R Z5086 u20 20) u84 84),Z654,Z654⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5734 u112 112) u117 117),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2418,(R Z6668 u116 116),Z2418,Z2418⟩,⟨Z3547,Z7300,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3809,(R Z7746 u116 116),(R u65 Z65 65)⟩,⟨(R Z914 u84 84),(R Z5201 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1832,Z5866,Z1832,Z1832⟩,⟨(R Z2745 u61 61),Z6847,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4484 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5408 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),Z6196,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),Z6995,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4975 u117 117),Z519,Z519⟩,⟨(R u96 Z1433 96),(R Z5570 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2238,(R Z6444 u116 116),Z2238,Z2238⟩,⟨Z3355,(R Z7200 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z699,(R (R Z5104 u20 20) u84 84),Z699,Z699⟩,⟨(R u65 Z1703 65),Z5759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2464 64),Z6720,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3606,(R Z7466 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3875,Z7800,(R u12 Z156 12)⟩,⟨Z1038,(R Z5278 u112 112),Z1038,Z1038⟩,⟨Z1876,Z5992,Z1876,Z1876⟩,⟨Z2838,(R Z6872 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R Z4631 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u32 32),(R Z5443 u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z7061,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5040 u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1499,(R Z5671 u127 127),Z1499,Z1499⟩,⟨Z2256,(R Z6516 u104 104),Z2256,Z2256⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5136 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R (R Z5792 u109 109) u117 117),Z1746,Z1746⟩,⟨(R (R Z2581 u54 54) u58 58),Z6749,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3661,Z7561,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R (R Z7625 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R Z5828 u109 109) u117 117),Z1788,Z1788⟩,⟨Z2656,(R Z6788 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z267,(R (R Z4170 u20 20) u84 84),(R Z7840 u116 116),Z267⟩,⟨Z1106,(R (R Z5326 u91 91) u127 127),Z1106,Z1106⟩,⟨Z1955,Z6072,Z1955,Z1955⟩,⟨Z2888,(R Z6896 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4904 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R (R Z5491 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2183,(R Z6344 u116 116),Z2183,Z2183⟩,⟨(R u64 Z3219 64),Z7114,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z623,(R (R (R Z5069 u20 20) u84 84) u117 117),Z623,Z623⟩,⟨(R u96 Z1581 96),(R (R Z5704 u117 117) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2393 126),Z6608,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R Z7278 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,Z7733,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,(R (R Z5847 u112 112) u117 117),Z1820,Z1820⟩,⟨Z2677,(R Z6816 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4356 u91 91) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1127,(R (R Z5390 u109 109) u112 112),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6144,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6939,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4927,Z485,Z485⟩,⟨Z1346,Z5537,Z1346,Z1346⟩,⟨Z2221,Z6400,Z2221,Z2221⟩,⟨Z3323,Z7167,Z3323,Z3323⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨Z2427,(R (R Z6684 u104 104) u116 116),Z2427,Z2427⟩,⟨Z3563,Z7349,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,Z7753,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z5223,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,(R (R Z5870 u117 117) u127 127),Z1836,Z1836⟩,⟨(R u126 Z2815 126),Z6856,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4524 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5415,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,Z6212,Z2042,Z2042⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7015,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5008 u117 117),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5580 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,Z6460,Z2242,Z2242⟩,⟨Z3373,Z7205,Z3373,Z3373⟩⟩,⟨⟨Z704,(R (R Z5110 u20 20) u84 84),Z704,Z704⟩,⟨Z1723,(R (R Z5767 u109 109) u127 127),Z1723,Z1723⟩,⟨Z2507,Z6727,Z2507,Z2507⟩,⟨Z3613,Z7491,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4049 u20 20) u84 84),(R Z7808 u104 104),(R Z189 u76 76)⟩,⟨Z1049,(R (R Z5288 u109 109) u117 117),Z1049,Z1049⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨Z2846,Z6878,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4645 u109 109) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R (R Z5456 u91 91) u109 109),Z1212,Z1212⟩,⟨(R u121 Z2119 121),(R Z6276 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3095 u58 58),Z7075,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z561 12),Z5048,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1536 126),(R Z5679 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u12 Z2260 12),Z6532,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3439,(R Z7255 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5142 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R (R Z5798 u112 112) u117 117),Z1753,Z1753⟩,⟨(R Z2607 u116 116),Z6757,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3671,Z7588,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7593,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z5810 u127 127),Z1758,Z1758⟩,⟨Z2613,(R Z6762 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z194,(R (R Z4123 u20 20) u84 84),(R Z7815 u116 116),Z194⟩,⟨(R Z1073 u117 117),(R Z5296 u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),Z6028,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2858,Z6885,Z2858,Z2858⟩⟩,⟨⟨(R Z386 u104 104),(R Z4662 u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u96 Z1228 96),(R (R Z5472 u91 91) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6296,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z7083,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5057 u20 20) u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u126 Z1545 126),(R (R Z5689 u112 112) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2276,Z6560,Z2276,Z2276⟩,⟨Z3447,Z7262,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z7639,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R (R Z5836 u109 109) u127 127),Z1799,Z1799⟩,⟨(R Z2661 u116 116),Z6795,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7849 u116 116),Z287⟩,⟨Z1112,Z5360,Z1112,Z1112⟩,⟨(R Z1971 u104 104),(R Z6096 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6903,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4910 u20 20) u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1312 u58 58),(R Z5500 u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7143 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z646,(R (R Z5077 u20 20) u84 84),Z646,Z646⟩,⟨(R u96 Z1638 96),(R Z5716 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2404,(R Z6636 u104 104),Z2404,Z2404⟩,⟨Z3519,(R (R Z7285 u104 104) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7738,(R u1 Z41 1)⟩,⟨Z907,(R (R (R Z5187 u20 20) u84 84) u117 117),Z907,Z907⟩,⟨Z1825,(R (R Z5852 u112 112) u127 127),Z1825,Z1825⟩,⟨(R Z2690 u20 20),Z6840,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4392 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5398 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6168,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6956,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4951 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1364,(R Z5558 u127 127),Z1364,Z1364⟩,⟨Z2226,Z6416,Z2226,Z2226⟩,⟨Z3331,Z7185,Z3331,Z3331⟩⟩,⟨⟨Z685,(R (R (R Z5096 u20 20) u84 84) u91 91),Z685,Z685⟩,⟨(R u65 Z1689 65),Z5745,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6708,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3570,(R Z7375 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7764 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z5248,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1853,Z5964,Z1853,Z1853⟩,⟨Z2826,(R Z6861 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4594 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5422 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6232,Z2052,Z2052⟩,⟨(R u57 Z3030 57),Z7038,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5031 u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1485,(R Z5655 u109 109),Z1485,Z1485⟩,⟨(R u12 Z2249 12),Z6480,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,Z7221,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5128 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R (R Z5773 u112 112) u127 127),Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z6739,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7540,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7599,(R u1 Z13 1)⟩,⟨(R u12 Z771 12),(R (R Z5151 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,(R (R Z5817 u109 109) u112 112),Z1762,Z1762⟩,⟨Z2623,Z6771,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7826 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5306 u127 127),Z1077,Z1077⟩,⟨Z1924,Z6040,Z1924,Z1924⟩,⟨(R Z2876 u127 127),Z6889,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4672 u112 112) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2163,Z6312,Z2163,Z2163⟩,⟨(R u126 Z3198 126),(R Z7090 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z605,(R (R Z5062 u20 20) u84 84),Z605,Z605⟩,⟨Z1566,Z5696,Z1566,Z1566⟩,⟨(R (R Z2293 u76 76) u112 112),Z6580,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3469,(R Z7267 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R Z7695 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,(R Z5840 u112 112),Z1813,Z1813⟩,⟨Z2665,Z6805,Z2665,Z2665⟩⟩,⟨⟨Z295,(R Z4221 u109 109),Z295,Z295⟩,⟨Z1118,Z5370,Z1118,Z1118⟩,⟨Z1975,Z6112,Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4915 u20 20) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1317,(R (R Z5507 u91 91) u127 127),Z1317,Z1317⟩,⟨Z2207,Z6376,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7153 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5081 u20 20) u84 84) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1646 96),(R (R Z5731 u109 109) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2413,(R Z6656 u104 104),Z2413,Z2413⟩,⟨Z3527,Z7289,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7742,(R u65 Z62 65)⟩,⟨(R Z911 u84 84),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1829,(R Z5862 u127 127),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6844,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4408 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u112 112) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6184,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6978,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4969,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1398,(R Z5563 u109 109),Z1398,Z1398⟩,⟨Z2234,(R Z6432 u104 104),Z2234,Z2234⟩,⟨Z3351,(R Z7197 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z692,(R (R (R Z5100 u20 20) u84 84) u91 91),Z692,Z692⟩,⟨(R u65 Z1698 65),(R Z5751 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6716,Z2461,Z2461⟩,⟨Z3591,(R Z7451 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R Z7796 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),(R Z5267 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5980,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2832,(R Z6867 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),(R Z4618 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5427 u91 91) u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2056,Z6248,Z2056,Z2056⟩,⟨(R u57 Z3034 57),Z7049,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5036 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1496,Z5663,Z1496,Z1496⟩,⟨Z2253,Z6500,Z2253,Z2253⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5132 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z5788 u127 127),Z1741,Z1741⟩,⟨(R Z2556 u117 117),Z6745,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z7549,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7615,(R u1 Z17 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z5159 u20 20) u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1773,(R (R Z5821 u109 109) u112 112),Z1773,Z1773⟩,⟨Z2651,Z6780,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4162 u20 20) u84 84) u112 112),Z7831,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5312 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,Z6056,Z1937,Z1937⟩,⟨Z2885,Z6893,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),(R Z4728 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,Z6328,Z2175,Z2175⟩,⟨(R u126 Z3208 126),Z7103,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z618,(R (R (R Z5066 u20 20) u84 84) u112 112),Z618,Z618⟩,⟨(R Z1574 u32 32),(R Z5701 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6596 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7274,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7723 u104 104),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5178 u20 20) u84 84),Z864,Z864⟩,⟨Z1817,(R Z5844 u112 112),Z1817,Z1817⟩,⟨Z2671,(R Z6813 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4340 u91 91) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R Z5382 u109 109),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6128,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6925,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z476,(R (R (R Z4920 u20 20) u84 84) u127 127),Z476,Z476⟩,⟨Z1337,(R Z5524 u109 109),Z1337,Z1337⟩,⟨Z2217,Z6388,Z2217,Z2217⟩,⟨Z3320,(R Z7158 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z657,(R (R (R Z5087 u20 20) u84 84) u127 127),Z657,Z657⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5735 u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2423,Z6672,Z2423,Z2423⟩,⟨Z3548,(R Z7302 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z7749 u104 104),(R u65 Z66 65)⟩,⟨Z915,(R Z5207 u127 127),Z915,Z915⟩,⟨Z1833,(R Z5867 u127 127),Z1833,Z1833⟩,⟨(R u126 Z2809 126),Z6852,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4485 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5411 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,Z6200,Z2031,Z2031⟩,⟨(R u121 Z2964 121),(R Z6996 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5000,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5571 u112 112) u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2239,Z6448,Z2239,Z2239⟩,⟨Z3357,Z7201,Z3357,Z3357⟩⟩,⟨⟨Z701,(R (R Z5106 u20 20) u84 84),Z701,Z701⟩,⟨(R u65 Z1704 65),(R Z5760 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2471 64),Z6723,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3609,(R Z7469 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3881,(R Z7801 u116 116),(R u12 Z159 12)⟩,⟨Z1044,(R Z5284 u127 127),Z1044,Z1044⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨Z2839,(R Z6874 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R Z4632 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5447 u91 91) u112 112),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2095 57),Z6264,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7063 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5041 u112 112) u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5672 u109 109),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u12 Z2257 12),Z6520,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3428,Z7251,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,(R (R Z5795 u109 109) u127 127),Z1749,Z1749⟩,⟨(R (R Z2582 u54 54) u58 58),Z6752,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3663,Z7568,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7626 u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5829 u109 109),Z1790,Z1790⟩,⟨Z2657,Z6789,Z2657,Z2657⟩⟩,⟨⟨Z268,(R (R Z4171 u20 20) u84 84),(R (R Z7844 u104 104) u116 116),Z268⟩,⟨Z1107,Z5330,Z1107,Z1107⟩,⟨Z1957,Z6076,Z1957,Z1957⟩,⟨(R u64 Z2895 64),Z6897,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4905 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R Z5492 u91 91) u112 112),Z1288,Z1288⟩,⟨Z2185,Z6348,Z2185,Z2185⟩,⟨(R u64 Z3220 64),Z7124,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z625,(R (R Z5070 u20 20) u84 84),Z625,Z625⟩,⟨(R u96 Z1582 96),Z5705,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2394 126),(R Z6612 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z7279,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7734,(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1821,(R (R Z5848 u112 112) u117 117),Z1821,Z1821⟩,⟨Z2678,Z6818,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4366 u91 91) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R Z5392 u109 109),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z6148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z6941 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,(R Z4929 u109 109),Z486,Z486⟩,⟨Z1347,(R Z5538 u117 117),Z1347,Z1347⟩,⟨Z2222,Z6404,Z2222,Z2222⟩,⟨Z3324,(R Z7168 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z679,(R (R (R Z5092 u20 20) u84 84) u91 91),Z679,Z679⟩,⟨(R u1 Z1663 1),Z5740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z6688 u104 104),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3564,Z7354,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R Z7754 u104 104),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5224,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R (R Z5871 u117 117) u127 127),Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6857,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4528 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5416 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,(R Z6216 u104 104),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7018,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z545 u91 91),(R Z5011 u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5581 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2243,Z6464,Z2243,Z2243⟩,⟨Z3375,Z7211,Z3375,Z3375⟩⟩,⟨⟨Z705,(R (R (R Z5111 u20 20) u84 84) u117 117),Z705,Z705⟩,⟨Z1724,(R Z5768 u112 112),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7493,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4051 u20 20) u84 84),(R Z7809 u104 104),(R Z190 u84 84)⟩,⟨Z1051,(R (R Z5291 u109 109) u127 127),Z1051,Z1051⟩,⟨Z1894,(R Z6012 u104 104),Z1894,Z1894⟩,⟨Z2848,(R Z6879 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4646 u109 109) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1217 96),(R (R Z5457 u91 91) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2123 121),Z6280,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3107,(R Z7077 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z563 12),(R Z5050 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5680 u109 109) u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u12 Z2261 12),Z6536,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3441,Z7256,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5143 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z5799 u112 112),Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z6758,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3674,Z7589,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44494 ok44494)
