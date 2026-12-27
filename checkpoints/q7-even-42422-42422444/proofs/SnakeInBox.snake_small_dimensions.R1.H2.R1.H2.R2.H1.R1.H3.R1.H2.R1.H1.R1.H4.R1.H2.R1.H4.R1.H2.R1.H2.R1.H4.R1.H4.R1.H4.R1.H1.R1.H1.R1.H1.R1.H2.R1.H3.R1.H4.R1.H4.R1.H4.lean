import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s37532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 1035927976698888232) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311429) (lf 101166881923120) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726061) (lf 7674737332057157451802) (lf 15906726061) (lf 15906726061))) (node (node (lf 79174032212100) (lf 4832165895) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 918828888426643500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 7305703361494888349704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800679) (lf 891817192172601406) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 8053653511) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 918839882200711232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357895706) (lf 828759097855049740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178765)) (node (node (lf 2214846491) (lf 981879282806915096) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 981896877006602316) (lf 12953575583) (lf 12953575583)) (node (lf 1603336999258325028) (lf 7674737328758622568468) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424567))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 981896874993221672) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477224663142154308) (lf 7231790284410349322248) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13503584176538181550126) (lf 1071957877122252832) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 94562832187399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8486529189186280128556) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 5682263784414951669772) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 7674755369545411149892) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8634058116775067467840) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 7305586274501646270484) (lf 6510321741) (lf 6510321741)) (lf 3326231)) (node (node (lf 14966579355) (lf 105559559241752) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028256) (lf 1035947767908532314) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 6494001593950499291158) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1144039658134208552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 8191029983444245594120) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960177) (lf 7674737337554715590692) (lf 16040960177) (lf 16040960177))) (node (node (lf 385055) (lf 100064618414134) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 864791192066850870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 6124994649384040972300) (lf 53331750363153) (lf 53331750363153)) (lf 141304358887615)) (node (node (lf 10256632912558071889926) (lf 1035953265466703883) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1573049) (lf 1144019866925072448) (lf 1573049) (lf 1573049)) (node (lf 14967070879) (lf 7453205263087864905748) (lf 14967070879) (lf 14967070879)) (lf 3195173)) (node (node (lf 12886220958) (lf 112158239719448) (lf 12886220958) (lf 12886220958)) (node (lf 141300197695649) (lf 1144039658134208608) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805189808295) (lf 999900282413105174) (lf 135805189808295) (lf 135805189808295)) (lf 3490125))) (node (node (node (lf 1105927) (lf 4832034823) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 8043645201829859950636) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 7453205256490795139080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974931) (lf 7674737338654227218470) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1026926274868150283) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 981884780768084022) (lf 12282388643) (lf 12282388643)) (node (lf 1826967) (lf 7305631306099873546252) (lf 1826967) (lf 1826967)) (lf 3227907)) (node (node (lf 6107160603) (lf 94560953106456) (lf 6107160603) (lf 6107160603)) (node (lf 1581245) (lf 8053850184) (lf 1581245) (lf 1581245)) (node (lf 7181492323) (lf 7453250299084138692628) (lf 7181492323) (lf 7181492323)) (lf 3391789)) (node (node (lf 12013887651) (lf 139646433427480) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 666607519896076296) (lf 15235342531) (lf 15235342531)) (node (lf 129207851638955) (lf 7674566195271317061658) (lf 129207851638955) (lf 129207851638955)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 125355869642884) (lf 105557948629032) (lf 125355869642884) (lf 125355869642884)) (node (lf 56629748359235) (lf 5903588682303826657288) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676941) (lf 828753601639006240) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 112159246352424) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 918828890037256236) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 909828288926007304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2089207) (lf 891820490707484740) (lf 2089207) (lf 2089207))) (node (node (lf 11879587985) (lf 139647037456456) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503480342) (lf 1035933474257174592) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350171) (lf 909828289194442764) (lf 122610379350171) (lf 122610379350171)) (lf 3326221)) (node (node (lf 2080595991) (lf 94566053412888) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 1053954470105055308) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789605) (lf 7231817313704694988822) (lf 15369789605) (lf 15369789605)) (lf 3277119))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 112158239719464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 8191020976244990836744) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943823) (lf 828753601907441700) (lf 16040943823) (lf 16040943823))) (node (node (lf 112711552835717) (lf 981879282806915083) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 8634112148975479734316) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (lf 2105581)) (node (node (lf 12013756563) (lf 119856096542810) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1053947873035288640) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 6051225691885624573972) (lf 14832853197) (lf 14832853197)) (lf 3244315)) (node (node (lf 1318945) (lf 1144019866924613656) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 8634103167064992415834) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007335) (lf 7674593214670058078230) (lf 15504007335) (lf 15504007335)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 139646433427496) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 6272586614173472079880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248936113) (lf 828759099599880230) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187979) (lf 1026920777309929483) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 100062001168438) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502259728) (lf 7674521151578461880332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140203773386943)) (node (node (lf 12282159251) (lf 125353654681700) (lf 12282159251) (lf 12282159251)) (node (lf 12685041835) (lf 1035940071326974024) (lf 12685041835) (lf 12685041835)) (node (lf 1144036915530023070) (lf 7231862348601457147924) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227943)) (node (node (lf 1335331) (lf 125351037239320) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 128650914381920) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 7305793441184017317910) (lf 1925227) (lf 1925227)) (lf 3260753))) (node (node (node (lf 581639) (lf 119855827861528) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 8633941012189639344172) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082829) (lf 7305649318299359805448) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7453367404769078444074) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 105561169854475) (lf 2214731789) (lf 2214731789)) (node (lf 3422855189) (lf 1026920777310273590) (lf 3422855189) (lf 3422855189)) (node (lf 16577716423) (lf 828752500785184780) (lf 16577716423) (lf 16577716423)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 112155286634520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211759) (lf 125352379449416) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 7453277320681902964756) (lf 15369789603) (lf 15369789603)) (lf 3211569)) (node (node (lf 2751766563) (lf 94564442800168) (lf 2751766563) (lf 2751766563)) (node (lf 42336097181763) (lf 693631316683603980) (lf 42336097181763) (lf 42336097181763)) (node (lf 1062978719843958954) (lf 828753601236353050) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 105561169854504) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 5534689829625983565832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324327) (lf 828759099197227040) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 614411) (lf 126450682626059) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8634058105779951190060) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 7231979435594699227144) (lf 6376005711) (lf 6376005711)) (node (lf 2023607) (lf 936857586492899398) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 918839883542921280) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060556427418) (lf 7305766414088694906892) (lf 122060556427418) (lf 122060556427418)) (lf 3260687)) (node (node (lf 6375596055) (lf 918834384642424856) (lf 6375596055) (lf 6375596055)) (node (lf 17114325167) (lf 1026932873280389196) (lf 17114325167) (lf 17114325167)) (node (lf 1062975421309026468) (lf 6125039690877872898070) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375425))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 119854821228584) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 6051207670890045292552) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718415) (lf 828759099465662500) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401546) (lf 1026915279751708683) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583343) (lf 9371999926323713490988) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (lf 1941693)) (node (node (lf 204821) (lf 126452897726560) (lf 204821) (lf 204821)) (node (lf 9076626847213796245654) (lf 8634103152771341254720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 7305604288900155785236) (lf 69825498701915) (lf 69825498701915)) (lf 3391773)) (node (node (lf 6509830169) (lf 125351037042712) (lf 6509830169) (lf 6509830169)) (node (lf 141300197744825) (lf 1035947769116541018) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781959) (lf 828759098526138390) (lf 16577781959) (lf 16577781959)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 9060024331) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 8043600165833586163756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 8781343808202534502408) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906513073) (lf 891813892429758502) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695889) (lf 100064887242806) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 1144014369366540342) (lf 12953460881) (lf 12953460881)) (node (lf 6107586627) (lf 6272586616372495335436) (lf 6107586627) (lf 6107586627)) (lf 1153061708313116862)) (node (node (lf 13745439023113) (lf 126451891093511) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819259547) (lf 119853210615880) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457348688) (lf 828753600833699860) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457321)) (node (node (lf 2886000675) (lf 139646433230872) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 9371981942711529554020) (lf 5570601027) (lf 5570601027)) (node (lf 109412288176133265261609002) (lf 7674737329858134196246) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359067))) (node (node (node (lf 1630343) (lf 128651921014808) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 981879282807144492) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 7305658325498614562824) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 855785096081817648) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 9060483144) (lf 3288473609) (lf 3288473609)) (node (lf 20669825044) (lf 8634103147273783115830) (lf 20669825044) (lf 20669825044)) (node (lf 135254830006422) (lf 8191093036038052151308) (lf 135254830006422) (lf 135254830006422)) (lf 3547567)) (node (node (lf 2214764557) (lf 126450682626072) (lf 2214764557) (lf 2214764557)) (node (lf 69823216672815) (lf 1144040757645852744) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442819) (lf 936849887495585812) (lf 15772442819) (lf 15772442819)) (lf 3375413)) (node (node (lf 2751766533) (lf 94566053412904) (lf 2751766533) (lf 2751766533)) (node (lf 11953832472922519257092) (lf 891789700288266252) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742797) (lf 7453250302382673575962) (lf 7315742797) (lf 7315742797)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 126450682888232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 6124985639985762959368) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 891813892027105312) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1663115) (lf 9329115176) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1035922479141093420) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 8781541966586139164680) (lf 7449731147) (lf 7449731147)) (node (lf 3080313) (lf 7305793463174249873470) (lf 3080313) (lf 3080313))) (node (node (lf 1812127763) (lf 1053954470104891399) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 918839885153534016) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 6124994653782087483412) (lf 1810525) (lf 1810525)) (lf 3211543)) (node (node (lf 12819112095) (lf 100063611633688) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588483047582) (lf 1053954471044661324) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029808136231) (lf 7305631311597431685142) (lf 61029808136231) (lf 61029808136231)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508168) (lf 128649974775848) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206375243971) (lf 7231799291609604079624) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485231) (lf 891813892295540772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647185) (lf 94567060668460) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 8043645207327418089526) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 8191020978444014092300) (lf 53331750412365) (lf 53331750412365)) (lf 69826438225983)) (node (node (lf 30238247673875) (lf 8053850123) (lf 30238247673875) (lf 30238247673875)) (node (lf 12886417590) (lf 1035933475465379904) (lf 12886417590) (lf 12886417590)) (node (lf 12913288357932668928030) (lf 6125039689778361270292) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522845)) (node (node (lf 53330676293657) (lf 139646433034264) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171377) (lf 1144034160576233562) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 855785094336987158) (lf 127008828350631) (lf 127008828350631)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 2684551179) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 819749698234925100) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 828750301493461000) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248690353) (lf 1071957877524906022) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433735) (lf 918839882200645643) (lf 1433735) (lf 1433735)) (node (lf 417827) (lf 8486421108292781178934) (lf 417827) (lf 417827)) (node (lf 1613973) (lf 7674539165976971395084) (lf 1613973) (lf 1613973)) (lf 2105537)) (node (node (lf 1261021641035644936) (lf 128650914381831) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104466222563482) (lf 119854821228616) (lf 104466222563482) (lf 104466222563482)) (node (lf 1585320401323032608) (lf 7674593213570546450452) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244331)) (node (node (lf 15235063971) (lf 126451891093528) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1053968764695822438) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245347) (lf 6272613645666841002010) (lf 131407546245347) (lf 131407546245347)) (lf 3539291))) (node (node (node (lf 79790579942186610048679940) (lf 139647037456408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 1053936877918814252) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 828755799051681800) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 7305766433879904206896) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 125353654517832) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 9371981917422762115126) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (lf 3227913)) (node (node (lf 1279072873855795212) (lf 819749693805658136) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 96114251527134608588390430) (lf 981896875395989580) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 59930162520101) (lf 7453367392674450538516) (lf 59930162520101) (lf 59930162520101)) (lf 3506485)) (node (node (lf 88255274378863047984037892) (lf 918834384642424872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 101165808181280) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 909828290133966874) (lf 7315497005) (lf 7315497005)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1053942375476805672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 5460866824533992112136) (lf 15369543813) (lf 15369543813)) (node (lf 1941733) (lf 828752502127362080) (lf 1941733) (lf 1941733))) (node (node (lf 79174032212100) (lf 9060286504) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486540) (lf 8412634126500250615852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 855785093397463048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800631) (lf 909831590682116158) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 9060679752) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 981890277923422272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 7305703363693911605260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195149)) (node (node (lf 2214846487) (lf 94564442800152) (lf 2214846487) (lf 2214846487)) (node (lf 17114341567) (lf 9371927886321861476428) (lf 17114341567) (lf 17114341567)) (node (lf 13134568224772871192612) (lf 8781541973183208931348) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522871))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 112156629106728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477224663142137864) (lf 7305577260705321746440) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 110621361574202983892762670) (lf 7305766425083811184672) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 95117487743109) (lf 918828887084204039) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243183) (lf 8634103141776224976940) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 5903624713299868942348) (lf 14027448519) (lf 14027448519)) (node (lf 1007709) (lf 8191291225207982391364) (lf 1007709) (lf 1007709))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 981890279936835648) (lf 105015642742935) (lf 105015642742935)) (node (lf 794717) (lf 7453160227091591118868) (lf 794717) (lf 794717)) (lf 3408153)) (node (node (lf 12819095703) (lf 1026926274868150296) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047604256) (lf 1053962166686449754) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012120989734) (lf 828753600967917590) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 126451891093544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 8781325793804024987656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105583) (lf 8191291207615796346916) (lf 2105583) (lf 2105583))) (node (node (lf 647199) (lf 918834384642424843) (lf 647199) (lf 647199)) (node (lf 11215908654132681310224) (lf 9371810780636921724982) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 101553310987325458780586000) (lf 828744804203675660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141304358756543)) (node (node (lf 10256632915856673923078) (lf 1053967664244621323) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819341491) (lf 981896874993221704) (lf 12819341491) (lf 12819341491)) (node (lf 140202699612319) (lf 7674566191972782178324) (lf 140202699612319) (lf 140202699612319)) (lf 3227941)) (node (node (lf 105563922088080) (lf 1026940568519524376) (lf 105563922088080) (lf 105563922088080)) (node (lf 9445602264933595545776) (lf 1053968763756265568) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 1071957876451164182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833))) (node (node (node (lf 73735) (lf 9060286488) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 864785692898099244) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114897932) (lf 7674566185375712411656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 7305703380186586021930) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 1035933474257109003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 8412697182392592056374) (lf 12282388627) (lf 12282388627)) (node (lf 2023623) (lf 7453205258689818394636) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 10404368998033136959498) (lf 100059182333976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548461) (lf 139646433230920) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 828759098391920660) (lf 15504023779) (lf 15504023779)) (lf 3457325)) (node (node (lf 15235113123) (lf 819749693805658152) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 720650715424620552) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690250) (lf 828752501724708890) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 918839882200645672) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 828739306377019400) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 7305658338692754096160) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 119852807553035) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 9371864818334892130348) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 936849886690279432) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 909834889216999492) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071633) (lf 139646433034251) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 1053947873035092032) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733373595) (lf 936849886958714892) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 4228112411) (lf 1144008871808172056) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 112158239883340) (lf 12819292335) (lf 12819292335)) (node (lf 125909316706469) (lf 7305604289999667413014) (lf 125909316706469) (lf 125909316706469)) (lf 3309887))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1144026463994478632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8781316786604770230280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 7305658340891777351716) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 94564442800135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 1035922480349102124) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 2105565)) (node (node (lf 801725406134829203) (lf 125351037239303) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7010591510958326464662) (lf 105561170116672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810637) (lf 6125012668180596998164) (lf 1810637) (lf 1810637)) (lf 3277083)) (node (node (lf 4362346527) (lf 112155286896664) (lf 4362346527) (lf 4362346527)) (node (lf 106115691421857) (lf 1026940569861783642) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577847527) (lf 828755799991205910) (lf 16577847527) (lf 16577847527)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 7084369473998944649260) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 828747002958528520) (lf 1679437) (lf 1679437)) (node (lf 16040730801) (lf 7305703377987562766374) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187975) (lf 1026920779927552054) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1026920777310076982) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 8781325796003048243212) (lf 14027448525) (lf 14027448525)) (lf 1153061708850118878)) (node (node (lf 12282224791) (lf 1144039658738401380) (lf 12282224791) (lf 12282224791)) (node (lf 12685041819) (lf 1053954470104891464) (lf 12685041819) (lf 12685041819)) (node (lf 53332690051105) (lf 7674584206371291693076) (lf 53332690051105) (lf 53332690051105)) (lf 3260711)) (node (node (lf 2617548835) (lf 126450683084824) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1144042956669141088) (lf 1597507) (lf 1597507)) (node (lf 61030211084363) (lf 7674728322658879438870) (lf 61030211084363) (lf 61030211084363)) (lf 3293521))) (node (node (node (lf 1122439) (lf 9060483096) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 864785694508711980) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 6494001586253917896712) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 7453376411968333201450) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1144019867529101376) (lf 3288473613) (lf 3288473613)) (node (lf 20669939748) (lf 1053942375477149750) (lf 20669939748) (lf 20669939748)) (node (lf 14966907031) (lf 7010501415318493364236) (lf 14966907031) (lf 14966907031)) (lf 3350935)) (node (node (lf 2214813717) (lf 119852807553048) (lf 2214813717) (lf 2214813717)) (node (lf 69823350956087) (lf 1144039658134208584) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 8781442893991406600212) (lf 15772475619) (lf 15772475619)) (lf 3244337)) (node (node (lf 6778298403) (lf 1026915279751708712) (lf 6778298403) (lf 6778298403)) (node (lf 55530236715075) (lf 765688910721662988) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071985919098699946) (lf 7305658335394219212826) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3211631) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 1144019866924613672) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736546106405347334) (lf 5682263782215928414216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076833839) (lf 7305703374689027883040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155211) (lf 126453166161960) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 981879284820557868) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 8191210127429340741640) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 1071965575314260038) (lf 25233924214) (lf 25233924214))) (node (node (lf 1543675923) (lf 112159514951756) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8412634137495366893632) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 7305793435686459179020) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293455)) (node (node (lf 6375858207) (lf 100062001020952) (lf 6375858207) (lf 6375858207)) (node (lf 17114325151) (lf 9371972922318135263308) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 6493974572352735019030) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1144034160575987752) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 6124994647185017716744) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 7305703376888051138596) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891447050372) (lf 1035922479140667403) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 1144008871808794668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845519) (lf 7305577262904345001996) (lf 16040845519) (lf 16040845519)) (lf 1810621)) (node (node (lf 172037) (lf 126450683084811) (lf 172037) (lf 172037)) (node (lf 9076653869361651826838) (lf 1026926276210622528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 7453178241490100633620) (lf 69825498701903) (lf 69825498701903)) (lf 3440925)) (node (node (lf 4362346513) (lf 126450682888216) (lf 4362346513) (lf 4362346513)) (node (lf 106115691323553) (lf 9371981937213971415130) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577781927) (lf 7231916392896497319958) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 9060483083) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 819749696624312364) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 6051252706886319079432) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105553) (lf 909828290939273254) (lf 2105553) (lf 2105553))) (node (node (lf 1302667) (lf 105562176553024) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 8043699250522946633782) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1522266157645053970) (lf 828747003226963980) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 1148553160883421374)) (node (node (lf 18143619768329) (lf 126451891093515) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819194011) (lf 1026940568519524424) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457348640) (lf 7231871355800711905300) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522857)) (node (node (lf 11208532131) (lf 1053967664244621336) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1053967665184194660) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261412394) (lf 7674755344256643710998) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391835))) (node (node (node (lf 1122313) (lf 9060679704) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 94564443029548) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 7453232278088559411208) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 882806693846089776) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 125351037042695) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1026920778652483638) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8781388846397831544844) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 6241394709) (lf 128649974317080) (lf 6241394709) (lf 6241394709)) (node (lf 69823216672799) (lf 128650914381896) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772442787) (lf 999900282278887444) (lf 15772442787) (lf 15772442787)) (lf 3391797)) (node (node (lf 6778331173) (lf 1144008871808172072) (lf 6778331173) (lf 6778331173)) (node (lf 97926681079912863791333380) (lf 999876091345354764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742765) (lf 7305703371390492999706) (lf 7315742765) (lf 7315742765)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 128649974579240) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 6493920521460625080328) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538450182190) (lf 909828290536620064) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 139646432772107) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1053936877919010860) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8191291192222633558024) (lf 6375989319) (lf 6375989319)) (node (lf 1040507) (lf 7453376422963449479230) (lf 1040507) (lf 1040507))) (node (node (lf 3422740499) (lf 112158239719435) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 9371864829330008408128) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 6272568606372032331796) (lf 6510321755) (lf 6510321755)) (lf 3227927)) (node (node (lf 14966595743) (lf 105557948629016) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 9371999943915899535436) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 7674566193072293806102) (lf 65427854647335) (lf 65427854647335)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8053850152) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 7305586267904576503816) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773452463) (lf 909828290805055524) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253963) (lf 94566053412875) (lf 253963) (lf 253963)) (node (lf 35737416605713) (lf 864791190456238134) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 8781316788803793485836) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902529118)) (node (node (lf 30238650343447) (lf 9329115232) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417590) (lf 9371981922920320254016) (lf 12886417590) (lf 12886417590)) (node (lf 12913288357382577569822) (lf 6272613642368306118676) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178785)) (node (node (lf 87046201075363972919787536) (lf 981896874993221656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557105825) (lf 1035953265466703968) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 891813891356016662) (lf 135805726941383) (lf 135805726941383)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 9328459800) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 7010483398720960593928) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153052362329948336) (lf 7305766428382346068006) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1695879) (lf 981890277923356683) (lf 1695879) (lf 1695879)) (node (lf 417811) (lf 8633995060882726027318) (lf 417811) (lf 417811)) (node (lf 14765555860) (lf 8781343810401557757964) (lf 14765555860) (lf 14765555860)) (lf 3162371)) (node (node (lf 1261025489527685128) (lf 128650914381835) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104466222497946) (lf 1144034160575987784) (lf 104466222497946) (lf 104466222497946)) (node (lf 1859683) (lf 8781397857995132813332) (lf 1859683) (lf 1859683)) (lf 3309867)) (node (node (lf 11476983971) (lf 1144040757645852696) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9371999958209550696550) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962059) (lf 828750302701420570) (lf 131407411962059) (lf 131407411962059)) (lf 3162463))) (node (node (node (lf 79791760533807327459983364) (lf 94560953106443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 94566053642284) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 7305676339897124077576) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 7453376415266868084784) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 126450682888203) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1053942376416755766) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7674593209172499939340) (lf 50033349713947) (lf 50033349713947)) (lf 3260681)) (node (node (lf 1279072873453092876) (lf 864785690750451736) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11732696719070564040734) (lf 8412697194487219961932) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 59930162274341) (lf 7674728321559367811092) (lf 59930162274341) (lf 59930162274341)) (lf 3522869)) (node (node (lf 125905692565667) (lf 981884780365135912) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 101166076616740) (lf 15369543875) (lf 15369543875)) (node (lf 1941739) (lf 7305793443383040573466) (lf 1941739) (lf 1941739)) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 100063611633704) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026932878448541828) (lf 5534653800828964536328) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941709) (lf 7231862355198526914592) (lf 1941709) (lf 1941709))) (node (node (lf 9195012228) (lf 4832165899) (lf 9195012228) (lf 9195012228)) (node (lf 8707709974640019669132) (lf 8486421102795223040044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 882806691161735176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 936853188446388286) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 9329115208) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 105559559307328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825607806998102042) (lf 855785093665898508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244301)) (node (node (lf 4228128799) (lf 1026915279751708696) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117047) (lf 1026932871938179148) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603340847750348836) (lf 8781559987581718446100) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3162431))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1026932871938015272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 7453151213295266594824) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 7305793446681575456800) (lf 16040943847) (lf 16040943847))) (node (node (lf 112709673787525) (lf 918828887084204043) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 1026915281094344748) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 6051198665889813790732) (lf 14966989007) (lf 14966989007)) (node (lf 893021) (lf 8781560015069509140550) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 119854821228551) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 9371927879724791709760) (lf 135802505322663) (lf 135802505322663)) (node (lf 761933) (lf 8191029990041315360788) (lf 761933) (lf 761933)) (lf 3490073)) (node (node (lf 14966579351) (lf 1053947873035026456) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 119854821277786) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911075) (lf 7231871356900223533078) (lf 16040911075) (lf 16040911075)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 128650914381864) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478226456714) (lf 5903651732698609958920) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1958097) (lf 828755801064947750) (lf 1958097) (lf 1958097))) (node (node (lf 647215) (lf 981884780365135883) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 918834384642572342) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396576851988690042896) (lf 7231799293808627335180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140204310388959)) (node (node (lf 10256632915856606773254) (lf 125353386246244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341483) (lf 112156629106760) (lf 12819341483) (lf 12819341483)) (node (lf 17114587343) (lf 8781370836397368541204) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 105563922088080) (lf 119854821228568) (lf 105563922088080) (lf 105563922088080)) (node (lf 9445602264933595545760) (lf 126451891093600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 7231979443291280621590) (lf 1892581) (lf 1892581)) (lf 3211601))) (node (node (node (lf 188423) (lf 4832034827) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 8412580083304722071596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082885) (lf 8781370829800298774536) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 882806693443436586) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 1053947873035026443) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 981884782378696758) (lf 1466531) (lf 1466531)) (node (lf 1630359) (lf 7674566187574735667212) (lf 1630359) (lf 1630359)) (lf 3260675)) (node (node (lf 14698143899) (lf 105557411561496) (lf 14698143899) (lf 14698143899)) (node (lf 12953559213) (lf 1035953265466703944) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 7231916391796985692180) (lf 15772459235) (lf 15772459235)) (lf 3522861)) (node (node (lf 8338730055520019054755) (lf 94562832187432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1017924579749298371) (lf 101164197568520) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1071986469458690218) (lf 7453223280784909303834) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375457)))) (node (node (node (node (lf 548875) (lf 3506539) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 105559559241768) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027628456416746422278) (lf 7305541231908302716936) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906480301) (lf 7305676353091263610912) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 9060483112) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 981879283209945132) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 999900281473581064) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 936856486981271620) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 139647305891912) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 105561169920064) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 999900281742016524) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 6375596059) (lf 864791188308672536) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 1144026463994642508) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 7453178242589612261398) (lf 15906676933) (lf 15906676933)) (lf 3326271))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 119853210615848) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 5682272789415183171592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718439) (lf 828755800930730020) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 94564442800139) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 9371981911925203976236) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 828743704692031500) (lf 16040714443) (lf 16040714443)) (lf 2105533)) (node (node (lf 1220629) (lf 125353386082400) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1144019866924875840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 828747003763834900) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 6509830175) (lf 119852807815192) (lf 6509830175) (lf 6509830175)) (node (lf 106115691389105) (lf 9371972930014716657754) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 7231889371298733047830) (lf 16040911047) (lf 16040911047)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 819749695013699628) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 7231817306008113594376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941713) (lf 855785095410728998) (lf 1941713) (lf 1941713))) (node (node (lf 1302673) (lf 1035927978913873974) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 1035927976699035702) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 6051225687487578062860) (lf 14027432081) (lf 14027432081)) (lf 1153061708850118846)) (node (node (lf 819742003734659206) (lf 1144039658134208523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684976283) (lf 112158239719496) (lf 12684976283) (lf 12684976283)) (node (lf 53332689952801) (lf 6272640663966070390804) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)) (node (node (lf 2885984291) (lf 128649974775832) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 139646433427552) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 8781532967083465801750) (lf 61030076604459) (lf 61030076604459)) (lf 3342673))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 9371810775139363586092) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871749) (lf 828753600028393480) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 7674737340853250474026) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1144019866924613643) (lf 5435957261) (lf 5435957261)) (node (lf 20669939732) (lf 100063611977782) (lf 20669939732) (lf 20669939732)) (node (lf 16577716375) (lf 7305649320498383061004) (lf 16577716375) (lf 16577716375)) (lf 3449251)) (node (node (lf 2214813709) (lf 6442778648) (lf 2214813709) (lf 2214813709)) (node (lf 69823350956079) (lf 1053968763756265544) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (lf 3260721)) (node (node (lf 3020234789) (lf 1035922479140667432) (lf 3020234789) (lf 3020234789)) (node (lf 55530505150531) (lf 101164466003980) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941613) (lf 6494019610548032061466) (lf 1941613) (lf 1941613)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 112155286896680) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 5903624711100845686792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324303) (lf 855785095008075808) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 128652189450280) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 9371927868729675431980) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 8191237149027105013768) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 936859785516154954) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 1026932871938015243) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 8486421113790339317824) (lf 135802505339063) (lf 135802505339063)) (node (lf 120960977551514) (lf 7674728317161321299980) (lf 120960977551514) (lf 120960977551514)) (lf 3326223)) (node (node (lf 10805829787) (lf 1026920777309929496) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833775) (lf 1035940072535146572) (lf 140200551833775) (lf 140200551833775)) (node (lf 56631493189671) (lf 828750302432985110) (lf 56631493189671) (lf 56631493189671)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 125351037239336) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206509478091) (lf 6493929528659879837704) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485287) (lf 855785095276511268) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 139275) (lf 1053936877918584839) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 864791188845625398) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 7453151215494289850380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140753327849660)) (node (node (lf 10000416900) (lf 128649974775819) (lf 10000416900) (lf 10000416900)) (node (lf 9076653868811560468630) (lf 9371972915721065496640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 7674539170375017906196) (lf 69825498701855) (lf 69825498701855)) (lf 3473693)) (node (node (lf 6509830161) (lf 128649974579224) (lf 6509830161) (lf 6509830161)) (node (lf 141300197744817) (lf 1053962167626055770) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 7305703369191469744150) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 126452897726475) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 6125039683181291503624) (lf 51132727140421) (lf 51132727140421)) (node (lf 2105521) (lf 936849888703545382) (lf 2105521) (lf 2105521))) (node (node (lf 1695883) (lf 105557948629003) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 918834385984782390) (lf 1466419) (lf 1466419)) (node (lf 1810629) (lf 7305604284502109274124) (lf 1810629) (lf 1810629)) (lf 2105599)) (node (node (lf 18143619751945) (lf 126453166309478) (lf 18143619751945) (lf 18143619751945)) (node (lf 12013887643) (lf 1035947767908483144) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738600452128) (lf 7305658332095684329492) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162411)) (node (node (lf 11476967587) (lf 125352379449368) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 9371999957110039068772) (lf 5570617411) (lf 5570617411)) (node (lf 109412288167125515646877738) (lf 8191291199919214952470) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440987))) (node (node (node (lf 40134926016521) (lf 8053260299) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 1026915279751938092) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 8191102041038283653128) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 909828291610361904) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 125353386082376) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 9371972910223507357750) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398278219) (lf 828753600296828940) (lf 51133398278219) (lf 51133398278219)) (lf 3178761)) (node (node (lf 6241394701) (lf 8053391384) (lf 6241394701) (lf 6241394701)) (node (lf 11732417495893667069982) (lf 1144042956669141064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8634112179769926238370) (lf 1071957876316946452) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424565)) (node (node (lf 6778363941) (lf 864791188308672552) (lf 6778363941) (lf 6778363941)) (node (lf 11953940561512800755716) (lf 1071933685383413772) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693645) (lf 7453277323980437848090) (lf 7315693645) (lf 7315693645)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8053653544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 828743704423596040) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 936849888300892192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167489029) (lf 819749693805658123) (lf 5167489029) (lf 5167489029)) (node (lf 7449600047) (lf 94566053838892) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 8781650052977196253192) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 7674737351848366751806) (lf 1007723) (lf 1007723))) (node (node (lf 5570224147) (lf 112159515148364) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 981890278326222912) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 828744804740546580) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 10671579287) (lf 918839882200645656) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 1144026463994839116) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219142) (lf 828752501456273430) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 58826892337187) (lf 139646433230888) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314800843) (lf 7453160220494521352200) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372022478413690945710) (lf 936849888569327652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 385035) (lf 94567329103916) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 8412580088802280210486) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 5903633720499123699724) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544902529086)) (node (node (lf 84022336846697872777953286) (lf 139647037456480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515702) (lf 1053947873974894656) (lf 1515702) (lf 1515702)) (node (lf 14967070927) (lf 828750302298767380) (lf 14967070927) (lf 14967070927)) (lf 3277089)) (node (node (lf 105563922088080) (lf 1026932871938015256) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115288670369) (lf 1053967664244621408) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 909828289865531414) (lf 135805726941351) (lf 135805726941351)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 105562176487448) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 864785691287486508) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 7231844327605877866504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007735) (lf 7305793449980110340134) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 105559559241739) (lf 1433759) (lf 1433759)) (node (lf 3691405331) (lf 918834387595395126) (lf 3691405331) (lf 3691405331)) (node (lf 1827015) (lf 6051252709085342334988) (lf 1827015) (lf 1827015)) (lf 3187075)) (node (node (lf 1261025489527668744) (lf 1144042956669141003) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103366039781530) (lf 125351037239368) (lf 103366039781530) (lf 103366039781530)) (node (lf 6913040483) (lf 6494019607249497178132) (lf 6913040483) (lf 6913040483)) (lf 3326251)) (node (node (lf 12013854883) (lf 128650914381848) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 1144040757646000230) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 7305631313796454940698) (lf 131407411962027) (lf 131407411962027)) (lf 3244383))) (node (node (node (lf 79791760605864921497911300) (lf 100059182333963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 1144008871808401452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 7453250292487068925960) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 128651921014856) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161703) (lf 9371999931821271629878) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 828755799320117260) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293449)) (node (node (lf 1279072873855746060) (lf 94562832187416) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12953575607) (lf 8486484170782192386124) (lf 12953575607) (lf 12953575607)) (node (lf 1603340847750594628) (lf 8781532965983954173972) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3359031)) (node (node (lf 125905692565637) (lf 100062001020968) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 101166210834470) (lf 15369609413) (lf 15369609413)) (node (lf 15906726117) (lf 7674728324857902694426) (lf 15906726117) (lf 15906726117)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1144014369366392872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 5682227753418909384712) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 7305649331493499338784) (lf 1941677) (lf 1941677))) (node (node (lf 9664798854) (lf 9328721960) (lf 9664798854) (lf 9664798854)) (node (lf 8707709976289488437388) (lf 8633995055385167888428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 891813890416492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783975) (lf 999903583229689918) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940553) (lf 139646433034247) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 1026926274868215872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 882806691430170636) (lf 122610379350219) (lf 122610379350219)) (lf 3293453)) (node (node (lf 6375612447) (lf 1053936877918584856) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117039) (lf 1035940071327137868) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789637) (lf 6272586621870053474326) (lf 15369789637) (lf 15369789637)) (lf 3244351))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 1053954470104891432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 7674512142180183867400) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718443) (lf 7674737335355692335136) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 981879282806915079) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 9371972904725949218860) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (node (lf 208915397443676) (lf 8191291226307494019142) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013723795) (lf 119854821228555) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1026926274868412480) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810651) (lf 8781325800401094754324) (lf 1810651) (lf 1810651)) (lf 3195163)) (node (node (lf 14966841503) (lf 105561169854488) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421881) (lf 1144034160576036954) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007367) (lf 7305658333195195957270) (lf 15504007367) (lf 15504007367)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 1144042956669141032) (lf 11611234467) (lf 11611234467)) (node (lf 8634058123378647646346) (lf 6125012661583527231496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1958065) (lf 7305676356389798494246) (lf 1958065) (lf 1958065))) (node (node (lf 81605370723245044590002182) (lf 1026920777309929479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 981884780365283382) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 7305586270103599759372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 140204310388927)) (node (node (lf 100615985488019) (lf 125352379449355) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819341467) (lf 1026932871938015304) (lf 12819341467) (lf 12819341467)) (node (lf 17114587295) (lf 828752501322055700) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 12886220944) (lf 1144034160575987736) (lf 12886220944) (lf 12886220944)) (node (lf 9445602264933595480224) (lf 1144040757645852768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1884388) (lf 7674701301061115166742) (lf 1884388) (lf 1884388)) (lf 3244369))) (node (node (node (lf 319495) (lf 112159246352408) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 8486367059599694495788) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301387) (lf 828752500516749320) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007667) (lf 936849888971980842) (lf 1007667) (lf 1007667))) (node (node (lf 1140957193) (lf 105562176946240) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 9371927874227233570870) (lf 1466515) (lf 1466515)) (node (lf 2023575) (lf 6272631652368769122316) (lf 2023575) (lf 2023575)) (lf 3293443)) (node (node (lf 14698111123) (lf 4832165912) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1053967664244621384) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7305703368091958116372) (lf 15369789635) (lf 15369789635)) (lf 3178801)) (node (node (lf 1351717) (lf 918828887084204072) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 666609718919331852) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 6272640667264605274138) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3539307) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1053947873035026472) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 7453115184498247565320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7453250305681208459296) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 125351036780555) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1071957875511640072) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 1071964475802632260) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674638256168252833928) (lf 981896874993221643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 1144019866924679232) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060556427466) (lf 1071957875780075532) (lf 122060556427466) (lf 122060556427466)) (lf 3244303)) (node (node (lf 4228112407) (lf 100060390408216) (lf 4228112407) (lf 4228112407)) (node (lf 17114325175) (lf 8634103159368411021388) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 6051252714582900473878) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1053962166686400552) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 5903633718300100444168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 1026915279751708679) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1053936878858616876) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 7010429357724455305228) (lf 14966972615) (lf 14966972615)) (lf 1941725)) (node (node (lf 172051) (lf 125351037239307) (lf 172051) (lf 172051)) (node (lf 9076653869361651925142) (lf 8486529200181396406336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 7231817312605183361044) (lf 53332690034767) (lf 53332690034767)) (lf 3375389)) (node (node (lf 4362346521) (lf 6443040792) (lf 4362346521) (lf 4362346521)) (node (lf 106115691389089) (lf 8634112174264247173210) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911015) (lf 7453250300183650320406) (lf 16040911015) (lf 16040911015)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 9059893259) (lf 11074084997) (lf 11074084997)) (node (lf 15771984035) (lf 7527091331768779194412) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921869) (lf 7453178234893030866952) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941681) (lf 882806693175001126) (lf 1941681) (lf 1941681))) (node (node (lf 1433745) (lf 100063611633675) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 100063611781174) (lf 11879686289) (lf 11879686289)) (node (lf 114912791199888) (lf 6125012663782550487052) (lf 114912791199888) (lf 114912791199888)) (lf 1153061708849987774)) (node (node (lf 18143619768341) (lf 1053968763756265483) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819259563) (lf 1144026463994478664) (lf 12819259563) (lf 12819259563)) (node (lf 53332555735073) (lf 6494001592850987663380) (lf 53332555735073) (lf 53332555735073)) (lf 3326247)) (node (node (lf 3422855203) (lf 8053850136) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 1035953266674679908) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609034) (lf 7453376400973216923670) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3277139))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 918828887084433452) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 7231871349203642138632) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651140118577370775602) (lf 7674755355251759988778) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 2214731785) (lf 112159514787912) (lf 2214731785) (lf 2214731785)) (node (lf 169328146415636) (lf 8486529194683838267446) (lf 169328146415636) (lf 169328146415636)) (node (lf 16577519767) (lf 7453223273088327909388) (lf 16577519767) (lf 16577519767)) (lf 3514795)) (node (node (lf 1812111373) (lf 125351036780568) (lf 1812111373) (lf 1812111373)) (node (lf 69823350956063) (lf 126451891093576) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 891813891221798932) (lf 15504007331) (lf 15504007331)) (lf 3309873)) (node (node (lf 55528357437477) (lf 1053936877918584872) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505183301) (lf 855760903269236748) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742821) (lf 828755800259641370) (lf 7315742821) (lf 7315742821)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 6443040808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 6051198663690790535176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291535) (lf 882806692772347936) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 9060679720) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1026915279752134700) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 8781532959386884407304) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 1071971072872398928) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570207763) (lf 1035940071326973963) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 8633995066380284166208) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 7674737324360576057356) (lf 122060489179290) (lf 122060489179290)) (lf 3162391)) (node (node (lf 10805829783) (lf 1053942375476805656) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833759) (lf 9371981929517390020684) (lf 140200551833759) (lf 140200551833759)) (node (lf 65428391780423) (lf 7231844335302459260950) (lf 65428391780423) (lf 65428391780423)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1333088032240467976) (lf 126450683084840) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410282221763) (lf 828744803935240200) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485263) (lf 882806693040783396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 253969) (lf 1053936877918584843) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 7527136373262611120182) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 1237015) (lf 9060679776) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 8634112159970596012096) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 6051252713483388846100) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490077)) (node (node (lf 6510092321) (lf 8053653528) (lf 6510092321) (lf 6510092321)) (node (lf 141300197744801) (lf 9371999951612480929882) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 7674638250666331865110) (lf 131407143526599) (lf 131407143526599)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 9060024344) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 6493974564656153624584) (lf 59928820162629) (lf 59928820162629)) (node (lf 1712305) (lf 999900283486847014) (lf 1712305) (lf 1712305))) (node (node (lf 1302663) (lf 918839886160166976) (lf 1302663) (lf 1302663)) (node (lf 450611) (lf 8412634131997808754742) (lf 450611) (lf 450611)) (node (lf 1810581) (lf 7453178237092054122508) (lf 1810581) (lf 1810581)) (lf 17249067201)) (node (node (lf 1261025489527685140) (lf 1144040757645852683) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466222563498) (lf 1053962166686400584) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401457250336) (lf 7453232284685629177876) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195179)) (node (node (lf 12013838499) (lf 1144039658134208536) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 1144039658134372452) (lf 6644359235) (lf 6644359235)) (node (lf 109412288176132714901618730) (lf 6051252716781923729434) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3490139))) (node (node (node (lf 40134926082057) (lf 9329115160) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 1035922479140896812) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8781397851398063046664) (lf 114912724033677) (lf 114912724033677)) (node (lf 16510632114) (lf 936849889374634032) (lf 16510632114) (lf 16510632114))) (node (node (lf 5436088337) (lf 125351037042699) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680279) (lf 1035927977907241014) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 7305658327697637818380) (lf 51133398212635) (lf 51133398212635)) (lf 3211529)) (node (node (lf 1279072873855795220) (lf 139646432772120) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 11732696719620923834398) (lf 139646433427528) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 6778298373) (lf 100060390408232) (lf 6778298373) (lf 6778298373)) (node (lf 13758931139) (lf 101165002874900) (lf 13758931139) (lf 13758931139)) (node (lf 7315693613) (lf 891813891624452122) (lf 7315693613) (lf 7315693613)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 139646433034280) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 7010429355525432049672) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538449985582) (lf 999900283084193824) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5167751181) (lf 864785690750451723) (lf 5167751181) (lf 5167751181)) (node (lf 11879702699) (lf 1144008871808598060) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (node (lf 1007707) (lf 8191246189211708604484) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 119856096346202) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8412697187890150195264) (lf 105015642841239) (lf 105015642841239)) (node (lf 761947) (lf 7231799298206673846292) (lf 761947) (lf 761947)) (lf 3293463)) (node (node (lf 12819095707) (lf 981890277923356696) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 1026940568519573594) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 7674584207470803320854) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 125352379449384) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314768067) (lf 7674521149379438624776) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958125) (lf 1071957877390688292) (lf 1958125) (lf 1958125))) (node (node (lf 385031) (lf 864791188308672523) (lf 385031) (lf 385031)) (node (lf 11215841098488869093392) (lf 8633941017687197483062) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395921) (lf 6051207673089068548108) (lf 53331750395921) (lf 53331750395921)) (lf 14093884496544902398014)) (node (node (lf 10256524826167014998022) (lf 139646433230859) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12886417590) (lf 9371999937318829768768) (lf 12886417590) (lf 12886417590)) (node (lf 17114587355) (lf 7305631310497920057364) (lf 17114587355) (lf 17114587355)) (lf 3178789)) (node (node (lf 10805821584) (lf 1035940071326973976) (lf 10805821584) (lf 10805821584)) (node (lf 141300197695665) (lf 125352379449440) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 936849887629803542) (lf 131407143297191) (lf 131407143297191)) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 105557411430411) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 7527136367765052981292) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 7305631303900850290696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974947) (lf 7453376409769309945894) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1026926277217255488) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 9371864823832450269238) (lf 1499315) (lf 1499315)) (node (lf 2023647) (lf 828750301761896460) (lf 2023647) (lf 2023647)) (lf 3195139)) (node (node (lf 1269787) (lf 139646433427467) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 126450683084872) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181475939) (lf 7231889370199221420052) (lf 7181475939) (lf 7181475939)) (lf 3375405)) (node (node (lf 15235080355) (lf 1144042956669141016) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1144042956669255786) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 7453205266386399789082) (lf 131407411765419) (lf 131407411765419)) (lf 3277151))) (node (node (node (lf 79791760605869320014209030) (lf 105557411561483) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 828759097586614280) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 882809992917844030) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 128652189450312) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 1144014369366933558) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 7453250294686092181516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326217)) (node (node (lf 1302559) (lf 918828887084204056) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8634058123372137234508) (lf 12953575599) (lf 12953575599)) (node (lf 1603340847750594596) (lf 7453376399873705295892) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3408183)) (node (node (lf 94569074278532) (lf 1026920777309929512) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931077) (lf 101166479269930) (lf 13758931077) (lf 13758931077)) (node (lf 15906726093) (lf 7453376403172240179226) (lf 15906726093) (lf 15906726093)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p37532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112281cc06f0542038a81bc41f098540d60c5808d20691d3617d874ca06b0464819c2fb0dc53ede063870f10461ea47db50318b321c4a817c44b098940b601b80a08e27031c389902b8fc220643105029853e196a813cfcb0eb1408e246806307a6408a812c06320471074207501da03a031a810c8330f86131280fc063083a104a80ec70f1f9601f238ac715018d406e35c853aa0331ae41bd413f80c6054c09f50178b8a081280ac5cd085d3b562a68ed4a0273f2c3e350118e16031a807c5c50401403627c8b24a017094c15f420984120862410c83b104219ba804c063045e00ec03c5007859a0f1a802cfcb0ed5400e0a980ef04620a343a65001873a0b0a7ffc54d09913e1e35c86208e9b018c7d987e10e9a085c00780051f0d3ece03186fd0e3e3eca7d3cfa704353ff6031815302851e2640b87888e77031c39d81ba9ff7094c1694ff98e361ca27c8c015018e3e4436f475b8fc21d6a3d0c8230f413fde0ea82829feb0f1c1a047af8f1e1eba7cfcf9f018d3fce0ea81fe8e1b1c340634ed5818e132476a870a9f33074c7cc4ff19f961c127b8c06f1ee108fe047823e8ea33d5c3a8882c8ee720ec3b94fef85720e923a8c81d0ea208d27f6c7cd0f1e1c227f5c05902693fa63ad87e10e0d3e2e04980ff04ee3e2a7f3c8290f293f964138f569fc70a841114fe18d2a3f7e3538827107620e27eec81d0ea13f6e7e282ec9ee30a847b847d390761f4a414c82b10513f6638980c69faf03f47d04845908e21147b24fd5894e038a375c0fb0dd53dd606680d31ee93f4e03681a3062605327e8c0c71f221d5a3aac8330ea93f3e02780849f9b01ac08380868e93208c3a44fcb90461be27e1c06704623f0a7e4c065027d1b8e03286e29f8f0bac7e2cf630d291c0e3818fad057d3f0e01c80788ee71dcc1754f79906a1c0a761cf79057d1bce33786a71d86207a35fc6f30d7d3ee641a87569f4f3e9c3a44fa380ce3ee27cfc70b10661c023a3c0eb04b60afa375c0931f3d1ba63d780c70dd61c5236ec7470e9a1b7437486f50f5a3e8a7e0c70f018d3e8e7d1807c9f7f0f34063840f0e1e3ef641187a89f771d343f087ac9f73074410c4fb78b323ed61e984149f6701e4001813c9f63013c76b4faf8e063eb641a87689f57026425080e29f533ea40634fa59f4a031a38dc8230e353ea638d8fa790461c3a7d2c7111df604f2371c0c70e1e1b8c38d81448edf1ba43b74fa3800e103a7d0c0931ee91c5e41987169f3f012c0554f8f80ca3e3a7cec065007603bc0a98f9b80f23dde0638f770de93e66156806f0622088a395c8170e553e0e7c187469f2f062409e4f9590661d1a393c8350e4d1e9641987a49f27031c38786e30f5210327c8c8350e191cee7bb873a9f1f04647c6c0c70e1e1b8c38d813e9f1701540554f89823e053238ec71d102e1d2a7c3c13d00f23e1638b8f8390661bd2774c0991dd13e06374874c9eff2124403c83b100d08263a680c70dd21c4a100c201003a08227bec1d1042d3dee15e8f79818e1d9c7bbc8330e153dd602980aa9ee701bc1568f7183a6088a7b7c01f006207fa7b6c05101013dae35e86f3908a1bcc41bc8370d4d3ad633d8eb48f071b5431686cc8de31bc43c14f6983ba077c33b46978d2e211279ec5231e793d9e33e86929ecb19ec7a34f63904e3d8641d87728ddb20a43768795073d1a5e37988250d2d3d7e15a839e9ebb042c0e14f4d8d4e15547a688389eb704b41764f598f2e0e827abc67b0d2d3d5677580329ea7075402a82029ea31a0c35f4f4f83720e823c8c7910efb211c3be4f4d90761f9a7a5c1b707413d260db85529e8f1a6c35f47758eea0e8437687949e8b211442387709e870bb4776c6a71dda1dd27a0c2d705d93cfe29486b49e7b06c42a94f3b8c0a1ad2392c4cd0cb51bbe37787248fa3211c3e84f3982120b4a79bc35906b60b941284f359e5619da799c7331e6320ac3ba4f2f85a20b240714f2d8c7e1ad2795c02d005e15d2794c1e305560942793c2a704a13c96295860907fa11fa791c5ff1e4314a421d847e9e3f154478ec82910561fa278dc68306d60c0a78cc1d703aa0d7278bc35906ba3c5604b81d505520942789c38306b13c46275812a9e1f1aac3598f0e810b01ac0424f0f838206fc0cc83c29e1b048c09a4ed387be3b4a785c09909520f7c2244f09823e04d2783c2bf1e0b1d1c41987669e070d8c1ae478590661e12780c0d101be06fa77fc0710d1a105a77ec7ab1df7205c38e4ef9882e3bde2d385b10ced3bd604b835c9de7035406d80329de31614777c6a70fea3bb6415883c9dd7075c0ec86769dd312ac2244ee78966038a772c48d098d3b8e29885549dc3065c0df4edf82063b5a3edc8330fb5071e06580d7038507060e380cd03813b761b18a6a9db703740e14ed980d604140414ed780d6020a76ac8330f853b4e04c84a908813b2e04c83db1d953b462518ecf80e20f6420b4ecd80d6128c20b408180d6041c0404ecb88ca12842204ec98d4e0e7c41c883b0f253b1e28e869f084e17c4762c4fd0d4e1f44761c847106d3b0634f85f1084e174a75fc6950afe209c3f9c83b0fe53af63538763103a20fa75dc69f0a3a109c2814eb98b7e3aa275bc51b09fd3ad634a86bd1d672094758c84710893abe33f86969d5b1a5c755c66305d53aa60ed82a70455) (ReplayFast.packedGroup 6 0x447e075845100863e7288ec03d0836103c671d02100f5303e6078c6101ce338a607c0ef01d2303a88dc04b01594466092907aa22f00840b4453d8a7a143a88ac1052227014476b5111831e0bec09e510f81da010c22c80a0a1d7042487546418c821ad2841c573210544362db85bb0ced442e2ba8676a21304240de510784f21ad2882c3e10ced440e3d7840ca203023c14a8fd0a1ff3ee41214f839f060862832d0651d0543f62518416a1f718c436550f9854604241d982d2a1ef1d2410b50f5839640247c18216a1e712443f650f181fe3e82877c06d0346038a876c3b90d6943ae0cb903aa1d3195435a50e78bfe17a2872c279015543362fd90cca1c717ec388c6270bcd196603687108ca3196432886b4a1c30a5c7e050df81c2133a86ec4f302c5436e36b86cca1b314ac35a50d787320b7c1ae50d58702038a869c2a3034e414a773c1a71dcd43461e6840ca19f18a40715087834601b4843431f864e0c7c33b4ee785623b9a866c5650bd1432e2fd85e8a1930bac7b08793073d431e7758204a18b3f24861cefb0dc9430625184cea17f194c32686b4a17b0ec41a05091a1221bd285dc031080942e63f687150dea1ebc03e90b7800e103285ac7e10c3d42ce01181fea163094c05750af8a4a40da856ceeb040d42ae7e5807ca15312c476750a7879a103a852c2530155428e1d78336a1431a24365509f8c0209fa84ec1a31f110a060c481191f9109f614086b104f9426e3e184c2a13317fc35a50978d920ac41cc50959dde160a849c0ab0166040479250918e2e04fa847c10108ee02ba82ac6010505413e38d8fc8a09b042c0df50378d4e1e641d0503587ba19da816c18d0fd9409603c8f851f2d1b0615886c10731406e03c86f5202b1c5c7e450118efa1dc2801c04d1dad400608584ce9fff1d2c77d81449f6b054c7cb4fa7820202aa7cfc69106690cce348832c86570cac33983329f0f127c7c34f9d81163e7a104c06704113d460338fa68d7f1a6c35f4ef980e23be277ac0f9209d3ade24a904c8dbb01a436e4eb583063e72423c0f3206d210e2488ffe90830a3c800483f8122405241ec49f203520ee14c9034906b125c7da4833812a3bd2041c071010520ae0389054827f060c09f48238306400a40fc48f20492076045902c90371a6c75a48198d363d4203ec06300f901e6031807880f7018c03d407f80c601fa2ebc69d0bad174e34e85d28bab1a742ea45d18d3a17422e7c69d0b9d141634f85048a031a7c28044fd8d3e13f210bc067042d028604580a08483023c1204163811a058a208c0690821103e034840e885b0244216440d80d2103220ac0690829104e0348412843b019c10e421980ce086210dc067043505160328144828301940a0414380ca050a09ec065027910ae048842a8487023c121442f812210ba35dc69b0d75140e34f850289ff1a7c27f48178d3e3ada35ec69b0d79200641588008f0320ac3c047f590561fd2408c83b103d1ef641d87bc8ec320ec3b0473190761cc2370c8230dc11d0e41187428fdb20cc80846db90661b6a3d9c83310211e6e41987b28f331e6c3cc477b8f361dea3b2c79b0ec91d4e3cd87528e731e6c39c47eb8fda1faa3ebc7ed0fad1f063f687c08e6f1fb439b480b903a202a401c81d10051efe40e87be8f6320743d847f7903a1fda337c8470cdd201642388048ffb211c3fe478f8f1e206a3f1c78f0fc51f363c787cc8f471e3c3d147e18fc220623a2c7e10e89134e40b84d28fbf205c3ef473d902e1cf236fc8350dbd1e7e41a879e8e8320d43a046a790861a9a41cc8410d4d207e41c86a68f9f20fc35346e7907a1a9a337c81f0cdd134e3e784d2802b1b9c00a46e58dca0052370c6e100291b7e36f80148db71b6c00a508d83160a541ba4f7d80ce3df27cbc11900ca3e5a7f1c06f1fc53ca604b8f289e4f025c793444181321102059c093016502be04980ae9d7301bc75c422380de088a221c0990885111e04c8446845701bc115422780de089a112c06f044908a6037822884a3025c128441780e2105a0a6c06d0299021e0358086815b024c05640ab812602aa058c093016105a604a8168a117041c7d8508980a23b7a754c06f1d51421e1588fd4a10b159c1f24f8980da3e22841c57100651be637c88230ed60b0a840c7770ec720743b1507f846240027e1c0f11f8541f61b2827ea0f701b40cb814ca0f3183413f4fad851e03d41ce82bc8eaf3eb43ab5077845a0afa83ac60d08fd41ce02580fb1dad41c62c78404a0df1f0c263506d8a2a1522835c62720d31b54368478b8fc21e2a833c6ab0d660f0a832ce5305f636f23ddc78f0f75418e04a81a120a541860f98ebea0bf074c157905d80de16bc1124711832e038a063c0c70e22205c3ef85369fa33f4412146f3855618f227bc4fb09ee1bca82dc4a50cb5416638880c6a0af008c00e8082a0ab043425180e2a0a70434828c4a501c53e7e7cf80a0a09f107426247a9811e1b8a387c0c70e1e208c3d4901ea0431e9437a470b818e4084385504d80c602443749022a0971c9c3d347ff90421ffa80ac3d320293e9e7d380c69efb0a4c7be5049821a4112823c7a70f6b20d43da5045812e0a7c071444581321112821c1092075410603180c70e1620cc37a807d000a082281fc2cf01c540f608481bea0770ef40de44498132)) (q (ReplayFast.packedGroup 6 0x110a927c7cf1016173a8c8c3612321493603782250052038a925c8270fe615f2924c3610d69491e31692458d0e1b2a921c6910ced48ee2fa923aa4830134042523f8abe15f2902c68b070a481291ec50f12ae13c291dc3ef0af948e60cc91b0a46f10ec24347f98f821fe291ac5f9013e1f3c3df846289fb146c29884fca46717dc0f782b904d148c61b583a0a45f015c0594e939d1e323c20d8e92a45b31b4727841b1ca148ae7228e530b9a3962914c12d05dd489e3738f3105d53e0e7c1807ca44b14b42aa52238a463f823c1c6870f0548860148222a43f46dc2a947118bf61c4290ec8112437209c34c4d2d9a7a34b40b68caca4333cc417652178afe48563fb8776a4030d940498097059a4802909c2d702620bb2908c7e11fb1483e69b816d1949483621385cea417026404a85270a29482621385d4a40f006401481fea40b1b5c36752038b4a19da900c607050547fe3e787f70af947f640585d0a3f7158c33b51f9803200a410251f78ba617428fac099012a14fc28b47118132025c38843058cfe0c14378c6930de220c28f9c099012a145266cc17102d633628f8c365059a0f228f7c6b3079147b6313865aa3d707b470151e999d205b46f151e7854e076c11251e59f0a04f28f1c2a123b909867b0881104c20bc20f0c1e103c619da8f0c67703c60d728efc08f05163f628eec1d30449476e24a83d3082a411c21746db80ce072c36d51d982120ef416951d789320f4c8eac5990829474e2cc8412a3a3110c22485290a21473e04884970fd9473607580f51811472e2e48250a3931a0435e51c7821247160cc80e2a38704240cd80e2908b211441251c18abe160a8dfd1b101c602541ae51bd889e11346584ea187de109c7504fdf9fbe3aba671cce308190c2608580fd196d0c0618086630611356e14682911ab546ee1d7833785e60cda8ccc041233146e615182d2a36f1fac41c51b581e612347c642438b9a090a8d9c5cd0c3d46c604b82a901c546be2ff85e4a35b044c08c8ca09f1b01947c65027a04e08fa8d5c2572353074411f51a780ba163c10251a580ba00ca12cc1cd04b208fa8d1c56d23431a3c33b519f85960d94306919d814e0a0a3abc28b057a1d5c11f519b8516073412a8240a333113c8cbc25b0e0602828cac0e101a2415c11249578952255a692cd2509ba34827d4c1831f52050a8c9cf310f2946461be918f85be0d5a8c6ceb10d7545b61088e4ca2d715742bf49538e621f9a2a1c54312a545961548398a2a317ec35a495787be105a491c3631245253e30586b492831fd440449338c061ad2491c6070d69245e16b877b05d523ee298851b0aa5150e2a1882722c922ce2f791488a871f4c47d89410a86255c046809112461a942fa8917116614a48b589329167248c47d8941100e253c2fb88b306c61cc435a86d922a224ca491c9330a46150c4ab869b102123ee4999165104e1f4c8b687bd0a86255c0468091011646348b489230a4e136c1f383fd11f6245c25e845ea31b1464290891723170ff426d51898f7a1f9a8c3c69109e14616348832ea3070b5c1b58304a3031f3c40585d48ebf20143af517f87fa16428b6d16d0a4624ca8bec66d05d945ee1258f02a2f314b428851778aca178a8bac36706b145ce294843b0a1d45c639b8838a2df3c74349516d8a86255c33d8693104e1cc4096808d011605ea8b5c92322d314c42805167904e1cc40bd51658a863d5c4ab5163904e1a4a8b0c6d90d69457e0dc85588a871b542a1514da29a0bb28aec3e70af9456e2b48567006545363318692a28f144447186d0a07f0b1c81f51418a3e140a89cc63301c5150e2a18932a00f3f9c1d0494f8bda44e2471c3470d69215634486ce8ba7202c3e745438ba61a942a188e322821cdc3cb872f0fa206dc42a8367074121568a385d30d4a1a2404680910d9e1b3429686270a02253c49185f12299150e8a386b30ba61a943448855011a0244045808f07061b3c366852d0966456c39787d10a02248c29485090a0e150c48b8df119ae17e41559131200e22ca8adc6b30d4a0234045817903520f1c29589170bf20b3445951478ba6451c344915b12821ad41b188b30be6253c2b286270bca0d14366515b8ba6451c2fb88b322ab0d8c35a4891849617922e9c5231122253c34e86890122023c35388370e7220142e9860f0d9a0e0c8a8d14311c522468a3915122aa238c44886b4a2b31ccc39c882922af1a9c32e86929123022c047914306c61cd4459876304ce07b44485155a2aa248c34483830a7e1b3a8aad151228e1ad434f86a70e7245041b088e2a2a7092c1ab5151a2a2238c8a087390a4e248c34f86a6a2a31a241c1914f8c4e1b328a6c529122d451e2f69147227217ec402894f0d3a20da8a5c1d504a14526048808f226d451e2f680910116023c29089170c1a17fc30488b3129e25042af85d5101e1d9413381ef1121451689d8732a287148c8a0c08d011644fe0db8178a27b1f5489dc8290d2544e6048808f0c0617ec4a0894f226f157c2ea513580ce1eb47de8f811f82002c10c5133812212643f65131812603f4071512f803607fa896c6b10d6611fa895c5290a291ffe3ff859ea253015c0565021881e408403e51278336042c828483580ca20d477e8144a24b0a3c1ce8374a24715ac2f15121851e0e747ec878b06e9) (q (ReplayFast.packedGroup 6 0x60c64f4c0f81ae032c037806d00c20d8c1b081c3181e34e46a78d191aae329c07781831ab6125401b8f9d02da095c695834d1a99303e0368061181e349c6b58d451b0a32ec0788231051a054c0c18091092a00dc7cd4c0f80da01ac030849d188e303c6a08d231ad232d40a981830462022c01b8c44988f166414d849d01b201b4030802301220f4c3dc85c90b9a094468d8ca91aba34ec01b80e70462054c0c18c4580f23f2c9374c438d324aec4174c419d22168620d8e8c874f4a84951411980e201ac08c83a7190e3a242d084d91add168608c806b00e20e9c643806d1b76054409685a0987b429415f4c2d8b1e4a6a609cc131bba05bc6704c1382e223ae0b58cd490e31c5c09e43a790ba107c08c807100da0e9c4388c9309b237240a98e2490e30e9c42e811901ae032c0368871037e21b243cc58d0d6921c60aa81531a4921b6038806d1b32054469f43a790ba0e9c2d048678a52445a2d0c41f023212f443988670d32209c41688250fe6200c75885a110da21be295918a8b43168443788710c1e18b443c88578cf61aea2d0c67d0aba16842c0822f10ad21c6038806f0d1a170c2ad856b0afa17bc43848698d4a146428d886909b60ff4436857d0ab6157c2ae887110de189446bc43b0bc50e9e42e841f023212ec25e84c110e6219c9678699104a20bc75887eb074e23362918552874f213c25b80d9019601c4037806d00c214ac26c8e9f1b92122472e88cd1d323d9443c86d50d921ad432d83a704f20b4a466c2fb05323ea242ec071023201ac06b80cb10ba06fc62f485d80d60464038806d1876060c0378c71097613049748c230226053c96b829b051a32643238c808dd31ba420a454f875e071208cc4c1097a12ec20e8c910db2190c32a86a90d561b54818811910ba153c46b485d89e6035c065806f00da01ac0308c75186631dc635850d052231cc04883d308561eec38a8183038a31522a7c4f300da01ac466850d0a9e310c42e8c3c919b036406b807100da01ac64e84f10b321a443468399188223322a7c4f301ae032c03581c509b2153c6328c6110bb0f4c8eb90470855153e2a788eb036e2172475c06b0372053c47388eb17c230ac612867b053616641e987b90b963f8246bc419083a12f425b80d7019601ac64a850d08fe071443388d70372317208cc4c10976107420c8c910db21b5432180d7019601bc036806b182631bc61c8c97189a0a6c0e281189827035c065806d00d613640e28c4718a20a6c6098c2f182205ac6164c13988e01ac08c8c451826060c089814f25ad046606c80d700d6023408c818910763e3c37182f3073206c462d4c5180d63144615816b18c9311e037806b188e30640b58c54a063036c06b854900d601bc63a8c9d0b3201c40369031188213c4348868d119940c606b80d900e201b48c383989923106420e84bb0982036c06b806b00424b6c64a92ed0a924b9435b806b00da30e40378c6f00c202340c4883b19221b2464b829b20614bb601080170a4e4bae09a84daa5b3036c01292d8a5d3008400b8134a5cf0f4c21552e582d23132971c1891f1d445e06b9116a5b74b7426a92db24920d02970c773104d4b7e6038c15180605b46094c07980e30240b78c44980f05c40b58c06a5b7106420e806b190a136426a92db0db2492496ec025002e18142c68404a5b712ec26092dd00de01ac63692d525b54b7606b80cb038a4afa96dc06b00da30dc60e811301ae032c96b81c50306316296cc6050bf6110a96bc84f1f194b5614d828d191e191c63f52d39d12321a810c013000a4082743c36b1d0d4b4601e807b07e61e7c37b52cf90d612f43028866984301c4610841d083e35da610c07100d6308c20c8c20a57f01b403592bea59b146c35f4139827604e47c84e89883a107c74452cb8dea1e9420652c9a0121bd410a87eca1930b5c864511d879a4472963c07100de01ac6388e2b0466392a962d21505d54b0e80282bea57f4af495f8c1d00da01ac960c14f186d4afe03692bd00d6316295ed2bd02a6055468e52bd9a7a05446ca4fff9ffe087279fc0db0196133c6e08f3ea31b17f42214dc181b6032c30284ce9927035c06581be988301b40358c4105f6324a646cc8d1b8205446b947e5a31a1f9295dc7eb0a46154295cc36b10320e7c95bc79910994ad600b80230c12183410352b391e2218c0dc88d2a563044c7c652af9e621fa2956c26b05a54aae1c192a986c20f1a953c2df06694a9603b8c58a54701bc0358c6d1c9208cc71452a1846208bc718529f84124a760098414a537005c0118204a533142c22052978df61eac20e840d000e01ea892c18522494a563489104a5273e140a15291851a082236ec6dd04314a3e16f928d86c60d62945c1cb25130a6c10c5287898642ae85587c6a50b014404252839de6105a940c4b1082d49fe2b585eaa4fb16d48ee50fb8daa43ea93dc0df01a2071293cc0d1019e1b2431e527788de49d61ed8440a4e704241d981c2a4e31a2c366526f852203ac7e0526d9ed2088a3dcc42d0c3a1f843dc526b89f2058a80cc193053a4062934c06503223f62933c0fd015549961f18676a4c70a4c10e5261831e051292fc529086614f292ec21924b349643a7525b84821d7492cc78f0c394846908861ca4af100c02c8590a4ab06e4929d0070d31494625685db07c6) (ReplayFast.packedGroup 6 0x316c1a98c231c56396c1478eb499db01c40378e5f0122135464e8e4b1c8e0a2c8da420d85f2044c606841f190205c4498815500e2083468984d5193a340c8488fc2993b193c8744c7b8a521212106c0d7004205a44988c0d05f2032c00b80ad015618341068c7b0a5231ca106cc9d1922032c00b80ad01ae00840b4841f00e211bc2868e9f0a9a1244429820c993b32440658017015a02ac30680d7004205a4294818302aa03bc03886b5193a0834249848d0c863a9264ec08f012239ac73d835304621d3474d4c9180e20a3414c82931cf20d4c731420d8196005c05582530306044c0aa80ef007201c403087ed0e1a3e9437a8fb900f23f0c611820d18b608fc7314c8182d605540778071019601bc0368061002e304c6f58df71b1637ec056818308f611bc23e8dff18e602442468df31f860a347bb493191d631ec606807100de30ec6348d1719ee046464089311a053206037807119ee1acc35880d901960efc44682d3045e09d46764c7b91d6303417c815500e23a44638c11910d531a60b882f890cf219c85f48eb85f2036c06b80cb00e2008426788eb18ca42fc29481691825319606d80cb099e11e485f48eb981a0be4038806f1876319432b807111d608c40b88d0291d70554077803900e201e437e876f02e2340c4208d11068e23aa632c17119ed308e6118071258e08bc7194c5f802e42ca61dc0cb002e0d8c0554c0d80d601c417c8c9318be05c461d8c0c8233153408c4c3b80d601c40368c3b0306044c0a78fc90e3e1dbc06580170156094c6348c6518f531a6035807100da30ec0c18113029e3f2438c8fb900de31c414991a898cb032c00b80ab04a601bc038806b18e2316c1378c69190208b414680f5057d316e065801704e202aa61cc08f03a21b7a17ccc5b05f2036c06584cf25d21ee629584da85f3316c17c92e90f71309e045828d01d61c52610c3531895225e036806b1872106461f47b980d6308461342f980e201bc3dc82f925d2355217cc7b905f201c464992e91a7d0be664e8c91007a1ee417c818701de036c06584cf00e201b403092e91a42054c63286450cae360c6b3849f046201e437a91cf0fda35fc0458896993b324420f87b900e24ba46c04c9985f6208a64bc68d09e1325612d80a0992301c462d87b925d235da3dccc5b0836107497487b91af531de29b87e30e41316e62d82f90a5a01c403684f10d220cf263ac06d00d6061c0c88c2e98e7036406583bf05a6195488343bf877e43b2637c7150f9a131a635c7e30a6d319603780711aaa0a3414d8d670c8e360a62ec77b05e1316e62d82f900e201b426c8d6f1a3a126c0c88c5d192634f262ec06f1aa201b468e806b183a01840a9884f189a195c6b14c5b80e201ac26c8c1d1ade10746b84c518ce613c2626c0f104620a34623c7ed1f1a1bd40018078988b16649454c4383a208222c2d2150b0930ae1498fa2985308bc87a4c23856a08c49634845908a3d5a60fc1f9057e1d043b44c1b8196005c056440b851a072c12d840a9833032c00b80aa88173e74050840b0e0a1d2410c4c17845a4a4260acfc51e81304616f835897c3387420e8e188b3708bc71e44218d224a9a17cd2e905f201c40358c230842166a17fcd311a7e05b465942f985f2106c21087b905fd24c6118888c85ff106c20e82ff1af5166e435807711190bfe17f8c2d1a950bfe0378d59045e223217cc42100d630a426f806b17c201bc60c806d182230740308853126e166c6138c21091e307c60a82f918560bfc2c98647183601ac0378c19111a171c116858f182d0bfe42982ff1261305606b80cb00d603dc07c8c152076306a60fc06d00d6304406b80cb031e060c60f854f18290bfe0358c4317c201bc60c806d1822018417c82ff18560b549014c4380d601bc60c829b051a30ac3238c1a85ff3f047de841500220f5c1ea86e305fe309217cc59905363f047de841500220f5c1ea86e305fe0be4612c6930cde2092210c06b02321084974859b184d21ce3d58fbd1df63f040048fc88b37036c06584cf00d601bc60c806d182201c461180610a56324c26d8c1508ca11dc0c18c251806024424a80e90cae191460d8c2b1ab63eda2cac55f0bde15fa09cc69910e5047632a86b507720d0208dc28d00c21c347ec92910dbe3e042cd85950236047410b866f02722094349887288434ba42104c0f86ca458245cc2990e99222636c92488aaf3d8417844218232036c0658071111236042678dc100e2360432b8d670aae079c62184210d6611e4659828704b622e2210c0711b02195c6b3806f1aaa08c4210489788d232ca210c8970d3220b43d8842107ce136a2abc06f00e235546c086571ace08c40368d21112e1a64413882f1ec21fac2ab882305f20baa444c11908361ee46bd8889181e4a6c6a54c0f80de35641178c43112d22260378d5907fa163c6a5822f112e222434c85211e3d1ee606d80cb099e112c32b86530c8a370403780170046303c6a98d7d1aca127407882310f7235e42338469217e492465883630116071c622825b03fe35223dcc06f1aa6166414d849d00da347c06d80cb099e112c06c80d700c20084011809107a61ee42e485cd1abe094412983631d863cfc0c481691a5d303e225865708ca11dc2398c0f217d3116036806101e208c41468ec3057e1da47bc881d1946)))) (q (q (ReplayFast.packedGroup 6 0x35c065806b0042005c26d852b0a4e06fc0b480ad180d046e01182f90816053c08d807100da21ac09c882f0fd605cc2a8833d0a5a461a205c2f9041a046c649840b0db63c7409c46db874e21aa205c0db019601bc035806102a23154631827b0cae302462b803f239a133c22583fd08161b6a34bc6970d75046e17c811b029e31c21e0c1cb182d046e106841d05f2008c096806b0782324c60484d50e0e315c07c8931089611bc4378c6101220f4c08d86dba536314a08dc20d083a01ac0378c5501f22f8c24782f9022601140e5822d0db6046c3e1819110ba131a498c06b00de315414680cb004a005c20280af0aee163c1298c53008a072c11681f90e7e1d0c7ca876b042e0af4179858d87360cea1e0c20d05f2044c011803f078213540128017126210142c68c0a9263026c25b92dd09090f0617c820d00461354076803f083a01bc03589310782112c1fe8c9318aa047494d8c5718a60a34116919698331c0c64a4c0d8db20d021e0c931004a0be4106802309aa00fc0898017181610120e3c3c1038d302e2bb808b083a01bc0358c9318aa163c08e8c5318ae072c146822d04b607e439f8f950db6102410c493181b6009400b846d231a1012205c1cb051a08b464a840b0e0a04ec87b4867a36e1562427c50d02d1084e0c182128e9b07fc2c843e98116024467c43ab89aa083420e841b05f2035c01083ab0a5205a40b58dfc8757083420d841d05f2032c00b80ad02e234521d3c5230ab1084e07a8f8c82831b5435a40d98fd61e5a011c02305f204b464992be8047324c0a0806b0046322c106848f05f201b461b811318b2213c0c180f7209e01ac0368c37030601bc63680611f820a64149816b1906308463c40238282036401187210f5e08340358c85079a01bc63680710c8a3a4c24e91d48047036c06584cf00d605041d380cb00de31b40368c3705f2044c8888c8301ae084c605802308ce42fc1d581c2842711e410943a780d6050417c806d186e044c62c81831f91084e85f83ab038d008e106806b0282322424a809108960be406c8c85008e0f340368c37022601bc63680610136008c6e084870d664b5432b886718fe312c07581890e19036617c806b00da050461b811300de31b4106827b181600fc109844b08ca11cc644849507a6008c38c9111074e320c0c48c4b068e42fa011c08b00de01ac63680d900c2008c3da8f790dbe30e421681cb18f21724633825104a609ac05080eb18fd0e9e0a0806b05f201b44348c368427036c06584ce8283050407880e7041a107420d82131cee39cc13d8d008427195c0a080e7041a10740658071002e310468584d50c9e195487286b48283083420e807100de05041098c411caa40246168e3c84270be40a0820d083601bc1098e4f1f86195c739421385f200e40a080790cae30b41d341418dea1c5c106841d05f201bc03683e90e9a05046df8e55022644447428213004a005c606840509aa16344984c0d88da11ac498c1c7076f0edc924421385f2083420e806d1b7e044c0378e550dee1bd401c8061004a005c74a809107a61b6c61c8e3d1cce163c26a840518b64ad4242414187d21bdc7bc86f50f660be401c820d01b60364065806f00da008c13d81411b46330c26786450896119432b8dc3014236f46d8849d0b320a4430e85cd04a617241288daa82831bd438b82f90072083406d80cb00de01b408984cf08ca11cc85f8fc9028202ec0618189042637e41a390648427112c37a879b0f4a1bdc037806107a610ac20a86df09e6084c88b8de88e9b1d3417c806d0dea1c5c106841d1c3a36fc475c18310d3044c7e4474d85f204b4036820d083a106c06d80cb25ba133c435847711d61d342968139104e20bc3f987eb10d21542475cd9502e2330a3a6c2f90dea1c5c089874d1c3e21b60c88fc88e9b23ac17c43e9841a106c0378e4f083a3a3437e876f0dea1ecc7ca80d900e201ac01186450cae3a4c739849d0b320a4411882bf1f46187412991cb1cc90dd6161839b1eb909ee065801708ee02b2106cc93181a0be4038820d1c3224c470983751836306413d807118e611e423d83e88e0f193c63943e99c4a107c713437580e23384073806d1b32044c0378e0b025a21b401c80d90196304c3838e23031e0a6417d91110e9a1c7c117878b1c0e0dd41cd82d304a609ac1f48e0c8e0f03640658071075a0d4c7068ffb07d301bc0388e0b03a20a4c073808b00c2009400b823f0eb21d6c7e586e10e0e402440e8e0708960fa48388e2492630be4038806d041a3664089806f1c1604b4606886d1f860a3437a87550e2e4444711893119c2304c1a991ab1c1924c617c8c0d041a01c4096886d00de382c7e186fd0ede0a3411880f10196005c61e48eb82264242106c8eb181a0be40aa80ef019601c4037806d002e05c40b5820d1cc2374468b8e01030602ac12989311f1609bc7208e6d2012072c1499026926301b40388dd100de398473e8c911f8608c43a686f51d3a1d541a991a91cd9083617c8171126230340aa80ef00e2032c037806d00c2005c20f8c81041a369c6638dc9015a02ac23d846f04a632746e78db5192202442468fc304621bd437e87ed0ede06ac15e420d85f2303420f8c8102e224c40aa8071019601bc00b81130306083467b8e5d09aa02b464e846f1c96397c048848d19da) (ReplayFast.packedGroup 6 0x37f66a68bd69bf735345d54df78cda0baa6f9c68306d61af26f5c0db089137761f184488da70e3c34586d29bab0db47ce4dd3865e37460ce812502d135f61b38d7d0d25373e0f383e70b21373697086989b9745146ad47758eea3d026e4c67b1b8f44ec4044dc590221b9c4138f312299370e2568dc1a4ca11226dec1b702f936ee4048db79e620bc26dac77105d536ce1b3928c9b6315846b34dad8aae209a6d5c68921f536a60198da785ce19da6d2c149230d3686308881a9b3f05240954d9b83e629126cbcd971791366685f84889b2f14c45da4d9381f21c2a6c8c5311089363e0db8d8b874a3f9c34a4d898cf644f26abc5ef164d303e00f820488e30d8c36c82cd1b121124017801f07c6362c2388287181e119c6058d57069e0e0c33b85ab0de5355e36c82cd048e4a3433986cf1aae0812238c471181d362e1a98169032a0f1a6c4c4cb095a302a6c2c059050d360e78e86989b03158430885d69aff07542c84d7d9fce3d2a6bdd0071d5d35d620081fd0b2135ce6b68d750d7235ca6bcc19501c535de1668c0a9adf1b9c7988f409ad701741434d6980ca3ea26b3c69d2301359633d8ebe9ac719542c782869abf06c44d14d5d9ae234f42a68d729ab706dc0bb4953836e15644a981769ab308443a84d578cb60aac2e2863c9aab06540e14d53848a05940714d4d8d3a17bc6a64d4f90521cca6a6c55f2301352e34d8d498cf63f82640c1b7190135160db88669a8303cc9434d3f80ba41c269dc18b220134e6029909297c712b45f14d3181e64a5a697c08b24dd34ae07c82c2906b064441a4d27852a0dea692c4931de9348e0798eb698a719d46294d21832a06fa3a1c6010e8532560208c94984f019c6134d1f831a49aa68ec529246d346e24e91d29a330a8c8e34d178a3645a268ac295047d210e07b8842908303d4420483f892a20fa41ec1931079344e28d8ee2989707746254c2380ba308a604c48d181122360d0888c909f068442746c381fe1b0a688c6d923e1340e2f791c09a030dac40c4cf9834e425a67bc101015933b60cd8f5c903b039c40e4ce186c23c4a631c6d718c5332e2fe91768e8316a43a04cc98daa491a663c5dd1e513306056805719391d7e660808b011e22b4497875f126933162218cc387b6136a660c8ad03ea24ba65fc01d003e09440708442997b166436e4c9d80a6136a649c0cf01a20944018844298e70f9c6394c9189660aac0714c899e660bb2640c6a70e7205e263cc67306ad31d60fa826698e7136c638c12d05e131a60e982228ebf099c3af914898cb0b7c1964c63870a49c2630c1ef0bee45aa62dc2a10451315e016801b0409315634490da98a70d641af83631e51312e1868226988b074c1134c418fda30fe006840c987b03c436e4c3b9f0a01ea61cc101016130de12a8fac8dbb408436e4c358966069c3648548986707449314c318a7e1442617c35d04d63c5a616c0fb2235308e1358c218b1e07541014c1b81da124c7ce4c198cee40d460bc56f00651a5e33d869698171b6432d4c09879e11342154c0787320d841ae4c058b5a4a025f1c5df23a124c60ed8f26912f040c043488d895614342a44879824a3f4a435c5ff0ae210e42f1485d803e04d2429c1a307311d0e125827e8e8319c47b482a104491b6e7fc81628d8709bc23ec0570155117e1e6848f221e1c1417ccfbd081909ee0828086841b17d42be41c78cfa157492586948273148422f411b8bea3afa08cc5992511008e036806b0236008c10680d7019609ec08c8139037e30ba09cc06d01b6032c0128017083a0be426781391b3610140e384d510f10be620d841d08fa035c065806d05f201b464984731b2d11f685f841d00da035c06582f9837e366a08cc27b00da046c011820d05f2046420d841d0e8211f436190bf0db51b0e0368529222e1b0c2398cc502da3622361c06d0db511f63a0847d09aa11e409c447da17e112c0aa80ef083a01b406d80d700de018409c8da908fa11bc63986b51ba636dc048849507a60a347e186f50f361fb42158185030e13cc6e38dd50d8615223a0c15501de107401c806d01b6032c0378025002e133c09c8da9080a15dc2c78d9f045e072c80486f70e8205c40fc90b11991046608d82f900da01ac3a1806b023601b40378c3304f608346328139187e13542478119193a24dc61a828d10a601ac036806f1866009400b84050b1e30c4116888c90a7112c23e86b510a603dc0d480610daa31bc49e8c7508170614422427b8236083417c8c9304f6106c61d806b00da1d0c617427b992601b4035811b041a0be413d840b185d1d0e0b88c04881701ac08d806d18d230ec602427b992601b420e827b0816366a36dc1711991102e03681711876332213dc03900da036c065806f099e324c225840b04f61b6c6c88cbd0cae30b40738d931b1e08cc12d828d18311b6e036827b00de195c61686450db61d0c11782331b411d0e0aa80ef007201bc03680790dea3e540b88cc1188a332a36dc06d02e232fa205c06d192601bc6cb8da501de055432b86451b663734118828d1f86166437a86fd1f2a1dbc7d188411b5a0d146e243ab8e0a1d0c0fc413980da225c20d841d1b95046e106840b083a046c42e82f902a204b409c882f09b61fac1d586da90bb0be408d812d01b6032c383c7b9099d102e08d82f9025a)) (q (ReplayFast.packedGroup 6 0x3c74921494b929635ae29185251719252e92382df06c61a7421286e710223cc43c9894b1a9a08ec1ab8367073e0ad413f828303ce330417880d1025a33124a5d2470d3a20443c988390e6e1a9c16f8363013210944a58bc11ff2356c89f81b7047604b404d83a5238e136c15a868f1ad6306296ec1b724614b6e660828522eb149c7b2c05d00b2136a3eac5310faa212c68b8f6502be45d296bc6030e994b5679890e49aff35fc1284f7f8be63dfa6bbc603088a111c25084ad1aee1d32967c0df02d133c622c8cf09eff14c47bf52c78c0e35da95fc6050daa41a490a836725773bd415a86ed8dda1a5295ac6030942119c224874d0ca645526e4cdc9212d4a9e33e8fe09b8f19ec2f78dc7212d4a8e78f8f56a5370b7c1af50c986d64322218c09901c2037c218803307320b9c1ab52978a463522944c68d24c53dfe84b8f7f246d4a1e2fb8810a3ab180c8ea521588920f6c01886050daa009404c90690d960e441c9867304a2038c2668c1b0cb60d7407f86b3091131e636a836107061b4463c84ad0c664854224526f9dde48fa935c1f51de1498e11185c29aff15a46bf4eab8ef63aaa927c6b31d0d492e3fa8794a48f17c42f78b92a31f0d9c8c752378c221a0435d4c2585ae309290ac03104a147c60db8774a3ab1d348528448a3a700b41284da59b4a39ee16f835d1cf605a28e6c5f314c9472e3569064a38f35345c98db117a13a1e0b48e8706b5470630292d90c0e1ac435480990da231e425686331926038a8dbc23b232146ae0f989f2a3531a3c04c9191197e078474d8032a33b467435a47fd8ffa20928cec689232f30c41a386cea31b157433e8ebea2d71fdc8b5518b85ae1a1433751478daa451a8bbc7990eca1dec1d2917704d13d7e1b38f5ea303209c7b082eb0cd63afa8bbc17105e145be2fb8d4aa2d306e4433516185be1a3c19851498d2247ea89ec1091db60b4a72ece5d1d5d44de89b877705d544de2af87f70afd446e0fa86851d7d441e3a691068ff311843fc8582a22f3cc41775107a14a110a880c055016543de34e8d48a1eb07d473050ed8be242ca874c1f521cb0b5c1754c5d98ba1a9a86dcab3212e2aaa86bc69d15122e745ca85f321671f3c4059096a16307d417850718bde41c23a6c031003e1d32852c0e101a2419284bc5610c22173a849c09f08c1424608682d2922f245c3534aa386c20b7c1be8358950f2a8c2fb85f5150d2a8e55185f9171d41c62f985f1150541961698ef4a09f3af4133503b813e20e43e084608e9b0f8c1ed874ca06301540564f8f9f463e3c1cc50279ff21a9a810c1b7206d40262f78d489ff31dec3cc8363036e3e2c1d282d5056a3ca41754fc386d640da7dbc1f31421284e0f98a129f5b0ad413f4fa98be217bc5894fa3819e038416384430506007c0564f8f8db20b3477a827f0506110c02a8031015a033c0808d77202e18f23bac36b0ee93e2e39c8799036e0d8c781835702be0d9c89f83a301360ad41414f778be217bc5c24f3f8be217bc5c84f2983ce09fa793c3e31e3a110c00e81d901a202b41424f1d87c615d278bc3a10c1e0d9c8344f13836e3f843498827105e1cc43f5913f08b6156277ac4a1095a196a771c1670a213ade0f9916a99c319cc6704ea58942110a74fc09b050d2cde0e38b369d3b0e3c34586ce9b6317c46d84e9b85be468a74cc5f51a953a4e1ef84a908853a1e0b490d698f331e43674e7d8bde204273dc2df071a0d5a73ccf031cef0d5c0cf816891e3008c4784e6586c63992739d03f1cb607ec13f4e6da07e399e13f81e71cc1399623486510505398e72e8f569cc31a742af85ef1cbf3bbc2bf4e5d85ae4b8272dd03f0066392e05482829c8f1a742af85ef249d390681f919d01c5333e046808b0a86479c2cc8cce9c67158c715c68d0ced306e0668c1a9c4f06dc0d789c89c4b19541434e239b5a1a4a709c69d1ace1b9c32f913a9b3306c44334cc3813200cc09a8cc28283005c0a084718a560914123847106c61ad436a8e0d10a700947858d9910a53836295801f07fe02a4705c44909961222429c13510a53666785802f05ce3694224928d1ae7037c1cc48538132136c1ed803305ce04ac6d28853251935768b7855291eb1a2433b414191ea005c705835306c6091c1228025047636240a081950386306e0b480d1005e11220a0c52b0282382c60d8d73084a3534705815f004a3c2c295809909b611941ed8033024a13c48c38679067635745df8b2715d227245e081af1b0935766cc86931aba209c3e9813113ae345c4e14d9997562f5c5798b330a623a1a6c4c24706c614ac04c83fd09b6048401983e30b2209c46cc4c1b8a5605047058c1b09b635ce09081349837382c0af80251e160264212844b04a611941ed846f089200cc2568121024a13c48c3868d067608ac60d8bcb139a04c46b94c1b9b1206dc6ae8e091c2a38747108cdf1c3e04cc03382990326306a6c4cb3d16422cfc6c48d169c17006c00f816901be112247ac471002f14ac00b851090ab1b5442a4017886610dc11d8099084a059c6a980170a5623d41fe92ea9207008c48148d38046234a6c2c36b1af523d647e8d4d004623d247ec02311f9354e0b3824706c614ac6a98033014e0ffc24484db021a36126f5c0df0299036606c83a4804b00946f54e01847635326ffc5ef226d) (q (ReplayFast.packedGroup 6 0x37245c3401782e61a74451801714cd358e301816506c6354c7394a678a4e0ff4484c4db025a3712030c6632431005e0b988a307fa171429384db025a14440af85f300c2005c5338a631ece209c3988177036225ea00bc5270a2210cc21b860302ca3b8c04c8363002e234c73940618be6149c28888a302e60ff42e284db025a180c0af806119022424471c6d511c61b3a640c6710cf245fc34981e71b5924262f989090cf61a4c41387311ab605dc0d7898292132a7c5568d5b1a9e3d9a030c5270a2210cc21b844b0c0605940af8ee301320d8c8aa80170daa39cc03088f10046375448448a382e61a74451921c962b07ec58a4b979ece2cea58ac2470509237e33e8bc69147149c30184250be217cc4518a5f06c645542e286d5115e2c6c3498b150c22149c28881651dc6209c41288071d6236048e4823b06ce0d5c33982df029a48f2451c5f30be2149c288860302be237c88388a315021b546ea8a8a91bf17c43018527084a0d8c8aa85c50daa22bc46f8b8d170e1a5430885f1104e20944038eb11b0237cc8e4823b231e2b5246fc5c50daa22bc293851102be45141f548af8cf619f45cb43eb8c0644fc6ad809b025a358c26d417391be0fac4578c730a462a7459581f511561e4c29181731fde28ea0b9c1f50a4605cc0ba82f10eee1d8c9198a3a98e7148c5df48af91be0fac4578c8118e643d45354c73884a149c288844b02be096454e81f50bde149c34e86e71e621fd463942598bde1a7437388391c8e35343fa8737052e44fc6ad812d0266136c1f38d451a0603b40fa82591fd20282640c8af0abe17bc46f83eb084a320458c8a6b013e07d43fc83ef16193206457855f0bde237c1f5842519022a745c581f5013e1fe41f78b60990317bc293851102be1a747c781b71022391c3c98f16915f237c1f58aa50be62ccc293851102be1a745df88390e6e356c09889d48ebf027c64043eb91be22bc35284250a461d7c1f58b268ebf22bc29188df0d4a109473383eb8ebe0fac0fa921b1157149c72d43eb8abe149c4558a730d32209c3f98f61100e15fc2be8dff0b9e07ac0fb83e707d60a5c26d823f025a1d6417682db0dc1399e46f8e67115d3d6633f8c149ccf148c54b8e671cdb07b451a4e678a461a9434c883122ee0ae451a4e5b8fe63d84639cc731a05373675f86631b99284e3468c18915f237c5098605115e390472d8527084a391c307914721ea352c5364e5b8d3a1b9c4148f67165e33246a48b349c8317bc8e648af8d3a4874302844b0a4e14440af85ef0be622bc7208aa71baa2a5a720c6d5233937560db867b0d26209c41788310e621fac3cc8d5b227e154c2ac8f4b0266124429a80ed1ba9284e46f8a12958719e47f049379072027c39b87c1126d284e838869d2439252e4148698928b1b5474e493d813e24de230817b11cf0f9c09684da91bf149c288894b11be239c3528523086610dc303836302ca149c04c8937177e354c81f855f050609fc23781e709b604b4496d21705e1239e46f894b086610dc303852706c614440b2815f1dc602640a0892d1666239c49e492d86c624b404c8937177e24f681f8a12925b181c34e8099125a17bc813492d836e0d8c3038945207e396c14182e501360d5c89f83670e6e3d6246fc94b0a4e144477188df0d4a148c21984370c0e0d8c0b28099125a157c4788d53207e396c13f81e71dd619e475f492d886610dc3038165013224b46a98ac291bf252c21986070a4e14440b28141127a181c8aa836311be0d8c32a8a138c0e399a46fc60702be026446f903f0506026c23784db025a459c34c493d8a4e10cc21b851102ca3b8c509860722aa1b541b1893d248e2b0e3038363013224b481f8e5b1c8209fc17281e706ae0e2c72e8ae8927b181c04c893d1cda2f02509c6071ff220c434c494b8c0e149c8aa86d50a22057c771869d084a252c79f8fa314262d04599855f1ace1b9c723823b1e621fd43088fb71672340c56183e71582136c16b92289f4714942918b8a94273cfc1b1842514263e3c34e8bcd177e2bb46a6891706d608ec0f38fad1d913e3e79f869d10221e4c41c87eb0e6e06dc6ad81310aa627844ea8e470d720e82509c69d1e7e20dc40286a7084a0b7c509823b15863e2c779cbcd212e2f12561c2df06c6149c3478e9b0cee110c2b780d125b63bca509c69d106e20146fe8d4d1b02359c5e7855b2341252e4a58f8f25c21a74303852722aa3e3c7d486d51a921a7459a8ac30dce0b5c7988a1305d53e3e303852722aa1b547c78d6b0a4619ec2928ad505ae36140b98fda8a970dac7578d85104a152c75888189e4f148c7934f8f8a4e14440af8f8f1f46491e2f78d4a9f473e8c7bbcf771a953e8e33d869d036e36147898ad69f1f3a4c303852722aa1b541b1851102ca1a7421292470dce20a478e8e471a9a3d9c307823b1f463e3c1ab86730cea0b948139263178d3c767578af49297252c78e92e18a4614945884f1d8a4e181c4a591550daa3c747d48d4a9e3b2c6c59a8525142639824a5c6070a4e455436a851102be3b8c4a5867b1e3a1a942918f270abe41842928a229e4f14945c24f1d8cf61a7478e8f771fc13c762938ee30cf60b7c2938363013206dc78e868f1d3619dc221856f01b603440198cc122ea0a1c15a8d8a9e3b0b7c1b18f1d1e4e490a78ec2df048e) (ReplayFast.packedGroup 6 0x2e92238c6051c1a00946c484709c27372412c80170d3a237c5d58bd7177e2ccc552851b0a6206dc2f9921e9c0301dc0ae4dc785be39ec090835c97a32e3433985c324c624c4156835a971b0d741ac82a904a127b6250844907c6490a42ec02f10b9096600b82591b92111425084ad258e31e44f64b2f8ce61f52533cb8d0a3614845c149ed9b9235dc22284a1095a4b1c223803101c209441f1802f01be0d84785816915460d743399263165e372425084ad258e41c434e842517a243d45338e611b8e07cc4f64bd18dce20a47ab86950cfa2f42597d0711e4e157c5974dc98c0a14ac4444db18cf607d47114b8d971a14745d34ac3897a1542406c5f3151d096600b8425101a17bc2af8259088a111c07080df1b7600bc0b48ac306c6330c87d86731c023c0a661ce870476359a561c01704b2111c017844501be0f6c0188dbb01c220342f7869d04a2330c56190fa998717bc34e8e870d66242212cc52b0c0a20342af85ef002e096436a8cc91d3a455459786d50c0a1094723860f214a4852597c51f0a462a34570911b17410966295855f0bde15dc34e8425165e359c11d82591aba242259ac36706b5096659785ef1a962cd412c90f514d909662128e470c1e17bc34e86a70f32157c6b3823b0a56181422581b71e960e941b382b504b224240af846506b61ab432d4b35a1ea2a7a597c55f0bde147c2918ba70cf64184516480d802e00947858425101a111422380df095a00bc1f183db02d22cd430383631b76330c36a8cc921f641a477a86730cf20d9c15a8f03185e08ec2c886ed162636c45974cc381be038401783631d0e08ec6dd860707b60f8c00f8031095a10946e48cc30d563bd415a8e130cf63ddc6c78b1f16263ea42988d671c8319a47634e138062471c74d92889b9308ec6dd8607084a17142c881e704d63bd435584db025a384c2f888af1c4536ee28f8525172f148c5bc4b35901a111c017844501be05a400f803101c20094128893d21f619cc1ae86b3198524f62238031088a0384128802f01be034474386b12395203678586050a5620348aa86d5127a05047328b97166a35746d2cc891fc935761b1860507b611bc224828501c2037c62b8e8699133d84398852b0912136c04d812d05da05ec16a815f1e05320633a8356966b0d8c5e08b351ff220c47578da515e92e5e302852b1cca455436a836307fa1714244809b0caa09fc0f384db025a2e5c5ddc67b1c452e5e5dd82f10ef21dec39b883102fa06dc5cb4bbb978e0bc47b18f66927b1094352851f0a462e9c5cf85c51b922e82406c52b0c0a1094406893d0daa33248ea86b5177617cc7208aa10cfa4afc256868906871124367834324c92eee34e87cf10161b9c4148cc91776320430785cf0cbe488a640c6d521412eee7b38bba927b203421288df127a19ec87b85f31c822a3c54b81b70a623572535c2df248524f659a8aa7178217cc34e86a70f321b9c4148f31036e0e9478e82df2486156c75682551acd203628f8523101a2e7c46fc52b0c0a47541fe92b50e9a1ab4244844901c2034406f8d7f0156006c743480d8daa47545cf41738a4a24da00bc1730a4e14440b2801711120fac30286030c0e17b434e842511be29ac406855f127a1b9c6a6823b2322296416b89f103e6203a49ec01702e6149c44485ed0c0e180c302851102ca0fac46f880d14d643d2407cf310fea0bbc4738582901b29ac29385111112181430192d90c0e17b40af8ee3084a2a945c8809f101a425c5e791a915e6275416b8131191205ea406c80f101a1ce43e0893c94d7149c44486051f45237e2128ab3173a2f5c0fa8525013e157c3fc83ef16ed05ce00b817311be149c34e88890bda352246fc5270a22059444483eb0c0a180c96c86070bda057c771869d084a237c53591a90abe43d452d867f20c227ca535c8890c0e17b4533c69d0dce20a487a8f671559237e5c98937154d22ae1ed88a380b610120b9c5270a22059444483eb0c0a180c30385230a4a05cc5c643eb870647020b9cf270a46149454081f50cf622ac8b140178a4e14440af8173002e228c7d18a670c06455436a85c5084a29ac1f58b190be2237a1f5c60322aa1b542e283630d3a10941f587350e5e1ce44058eb10d4e17c45ce8b950c2236046f991c90476463c56e4a6b8d3a2e2c5e290ed1799299e301869d084a441c36a85c521ae17c441c88370e6e201477990db11be28f604f913e91bf28f459c48a38a4e14442198437002e05cc77180991146240c6b148a39146109446f85270c060ff426d812d0b8a14445358b390be6158451e86d5228e238c74e860f0ce22b042e7917f05ae20240f39116947b1a748598b4091bf149c30183fd09b604b4288815f1dc6109446f8d5b036e1ce43f78559096e28de24480530269237e2e286030d3a2a742f985d311bd228e2938511086610dc77180991cb6148c293860307fa136c352812d0b8a109454e88a31b76237e5e285610b9e299c77948a383da28ea00bc1730a4e14447718099084a005c45184370866396c293860307fa136c09686a50a22320447185230b8a28dc41386930cf6237a51bc5c51ec2201c1788a3d212e2a640f68a36947b2a7c0f68a3c9cb7358c29188f094cf183c8a348a38c06109453388a3220d299e3018527084a4554451c5c50daa35ac35285250a46))))) (q (q (q (ReplayFast.packedGroup 6 0x181c2f6842501b6352c5588bd5013e07d43a8812d09b60f9c23087f90f7e19943e7475182f60bbe39987391e621a9c33382ee81b7352c5cd4061802e06cc29380610daa3a7406d89231992149c288815f150e1d445e98b99167a2f245578fa317b22bec0fa8a3d0aba0b5c40787328ea333243af8a871992149c288815f11c604b466284db095a43ec1f390690cf235f43a8475f97122ef454d8bc303ea157433e811a81b7180c8aa910680c3005c0d985270a22057c77180db0ebe01845e98b9917be2cf45e48fa30bea1a6c41c8737038e04c44ee40618a4e144440582530a4601845988b171d322cfa030c52302be018409889df0d3619ec78989191ba9018629181c71b960184399480b97962e245de869b0cf617d42928fe08ebf005c2938ee30a22057c0d980db084a2a1c0b9880b17322f7c59e8aaf1f461a6c3af48e38a46214c0e3817b162e027c53448538e661ce479886a70cce0bb2405c425002e149c288815f03663b8c06d8a8702e62a1c293851102be148c4058d63167d202e2918d4b10a6456451e8ab082e72f2c5c48a9b0d3605ca06dc5270132180c06d83db0806110c47e803301a2330440583631629202e06d88fd07b6026420180330ad20b9433b867907ce202c5cc8bdf17922abc5b98fa312a5202e40588e3162e29a45858b3f0a46254e25e869b2469238e34988270e62148c4298f13147a1a6c55848538a4628dc5cd480b97962e2454d869b0a4a17e490e40db8c06149c26d812d10a60d8c8aa88e301b6202c4a940db8132110c06d80d1198227b40fe81fb006527b63018e249017171430183e30b22202c0f38bba91c7180c5e58bc9171219ec3498e230a4a209c0f3873102f6195474f48538a4e136c096885311c6254e5cc8b3d16e612f44a948e38a4e136c09685c5101619ec29384db025a3d5c4138e230e62071c53481ed141d214e5e58bc917122a6c34d85250bf237120d9c5270a2218140d9868911c51d465988a690bee2cda0e3c5231ab506ce3a880171b92149c28888fd086610dc2258ee301322cd40d981c708de27b41f385270a22057c5238852998717dc60d4a478d36148c5238bd3155e17dc9354a479ac628de33d81b71a961a4c41388310e621e6489f83a504be22d46ea49ed8c0a05941b1903f1aa60a0a429cb3f17be148c34c88270e62356c09889de838f149c77187510c0a28da0d9cdc90a4e23f421984370c0a02645948bcb17922ef433d8695104e3d840d984db025a291a0d9c67b0d2a20943be8eb1104e3d843f98935086610dc04c83e707fe11bc01981c905ca071c5e189ed15d60b5c6c290e51be6340478d81ab036607cc24f829b0411071e2ae81c70b0217dc0f388531535291e3028165148e0bc41b1903f1aa63ca259ac5270c0a0ff451bca3709b51d4600b85270a2223f4219860502ca026426680e30ea218cc8a347518a4e144400b8dc911fa2cd423284db025a12dc0af87510b8a330c6a7852312a62cf46b1cb3122de29a24a9c52312a5353e59f8bdf17aa2ac40db85230bee45640bb4cc3948e2f2a59ac433086e181429380991aa639923a8c465002e026421984370ea2171a523cbc9177a36c454d485386c6354c142480b967e2f7c5e58bdb036e3d9c2918d4f02ed1d4629384db0a2223f40b284cd01c63b8c6b1812d1b92149c28884cd1aaa3b8c09a91750c8a42fc32b8347069a0acc1a0820b10161d444298b3d14d2283c0f68bba90a706dc70a8e210d72387a3a8cb2917922a6c51c81ed05721d42405c341167e2ac45e589df148e06e48f543a383ea07cc4f44259826206bc3ba4017802e0e8c2228dab04b11d3601786030e9a05a478146bf8d7e147428d8b8a8d7f2e942908b8084b3005c1d18445095a128435f92c706c6111c01780df01c209642128d891d0e08ec4058d4d1e7e37ec6fe8b91177e330c2988e409017005c1d18445095a128435f92c701be111c01780e106c63a1c0b4860707b60f8c00f80310b2209ac32d86ab10a51afe00b83a304b2111c017844501be05a46c492d71e7e00c4070825107c612b47858425127a0d848c88bd1166a1a743e7880b21ea436a1d1c01704b2372435f86050daa14ac35a915523aa109466486d51d3a362472d85ef0c0a1a7472388110c1e1e4c90a90691dea0d9c15a90f51dba2a740db83a29cb71a745528bbf16662f3c57985f3036e158440886e71ace1e4c79883a504aa4392709cae516460dac5dc4c1b83ea245a59acbab17ae2efc5528f7f179d27b6347856f0ced1afe6e4852b0c0a096400b869d084a362470985ef13da0d8c0a08e651aba136c244812d1b8e026c6c486e70d4e20dc79887390fa239cc73d8e5b0a6213f468b866102be2cd435f49ed884a3624723860f0d3a17bc37387f50abe27b48ae8dc90a56181404c84db1d3612240298f750156033c60d80ff0732196c3568f369d37128442e84489cf73d045764e739e822b924f6c4251b12353411d8e470c1e17bc34e86e70fea27b41f38d031ccf07d40f989f093db0b7c295860509b6371c35689ed091243c432d4e13802e09646c486051c2605046ae83631b9214ac26d812d1b8e399c5eb8bbf166647c45794e6786c614ac6ae84db1b8e18148aa8e0d1b92009432a827f086307ec2188449005e04d272dcbcd1b7a2d026aecdc907fa35726c4c5230a3e) (ReplayFast.packedGroup 6 0x133a8acc2af044931360338c4ca2af14848a3c4bd0ab14516119822d18d9446e34882e30ced445e296869698ff39249508c7ea20f1e0442550f7824619da72dce5b1be543b61088f1aa1b7074469d50d7947608445e250d58d8e19da852c37f21a924b60fa892c80c307d40305097938a14744e05071961a0fbc58c5069819e03341cc4e2d9c5a38fc2e68e3aa0c3157c2e75027871e1e0a7fcc36b073d131e7f684c69fd30e4431986cc948f0e4452383569f6f1b641e34b379bd62cda7d6c51d17110096012857e982f1a3433b856d182d3ea61fb84da9eff17dc7bf4f8f81ee1c2a7bfc1f50dce39ce3fa8f3105e20bac096866b1ce6136a7bbc5ed11113d6e30284889e9317dc2f78aae9e8b14c44e24f2981f2131278fc6d50d9d3c760fa8afc9e2f1e6c3804f138daa1b32779c6d524e13b7607c82911d853a9e34f8fde984b19fc6124ea38daa3cea74fc1f523553a6e0fa92d49d330b9c5c6426583ea0ae41324e7b8cc2205a739c3e70b051f963f285529ccb340472dcf4521c917462af85d09c8747845c64e418d3a49ba712c69f0d3a2a42710c7cf0abe47f2706cf4f23260bb2705c2110b3d37f60fa922688bb462422e4a87a0e22a1a6fdc0df099d37ae25584449bab12842224dcb8d3e1a745bf4dc5897a45a26d8c9311b5b0c441ab4dab86ba45941ac4da59022212435d4ab187062ac26cdc69b0d3a2f7a6bec4ab0885358e0ea8aea9abb14b43674d5b83720e926a9c689141d353e78f869299e34644498893786fa24da46fc69d11bd2bf657e877b05d6199c3318fe099c333842f885f3150133865c485f91535331616b867f0605330615c839e90c7008c4314c9b97a20d5a644c67b0cfe19f457c4c7986b20d6c04b8bd09837025404b835a97a30b941738032975f02448da4b3f8ad20792558c35b06b2025c3398ab0966f3c2c2228deb09e12cd66708a0e962b1a7c34e8bb495fb20c48ab4af19c16121a575c29f04a12ac636b83831e6e0d6c523c2ab0d9928de1ab8cc70ced283e36b83830d9d27b61ed844293bf0b942b4867692a7254c2f885f31515254e55885f9173513fe8be84fe927b24f42f885f3151124f655785f9173124de3488c6491fb19b447e491983da0baa484c5690ac64a0a47ecf5b09b5238e0f38fc68ee73bac0ff46bd85ae1af43b9884891bf1a6c34f8bb6901f0b7c1c7835890170b7c1c783568eeb07b4872475f90221d463c983a48e9b06dc238c85302f9118609882f08687096c178420d87b6111a0a0c15f1545046e6e2865d0cce3f6a030d1811ead009633192c4802f018401280170282046c5e480db088e0f8c5e98bb5173217d434f86e71e6229ac57d8d9b21c9046e0a08061004a111408d801708c236ac00b806101b608345db8ba91d322dfa106c01700c2036c22383e30d3e08345cd8bd50bea3f8433c867f0cee0b7c57e420d80c2111425684a1002e109406d92c706c60d0c1068b170bea2cc2106c5311eae2114413882906d61fcc7b087d30faa13f416a82df0cd20bac5788adb0af608321a1c67b068511865d18bbd17121a7c2fa851d1fc219e433d90fb1795050608d860700c2009422383db07c6111425080d11e16005c2c88fb108c205045da8bc917322dcc5ef84bd0a623a8c753841b193511861ed860707c6164406f86d521f63bd4339826b0e99050622284ad09424b1c22383db0c0e0f8c2c881e7005e05041358ef50d56136c09683eb9b5a1a620a0c36301be0384743411b80c20094223801f0062005c96b820702362a1c5e480db02821b5474e8bb5155e2f4c57d869f1835050622284471792034400f80af0942036c5438bb5155e2f4c5cc8bdf0d3e07d4935853119e2390a08dc025002e018422392d7150e00c422280e104a20f8c01784ad01be3c2c0a0836118f246441f580db02d22f442308bb715222ea45bf8baf0cf607d42ae811a88c31a7c40888271a963d9c5ed43eb950e2e8c54d8bbd17122bac34f81f50a3a245a0a0c025002e018422392d7150e00c422280e104a200bc25680df02d20504291893d0daa43ec83486730cf20d9c1ae86b125762c841a1c69f1fc10506543844700621114070825107b600bc06f8ba30d3e36ec3af89091992493a06dc5210a362dfa012c0610a56181401286d50d6a1b5434490fb0685009600b80611b9214ac302802506c6036c5e48d89167a2f7c0db81411aba136c0968dc70eea2bea06dc061004a18146e4801706c614ac06d8523028239946ae84db1b8e0fac59f8afd1ff210c64188eae87d7148c3028da481b701840128605002e14ac5d18bcb0a3e19ec0a08e651aba32248b14025804a005c03083eb17be2edc5e58bd501b62ac434f851b10221b9c0fa88271e623ab21f5cdc90d360fac5da8bc91b122abc59e8bd30a6206dc2fb921e87d737241f585230cf6352c6b18693105e1fac23085f708622a42230c523175210c62988f4887d719ec34d8ba30a3e2a6c5de85f71fc100960308dc90a560fac36a802487d7248c8ea40258c0a018429583fd1b9200941f583631c1a455432a847109b609fc6e3843087d7372446f41b3a426274a0b9c1b102ed036e55885f717a9018600b81b300c2149c288816511120fac30385ed02be10940b980db17322f7c5578fa30d3624da06dc5270a22059444483eb02be148c29388890c06)) (q (ReplayFast.packedGroup 6 0x49fe04c8097012a0d6c3598514922704c408d4911a4fe244c28d8910a4ff1474290891ea41f4d94680506d81aa034c04c809520d9408604c809724fd375e0f3827c88c7027c2314d378a464082694d20f1a51337666e8dd702de34da9dec1b70ebd4eee38293b99f7a4c42419c2df1065304e04b809505be3c0a17fcc1305fd35162918d44a76f025c04a93b5871e4a6a9d9c097012a4eba9d8c097012a0d8c1ad53af86c20d6a825d04b1a3d4eb60f98bbaa7571a742f8852510214ea61b1826f05460d740cf80e2a74f1a949b853a586c64e8c1238c9aa74700cc0b38c789f5b1594017824b05ce22448668f03095a059c22040db81b63eb45d153a1812e0264866539f84960d8c3a18285273b03fc056539b8ad207ec8bf539986aa19da850c53f21410b6e16d812f05d94e5e2918810a72b17d40124e6d88de44a21d1c3a31cda2a5a9c9c66b05d54dd62fb9374a723004c10c538f814e0a1a3cec7a50f394e3623b9128a717063c43453898aba47fa9c3c0f325dd4e160ea9320a707005c2874e418bde39029c0c54521f54dfe0fa89d4a6fb1a3c19a4e0b8d0a382a9bdc19520792cd60cd8195166928de1aa8a36a6f307bc2ca537783c209429bac1f500490c7633b85c31ed20c7285dc01d21750c76156831d04454dce02980b2a6e307cc01252e989664ba29b7c6890a8e1b3a950c1a125414db6294850ea6d70b64176536980c603c41459058a6a34d34119935080c319ec2fb8060a6c7149c35a48578a62215a057c6af0d660a0a025c04b015d4aee2b592baa6c34da49b093629e0f096c0758f068a23048428851238c4a448a9b4c17126c54d9e14c821a997b127465e4e7b81ce01f235dc5311d621f4473d86baa6cb4adc918536399be05ac669536182de376a9afc04f0ee523fe4a481f511790eae2e688fe8083010412d83ab1929488691080e2a69b00ec9a6535d807601ea9add12f02691d2e118874aa6b308a411283191ed14d5e0168134a6ab12ac93a535383b641729a8d00505791cee147873aa69f16a433b534d846601e29a5c03700f527b625089eca693027c4c4534380364d0a103c05d00660fec1035347811e023466853458b16081a3abc1cd04aa1d5a9a1c02f08094d060a78cac9ef7023c14582551ef51e8e3d18708a67f076c1538222a67b040c0e24b2d801a004c10449a9a67a2cb40d889a8a67b06dc0d789d0a6771d048f18590a6730f6c6be4551893e124c2a8530b8bfa4c2a995c06500ce0c1a83ec60720f9430e183932b00ca430a99bc43b2255460615782289863149c6184025a302197c0125181a3021a5299ac0f1258601f2999c48d0989081e02e8206a663148c90f532f8cfa184435d532d8a2214541f18d7ca6570c0c183818f1f914ca634486cb0a7e4c9e2558440a64b183c96353238a3e20427dbc365059a3eda990c05d24514c7e3038888a63b01b463c8125006540463419010987b0a3461e531b97a617d45cc501d80c6407298ccf69044d4c5e2da8ecea62b06444345051820e01ac0d39050a627025c15380e2a62312541e9840ca61f0494427530d83220512985c5650bc94c2631385e4a60f149c2884d5d86ce3572982c0f100f94c0e2b58890a6031fac46652ff884a178a97ec5df08854bee16b92eaa5f317e46a552f78cea19c41984c8798da166464352f58a4e143a8a9c36322a54bce448824b190122463008890a5e316fc8ac4d31891e34c2695c2911a55349e0c58d2691d7053c47552bb8bf64aea7f4c6d51fd141862f790608ba317bc2e84d758c1a35d291fc5ef247d45fe304917e8e870d8c3a14c9581d6325268ec5ff1a394b2603392c8a2431a7c27b4f87853a3e1a7d2c0651f4921ce0c2912089070194439448189061abc2404fbb8b32475c7dd821aa5df107c01e807a8e971d2c37d8079000a0862671c1531a62107477d813f0022000c67152e3811a4b8a1a1c04f1ea90b2e16582618d42097c13087508597204437387931e620d0c1d242c585960b1407152ed8a3a1b9a31dc6870c761b32523c6cd0556291c1ad812902d1401e8038694a5d704c47ed51398c6244e2974c2a5238523360db88cca5cb46441be826b078d4b6e0498099090d4b664ab90fd08fd0c5618a8676815f03ec0574b09961218445854edb819e3b6a8aac6030caa4552960d1450cb54af60cc8daa86370c6c33b4c1da57a31649608c1ca5ab0ff424452c5882e152427852bf87f6136a95dc6250bc94ad62fc85f3162d48a604c9228a543069c1ac528986820cb2937d163248541b68368512a4d74b5c221526381c2498a6fdc0cd1bf5498e06882d2a49f4b5c224524795460cf291ac19d024a0532919c0cf01c2133c32d512f805a44ba914c3db006548661ed8ef508814856223856707b616423c6c61f0f1e1e328fec2cd050d47ae8a28c0aa3c3173412051d5857228c28e6c5f91445471e1568224a3830ac431e51b5895e105a8c1c683230546ae21b847e97c32f8462c51a99afa1452808d0e52022460a441c02318fe220a515c5f9145546862cc8a42a33b1a446d5518f943a28ec25e8a28a3131a3c8b18676a2fb00e403d4dc58a42371263fcc7f18ce4a8471451778572098a8b7c4df1dd5459e6448fe0a2c70b848b1508f80ae423a8b2c4e70ced451606780d10c7931fe8a28c7ea2c70b8c019515d894a) (q (ReplayFast.packedGroup 6 0x3f043a48fbd2902346c20a8077272152062cc9482a8df515c0cb81950332327c6508caf28de329ca40883aa9071394659546f82a6328c032946f290303c4079943b195551be0cc8caf053a066c65c86b9093e0654650808d02fe037482c87150f121e3c31085930452479c1798d2719513ad6179933f19520a5c04780dd0446074c652801d0452033476b8c031d6a1274a37547f980603bc657817f01ba018ca3f82f318d24cfc1148ca5195216d42d78233196632ec655849d28663f2c9ae841d287551fe60180ef195e0374a3d8ca5046632ac3238cbb053a51fc65985b5044a479c65493d9011e32e424f8d68a8ff05fc14e849d090635a4047947d801a32a420a859323cd51ee60180ef01ba074c93e91dd1966164c2d78cbb093a44748d38cb09f6b3ed46505479a69a3292a3bd33f011e32a2a3ac64b195551ce1798222a8e303cc80e546f8b6a32caa22c29719760a2c65585af2889501ea038ca8a8db0a3c14e8cab197604342539038a03f164c80f546ba67e32a2a34c2a123c608a4a188ca48cb3042432c43cf891a0f3c2165467803a0892a32c28d28c1518e3228cb6a8c3191c655545f9976124c07c85930512139464f8065031e41dc65382a71952477c3f086210d72514a83bc18f00ca0bec7ff8fc10dc61d24007821c9fff00240058ffe9e0b03e414482ad0552329c65493fb27fa32946158f0520ed517604781d107824a4465282311f62300aa2dc72702c5516665d9457893a127ca2accb328a7137465c54519fb21e2c1799124a89f060c0c28323993e0c8c657544d8516095415f5449821a32dc247849124ba32caa22c10518060424651810d196e03940679445194e5124a238224a8973e147fe544981ca0414601810d196e04246519445194e033ca258cb328920892a25c10919460414601810d196e039467154498062034420b5447891e124465993d919715116047815303060a4c1178c291d6a22e41798491092632b46578cb919760eb467c544382a651060a68c9ea3270a2c8c95119832206340c38c9f194244646514ed589223b529f1ccad1f323292766d3e31d9950fe0078218a87b195c655543b8cae32da8cac5b5232a105aa1cc01901923b5aa1bc06b020a038aa1ac185051e1fb2a19c08f052a3f02824c28d052632ac8248ca8a86308bc6568317194d469681a91a4a85f01bc9a68079194a00d40e9803d006640d4658542d995a0c5c64f5429a84a50a2a15c18327fd50a607b8069091a024413d8cab26a64ee47e0818703064ffc65c54278c8e32ea9a9c28905160a341488ca9194e4d4c65d54258832508e9428cb0a84308b40e5828d091e01a407c80d1096612b465c8cb50122508465181871f823ef49888419222632c2a10c091091e01a4a0693110f5a3ef47c08fc1042e06440c682f3193e4464650541ba81a32ac07c8233007601f437a87a52836329c9fc9420a837503465580f9046600ec03e86fd0ede1bd43d2941b0b26507ca10ccbb095a4c4465a541f995608cc07c829123ce0afca0ec2551951506e8118cb5095a46cc65d541982060c24601940d046600eca085417875a32b2a0ac3531951504e0cc9108a82303cc03e540f81f21322a06c41d0832300c8448cb0a0ef095483b4815a7f6329c0e980f9102a3ef43f0849d00d246cc2c991e723ba32a415691df195e063c64f822728170c5c65651b3883a1d7624e841285831734145808f233609543ae8fb90f1e1da438691b306de0b02a04cc691949496e14b925aa80f4cfca02c3111959310e0478c42a80732a4a00c35319414ffe2708c9ea7fb08b41188ca518064fec8458cb6a7f74fe47e78c02a7f303e414d823127ef107465e49ed88ca27b29fac46519614fce2e4861ca7e30a3403382091fb23b0c0e481d10fc2094c654861d068a0d4c2e4834f17194fbe30e844b0b92110a9f6c193031632e42868ca0a6ab327c92ec4eb19713e0e000800b1f0543fe22590ff195e062c0c78ca1261e327a87fc4ab016e030436491c10b92177c2628ca921fe1f12236c48f08da20543d98fbd0f86103c79483cb00260f34225925d196111b60bf8291091e187431085c90d6e11b42078fbd0f8e3ca42258d7d111a00bc650818b031232bc64f8323029911b60bf83cb079a35f47748cb10a5211b42868ca1031606040c48caf1946327c15683b706460e6292ec291091e4d546be850d0b92328469f818b031232946578c9f27da329c2cc822d24b94fb619193eba7ca32b29f4c23319494f969f28ca320f60494650818b27cf428c65753e5830248d465050eba1d6328a9f1c01f0101480e2cc83cd093a10528c9c255047d43ee2d59202998333048c98918a0b71b54071913920b643ea9f0c98527bf17e44de53dd8bee17d454553618bea25fa696d3611a594f6e2718676a7b313a47b44f0386c63c0a277c4ef0ced4cce36a936ea15703cc8559332a7af127c3f653d5879e4f529e9d3d309894f5622693330b9a4f4e3e287b508594cce2269332a7a307cc50e53cf9fda13129e6d1e723c60a129e5c341230946ce14b91b2a7933e3424193c580221032781cf03033e0d5a506ca0d27894f1e33a85dd180d28360d881af14194f164b681b712c94f0e2a4906d01c54f060839002a77f17e413353658bea29ba06cc1b901b2154a235c46b0a0e4d52906c5612419) (ReplayFast.packedGroup 6 0x3b5275ac2b100d6035c08283ad28720e6431880e298770a947ea470f8e1e064c0c38caf1946505c06b91088e1f1074107849d00d20a5c04790590fda1c5477d86f50f5e30ec3878599194e478c62d8ca505e600ec03e9469193e4f14986470f811e0a5c24e8069041e1c3a61dc069041e1c543d7901e907710647df464b852e47821e0c897194650a465a84ab0132035c1e08cab020a40e43238ca70b3232ea1e0c59307823f3c652822d194e021c04280cf28cd0f0644b8ca328560f049a982b50b26225c6519429196a123c107806900d6079c41d864b195230ec65d859923ce329a61dc0cf0c7e177c8a286c503c2094445cc363050d20ee2558099091e083c03480d701c620ec653859919763b9c1558caf19520e747bd483b81ae4c4c1578ca91976023c12a8edc8c97023c12a8ec28907120c20643c19f9e32920a1cf811865035e82b8143117232dc107883b1966035c65380df083e32c476784dd0b2616b42728cb91976327c80d9391053641dc9718caf033e32820a1c8b9196e050c2488cb910760c8626e8cb2828722e465b820f02860c84601864b117232dc10780d7194e05fc0668fb104f632941e08caa8c9722e465b820f01ae329c04680bd194206740cf8c9f20ee32ba190c321194622e465b820f01ae329c325808d00020024650819d033e327c657815318764442325c0d7194e192c65d94650c9632ec45c8cb7041e050c06b8ca702fe410411894608c9722e465b820f107632cc06b8ca700ce05fc9c8829b1f823f2c03d80031f1a30da190c8b9196e083c0a180d7194e05fc44b8197032a06646018c9f194246b4657808d05320bec8208fa504624e4410ad4271955083e07980f70641050e2c98143180620ec65980df019a105c00f8ed68287164c41d8cb3117232dc06b8ca700ce05fc06f8143082e255c1ec8cb5012246f4385414381ae329c14c8215041e32bc3258eb5028520ee06b8ca71076327c0d18caf053205fc0ce8ca1011a22e465b8197194603dc0d28cb900ce511c601841d1da94bc620c90d0907722e465b883b1946123c07b8ce320ad20ee45c8cb7091e035c6538897032a06646018ca1195e03cc41d501b8936406c65948b99172415ea238c02917322e465781990346067c6518c9f235a415c8f2cefb027d415e45c8caf034e32e40cf8199194603bc82b8cb32036328404680d7194e019c0bf91e520b1406e24f84971976406c65a51e581ae329c146943ca0af22e4657819f194202340d38cb90346327c32580d7194e05fc24d8c4d287922e645c943ca0370f7c60248b99172327c0cb8ca301de0674650808d034a32e406b8ca70462035c653829900ce05fc322884119764f5c3b348b991724e447dac645197522e606b8ca7117208c4a1e48b981ae329c0bf88b91f2f03c4a1e4eb59f0a01fa61bc4e5193d192e0cc81a31946054c64f45bd81ea03c4190cca3112e300a0a3c2910585050e0cc81a3033e328c7da8c9e81af3ad406b8c032816415a06bceb501ba035c9c88cbb195a0c5c11485bd24d9035e06b8eb5032e328c0778063034a32e40d18caf028605fc06e80790dfa3f2c3b7814704464cfc0e98ca9194a30dca198cab093e124465d864b196d051ea058eb481af3ad406e80d701a600ec01e8ca51962074c11282230d1e0c840a391a49d6b511c75a4f87a80a32ba75acf971976327c60193911d6a3e1a7cbd489019a007476b91e51806327c0a9901a9f0f328c0cc8caf033632e40ca8ca101ba479411282232912164c1798cbb1f2e1c7c3f08f86a3cb328c0cc819503ba076c1af4eb59806050c07781531d6a32eca4481d303b63294654803b00f21bd437e87170ede4794a438caea3cb05fca454eb59806054ca2b8eb5007651ec6524eb582a6050c75a80ef02fe4bc403c800923c94bc69c88063028605fc0778eb5204a3e6c650829d033e32ba82bc0dd0446033482b4143819a0374a3f814325e2415c11152f1a5e250b2a3fd2f1193e033406e947f18063b5c00e940b0445520613d8caaa8ff4bc464f80dd272232ec6569485062e31a2978c0dd28fe0bcca238c0302864e440a980771976328ca4281950336074c8ee91ad19724bc42c98cb3261a126ca40547f819a0374111801d03a651fc76b8c032722521465d548b9f92067c8d6547f81ba088c00e80cd1dae050aa23c0cd010d50c607a943ca80f127465d414382fe0374601814323ba08948f38229194a521465482f3046650c465d808f052e32ac64f8cad0622195ca3f8cb71946511c0798195235a3e920a1cc0300c605fc2c985af0b6a32ec659849d0286327c0d1819d034a065c6578ca11972328c14e86b9011a03bc38941438b5e32ec2da8cb3093a300c0a180dd0446074c6528cad0672300c656823319560ef41d6947f1945050e6598cbb0b2605fc17981430e421ebc209841500ea00340088fa5053a0a5ca038caea913037482e501b980605fc0e98ca500765214a448caf0332068c0cf8ca3193e46b4077901aa913076c0ee83672912328c0ca835ea913076c6548c0303a65214652803b01de01e437e876f290f30dca305485994a08cca3054818e421ebc209546f8fbe1eaa9c8d39128de328a9c8c0dd02a6327c6569391194e0c5c11482230b663da29c8d45702a6327c2728cb301de05fc03181a3195e0a740ce8ca1011a)))) (q (q (ReplayFast.packedGroup 6 0x328404680bd004e008406b82fd01c6039482c872b0c4632cc2768cb5085e049c088802f188632a40b184f308921784277462389d632ec21780270042035c17e80e301ca170465381251942023405e8599093a188c6518181226a4a7a311c0e5112e0c2429dd40d197a300a276c4eb19761264013802101ae0bf407180e50b82329c03381251942023409380bd0222188c6598f110a7632e2275c0d705ea32bc092812709d61eec276867702924f1a276c4eb05fa035c092812705ea32bc3dd8729196a10bc013802101c6039465080bd02220c9c1cc839b1e5e32ac16187690e4e347c2768cb88e53176c2ef87290ced1eee27582fd05ea32bc09390fb2381188e013802101ae0bf407180e50b82329c0928ca1017a044424a83d700ce023429dc18d20b21cac68f44eb804e008406b82fd01c6039417a8caf0b82329c03381251942023409380bd005e1adc36386c90cee32e40c69447196a125c27c90590fbe14ea217c2fd024e00bc2178ef9196510be013802101ae0bf407180e505ea32bc2e08ca700ce0494650808d017a0444017842f197616649fe849d195650dc68c810d1806328c65b8181195a41647ec8d2306260eb439587e1196a41a40b186b709e6188c2e48448885f009c2e08ca705fa008406b80e305ea32bc09390fb085e32a4275863d0c8e19142ef8cab196e32d41188c03112e50a465144eb824e43ec017802d0d8e2f8c33b82510aea0d1416786070b120a1a217c02f024a049c17e80270042035c07185c1194e43ec27580e505ea32bc0338ca1011a02f411d87290cee2f9c3648cb9031a416438a87df0f7610bca238cb497cf035c603876d862632b2394c6c7064e301a217c18d07a613e421785c923821adc29d45dd895632d217ec2fd041e32dc2ee8f97180517761078cb7112e50c465142fd85ea32bc17e8cad06264f9217ec48b0b82329c03381251942023405e90591fb21cac3f082fd1976177425484ab196616649f980168bbb0494650808d017a122c2e08ca700ce41643958111196a347c1ebc4e119710bf608882fc85eb0494650811107ae1db439582f505fb12cc2568c2f19710bd61eb812721f6009c01080d701c61db439583d7107a0494650818b0b82329c0938111005e13ac82e82f5196a412c86e8ee885eb00bc1eb905d107a0494650808d017a062c2e08ca700ce049c013802101ae038c2758fd90eb61db43c4872b06ce044401685dd0e5218f465486b70d8a07446938d150cee34ec0b182fd05ea156c2f991208bbb019c2e484ed0cee17745f3505d87ae20f40928ca10b82329c0178127004e008406b80e309d61db43958111197230bc65091d12097019c2e485df17cf436c65444eb89d632e424d8497196632d4a2584ee89d713ac659848f196e2f9c24a8cb497cf133492884ed0ced1db61eb883d024a32840c585c1194e019c0468127017a00bc82c8be719721db424784eb19651db6017812707ae0494650818b011a02f42e08ca700ce20f482c80270042035c24580e317ce32e43b68cb70612414c0838ca3195641fc6014be7893632cc8869280907b008401380d701ca083c07184a7196d0f5e0928ca10b82329c010802701ae32ec1eb80e5041e038c65b84a3094a12846598cb9196a13e48eb946f10790f5e65d81251942062c2e08ca700ce023405e8be720963e1c7ec8fc11f023ef42728cb30b32480c68d84151962004c1eb83d50412087417e82f5250a19bc601882500ee1a4c4ec504b8d1a04941b38127005a19dc2b590498e520d7a7c3c127024a127c24e8cb91e2232ca394d28d04a11706a0587288b7316e42e0867698d71a349a74729805a088a05ec0bd051200b43948222985f347c65a4729817a1ca465d829d1f0d1cb620e942518051ca605e8289005a417205fd28d12620d7a05ec2890042009c01680d7194e0a341498cab195202f405f903f04a102fe653829319520a646578353005e009c010801b17a20a6c65d802d0bba02fc65c8da909da04aa05fcca7052632a414d8cbb0bbe32d414c8caf06a632841468cab004e02f40108d191946412465b80c5018204442a684f91a3e31ac39640bd994e0a6c65d84ad196a12c465983d3096632e40109049196e0a4c654828d19560a6465780c5017e02f4088802f0036009c5e88353068a328427c8d1f0e521cb43dd842f181217246588c2f194a072c370803b222a300a824c29b1976035c253904897c71b1c2ee867690f314b443c8fd3194204442728cb3083a2f8c65a904b26212f8e7e9802f062621e45f18cab28c30eb419f544b895a511e2ed91d097c70a441458cbb17c632a2a15c19327ca0c4c65753db83ba077c9ed53ff830e3b529ebc5cd19514e46249849d093232dc6598cb5013220aa1bcc6b71946060c17980e5019232ac15780d700e6054c0878cad062232bca36839d06f21e1c2d78fcb23ba51e2982c18f1f960194107943319521bd400487ed0532478665385af23cd44760c7815321d6512c888c20f00f61074659874127b543ae0c78065041e00040038003007604f465287210e36478c3d78593103e32cc2df8cbb20af124c14e8fc0a08332bc0c78c9f030a43aa80fc23126093f56247820f223a054c9ff431b85c60c6a7dfc4c308963dee7698edd89e614da1e0c20f00ce225c651928519620f0420c8cb9110a) (ReplayFast.packedGroup 6 0x329c1158cb90042009c2778ca3112e4ba46018231195513be0a1822b197213b40408cb30106327c00d8ce30ed10aa61158cb9028613b42db8ca1010232cc0418c9f003600841548cab20c632dc2778ca319c63b6460144ef89de050c1158cb9004216dc65082a91956418c65b8083193e0bd465384ed017a0204659859920ee32bc013889723860ecca068c030956498c68d822f196a1eb465287e104d64f5c30e44ef828608ac65c80210b6e32841548cab20c632dc0408cb305ea329c2cc84ed0106327c05e85bb0306328c44b853a8553020465982f5194e16641158cb9028613b40418c9f017a008401393fd0b76060c6518897224e300c9fc8cb682870bd465380811966020c64f80bd09de050c3718cbb0b3241dc65782a3055232ac65493fd1e0a30ac65b874f0f5e475c9018cb51d9632c20a1c0e105ea329c1158cb9010232cc0418c9f022202dc10785bd196e32ac2dc82a5053e051465d8ca90e3e16640a146e385ea329c0418c9f017a044415882ab195e32a40c782fb0f5113be17a8ca7045632e42db8ca10106327c05e81110a1a32d404884ef0dc632ec1588caf031e40ca371c4ef0b6e32841158cb90a1a32d427982f5194e02046598083193e02f42cc907723b632bc2e682a9195113be070822b1972020c64f8111016e083c2de8cb7195616e4152829f028a32ec65487190f6a13ba17ac2f50b6e32840948c6a89df16dc6508081196613cc286883f19690bd627782a1195616f40418c9f055a32bc0c782a71952023c17a44ef805e006c0108027005a088c11285a9231113b6010802701ae039410780e3094a32da115c02d09de329c11582ad28e613bc653822b055a020c64f81910b6e328405e811109da1b8c047941489db00b4276422b89de329c016871d045616f465582a109db13b42c98224845732bc3dd8081196604440418c9f0e3a4c3439087af0e3613bc65381910b6e32840948065017a00b43719433001a32a420a82a70b26461411547bb810232cc0888083193e1c7498687210f5e1c6c2778ca70322019405e87bb0dc650cca3e47bb8b7a32ac15093590b2613b238ec4ef194e0bcc04180810a5a00b464b822689df020c64f84ef05f620f465744ef8e3a32ac0408cb30f7632ec2cc84ef0106327c0c880bd022213b47ff86e2907b1c7465582f328c232b241ad07706a632ba277c083193e044414f82a3195232bc17d84ef26191eee38e8cab0106327c0c880bd0222035c152883d0e521b8c3dd82fb194649cc65747298b6e328401787288f771c7465582a5107a020c64f8191017a04447c686e302a64d0417982fb18063ad4657471d80361c743b4c08518051cae2cc93fd0b751c762de8083193e06440408cb30b6e328405e802f046216ec2cc8cbb0e3a1ca60478091195232d425685df02ce112238ec083193e02f40c88cad02223e34371815305e60bec9f38ca28b7744d459684148b6f009c010808302be00bc00d8bd1025513b60408cb30106327c0888021004e035c072820f01c632dc25284a1197220d465a44eba80a088a040c083193e00bc0408191031232e465084af09d502060418c9f01021cac6538cad05f632bc3948c030e3a13b42c982f3017a00bc00d8021004e035c3b485b719560eb41cc868717a2169c33b45b789da1eec2db85bb1b4d1eee05e85bd0e3a13b42c98729180608c46218ca90106327c04082fb195e32ec9f8808d28011da615182a9195632a42de823118851cae2da84ec8e53006c042471d89da00bc00d8021004e00b4a2b8cbb0b7616dc6d44659995e46c465445b98106327c010802701ae16e2276c02f09da105a2dcd0d3021a32bc81c82fb194d13b604082f30106327c05e8111003600b407080d1091612bc25484a3045632e465a8cb7194e0644048820f05f632bc6568f8d1dae428c6018153194502060418c9f017a0444040848b095e12a42518cb9196a32dc0c88091041e1b8a040c01b0cb232dc2768081180513b62768cab0cb200bc20b8083193e044406b84dd197206440a28efb0b72054c6518309037d16e62de85930106327c05e874b194e16e42df81291976328424f92e289db196465b8021004e035c276810d1876516232cd453041e00bc20b85930106327c05e811103221244371808d1ffe328465381290b7117062e0807c8c4708c480f85c1800a085a276c083193e044401784ed05420a8c14f8ca7195e32a420b859324c213be38e8c3289db020c64f80bd022200bc010802701ae038ca1b80e50212300c651815303063e940468ca109d704a477c442f895e12a465c84f919690bd605e8111005a1b8c179822682330714651408385ea020c65d82ab024a0ac408c408385ea020c655812505460a7c08cc12706bd020e0418ca7195a049c016831718d6089a041c2f5019e006c08c823127fa300c0418cb2823316f42708cb9093e10bc03381251942023405e8fc11f7a3f647c084eb1966166494e811889d70bd40708127005e3be2217c12505fb32840c683d685eb0494650862319660bd40c6925c85eb009c01080d705fa038c2768ca3061213ac65d86591956124c21780e505ea32bc2e08ca7024a328404684ef27e113b62758cbb1f0e13b2277c62319660bf401784ee89db0494650818105fa188c659802f09da13be2c9841689db17046538067024a)) (q (ReplayFast.packedGroup 6 0x1ca41178ca50c9e19541368ca90e1e32e408c86b504ea08047b7930b0b1e12246be41198782300c14d8729045e32941368ca90e1e32e42db80d708d632c47ea811884db0a7c956422b996616dc13686af0d660ec43238657197632dc2ee8ca70e824f3437185b3045619da2eec25309160f04601829b0e5208bc652826b19521c3c0e885dc8e530f04601820f27ed1b8e99f8f7105091b162748ca2876316dc3238cbb0782300c32b8cb7083a083c931848b00c6008406b86e3194e1b146528cad077a0eb46518caf0762061499f944319524d747e594328dc70f04601841d09160a6c65683bd075a328c65781851a4632d42558cb910861ae481587ca8d8b403c8f1426d996609b4931864f0d8909b632782530b6e122c1e08c030c8e195c65d8cb70caa1ad41368275195232940e6870f0bbb496c65c85cd0bb91b161df8cac8b7f1074a0845b7a87616fc3238cbb0b6e329c2cc8cb30b26255c65a8499012201c414d83c11806018c01080d7041e1b1414f904505a612bc1358cb9194a08bc0e5803b0dc63f047cd8749042e4424179871da886328a371c1870db749ec65146c5841e16fc3238cbb0b6e329c2cc8cb30b26255c65a849901220a6c1e08c03195207442ec8cb107b23b3c8da92631972094c325875b24d230da2ecc499083e4f522dfc5b7194e164c3238657059232ec65b829b0b3232cc10780d727220e6c1e08c0300c616fc4ab84af196a32e40489417195e1ae40c990590f120dda2e0c22f039600eca0881f90e8a1bf22dfc07101c600ac20b45b78b26035c150924d0c9e16dc9318363279916de62d91e7232114ee7b48224881f0a447e043c18a7632ec1e08cb3180a007c04243c18a7632ec13d8cab26a63f3465b820f112e328c2df8c9f0306019424792851f9e32c465284190b6e3f047de840f0b72329c11683c08b6f023c4428ca9045a478229dc27b195617046598fcd196e16dc65393fd0a7517067e68cb7092609ec6559353041e16fc64f8cad0b82329c2ec808f012202346548cb51942255c2c988348bb3514c7e68cb7041e124c2df8c9f00ca09ec6559353112e328c0c187150fc61534637844b0bb23dec65a45d99f9a32dc94291bc8b8316d48ca8c4b27b60f8492182268b7f16fc7e68cb68b7f520401080d70b7e32cc6568087029a0214068830f003e3be22dfd423079a10642478cad112e328c01080d7029a3f4c1798caf081a1eac3c491248b73123c20c90a68b6f225c6519429196a123c13d8087250a02142078cab019e0344658801d003e1eb47de8291083208943f087c71e52164c9f7453b996614ec65393fb0b32329494587490ed634ac1cd8341195914ee29d876b1f7a103e2478087250a02140678cb1003a10641e682250b26103a29dc897194634ac420839b195e32b4188833e86f332cc0688ca706f2329429d8cbb27f2021c6014379851a01a4107848b27f632ec25684b3196a32e404883d30e5a3e4c01080d7030e06446518c9f112e300c98887ad0f5e3e0437f83790b8114ee14682b5095a32d42598cb90e5a0244107848b2842300c01d941b203a13be0c38ca2865332ec2568cb5096632e439683d3012201a4107848b03b632a41458f9322320c8e0c88193064500a6656832919560a5404784ed01de0bcc18b83b1193e32dc6b4810d0542035c2459391207200a465d4329852a08ec04784ed289e03bc179806f00c6008415a832904663294a2881d3091614ec2dc807b09de32c402e85b68b73122c0378021006a00f465885b7a4524c5c65a8495196514ee37a8785224913be20d901b28a90ca66559405195e0ca404a929a865313b4a2782f30b7a008416f91250f0e1e2c7e58fb3285e0ca464f44ed82a650b2275cc5b0212328c0868cb709d332b41d8c2f3062e0c441868c9f223a32ba1bcc2f302990bd62b2859085530abc2d7924c82870f6460240bd854213aa05cc5b527b60892041c187239d02060868c3a804f328c6018027010251d2013c02901ae009c15290528053008401480190056026465a8495196616b49414081804201bc0388ca71966326424a8caf196a213c04140279946300c65580270916035c0718081194e050c05c837905e6328c60180270186122c06b8549017a13cc8d68ca10db63ff2115c30d195902e6657839d1806009c0a980b9018a31a465285af26a23aa4a0e41439946300c0408ca7004e1b2404180bd911a32d424a8cb30b7e4f641124081804e208c64c8cad05e632bc67c83b10102020e8d68ca1018630d427986db027d020624580d701c600841a8884f196a12546598c3509d2142488686772492176493c4027855e0ac46538c99195d00860178081196616dc65081290042122c24e849b092a32ec65c8cb50a1a11242ed86770d8a2232010c5b71942020c64f80bd0222008401380d7045632e40a182a919761ca425980e305ea32dc1849063020e328c6558c0302a6084a17ac2f509de328a17ac53b02860aa465d8729045632e427682f5194e02046598083193e019405e8021004e225c974940d180632ac85c85b90f5a1ebc7c086ff0c4604ec03f45b9810232cc17a8ca7281a009c01082a9197608ac65c92e9195614ec44b8c03187a164c0418c9f017a01940a184ed0e5242e425985b7194200bc988840d196a004c28690ff088114ee1548cbb05ea) (q (ReplayFast.packedGroup 6 0x9d6657818f03264d52136c07d1966255c2c9826d195e01f465980b9023216f40148ca7051a41dc64f83df09463be401080d7029a0c3c656426d80fa32cc25180b900e204640148ca70b7a035c8d88ca912ae164ca2e821b89ca080e26e8c9f032232e20e2c957196902e603e8cb300e2035ca2b8cbb017232e42488497196e32d47d5862f12ad02e6190807d8406008406b80b905e651040e280b900fa32bc06b81831946153c656413b85e6008406b813b288102e605c8cb70782300c08c85bd0052329c1468231041e191465d86dd083632c410d874f0f1e3eec65a93f313d9083e2cc8fb48407125424d8cb5197202e465b84a50782300c101841b27ea133a101c0b9196e04640148ca7051a0f0460182310b7a32f47da41c5823200a4653828d0b7a071465d849d0e550716a3180b9880e04640148ca7051a0f0460182310b7a035c9fc8379083a123c65d80b91952025c15580e300da327c10188510389080e0c7820f195d02e60148ca70782300c08c823127f232ec2038379017232bc1588203041e327c877809505f9083e01080d7031206446508cb90c8618fc1a386b50a1205a2101c029194e023c24783c11806107408c828d046216f40e2c063217102e60148ca703a2023c24783c11806107408c828d046216f403190b9091e0f04601841d023200a4653828d046201f410b874f1f2a1bd480f8007220501f60c783aa805304642de83c11806018c05c8289055e0a9c1568cbb195232bc0478203196e124c1078cb3083a01f465281d3102a00a42c986210c3a1ae42e68cb9196a469c236883b196100a61e08c03023216f405c82af054e32a41568caf040632dc1078cb3083a01f465282b501ae31140148ca30b8e180c60581c4841f080c65b80b9054e32a41578cbb01c204642de83c118064c5c2da8cb112ae176465a407d807608cc03e86fd0ede5132101c0b9054e32a41578cbb0232083c65985b521fa255c1f08cb50bd617341018c452486312c656420399520ad41e08c03194a09f41198202841f02e41538ca9011e0ab465782af19760a2408c85bd0782300c031849d041e09b465a89ed07b6119476585c9261610149f6805d1fb232943ad919a84db02e41538ca9055e32ec107849d055a32bc08c85bd0782300c031826d05823292136c1d3234d083e05c80e10e0d080e12a89ee817301bc08c85bd0782300c03180d7017232dc7d58cb50122083c6598203092a0f4c1198645194a32b465d91dd1f3231a418b82910b2632bc64f818f0dd1083e05c8cb700de035c25180e3005616d487e4203817232dc03780d7084a080c65c84a52626038c654864519761734322864d0bce2252101c0b9196e046401080d70c8a32ec101829107a6125404885bd0782300c0318fc11f7a105414885bd0782300c03191330ece1bd401080d70b264774652934d0412328c276944284130a441ba420386460644a2040b982320f0460180b9196608242c985af0b6616a465d8291041e080c1198ca5195a31a4115c30d0ced080e2de83c1180616fc01a8007007a00ec40f8cb1194a1eb42c781d30ede402c101420f8782300c37a87a52365082605c8cb302320ad41e08c0301ae4774652803b046616fc37e876f283e0894194924c823332ac08c8209194e0a8405c4209a87a32dc655811900e2035c13682090926123465d8cb5054a026407142099956509c65585b7041232a4149943d196e083c1e08c0300c609d40478fc10e9230cc179826d023201c401080d7045632d404c80e3054632bc14fc2fb288108ae65585b7041232a4149943d196e083c1e08c0300c608ac13ac26d041232a40e88cad1956046403885b701ae030c82082a3075a038c32382d3013232ec1298cb50b9a496a136c20919520a4c1e08c03195a50f465b820f195604642db8063091612bc25484b1197232d465d822b2856064464f422b8b9a023c90842098782300c1048cad045e3294a1e8cb7041e32ac08c807100c6035c822826d184612bc25484b1077a0eb46588cb9196a32ec6518caf083e024414d81851da90826a1e8cb7041e32ac08c80710b6e035c6568275208a08ac24584af095212c46528cb9196a32ec0e5809125160a6c7c082a9041109d6656943d196e083c655811900e216dc1e08c0300c6035c654808f052630ac3a48f81053e09d4071848b095e3f6465c82a9a85649a464f427599520264449827519690a7e654808f041e0f046018063054a0a8c65d8caf2082415a13ac5a70b5a17ac65d85cd112908aea1e8cb71956046403883c11806035c8228c23095232c465a803d083e42aa08cc657045632cc2db83c11806035c65b820f083a123c08c8cb520463ef43e382751952025c81c8ca70c8e131465d91bd05361ca4611822f194909d665985b70782300c65b8119196a408c3d68f81053e0aa46538293186609d469183ab85e64fac64f42a9853e08ec11580d700de0a848c89220853f08ec08c8cb519660f046018cb7083a08ac06b829f194e1d0415490390bd60eac65d429f8b6e0f0460190230f4e3ee40e882931a46191c6568cbb2082192c1518ffa84eb123c1e08c03041e018c65683ad195e410417d94330e9230ca08cc22b01ae026481c8ca7196e32cc1e08c030c8e32ec14d8729045e329408c82cd18be3cba08cc3c11806191c65d8cb70536) (ReplayFast.packedGroup 6 0x3941e08c0300c608c41178cab194a32b40868109075a32dc6518153030601f43f686f500e2000c7c6407d811e0234a0140718052039406880cb01920f04601802125de01ec658841d00ba32cc76783d9067e458c509400b800e327c01480e501a20f046018063195e063c0058cab021a042465b8ca302a601c465382fb185201f46524071801632ac0388caf001f0f046018f71194a00ec0148007193e04246518153021a32dc0c780e500c63f8c99f81dd195250cc7e59110801701c41e08c03001608cc1188203194a074c653400b805203941e08c0300c6001c64f8caf031e002c7e087490e3604f465382fb0412003c930413d80e20f04601813d007632940e2c1d30052033c111413d80e2001c64f8caf031e0f0460180630052039400587ed0dea02e465880cf0042035c7cd9443194631a409e8ca481730f04601803d0389002e0388caf000e327c01480cf0196008404780910002002c6548cb5017232940ea93211962080c0e286f51f2a08246348ca684130bec10b42038052033c1e08c030462088c65341c5805203941e08c030042035c136807906121c7205cc071000e327c65783c1180608cc05c8ca705f621f205cd47700e332bc03880b9194d04f601480d10389046609e8f85269902e605c808f1952479c65685a90d1e08aa05cc2f3000e327c0c7802901ca033c1e08c0300c61fb47e086f51f7a080c05c8119195632c41368233194a49f48ee8cb30b2616e2101c02901ca0f046018063196e0c240868ca310e632aa08cc007193e063c1e08c0300c600a407287ed0dea034406580c9004212dc05c8cab021e32b41868319023232940e2d419262e32ca08cc1d3234902e601483c118060424362407d80fa1fb47e08fa50dea1d24001800f25de01ec10e8cb1083a164c7678cb280fb00a40868cb7000e327c07283c11806023c0048ca9027a308c77d8cb10df64bba038c00704161082003c02901ca0f0460180630042035c003810d021232dc65181190f4a01f4038944309da32b4653831309ca32bc65981850532107462040718172329c0e2807d023200a40038109194603941e08c0300c632b41898caf030a0a643f6808f00e232a203ec0292892001a038c0b9194e0f046018071045e32940148007021a32dc0728c2319624bbc37f87cd00f901c605c8ca7038a0bcc08c8f950f0a00a400381091946043465b80e50782300c031807110b23df47e58ca90eda32bc0c293670532415c1bd85930fda32ec35b9145091a177c65a41d18a9a14e20e2c00700520f0460181d1194e13ac34681c483a3520c08c87a50052001c0868cb70782300c20e8d1b284d071601480cf24d904663e1807d8052001c0848ca3021a32dc1e08c0309ca13846598cb9083a210a038c029000e0424651810d196e0f0460184e509c232cc65c848f030e01f414c8cad10f232ba003d483195602e4653828d0782300c11880070dea1e947ca80710232083c10c80130821046600386f50f4a01c465580b9194e0a341e08c03005208c47ca8021196e043c247840d0026085c179907a80e3001c37a8cab0172329c14683c11806107465b820f09c201c465c40078042035c0a68cab0172329c17983d7051a0f0460182310052126c03e818719460c24a0685bf0c46001c881874e80fb00a407283c11806018c2dd820f196e107403e40b98042035ca05814c80fb42e400085be80e3126c3d2802901ca0f0460180630826105420e800d061213bc3f64029805201f4659820300fa520a014c209196e02e403e8cb3023200a4653828d0782300c11885bd00e232c401e841f203a3e0c0488593038901c60e88ca9012e082465b80b900fa32cc03881190052329c14683c1180616f403180d707b2090c7e08091196a12a48d880e3195e0aaca2f807d1966024465a84a91d9d090e0e88ca9012e082465b807d196601c408c80d70486105c8d880e3195e0aaca2f42438e920f046018063023216f405c8029194e0a3403e8cb3095232d4048870d0e4e08c42578cb9239e1d9c161839b01c2074465480d7048632bc13a86b707320bcc1a982171942003c217816284eb04640148ca7051a16f41e08c0300c602e403e8cb3095232d404887150f1e08c42588cbb1d86094c07081d11952187c2e484e326ed090e08c8029194e0a342de83c11806018c03e8cb3095232d411884af1972473c3b382c30736210436d41d1841232dc05c807d196604640148ca7051a0f0460182310b7a018c04781d11886477c7e085930eb63f2c1368cb107b2255c9408cb5048632ea136c03d083e5042104c64500fa32cc25180710782300c08c8029194e08c42de80d7041209d48d88ca90526164c7688cb1007a09b43db8fcb0e9201e409d8f7c84db01f465984a30526164c20b83cb04da32d465d80d700e2082413a91b11952173405c842d08964302149c26d196a32ec03e8cb30946035c038820904ea46c465485cd0052329c05c8119051a0f04601823124b230aa104c26d196a024403e8cb3094602e403881190052329c14683c1180608c42de80d70412310c1498658841304640148ca7051a16f41368cb501220f046018063017232ec899876700fa32cc11880d70b263b44658803d09ca3e6c64f81530412328a149c0b9023200a4653828d0782300c11885bd0042035c7a882f3053d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c1cc44e98a623cf2257c79106050f061c183c1141d0bd62fe82f4891714fc8b9446d891e131222ec7cf0d4e1fdc3bd845c88d717dc0fa87f31ec211769c9857e82b70194031815a889321347a3442f840208143038ff68843420c86544118a422b0a207c48f19c5101e324864087c712ec29992a287af16bc8c043c58cfa3f1a1e0c6d7078a0f0c97486cc877b03f405843b18c4e318a1d7c4a108810eae37386650af90de61b1824b1f5a39e21bac6f323820d5a19bc5f50be22f52194c3650c0e4d8a191c05319ed0c860908319832a05a2187c0fd015b014c056430d826205da184c62705fb1a2478942c18a621f9215fc5f90bea2a3a157cb810bf22a4a154c5e9050a12b493b42a78a4212f422e9146854b17fc46b429f8d0e171a14dc43b21c50a4e2b9803484eb069c3c142638c02092c121c363050908ae1f18446844717bc710421d954646441be812523ce0cd210dc6252605086631590ce842f0ffc3dc420f8cca3afa0edc20f0cfa2e843c18a2d0cfa2e8410c82170bda19fc570820f072e0e5448f88f103b619e42fb85f5151a2de436a9381207e1c9482d42198cfa2e849b882178b8a2e7a10ac1af215d083e33d8ba683b7076c33d867d176618945db85c50cf62eb433d8a330bde198c0f9913683b718b40ed42038c1a22e20eec489090a0f6c22441db8cfa2e820e2cdbf1ae205446454147a2b2179209ec2cd078504ee045828b04ae3b0a06bc5f92075032e2fc809f0a4a413a062c26321020baa05ec60b0b2102e6776877480ff0a1c1f381e71a0501f6300824b0bd101c60198573049e00d621d90e6805311fc7d38486804f19d4338832c804312440c987ec801f0ac48e2400b824205a2003c0f5081d001607b90f28007002c179800f194e001c64f8003005200147b88ca5288a51aa002c3c1000a000c010802880170f0400280030052002c010ccab021e0a447da400b801e329c0018007193e00a40108caf001632a4a228ca503a602f2005c021195e003c653800b000e327c1e08c03000a328c0a9802901ca076c1a98ca1204a00d401d8ca504d607fa010c029021a32dc0078ca70016001c64f83c11806001465181530006031406080e5053a43ac65d80790dea4c14438400f801e000a005c0030016329c007c28d05360852005c0051946000c062802901920f0460180d7001632bc147946d195632dc274800e8017000c062807c800b000c014810926a632aa001c029000a009c659800b000601fc184400b827632ac1e08c030462002c6534003800a0f0409d8029021e008465a8ca3004e32cc0038c9f180601c465380030dea1c5c7ca89570b2650fc09f4021800e327c1e08499092e0082001cca300e2329c0038c9f0782300c0a9813b0052043c65580cb000a009c65980e500f202e40018cb11da2164c8f2874a80e3032c01480cf2812001c64f83c11806054c09d8cab005203949a686f50eaa04f40388ca8827b1bf43b786f50f6604ec65580cb000a009c659802901ca3aa475c85931976051c15f88410736094c657906912621adc2e4861a801704ec65580050782300c00593e88277001401480cf01ae4e44a1340cb800a0bcc09d8ca70196001c64f80290782300c65b8309021a328c4118caa82770bcc0618007193e00a407283c11806002c65280cb196e0c240868ca31956054c949934c8197009c659807f8922514a013c007193e00a41e0848f093a126c65b8309004332ec0138cb88017074c01480cf044a49f42d79407196500160058005194e008403ed405000e327c01480e5019e0f0460182291ee632941198cab021a04242da8cb71946338c6594021800a329c0058007193e0f04601802102a632b4651831121450086010807f0dea1d540038c9f031232840058005194e01f409e8cab06a632a49f18071839a464a010c00b000a329c03e8007193e00a407283c11806018c7cd800300763e9465282f3038900161e08c03000a32940e5802901ca002c03880210dea3e5410b80cb0eaa07746559193195208640038c9f00fa0d4c96481891941032e0028ca5039601c401086f51f2a085c005802901ca0f046018063027601f43f64021800a32940e583c1180600ec038800b000e327c01480e501a201e40a98cad19460c24084826d0b7e32ac6588cb304363b3c2c9929123763ffa002c071000e327c01480cb0782300c010820302a6328c184820f0dea09b465880050e9e3e043d7821d011e02446549385196908761e08c030052001c64f815319460c24072926919721374659841d216e16fa002c0710052001c64f83c11806080c0a98ca30612083c37a826d19620174002800b195a0ebc19b8216800b0f04601826d196200a406580c90042072400280330b7e0f64659420f80160f046018007193e080c038802901ca018c7ca807d0fda04ec0c48f7d2805080e038802901ca0774655820f07361be4038802901ca0f04601807900fe0004101420f83ba32ac038800b000e327c01483c1180601f410181890322060c6508cb919460c2403f86f51f2a086c65993f9197633e41798f7d282901fe0148007193e060c6518309032232e407283c1180601fca068320840707746558007193e0f046268c0283bb01c4005807d027b001c64f80290212328c0c180e50782300c0318c4680e3002c0038c9f0052) (ReplayFast.packedGroup 6 0x1594873824f266e32d4650834d08020fe49d146c186c61b02351c3ff00e116f634d833b0d3e2d6c2938b6b16ee1a8c35085bc961f0cec34d869f16b6149c34e8b750bf62224587836716c62ddc92a89b8997b19d416f8cf90bc9093698381a70a4e14542fd8889049a0d3c2f0924307313286011933702ca45cc21d85290bf63c8c2668ca1043209342f34cb580464cdc0b39173087617ec1a984210bce3b9c26680a518f532061258c8100f93276201925709b52fde059922f1939240e059922f00aa0bd23d4c6d50f511fa61a292ba86771fa4293890309b632f42018cd700ae32d429f81c125ea338c19d8bf717da05c45fc4ce394d6176c3694cbd8d3a338c5b987e91206197434986891979338e01187e90a4e240c9058ce30aca4afc5e888f499c71fa490585271206136c03883db0a7e4bd2038c023080a4cdc0b3807099bb251433b4cbd8a4e482c65e4cd78d3a2d9c5b987e90a4e1a8c35086d512463c7453c4cbd8046209c3f9882909b60f9c351869d0d420eac5b392bf0806161c5e88676997706dc4d749458046420a481c12d0fd2149c344853f186205944a28cbb120615ac9cc4cbb8d461a74350811b16e5251629f8689247a25147c44b578c6a4c0a3f4c69f0d3a2d5c2fd86d519762d4465a8b030d46335c3ca87e9197a0ad432d84b719ba0d9c1ce922520d5337666b87950d3e2d4465a8f4b1605335e34f865d10521a545ac4cbd8d3e1a745ab8cb51606235c1cf4cbb8d3e1a743138b569973027c5f64cb78ae24c9a65ac6890d3e32cc34e8b5707061d52659c53f1aa532c631a9244920715ac31a85e50d524912460c69f1d890466078811890c70ecca09408180461804620824b00fa179c33a8f0301010f361e683f080df079c72e406b8c0a4362011c90310c6008c03588c100db19fc97d406b8d2201ac037806d05be0df419a4caf897e3e42656c52709b501ae1a0806a99570d9c5234ca9891e1032652c091011a3632469c69f25d902de05b807a907f03bc0788d8a80d7234c4818023256620fc03588c0907f01bc036883f065501ae75788310f3239741d281e7056a01aa441cca51c7101ae037806b1105329e1b5916c994b166471f4ca3849e0d72360c601049645ec1ad867505be069c35a86c111210f061b0838318360f02500c67d0cfe2802650c4cb099a4f0a64fd1e718c9277e4ef8da89933159c7b783fb0b210e5e1cb9332992f113c40e4c7598ea34a2648cc9102de05b46a14c91800605ac6724c77812a35e263accdd02e205ac6664c6f975614c45df4c6b809e3b5c06791dd03a6405a241d3c9001a120a634c08b0122335a041c54d0105188624982910c4131861b1835698bf123422784c31fda0282626c4930991312e23d9128989301f42568890988f01541024c438c0215cc12485e498830d8c1259054987b05a41af4c3b895a4bf261bc097192130ce046902c8107123407b8083213530be1b0835698573abc7598df29853005c97a4c2397a236aa18ad16306291b3636692e90d9d300e047828b1f812f9e3b6904726210bbe177817c97c7092c9854ba7838e148c8b8447d890a11f423f4b2d965a2e442fc8aa4965b17dc2fa8a8895873d2455285f317a52ac631386ca948f1a042988f46895f12bc1d041dd8d661ac40ee4a138136375a3a3cc951f5e1d1a507c3411a79247e0818fb09213458c0198573248523c63f3879303723d3c6ae855290e303b443848e781361e1246bc367061122561f382f4912706d47c8487d895a1102218c77b086109f6049827c90f30a3407c938704624b0a439c3a11fce3d5a438c44f091a3e7227fc51f02ee1ccc3978f310fa213fa428c5a71d9d21061d087930f2a3d84414914c907f0d9c929483d8cea0cba41dc1b72661208e6f68dd91bce361c4118c48906b441477c48159aae2ca23fccd6d1c2a053c6dc457da686136a14cc299052a3912104ce111b2a38547048e0319be0a340e5857d04111f962e68b29035e27323f1c08518391eee16b90ec8f671a342e347ad82be45e23d4c62721411e4660d8f36843b0b8c10e4209853208223c4c08f26d11e1e2498f288f0b148c89f476d892a4b9a3b5c44d079d0ca636c83288ed3123c97847558daa453a3a7c2711ea51d2e2958fa88e9307649a2474581ce4d2a3a0c2cd20f91cb601b8e7a8e5717ec98446798c0e19e2394c68927011c762fd91228e27022c9a3470f82024e32383c69b1f851be61c88a46868701ac1a1445f8832117a374c5ef226d1b8e2fa87f88dbb03ac8cc46db86ca4b92362c5f718e91abe29491aa8cf30d948fe465986c22ac2327c5671211193663b88688c970d8463c40af840208140ea80ae8c9303f4894464180b23d5231fc46f1859188e02b83db08de10121dac3a9076a1ad230dc50d1dd117ae15585df229517760c986b90e2517669698e90855b0ab411445cd836206dc4d245bd8d32209c3f988290236239c1d545bb9b063cf22dcc60d06aa392c5e845b78c5a318a217c607059a10bc8fe4239842208e22d9c1b7241d087e630924b1fdd079610f81e48ac7158c8bf45af8aba17d4777923a8aff45d4856413d86ca1b6409e457d845a3c1a199c3330299102e0c3840a8a9f027c2928ebd04d114e62fc93968a67093c0f244ef8926364a197c32f06620ab429d44ed9c12368c0a98c6c89d7)) (q (ReplayFast.packedGroup 6 0x143a150c225054209fa515ca2b13e502fe08f8121017d29de5b685f314ed35f60d385489ae328342ac896c828f479c0a34d5d8c5249d24e5c1af036e272a6abcd7d002d353e6fd8f5c9a0740c41414cc388063462623c4cd0996038a61bc5f1084e42ca5f5c60f1de51c9e795911a82c723346ae8f4a822b1a4c4188799105e1fac4138731105206e42918f3d0ab2362c1d0849101f2064c1478ec30e161c342fc809f147a1c9c469817d022a058a5b2c23b01952d7e125836718c12c3e06680d10a9110be1b2842e93630e2c1c680e28d8326c43608b66960b04c40d78d3c959b09fc623828293631b042f88b46921b052409a49078cf6146c2988d4e91e348142598c6291c70b7c1be8dd31545153e2fc854e90830a3c01047f18d361a745ea475f823e0cc2392c36325e510a616b88e2876b0d940354389896e4b1a19dc53125990c563aa8387071217ec31386d50a56097c1da8d5685770a0c7758c46834b0b7c0d281a1017f02fc19a42559ba20cd210ac38306c21a2c12a8c6281b3085406c838316d20aec1848acf16e60b5c9e886e884bf0b44392421581b20d841c1833b042a1a2c6318aa304ab28dc8c8421581b237241b0825507061e0c19d8215168a093437388291ece097c18a421581b20d8412a8214867703641c1931f0a320d8415d878304aa09347ef8315849a4a9c56642bb870a35c212fc24d198629da10acb5d0a46244c4d840d981b22da40b082550bee0d8c53d416181b22da458686d5049a2d8429181b70d4e1f3c3bd87f702c229ec6c390e9159e1a2c1c78e9d24e21d54296860f16e63d347238e211a0612dc212823b07ce1134405912d16990586586824d16c21b54291860706c64d8c86c8b59169a1a2419d8d3716e60d9c213831505f9036636a80d9160e097c06c8215160d036606c816104aa0d8c15d85f712f90aee06c89b084ab17b436a90d926c60954395823d0d81095636a85ed26c643645a385f90be229d45b3823d8d120cea0b0c161047a09549b882bb05df148c50b42bba6e2093415d8d3706ce1e0c50c42bb849a29cc6618b0e84ab093433e92231b1908f636a824d0c0e248c1b1936321b2146435388110f32209c7b38beb1e960d9c3c18b5516920bf4184860f120e2db20b0c6d5049a23cc47b8b5d0fe229d429181b71a6e20dc353875f06ce0a3c40287390ef60aec3c1830905fa1a2416d8b6516ce183c367856123ee173c296853f04ae08f412a8f4d16a61e14177848d085205840998f908fe31b54126860712460d8c9b190d90a322d4c5a38d37106e0d9c402878306120bf45b28b670c1e483210ad3711411036612680d916d22c345b081af0a4604c4344821514f6361c2fb82cb05dd085609885230daa0934303836326c643645a6833b0d8208545d38c371e85036636a80d90a32148c4918d8d16b9036636a80d9160e2c140d8890d04bf17dc6da836314b9036636a81af0d1203645af87f1124617bc2fa85270a560cec5a540d9835e1b545ae80d9121a04c447888410e623d841b381c702fa0bb40af825f05aa36ca6dac5ed0bea4364580490d849a4cc47f0852d0cfa19fc486433b8daa0cea5afc6890fe217dc21e8a7306120d9c92a47f18daa09344089037104e0d9c7b387830d9e2d7c296921e81b3362c06c867d0a5a33245b245d18fe220142e84db3a51a29d26d4c523159104ae095821700652d1629285231689369e2a280e28d9b1b5c1d986cc9b27364c683cda7089e11346834da79d1611646844d939a163a542288e8c9b1b4dd45394d8783ea29ea6bcc3831ae31e0c2e34d6d81fe02c261bc15f05aa36ca011c023186d31de0118c768783008c1e049df8046277a484c0231211190601186408d9b008c366464b8046192a611c023184516e601185b88843008c2104c178046305a10cc023043135a60119320801f008c0074d578046416a6a1c023275134ee01193a49a57008c8c44d2980464e8a693c02322b5081e01182069937008c64d42c580460b12691c0232271347e01192e89a37008c9144d19804649ba68ac023214933de011916297a3008c5e84c79804631e260cc02318313396011923899c7008c8e14cd7804646c265cc023237d32de011903e97eb008c8984bf38046449a5f8c0231dcd2fbe0118f2e81c7008c0714033804600ca5f5cb5b161d0cee313824b06752fa6307836705f92d6e1268fde961f2b248138b5e921b1b546648e9d15990cee19d86ca921706bc1d24907884e391a409c94511211cae2fb93648d8317d42f78b4a8c3f14fc90245bd83e6157416b918b1b6910f62fb85ef14f10cee8718cb70e550c563078e46852b0d941e4424d80461a6c34f869d0676241c486890b16b62dd42fd85bd0aca2d8c5a78527193a09340b38165062a10f421f850d17a200cc33b81c9049e3bfc985821901ca2c3c6308a7d1206027c5f98beb17de2fc40c9829509363f4218ac5fb219a332c1a6864326c50936011869b067616f434e8b750bf61a7c5ad890d16c6149c4448565193a2d3c98385150d8210fc53e8bd1049a0d7c9858cf9062a240c65c424d80461a6c34f833b16b61a745ba890d0b7a2d8c2938515087a10fc2b285fb193a2f4433b8eff11124c1c3608a7d169e093c2ef824d0066240c088809f17d22fd45f78bf1093a0a7430f818b28b6204a5b1c0230876) (q (ReplayFast.packedGroup 6 0x439a744c4ab0bcd39f6301859091df02640498d9311dd38ae4d689b90a6226ba59bcb37005e111a642cc851489382e4ab92811995379e2b58e2a905737ec4154dd38c0615a42c84dcd8bfe342a6b1d33f07ae4c2a612cc2518d9342e2958486985f51c480e80e71a153096728841d1ca90b2616483ad04a230ba233cc251c390b0e2338ea480f303c411882c3200a01e26afc0cf01ba06fa615c26b1ac5176601c8037000506ee07781ba8b43176461585a1191532be30490d8990b28a42138a3098573a2420c8c84984b107c70b4331a38e0cc260fc22f1ca92e1e6938d188ffb1ff434a4b7d9ba62df428d8b8697d3147c5d04abf8d163c7a55dcd8322ad27d634a83ab904e20a43f983aa87db0fb465749a5802e4db24cbc3630c0a265c142c09701260a124cbc3630c0a1a243948e471fd232dc9c780e2932b41cc636498d8a423f824bcc6b309b524469058910907f4eac41347ad919a1eb40e346f18d3a357a372c69d1cf91abe8d4930684d30f9c72041b38be617c44bf4015802a06cc4cb8a0313ea2afa0d9c0150cfe1a4c4138f6100da25cc0d98775130d06ce1b1867f0d26209c7b0833f002a01b44d28973008206cc30590e503ce20c43cc87e503823c6a0bac60907f21aba020c1f321c9005634e8015008226344b18699104e20c43b087990dca25e42f982b91fde48740ba81ed04d11b9600a8041131a1a644138963067e4eac4c886e5132a0ff49cd85c5044e07044c981b718551b96372896280831bc400a8041107e27d634c88310f3220bc37788271ec206bc48588c782622fa4178483f8d3a278c2f9883e8de3010400a89f5149604c40f683ea8083231c37881c1067e00540d783630b8a1a644188799074a1a7441786ef157648742f885770c0e01046128c1f07fa3114615c69910621e641d28e0904621ee49208c58984b1a644188799105e1bbc4138ec5035e242c1f58be984660572020c69910621e644138f610e6228341d2813102fa0fac9b580409577181c1298de71c424e6c1fe85c50f72089c09683631c123a340ae48c7802a1bc434c88310f3220bc3f586ef15761a942f785f1102a27fc46388c915d2154c92983a5026215640c9828f0922309255dc69d243a3aa4372883f9bfe27f2378c01513ea1b9455e81310d3a0cfc55d83eb1bfe079c2f883631e262ada372c55f0bde07cc6e640498362298a00ac0490029134e7748016809319fc349882709a6012437281c10cfe1a4c4188799104e3d8419f90e50b8a1bc41d2822d0466382462c8227003a0212372cf611e8204b44379213275625a2024c67f0d26209c7b086e50eea0122269c06f0b8a180c2bb84d317d220fa60fcc1f1c052fa60e0867f0d2620c43cc88271ec20cfc87286f106c63c6a378c67f0d2620b440189cb0ac230ac1088e0b13522fa43784f1b874a307e15a822d04fe4cfc704483f838219fc34988310f32209c7b0833f141a0d8c70182530cfe3d041d283a1008a0ad4147827f050e4cfc8398e0918b2072c41f8c1e89a719fc34988271ec21a747a0812d10de134a789c5c510de01ac9cd92410caa089c63f44d3a426134c2f8899c9e2317c44f34e8d89ae136435a90bf1c2e195470e803d1c22107c6d9c2311d1930960ae8e0101e61c2a00ac33f184a005433f8693104e3d847a0812d21ca20c43cc8db3042e07045938085074a36146bd8c590b8e0d9c1198783148137fe291921c802b19fc34988270fe6165491f88070bde20943be8f610d3a3f848748014984b19fc34988271ec21fcc6ff8c250b2937fe90989a2984b07cc372cf410262259227acf2b11e9134e91189a087a31b5449140499e8204c44bd4015809222cc2af869d0cfe0b5c7a081eb184a4cac1e88117002a1b943ad84d309ea41846ff8297047d369e2a38da69e0f17cc2f88a4e9c4f14847ef4d5f8be64e5a593ce271abe2c9a12fc60504bd06961c681a4989b03e4626420f8cba083a0e8c49103a1103e077840e99030d8c6404b6b81b22daa634c08d18d128de1a98a369e0b1a748fb42a985521792777c0631f353b9e2918f8a8b730d2c2dc413b81d604ea06bc52501ad0b0628d82c089df0a442774d438126350a37cc0dd0df1088e34e8222841f1a841074ed981ea50d2002c187000907460c381d09a5349fc6944ed78c024e7a60dcc1b263909962fb8264947b148c51e4ccf999e1c4a69dd3b11a75326e60d8c9a9dab06545fa48158fca17bc7138d5f1029379e2918de69d8b4eac09889909d7f007c054805b15e132e68f98c1687270e4c1c88cb89d7b148c2928b889d7314945c94eb5872218ea759c6a90d5a09fa615c61118553abe0968cac9d53148c5744e998a4a2b5a74ac52513793a3614693349d17068c3674aef8cfe19f4577451782ca145a73dc1650a29340e1b286071a061d0273cce4702d1392e36a936f1a460bf2723c39326652a7e0b38e9895172a2c2908a9e9c43148c2928ad49bdb14942918a229bcf06bc4c945dd893e17726ecc05900652f562f98bd4944f17cc5134dd78a4a2c4a6e9c51d0a422e825a5c0fd050529be5a58a6f0be229e25a5c5f30bf22d2a6dfc60d21b11bc63788cc49b731fac8ab4db5820240c26d9c67f0d26209c97d93ab137936363b8877d1e35361e681827e8543479c15046338a7e149c91e4395872a18cc7794b6d8a7e) (ReplayFast.packedGroup 6 0x91c305821d06c220cc1be82df05420cd47c380a31dc23eda0f8c06d03d34e8417a856503670fec661413986fa2a8c03ccdd11f3d01d6082828680db01b410480750cf21d041669073267e0cf463f407580da082403a85c50db20b341948a010d2a209c0d9813913f227ec25e93ab120e280c03c8a06836728549d581b2827301b410483291bda07a409c8ea7144104e60f4820900da01d409c86dc83d317145008695104e3d840f4921312d107a6104806d059a01d42f8813903671d0c50d41398b8a280434a88271ec20b6c90990e51e82011416b882f0fd620943be82530aee455c0d481ad1f6e0d9c6628305039607e480a873e80eb27f4511867f0d2a209c9d58b83147101b610481b300da293c34c88272756295a036c1b3027201b410480750dba180c36c8803182a082433f8693105e1fac29084bd082214b42e28c5b0c0619fc349882d0f62209c7b090e51fbe0efc5ff4075836604e403682090bda171462d828d00ea28bc53740758b8a19fc34988271ec243940f481f10d4a0b5c412877d105e1fac4168fdd056a108c4528a85042208e490982db198a0c1c03a8409053a063c2a88f8c8847171462d82090cfe1a4c4138f611e8243942f6882d0f6235b425e8abb0be20efc554821102e233ea1dfc2f507ce135432b8423077e307a146c5c50bda19fc349882d1fba0ad45398a9919c2084411c856505ea3c8c0398657180106ce09c854b041206cc2f685f90be62f9209cc06d1bda17145008693104e20bc7b087bd0fd60a344f289e713c627a425e8f410ab24eac0b889ef05ea0f9c3238139084a332a146c5c514021a4c41387bd1bda0a344fe89f913ee17e425e93ab08c622545014a278c4e4c2a146c2090b8a28043498827144e3d847a0812d0f7a1b643018ded243a1b7434f869d051a0f9c7128e811dc62882740c4bd08c5389634f8ee31459289e3018e81145e289a67dc65719f5300661284d5077d01e630182f50c4e332c3d4921880db082430186d900da01e440186dd180230566ff83610d3e4d8c53f4c0180f2200c2908699105e1fac208852d041201b403c921d1d962ffe6148e2490071a64413860304122a049d58a2f153501e6036807903671a647b181b28b470e0c1844409842220943be882d1006168c20490c280db082403c8699104e3d845ff85c500da2a14527867d17d23052036c0790d3208244138f6117fe17c40368a579d96295a036c69900f208244138f6117fe17c4765806d130d2ffe30185f90be61dd45f2cadb145f0bd43abc4d511110f267e28774836707b43ba8e2115f901e610485c514021b646f68695104e3d840d98fe10cce3f6c03c82ea851b0bd46568a2e80f301146f6820907360cf41e48c0117ca03c43ab8bff267e2ff4146891300f13b8e2939248944f289c78889ee944f1a8429c8a269d0347344f441b384121b643018e81036601b47838a029d971b643018e8185ea13549244c1b8c160a1a1e4d285010e4904081897907912e5e6e58b9710212fb64088d4b0d3a2e6a5f4c13112fd082600a820907fa0bd2154c36304960aa25c1c7bb05e928ae7408e85083a320a104c01505ea08243ddced700ae098a36ec24d168a4872104c5c5002a0bd41fe82088a9707b472e4209802a4e8417a83fb08062f4400a93a10aca0bd41fd84030412149c33b8f970066137c7714209802a3ea46448693104a1df417a840307f648bc19c93a117a2082436e8d6b1c424b846f6854b0f762fa236ed1671a961a7c5f68b83013e2a52104c0151f520bd420183fb0aca3e5c00a82f51d9648bc6b183390bfa02140e086dd088235cc93186290cb631fc3568a0d1836082236ec1c10d4a1a8400a82f5245e358c19c8ccb0c1e191c63f8a2b141a206c7018e1d1c22337c70d828f0db93ea600a82f507f6189c36a932919953e9632e913a9f3714948494f9984aa4a327cbcd630a6536b68f38dac987329fc2f98b7e816302c48a28c3893b735ac4ed4ecb8c8a3b2c66543ad95d60eb41ab4f958bea17dc5274f938bea17dc4f34f8b8cf61a6c7ab8fe1104e27ac94385f513cd28ae5038a2b1fbd27ae4f585f9144919360c8864c9f0f349c33b41b3836625ca7c2c699243a20bc9808ce09f0747545494f81938a109c4e046d192ae4a042f344a7894e12943684bd397222eac2138bd28ba317442ca4f3f9e0605a231cceeb221518de31c863701c518ee79f931a870f1b5c1c3863a83df07bc72f4f7d977e06dc5994c399ada30e432d4f7b8a462f227b9c01d015537762928b94978f2abc7208aa496771b548a84af19dae014c13145bf95e2014c7d380ab08fe03446ee403b807616fa4edcd4b1fc219f445789db16762dc46e28bc68b5f14942d74f71843217927a7d3dd1e9d3d76019843f08413d5632f8e5e9ea722b47614f518bea17dc5404f4f972617e45534f498d361a7c5dc42bf857e2dea79ec5f50bee297a79bcb0d16ee1c1c5674f2f81ba09440cf4f2b96e62d342138b589e530d5c1cc819f86ae067c1ae4f2392ae42a42f14f1f967a0dac57d4f1d8a56426278dc63d0cb53c4e91a84e1260d3a9662c8ea51c2d35ce0708d729b4b1a6c6d2472b8e562d1c2fc8a749dd317dc9ef4ec5836206bc5954ea9939e06dc4d34ea5883638625cbc51f172d32ee65d899a88cf119c62c499f933e14c44d04e8d8872)))) (q (q (ReplayFast.packedGroup 6 0x1a847ab882710621e641e4816103d22a5c96e86dc907f235c6bd483d91ae3d2a3cac8d70741197614681e902c2375c32e8b310be2244c4d1465d83d20a340b08dd71346244c2fc83c914c90c162fd91ec82c3058418293710f2a37b432e811b07ce04b46568dcb24391e560b09375060a0f24540852317d2046a381c7930f2a3e944084305860a0b7c0b0828d03d217b42f78703150e2e2458b8363105a2e6c1e8880f0a4e1c9e1c787831c8e1c9c0b4482d836e0d8c33d8f5710e6363c4138367056a1cc4946828702be239a381c5f70d4a0c14146816103d20f244018f3d1eae20c43cc88271ec21cc44bf8be9035e4eb4178817d10e60e940fb80eb01420db4381480384723d3a195d1531ebe1d0a0b0c525065617d414681e90cba0fbc0b04239871e08e2195c5250bea046c32e812d07ce32b419583c911be4872195c65d07ce046c0968cad26ea352c195921c8cbf15ac69543058cbe0a3400a937107920c1232fc65f051a00549ba83c913cd197e29285f50cba0fbc5ad9375051a00541e489e28cbb27d432f865d23fd1f9616f86768f7b2e142fc8a968f6327249098ae88e7f12dc99246dd95d22b5c29c8a548d5f4e845b145338ae614ca2b7c5270d5d07962b781e484bf1b6412f46d38ae23a32319c69d186d04ae3a5812a8bbb0a742ee45c381ee4ffa130c6a504c116e61668d02817f0b9c05f45518d1218ca18ac7110629152e1a78cbc897f02542dc44a781fe350a211ca5b25f6262a146c28d0846118e3a086790dae0e0c1228fb7166a2fd431884a7258d108e14684230863318c3458361232228dc5514305860a10c47ca4423851a10463448409867a0f0219bcb930fe22f0419b8dfe8793092c76b87bb15e2006c00f8cad077e19d479f917a877f01f46248440851b0a343a0867907920cf412283be8793344409e8f0101fa33921dfc37d15463edc7808ed4851b07a414683bf1e9e4dd49b889f2841f083c7aa8fe0877f0a340f4806108220efc5f493ac877f17d49b8428d83d20a345538a4103da3d3c75c8afc851b0efc0f4840907923d5c4138f610d3612fc3478a87051a15ac48c82d50ced10260f485c687932a0c7ab882f0fd629d454b9157036226121dfc3bf03d20f24204828d0aa2018434d89e913ce389c4f1440983d20efc1e484091e9e07cc9ba820f15161172204c1e9077e10241e4c42307921542211c54b1eae209c7b0846308462a0a231cf57104e3d8433d869b08c617e44c683a321ca2ba2231ca970a42295454b8f5710521a6c7ef8361150e118c2b5871d0c4a4aec29384251da64cfc5478b2f0b85152e57a854b154d1a4e633841b1c710efe0f483bf082215464f99375148110466f68f8a879328d451285211f150efe0f483bf1e9e32241e481f3231a2be42a58aac877f32240f4840908220efa231c513150d0efe7bb83be88233d5c4138f6108220efc231921314a90f2657a83c9154d104628c85270821144e36c9150897f3c9c40844119eae209c7b08d4b057e1044231c5f908471dd456b44119eae20bc3f588250efa3ac44138f61152e295455088b11506291c298885704220b5c16d829d06e6185c1838f8d036a12fc2aa44099eae209c7b0830526e10efe7ab88271ec2352c74c92131d29077e0ef85e4860b01047ca428d9f2627aa10ac0950132144a0fcd3e11dd24d820f8c5a111dd07a62e2802682c70524197415981da317a06dc60f25fd01b6293853f16da29ac92886d2804f036c036802703d207e40b181590d322e5c41341598d3220fc0ac41638a7e30a20acc1c11d7a1f9490e834117f1036e036869910621e6441787eb0dde209c7b0802703d21a2c0fc80db02c60564580416383f2009c036868b03d21a6436a88310f3220bc3f5816306820c120b1c16319c10566588899d026206c47008a0a81b71b542f887e502b22f0c33e80da82b3455c0b18b0a81b71f9459489cd1b16231c51c40278c0607c40fc806d0d220efc2b486990382209c41787eb01b626a40ac836308120d041508463004e2fe490a8dd109c20d9c4ed8e1b1bb6387c146900c82b326a46b58953042a276c5f6869d22ae2f2a06dc06d077e15a430181f103f210441b182a11eae20bc377869108120d0409b8463004e0d9c40d884501b6352c0ac828d0fca18444e541599612267c098815902ae01dc506441180da07e40f88f57104e0efc34884110812108c231c4e11851108e21184630d4a2e5a231c4230d36352c7c28ce10a6230e2211c69b0a4a352c7c28ce10be217e42988a9088233d5c41392e11a964ad453493ab14bd10261a0883c877f29ac03643b98caa4d8a1c2c5650bfa17a46ae930a86571a7c54a43058d160d8c1c78c9f10150a361d088730f2a20a434a867d115e17c45ed42559b5a0cd211cc68b0ea9082620183fb170d07e62e281f9059a07e436c860303e201b410483b90d2208e2104c36106fa464455193631262374419541f98b8a07e20f2c2e103c9036e06d8a671b422df20fcc1f100da0824305836504fe0a1c0fc86d7070a318c90288f1078e0aac0cd8bf483f3182c1b2828703f219c405e870f23d644a2104c06d03e2180c104423985be0df44199191154636b412a816705be29ac3488d27066a32fc27092f4842b29bc36e42098db20d841be8aa3078e08540ca904d1abe3c0478d41f9a322) (ReplayFast.packedGroup 6 0x8ec7f980590c960d6416a833d018a16845268e6314f9031625689570b42031415a8c0b13f103160628a15158a2d246ac8b4e8e4b0cf417f83bf027a0054392903113f51c9617f813d002a215406780cd01a2110401785b986c6092c74342ff877e163c42a85c512ae0bfc0688441088a4b5c167833d0b72191439245b9827a094c2dc8c2d13f516e62d08acf16ee2c3412c836b10f10bfe1df85890b1e079c42a83850b8a255c04c86031f6240c42dc8f6f075e111c22080e101be12b47b8823b1fe60164325835905aa21ac19c8c0b056a476417f8a0290d73d244354a0394f62d34062c09f018921ae2d0886b14f516e61df8fb10b1e21542e289570b720ce450085a1159e2ddc50e8b0d194e2dba500c4a1099d16e630186d91aee16e41668fb70bbe3bd44fed00118150efe301921505ea1eec301921505ea49d41ed838508060efa4fcd27b1a59192e06880e10d5a0d8483243bf81a2038463c864b23950e163018dd1077e07a490a82f524ea0e1406880df2226002c1a684d51e020cf435a8c1d0caa31fc4ba43bf8b1227e41df802f02d2033481889fb109e005a4fdc3630c062f8c125864705050efe1df844693f33dbc89792cf088127d60fe81fb006517662ec807a93e734640a649ef97a20d7a094c6771dd604a46b44855861221524f5ce3d191639547488e97045e468242ac8550a7e37aa43ccc831cfe3a1473888791c9927a607e903093cf17144ab49e380d2024424a8fc093bf03d412d81af0579190e3218f2c93b7024c04c848493a32ec4572821114611ef67a887bc939b45ec33a807c8c67147431949cb87f6100c4ef42b186c615945f1824b1aea1b4c64d8bd10562435415240db904e20943e98eb101b5211e0758c02891b1234226884688db1064236449b8e2e1e9424d93c510d926865c98ad706d62c4a4c9c9d113260dac4d040758c0e01d24e4d2bd251901d68398075010d267e79781691719239e06790de85ff4b7c473841d05fd26765868b05136d1d7e42e813519ee1d7a349c6931c6d26361718f34804f21bc013497f9e1e244a4a9d37f1311244e35591ee91e3394424d8e568c7b177c31e48ef94f6153e15c854e91cf32446f08c9119b234d246bc60b23ce089499d80cf1b0d0d5e8f391c706ad017e02f859082c71a4467b8163006522be305856903f6164244acb4b1b0d224e1718d9e90d7032c5a6483fa25e3faa41ed1750ee5074e0e98146905b2dac2988b5280bf017c6934803988e3d6a3cec363101d1e56799817c8e9f21743a54727953a06c44c4470385be454a36ec0551f4d00a629580288d971b6478e46a38ca21212337c79d079918de8398fb10913041c24443058daa189c18287550d96069c623427d86fa319204bc09704f9189643591af049e00ca2bcc031181d0a36100828c83df17dc0f7454b87ce16021c9c3a509de344a131c5ff06c6092c13180a9014e1b4c0498bd11936067c1c98637086a179a253c36304961d0c13186d3012602a45e88c9b1ae6129a00fc625002a15dc00f84bf8436171a229c24b0da60d8c392915306b6101c25f442384c60cac0548bd088170d8c6df42a584963ca200fc01f0c4a00542ff8577054a171c16dc6d519621e0c2a58de6854b114c152937508450a9600f862508a615dc03082a50c4a1a544188799078a352c34d882f0fd620943be8eb1104e3d843518f591cba0b5c02082db008a15e40f5866f2656102c8c18d011ff20dac9188df302c2064424f829101ea3d4a205ca6114ba227c531885711f613441f18d91053a102c44946a394a6292c528853111990a96295801520da0a942b8865d8d463282229c67b0cfe114a312cdc9003d114e9ba8a5a81b7215c06d84fc885f10ec65a8c808853092c8a98c49233e34521e2c51f0a462a32152c2a522e6183c88b401f8aee007a0b0c1b710e500960178168803f058400f806d03ce397403681e7004a17b49ba801515aa2adc5278453078a3d9c16a883104963b9a00fc01f0cfe10a4036401f82c201b40f38ad51c42398456d865d25761c7431282010e9e4b1c217801f22ea0eba32ec1e715b219f47308adb041e3f1c7b38f9505aa20941948eb115a608f48a98cab15bd114e10d8ad883f317d403681e7041d058603681e7272901b60fc81e902c201b45c7869d0dba2e4c32e8b851bfe17b454383630e4d01b60fc81e902c21b745c9865d170a01b45bd869f08a637fa36ec65d051a07a40b081f916262e14793867b1a96363c2f682df105a2a0c15c8a248cbb07e40f48161051a2c4c5c28ad70cba2e4c33f8015036e3c9c72e8d8f07922a0c12e86dc8cbb06dc6c245338daa0c1219bc2e50a6507e60b081e903f20cdc793811b0262197434e89d28cbb0cdc0f481611e4e487219bc65d051a07e400a816103d217b42f88a8706c62ef438183370e4f1b549b18727101d1c0e16f882c83f319740b081e91e4e07e408d8d4b0e061e54098883d13911e5609889d68dbb1c0c3ca445b95ea19fc16b92eb13ad07e632e81e90bf21b740fc845387921adc40141f98cba07a40b085f90dba3c9c1e485f9152e3d3c0db8f5710e6209c41783670e623d843e987eb05be07e40e382ed02fa057c336845308b60d6427e85550d6645e415f41f9826207e236ec16103d21b741e48a9714aa06dc41f46dd83d21b741e48f4e8dbb)) (q (ReplayFast.packedGroup 6 0x392467a8e090ece1c043cd87db000a1dac0e8828b0b921adc3798e44827718540688e591182131c7278ecf07b221442c98ef70b6213946d188790276392407f81090d7904ee064813b19ea015c5e8413b8222395472c8291056a395c0c8806509260394068808b24d217743f08e4d0c3a17241a78e45245604ec8e8812918fd1af635e8cf4898f230472b81111caa124c072841f18da041407d81031c9233d470484590ece153426348c189ba18560888e55184a394407d8103083233d470486151c9d21e607d8cf502061af23b3cc951f9e38a2367c3531bd1104e0a18e50857b17ac72241118222191472c4111820e31b40808cf5006e042c07286cf0222395c209922d057a01ec24ec4e109d90af62098e51093a044472b810d1c920a440838c6d00c6040467a808b0216382407286f5057a1fb40c08de88827044426e8e568223040467a810b1c12173c0858e09030e040467a808b020e31b424f80e5021a392414886cf1c9e018c6978fcb0c1e3ef4209922d10f21d9c064805909ca368c27182131dd6044401983df1ca6447c1298f6e90f3041c085880589ca13b2209cc6d0e8a13b427284131ca11dbe0b68de8857b1bdc7bc86f50d9e393c0868e490522041c6368063020233d401b808b0216382407282bd1db21fb472681831b461bf4228930f1ca51bf605082570b4f0d4c72242bd81ca0434083810119ea042c70486cf1c9e0af406880c9093a12647288e5307be05c44ab8eff1aa2169c87b8640857b1bf43b786f71ef23f2c724829118da018c63f8e2902e2325412d8d5108a205b415e8e531bd206ac0908d2f109e127c72b4767811631b403187ed0ece00dc7248c7f1c52277c777479589c2368a383c4d91aa11b3e0808cf502161af6704861589b2173e0b88d50879331b472a8c25083e3b3c72742fd9c1231b427681551f123542111c37d0785071e1ca80e282af183c40d41378d5a14fc8cb40eb85be4a3c3ce917b06ce366c69b409d81d60274295815710de04b409b8b3907fa0bf45ee8bc523e22bdc16f860d038e4a5496c41c796de02741fe813716722f140db886f03820d049208ea481d72f3c0ab809d0a5604dc17e8bdd167225545e281b701d617bc5ec842f08a62ec41b383a10f2e1fac47d40eb826e2ce45e281b70a46055c04e82fd0a5618342258bdd0d36094c4a888110d4e34dc38387930e720d9c1b6836f15ee0e94947845305be057c5ec8ee7038e1e142af823b007e03ac78286151f39027617e8bdd0d3604dc0ab8253167225445ca8ddd178a06dc30383c9179e17d43538d370e0e1ce41b3836d06de2bdc94782df0e06057c7738bd90f0a08ec04e8d4d044621c435c8f4c879337745ca82fd17ba055c1e481e703f607f435e8b6f178a2f7434d81370b9e2ce235ecb9502ae04dc59c89550be21e545ec860f04963eb472d8f5d15ee0b7c1bc43c9826e2ce45e28ddd172a0bf45ee869b02ae0f245ec8b6f0be2173e25e916913b10bf609b8bc50d7a2ec428f869f02ae2ce41e886d50a562e5411e8bd90be2109c41b8d37100a0d9c34482fd0d9e183c29685cf0cd2230235ec1570a4e0f420abca43155604dc59c82b902ae242c4ec4157955607b43c98f6105e204c44ec4137978a1af443c8157026e2bdc1c18bdd0d060d9c19d832917611af643c837f12aa0e040ab86bd258e311c5ca87958bea17c45e78be317b11af643c813715ee0e0c5ee86830d360d9c30786bd0c522f645e285231ed617c43ca46bd82ae21e4307813715ee0e0c5ee868306ce0b341b291c10496427c0f386bc90f3055c09b823490d70914141481982ce3d720abc1570f2b37245ca44718a4604c490981b10f29055e0ab869b0d3a2f742d18bd882af2aac2fc8bc50a463bb4555813702ae2bda1d6c131036211c213ec5f90dcd055e3ba8a42826f1a448c8813905be2a8c1be83610db2290c8f3827d066a206409b8fb7078e0eb40f18a6a826f276409b81a902620bc43bc86ef02ad20660f381ed15563edc33c80fd1a411e36342868115fd1dc651481ed15111d062869326874f06c41d3471d803a4d5a2ccc08f21c1104e86884131d1e16647274139a32204e416f85e124850d5e14e849f20321ae43c6413986c217ec36c936306c2464412782df0e3a0d5c09c472585be1594921464b836214c427f44479cce111a2bccf4513c1111e51f81ed154911065ea8aa6885331ec58744218d4e3aac7f042a98c16159412582f5055200d43dd43bf8d060c0c8838818870b0b5c1b58e0c846b0cf409e41d986ce1c0a0e9c5fb06c2092c166874118822b3462b857900aa07641728f1908423124214929881af074c0f48b4d049a10941c283e7046a035c53d43858c060bd42c885671aad08d61ed87bb1aad074e0f3885503a628745a6823505be09341df8a7b11de032c8db8b0c846b074c42a85c516de28745bb81e70c062b3c62282d70422439406287770ee23f743be823521da0ad458688890a16491c83341d390aa17141c2882710aa2d147b085890b1e079c12685c50c06204417582f105aa04b41df8a6f03a632b417f43bfa51a454c4468016870b1a547ab867d16e10bfe06292d7264e11042e289570c060bfc6e8918685ff192c60840c590aa17144ab80990c060e141df81e70b1e162417f87251ede44041d784470882034406f8fb11ee2) (q (ReplayFast.packedGroup 6 0x40c70481051c92022c09d81111caa039414781850e150ade0888e5508b204ec27982b71bd214345f38e52856f040c0b68e0884e700ec0818e0904da33d40888e55000209cc225844f1ca60f6c3a08de909b205ac6a8427380760414724826d19ea044472a81591ca2123c09d80e504e638a49e78c9484e700ec000813b01a20334064805109be13848b79035068619dc2c580d9080a136409581670a9100ee1368cf5022239540ac8e51000204ec06880cd019e03241398e0919c60adc01d83271c9e0af42c78e5301b215242798be6864f044472a80e508da0be63e38fbd0ed100ee7248e2900763fc464a42bd87b601742c784d901b2101444684e122de04aa15bc0c901a2000406781591ca209b41398e0919c633d40888e550896113c22c8e531c9e0f6c15b8fcb1a7e00ea15bc44b000209b467a81111caa113c72984591c9e0f6c3a08de92672032406880cf02b239441398e0919c63924247806909be138433b8da30bb606246978e5884e731b408882411ca909b60888e550002056472880fb18da03f4704824189c2103c6d141d18b1e31fa0acc4dd0003034400080051ca2004e2718834800b033406780d10222395472b854d1c122fd467a810318da00dc0848e49027600147298159089611640098e4f1cb20f6c14881d1266a34fc63f41d19caa11647278e4904a6096c12b8e291c8a01746104159800a394c06680cf01a2044472a854d1c122fd467a808b020631b403181091c92124409d815904a6096c12b8e291c8a17ac8a58e590b920a442778d250a6a42d43e54159819a033c06881111caa15347048bf519ea040c6368491027603949e7881c800b044472a854d1c12042472480cd019e03445fa8cf5020631b4248813b07a600149dd8c96800b044472a844f02760394067825304b6095c7148e45229617249e940018222395472b849102760004728800519ea07447048103021231b472480370106394c22783e902b20adc6a04083820631b401b81091c92020c0888e55092204ec0728013098635043e28c7f1ef2207412982570579004e0848e490206022c03481111caa124409d80e501a20334064844b08b208cc9288e4f1c8a0f6c14584430b92004c3ac8fb90eb63f2c3869269007606346d1805d1bd204944f9401384ae0a2c0348241233607240098e291ad20be4423818d032237a40928da283a3022c03481111caa04ec2e181d118da0414724828f0516393472283530edd08ce225845918760f6c72741d1830e044472a84910276039406880c10f8e1f74261844b089e11647298e4f1dba49d2060c13b022239547de8fcb0e8a05546a8876909b2393a041ce59010639240848e0900d204ec0888e550182210c3e387c304661f6c30c81d0846704ec7de875c8183382404581111caa04ec2e14083811601a40888e55092204ec07280cd056a0a4462685c30f8e1f143e18e091f963de43f680211866040c01d81911c9a37a463683e91b4600dc72981250dfa11640a68e4f064e3bac6b44005800239440348e570276044472a80ff01fa392470480051ca602440418e590522170a041ce5307a603f470480ff1c9203ec63680690222395472b813b0c1e020c0608e4e8107124401e848d089a35043e387c5010608cc3d087b505160fcc2e8876a8183394c1e980fd1c12061c07f8e4900d2044472a8491027603940608e4505f2300a060c0571ca603fc07d81111caa030401d8271184100ee6368c7f007638a2060c3d302223954248813b2595001607e8e09030e03fc724806902223954248813b01ca001437a86ff1f961e943e68c030182130c6268e450796112c61d8e58800b044472a84910276039400284c8818304ec0888e5509221032002c0fd1c1201a40888e55092204ec3e387c31f7a030461f8004818303fc72480fb18da044472a80d1051e0a441458e4d1cb239142ef80c10886324c1e5926504e6207c363859306e9030607f8e49051639141488e5901f631b4088826d1ca900060888e551cae124400084c71ca60f7c0608cf501f603fc6368e4905220a2c2d88e591c8a1f1c61d8fcb04db029c23785eb1c9e31fc13640c19cae044472a849101821c243e685b08183395c00084c71ca60f7c06480c118da04140818e491c120a441458e591c8a30ec2ef844b1e1632540b885291c52354428881d51bb103062638e530222395424885dd1c92042406045dd87be04ec148828b0b62396472287c718763f2c225872d056e2072060c4c71ca603040888e55092204ec07285dd0dea1bfc3ed87cd1f7d1776039813b0c29131e0888e55092204ec2ee87c70f8a3f2c3da84c71c9203fc084810519ea31b430ac8050e89131e0888e55051e0a441458e4d1cb239142638c0909f21b3a2eec13b0222395407284c3089e33d407f940f1c9100060888e551cae12441e48cf501f603f42d88c6d1c12044472a813b01ca201403187c70f863f2c002800100f516c609d81111caa039426443c98222395472b84910276039404584e51b4601940c883c8898f050c72743e998da00dc0318e490116044472a84910276039422781590986095c3e18e45186600846f483531c990f263f680c70f8613cc261844b089e3b4c729413b8c2a044472a80d10276050c2d68e4f09ca13741e489571b46395c08280fb0206394c68383e900ca) (ReplayFast.packedGroup 6 0x40aa8ed309e604242678e54821303046a88005000212442728da30c9a13040c4810882ab12a4000846508de395467a80ed092206246d1911302a9062604580c11aa20014000811303223e341448c770105061626e80c11aa237a40c2846f02de33d20c2d3071da505fe06085ce82db4c546d14159a70e404c246415589ca309209fce590522392209dc2d71b1a3d02088c5c70cae0742084d12919e904163b4804308b219ba060c0c11caa04140608e5509b2393c0848005000226bc8018c6d007a4e1c37a86f70e2e1e7c1e683f107ea3944008857701b213744dc84e51cae14d47e48da28213000420f900318d9041626c8e4f025a001422a845908ae33d48398c6d083e046c4db40c1800a000406084d9020a4304267915d1cae4bd49e0922d0e5238aa082c0c10207000450040c18a56112c26c80c11b920702060ce4f278231b40028e0901de030491684a3217e191432b8e591c920a4426e80131cae127c1a584e51bd24b8c6d140c181de00f4002807b0dea1bdc38b879f079a0fc4728801109ca04fc6d14005807631b40028e090002030472a81bf032e368c0a88d51038237ec30284d7111103060609073000a382400081bf032e368c0cc81c1018231b40a88d51027a3f5a063c4e51b45030608180c71b4603041208e4e8207030472780012225031e67a80051c12065c0638f891aa248d401b40c7800a38240cb8001126e06f2060c0010182107c0438c6c818333d40028e090076031c06080d310c64ecc88440c1800a3824060845901da040c12993cf221d040e0028e090182116407684c50f9a0014704913d0776218c7268c6d00c6022c81e937b02fe37a438a816f053a354472c84d7080d031e01d8c6d1c9233d406384590e0a1edc3e3881d192a1e1c12982571c52396472281d50bd60aac1288e530b920f3a063ce4918da11640458fbd1f961cb463f80c71aa2016409a8d5100c600bc08f81211b4637a40c484ef1cb230143b48e50818f05446d1876909ca3942060c4930922396468f8e56800b00040028c6d0182368c0a790031aa103060028c6d0182395400091131c9e13947e7827b1ca241cc7148e4919ea096c22f40c1800a3f3463640ada0e633d201dc001010d00160d4807309da139403981a902aa3544276811f000a37a409a805302da33d2002c0730352127447880051cae061c0aa8d5109da047c0778063000202540ce9235066600ec67a808b036237441a984f3136239140638537052e1f7c72c87c9210e12b472a8c251ca6113c261403b812a002c4d8925f0159001616f800519ea01cc0d484ed246a1dba002c073035205546a880531e1213b2000c0c9019a000433980051c1200ec67a80fb18da03040aa82fd1aa2014c3af40c1807633d407d8c6d01fe39240ac8e57000a38240888e550276040c0608e448207018c047828b0b85030601d8cf501f631b403180ff1c92056472b80051c12061c0888e550a9a124400086750ce603949cc834f1bd23934046839d0e7500ee0818d51000a382406080cd02da00ea081c005010705c4704400581a203340678bf5021233d472481051aa200140c2803782de37a2002c0050e0a033406780d117ea33d40818c6d006e03040888e5501ca443c64b80a11c9e394c2259274800b04146a880cd019e03445fa8cf5020631b40ac8e5702763ef47e5874502a2368c2728e51000a4c440414105819a033c0688bf519ea040c63680370182056472b80010ce604ec0888e550192048c1908de9031a04140c581d70c820f2c10281ff0aee163c1298e4f08b2443c3d183f28317033406780d117ea33d4045810318da00dc0848e49022239540ac8e57092204ec0728c7f1c521cb4617825b0dee0a441458f791cb2391464b80a10466394a082c1091c92033406780d117ea33d40818c6d0276044472a805900b631fc7148e4f0e5a096c7f8910e8183056498381111caa056472b8491000203341a88e4d06aa0b7c0c98e45018233d407d80ff01fa31b47248e090f1215341ce873d05fa06ea060c00106a239341aa82991c8a056472b81930222395424880e50316392408481051c1231b42a68063079250cc0608e50831700041aa8e45011e0d44726829902b2395c0c982b504ae062c63681031c1205c46a8804d1e19062e0888e5502b2395c24880010cea19cc09d80e500e6018c01b947110e23e7463f8e5308b204a472740838106394a0c2c0010cea19cc12b818a82b3044472a81591c9e09cc0c28c6d270e1bd43d28769056d09ce1398185830a0ade26e8e50830b056472780fb030a33d2139c4e102b2393c0888e5509ba394406880cd019e13b45fa8cf508b20c9a0acc1111caa0564249848f082639620c5d3991c89056600081111caa056426e84e11ca2368c139887918da34c477d818a84e74a14120cc6d02a21c1a0c5c28106a237a20acc00101a2033c0648e4d048233d40ac8e090206338c724828f04e6062c0c78de91b460b7c91a427398da00dc04580010276039480e8c7f03ae469a0acc15904db4a1463641598222056472a42418222395407d80fd18da38240acc4dd0482394201dc00b1bd1000600081591ca209b467a803b04e6393c0c2c1111caa11640828e490276061472c87870f8a3de43b3418580d2044472a848f08b2061472682b718690af617c84c2830b))))) (q (q (q (ReplayFast.packedGroup 6 0x393c0608d51007631b4011800500423bec37d938722fa395407886571c91004626e8022800303046a8803b18da018c01180111c12003c7298091000a00040a18e59093200dc72a80f309ba139472b8da30042044c0c887190e362ebc82b85991ef20a241488e4d1c8a39241d982d304a609bc64b8cf4806f008c063800100464e3467a84a3001e394c0a18e59093200ec6368037016e395a01bc03b18da039c0608d51031200da011c0111c12008c0cb8001037d008e01c807b001e394c72880830e321ed43b684f30046395c27c8de9002238240ca816900363b7a011ce51001e394c1e984951b4601ec056841501061c643da842d0ac217243b684f30e3e1e2c2c980111c1200040cd80450046391407780691c9a030c6f48169003600bc1b08c9a81870e6c307800f1ca62ff427d908d0d0a0bdc3ff406989661b248e040459ca2003c72983d3092a368c03d80ad082a020c38c87b5085a15843b6871f0f1600e40608d51022601a4048800117fa396491586130b2e172c3088fb11c52011436f81cf018613dc6f440ef802238240cd80010385030e0088e09033600041a98e4d031e070c1cd83768107003c7298e511b4601ec1e98495007203046a8811300d20244002800110da0a049c58e571bd239347d88e29008a020c21687b70dc207342d34083800202545f8800f010502b60608d510226003c72983d3092a001400087a70f561ed477d842d10da0a049c58e571bd2393404a8bf101070d4c91540399b4639440078e53018235440028c6d007202b40419310815b02b40608d5118da00e403d8da30226003c7298e5107a612540348091000a30943228e59016e395c0c8886d218a1c6439081c90f6a1ebc21684150b9248ac3098f8d01e2039c7248cf504de2baa05bc0c11aa2044c0088e09001e394c04880050002457423b847308ea03a467a80e71f1a4b8c0c78de91c9a0edc6aa40ad818235446368da3001e394c7288495000a02b4727407b818235446d1800f1ca6394424a8005089601ec727845119ea30b463680ada45a011c86880838f561ebc77d86ff016e21a203dcda300f639542258e51002238240418cf5015a422463640ad81ce03046a88113001e394c24a8091000a00048ae8e57032203a47c64083818601ee225800f1ca60044704844f089a33d43248e4e802300040bf8cf50106393c008844b225100460bf8cf50022018c4ca4011802201ec72a80f7001e394c24b8187012203046a880ad1f821c347dc816b1bd203bc03d80831c9e395407b800f1ca6004424b8187012203046a8800507b204249588da2821300040bf8cf50106393c02b80ab04a6024c0928dd1006634ec1a981c9047e3912056c17f19ea020c72780ad01de050c72c8291052e39243618e4481df01ec0bf8cf51ca203bc8398c2481df003c72983d31f7a01ec6548e54815b01ec0088e550a9a03dc0078e530f8e3b92041c07b02fe33d40088e550a9a003c729800502b2265203dc0c11aa2020c05680ef1ca201ec839922c81df03a40078e530022125c0c3809109ca00846d18efb00ca03bc82c407b81d200440c3800f1ca601ec9dc89e282073c5c21540ef81de2652074c6570c8a04fa056c0c1015a3542061c70f1ca902b638780828023395c26e8011018605fc0568c248187004472b84dd01823544061922d02e202b2061ce57094a000426780c11aa211dc041c17119e900460088e5680f703a4077899519e9004626e8e51001e394c0608d5109c24c440618da2801f0044704800f02fe33d2007c08308d239540088e09001e395c2a6849101ee112c03d906e801f0adc0088e09010611a472a844b001e393c0aa8de9011a06040b6810902060264000828901c6069c726829d05320a3c72c8e490bbe09bc7b9825082db106424780691f1d05560848103010611a472a800f1c9e106424780111c1203dc04c800500020684071828909c2368c0c184828213020c2348e55001e393c20c848f0022382407b844b1cae153415e4103810611a472a800f1c9e106424780111c1203dc22580c11aa2001425584331cae1534261816b0f8637a424d8dd11b45030e77e88ea8107040c72a800f1c9e00146168c6d270e01ec37a4011802233d404184a108d24002041ce55001e393c002807b0dea4e1c0418c6c80f7003c72787a50e2e1da403d8e50810702b4008c03b0136022c0608d51000a000463680e702de37a400884a907be13742728c771cae368c144811303223e3424f8c051cb10046636800f1c9e03046a880051ca248b42ec86f50f4a1c5c86880c311e221a43ca400f8022003c67a407b89ba395c010c0c11aa20014272816c80230004736400f81823544002800f021213742728e571b4606444348efb0df61d140418c6c801f003c72a84650205003e13680c11aa205fc704803707b639440aa80ed000a03046a8803f00f61bfc3e6848f0dea1e942068011030a368c0ce84e11cae01a40458099000248d40c584ad01c6003c14480211c99062e728848f000a03046a8803f01da01ec37a8069011639640c58e4d053a00820c5c0050182354401f80ed00f61bfc3e68fcb10c60c7c7248587189a34bc06c8535137106160028d311df6123c140886d1bd2395c8178740810742240414155896e03046a88c250c7e42240418cf48213137472b81850952) (ReplayFast.packedGroup 6 0x1546e4872b168e2d742908b6b049a35245b4405596d22dac02a8b07097e3d5c4138b67275637245a3405582c2181c47c80d907362da400a821b0496055c0bf917b1e06033c070862b058e059c7b88c430e86015433885711026206409292c482af0e6c0b08b69002a2dac565836b0cea055c448416185be2da40cc8b5f02c1066e62b816883332d9c5b58b690cf61a540b08827104a0d9c3e98eb1251e057c5ae819916d619ec34a88272756352c5a3851b001e2d4a0cccb6716d61a94360800f16a620b428085cb10ad05865b5881b0c1e06645838b5d02c22daa0ccc6d9059a0df45519191258e4aa4122810b1e0231da0cbd0d715d90626108833d0311063e2c78c4b0cf1063636c818b86ca32ba03acfcf00e9062609e82ad000106164d8870282ff0d8c15241758be248220b8c7551ebe0c120b7c6d5081505b62ff8f21020234720b3c363058e21aa0b2c6ad0d561aa40299155050d05661be80c682ab01ec1544143a0e6021c9428488827f0fbc2fa81f30b0a0102087c341066101be0378109a2fe07a207bc00f09a503ce36b92aa81e3284c3c240ef8272007a074c33d06163fd2073cf8113b9031e16f8f98818743f476883e10b210306292827c815b4d244e040a783ce01b202dc3fd0b8d008606780cd014a200a007c00f0a52016c656802100a6194c7ad4021801e1b54294906d00b632840538605004200a202dc529001e1b5483683ff07ee029c35683fd0cba016c5e88cb90b8d016e0168a9e8043003c36a86d90d5a029c00b852920da150421d84370c362f448ce8e42801f029c294805b040203049c1852900b6029c30282011266003c2c780ad2259003e296852900b6029c3028201111203042c485c514d600546228021067202740618211001d02b636e848680b7016c05680c189161aba056c5290c0a016c44480a7015a4e0c2e28015013a0ce42968021018608440608000818700545608afb14b22bb415c81b70de21d42060c2270ad245fa010c015148a27c4508869d0be60082056c05b015a030416f85872485030602d81750c0a14a44ed89330b8a029c89685911ba63d6c21980170c3619c40d280c1019e02dc12893b4818326c40718c5320524a6a056c0ad05be14a4302805b1112132c26680c125b616444d886712511030616f852900b624cc4f683f9080247cc895834d02ce2cfc01940ad85be016c2e280a7015a14a449986052486161c2438d3912f102b68f392d7002e186c94d838b0185016e05380ad01ce016c29486051112030400a8446818302b407380c1002e10dc30d80a70a5a4a6c1b3838f018e211422340c79d3e29040f68aa680b714a430280ad01ce029c0608433086e005c30d80c700b64a6c074920b0716200c4d884cd05be171c87d865b21f2136463a405b81d2181429480ad01ce030400b84370c36222402d8ced067247a4701405b81d214a430280ad01ce030400b84370c3622249058f5b01de33e44f7805b0672378c674816f1a8d03be85086050cb614a444480a701de41a48dc40ef8a5203a47ad80ad01ce030400b84370c36482c1ff89ee81d3181405680e70182005c21b861b014e11a407480ef0cb603fc8788217015503be30285291112482c67c89ef00a6085a074c0c108d2181405680e7002e10dc30d843324160b7c94d838f136202dc07f868f0cee169432d40c7815a039c0608541002d030690585291cf602b407380a70a52031c2668c470b8e03a41b081c31d6a0d843178515068e030411086570565030631780150672111c7018e351c5a3c7c06040e98a523cea063c52916da1814294848508fe015c05680a701ce11f407f865b018e44ac0b385ab0d6a0d2c60c40e78c0a14a421d91f3266e0a4c14d85e7103205943158219188e143c0528428818f1814242847d016f03fc96040ad80d60d841a28349015a10ec00b80a7016e2bac3d981e0816f10ec219893101ce10dc77c8605018e196c23280b681cf331c87d8677053e1bca05bc5291eb632b426690030b8e02dc270937c818f1814234865b21f6171a05bc0150672111c63f8693143902b630285290d6a0d3428a40a78c0a14a41b186b50a520d8c05b8e7b0daa41b48958167014e02b465b9079018e27d485f8174818f0d8c05380b70a521b548368e7b015a32dc83c86050b8e1a3415d40c3864a14ea060cb41036e2f32056c529016e14f2053c0b70a521b5483680ad1cf6029c122853d01c502de1b186050a521ad421980b7013203042a08cb68183030421b80b70a1a026429483630c0a030c78c89f5006635a40548acd1eb609142a08c4681870d8c1438eb30152091c01940c1887602dc21b84330a1a026429483630c0a00b400d82e71a524a841ae8cd7196e091405384cd050e200c06186d90daa308c0608d190d220524087858b0c720d046359160818714a44998c5681831b640e040b78a52085421789a4815b14a41b18e7b0c0a31ec351886b188d020e5e888f480f7159403e81fb03fa3eb421f803280d310947924063871e0b7c61e40458422000201dc58b09b500e633e87fd0b3d00de6438c8e8047367463381531c05008641d8a3a80230d8c60d40058cfa1e32000c03b18da008c0078e53012203046a880050002393c0088e57092e008420f8e5509ca368c089819101d2195c7c680f11c9100860088e570002)) (q (ReplayFast.packedGroup 6 0x42f435a40a385be490c0058363006215b426b86b501464bdc34882df06c60592051c36305be490c2b680310541002e26c814b06c60a1402f822d0146002c4868053009a0a1c947879d154640f41b3831311be0474036863b1b76074481b8241161904762958ebe814713841168c2880bf0b7c34883630c16490c2b3805f01460a140b18149062e3f4c5c381f100a600440638527023907c6051860b06c60a140b181490412017c7e983170d2232b4063416386c6182c16f92430146017c2b48e330d22058c26a894f02cb0a8485e833482c70b7c71992430146058c1b1860b00be15a43488cad06820a840ac416386c6017c26b8c0d129d028e16f924300be159c7198341014648044fa40a38d22087202fc2df2486159c2b48e330c1608b43488363065e05240b2852b0a4e08ac0f88163041227d4150807500be014c10c822480bf0d8c16f92430ad238cc2b38691065e05240b2852b03e2058c03a89f50412052c305802709ca017c05181bf1a22095e4ce81d11d4907c6305801901920354a1c82850c9e133c2c581f082cb1a4416f8e33065e0524921860b06c6059426d803b050a08220b2c363129e1a4416f8e33065e052409a805902c903a635580e91225091e7db83408483119c75288e7105508fe02a8b33177e2e446e289d4845b0b7c11642338bca21f42f4422f996e0a1a116cde7248615942e3422580da07041a081d10002385c7018c591c36337c11784511451088e50881b71475043e0a482e3005a1a4408793ca83a33b1475441c7803600b480b40f3a76e03cc0d9c587036503ce11c81c701e60e3c42a9085157e14fc9db839503a2180c1cb8589223605a44fa8d7f253507461ca85c504460bd430185910cea1a2c1c78ef303a20cd46e88c52844708948ee8dd284431a2c16f838f1d3a138419a41c78b8a1ca4345841705be4412079d3b7072a0e5c62381c70b8a180c39486d5044203fc5fa865b0d160b7c1c780f325123da48ac4221a76e0e541cb8c4704721ca434582df001e37040ee8481101e202c2c39398815f0a1c02780ae84331b64166822283530b7c16481a8842b1d3c2df41ff8b36322a0fccc7f0b42029a024c04912f606dc4c14049835e01220ecc2d71cca0dac95c822d077d075e2f8869d0a3a174c76041d18d22187c94441c78e520e5c0e3418b8aba01040f992168287062c0a185ef0bda3f9437885c903a226140eac00f0a561d3c43783fd01ee16fc92b802883a3062c00781430bde17241b181d1138614c47ab8697105237242e5801505be1f520e8c5c90316073e1b1852b195e1d3c1fe80f70ca641d20c5c1430be217bc7f28f610b9201b44de81e71eae3974175882513220b547589149137e184491b88570a5a30a44dd41438d3a4a5a08dc563004d02fe0c589b7017e26d408d80550aca04240e7899b136e00844d780bf136a3f3c0e889b90cf632ec6c788730572050a0e8c1cf068226dc010899b0236015405f89b50c4e289c2e28ef31996479c4d9836712ae000401b867d04621bb20e7c18b017e04e44da418b8042046c02a80bf136a263c19e85c51ac601144d9411b8236266c05f89b501de26da08dc9b7023615dc06c89b90cf60e6c05f89b500c239744be898f0e060d9c65d9006828707644be411b83e6008205fc9b7049a02fc4dc80d90daa17144d989af0cfa488c2f985f112fa102c4d540bf9eae19ec41380bf13361b644d793ab1356093491186f10bde25f40c58054817f3d5c41393ab135620c43cc882f0fd62094758886510c20e6c00789ad135e32ec7a5885706de0e4a010c0210a4625b2010c975004225bc05f81f912d102fe05f896512ea00844b7801f26ea258416f869910621e640a1811b07d617bc0f3832b12e5050e05f896512ea00844b7869910621e6441787eb039e1aac9ba89610c1a0d0442c8133014e050c4b681c1141a35c47a588cd074a316426084bb03260a3c77741cf92ea00844b79375081625820e6c36321b106ee2fb845c817f25d4010896f017e25dc6a580610bde25844b983650d9502fe010896f003e0ec44b986d721ea0ed44b0402192ea06ec4bb802112c60cf472e81e7021219c42b283c1002900864ba81bb12ee1a64413885b0d160e3c01081e7017e25a49d5875512e502fe4ba8699104e3d840de4021871e1a2c0f4810910de0ff4295874f0aca15a405f80330042392a0e4c1e7025a21bc0f441bb92ea25b47ab88251d6206ec0f481090ac615944b88973265e14c4007896a837b31c443741bb92ea3d5c41381e71ec225b442d85231a960bc4872812d12c621bc4b485f92756258403d897282ab4e840aa40f781ee355a082c419020906a609c8cf0833b17e47cd419989720fb20bfc52304b609743a641158262148c0b940a7849a287408a8a15014e286c2f8806d0a4a079c21040a7822a28740538a1d022a2854443824d1cba27dc9ca805503d20bbc21085f913ca01ee16f807b06f104566e48a17143a2824440888502fe171450c867d022905fe06c8a1f0cf6285c5048881110a045608a896682c307b46db415780aa263c5688ac9159e16ec098853117762b1c0f3800f03d101565b48157160e2dac47988f70cf63d5c412882f10623ac43f5879900aa112c0078b5316ba215c4168f4706de06dc1c9405596d63d5c414805514ea09340608b4682af) (q (ReplayFast.packedGroup 6 0x22ca06dc08101f61814081800f11b614ac086889f020e239411c88ed00c23d5c470882707fa15947b088dd11fa036a083c10d113e03ec083800f11b6147c34f80810be61082086c05d0205041e46e81e7020e23840f9887e820f03ec29586050ac60ff4437885f03821d3c46a92d9248206c4082c3411d49040e040801f002a22fc470856500dd03ee07d88270d32020207dc08100da079c46c808b011e1d847b093ab11ca03ec9df889e81f7020403681e711b2022487288bf00f64e5447040ed83da223a071c80f0a123a72040c08111d2023404889390a46450c39787390fa203ec493869f01da345c28088bb12be14b407186d50d122ac44ad40fb810223a449c91430e72148c007891b01f6251c301810312b61a742f886a68207246c39a87bf0ec60244045808f02aa159445d85f904ce373c0ce40fb810223a449c9143001e246c39b85230122023c6a685f512b620e434d87a912bd03b604680911a2e08244af40e59d06386c1ce8e7481c717cc35340a18112038c179808d011e1c4c6f78bf501f603fc18983111045020643a89390102249c04580a112be08242388431119d028604680911a2e1f6439c8114810324e42918cb312be1a6c046808b065222ec05086a710721ce43b287c102f6020475740a1917617cc2fc85f712b6246c357894681030f9c048808b011e1b144a3819d07fa246a03ec1b911f501961bf8d5f255100fe0e0805d067200fc02e821880a32c640db8b8a807f00fc03e820900ba02040328055168a014400f85f51e6d0196455809919be082402e836304a6019425084cf020e09043038ea502b20a1c1ef895700b2071c019406580ca3872040c07d19be00fc104805d04a6386c0408e1d089e0144032c0651c32117c26c8e1680cb3874076808b0142385c233910f0e02400c27284dd04f641a46ca8e1f1c223854032884081430f644514081807e0d8c26b90be80a3015400f8b4c807f01f4104805d04a6070419f821917f234f466f803f01ca38640288e1b092a0f4c08284f32416149c7898cad1cf6028470e88e71eda02041cc8c1d002a18ec70a89931f46219a050c0ed089e040c050410586c60174104833f0382086469e807d19be039470c80511c3604341e98495007e2fe41298dbb020a385c26a81131c3a03b422780a10e0a1c047de879b082a10b42e480150c764e245e94113867e07046fd8f6d0c0e19440a68c1d0506092c0a5410599be041470e8dfb0285043610c833f03824d0c70b8451020a38746fd88e7073238544d0801f02622702028c05d0432070419f807d01ca386466f8051021a00bc9a183af1c2e041470e410d80ba0824028821903820cfc03e80e51c32337c0868e17020a38746ea8dfb11ce16e2086d275041a038406f85b880a3109410c833f0382149c7898cad0afa0f9c85d8d1b1ad201440368c1d133a27544e789c10bea0a9a072c1c10412017412984e509c613740728e931da6255c2b58cad260e04a43dd40e59b2a387c0c88d3d0226337c0458e1b092e051486080e5021a41a40838e111c2a30741478f8c828b386c6ca8e1f032234f4089806519be00fc6968e1d01da21c4227828901421c1438d8869028a087427587f8843b0dc41b48b1a828705a46964101959e2c345bb85b316c101f6616820900ba01f4096830f0646040426c821908ce015400f821c8203017419f407d80ba0cfc104805d185a070403e82190202015400f899c8203119c7528101218101f60e08c2d01264d0c85d870f00ae44a43118033019a41a41ee83d9029a307405f8a2b17c2264c0e889a900fa050c2e6421d817e2c345bb8b61070a2b3a10cc1d1003e2c9a104c16306c608242958b3a8413058c5ab805d047a0816789855082c701743448163081200520b1c05d067a058a012cc9b004a0d6a0b1c1630d120f020f8c607059a225468841638d1201741b1833f0382058c91a820502de181c36a81f126c6048459b87e30295081600d81f186c6181c36a93631cf1058e0e881c100ba0cfc3448c3102c607c469e8217166e04c40a541f1803201640298e4706c6181c394822e82c730c402e868906c6058c0b2c52b1d45058e0e881c1067e2cdc0a58e1b1e5602149528c8482b33fdc143414b867e070400a80e703a2386a0a4c899008a234208ec339013a364c514804515b9028e01886010ae6092411940479d4a385c62c8d3d1c22011c6d9405d80be171c05181e700be0b7c1168691248605240a5805d00b245d40278f65042e14640ac855b0d224a241a081c106ce4bdc27284e11992058c46f8ea50d82487408e416383a22c9c40a8d651351052e02f8691218e028a0a4c2df0b52490a054cf650409028e30380a305be490c2d483630016017c11686910152090c13f80ff059a052c0a483672511052e1b186551b7d052603691290c763e8c6568b1503a2047681b883916562c346dc8b1881530d8c14280a305be490c2d4855b2346017c005822d023a305c054821702960d4c1c7856f11be01b46dd814882971a4419a832d0296410c12340a98ab60d8c005805f045a1a441438057015232b40368dbb162a031c0a4c63b06ce0df40e89037047e41c48ff411d8d22052444983530669028e02f85c68017181c051800b0d220b7c921822d00be3da42d485748017002c34882df066a490c97b836309ae) (ReplayFast.packedGroup 6 0x26da001c081243601e4116800303ce0024040806d00f200341cd8263094d000e0018f611d5a0202004c003010201ac398808100124dd42e281450019002600691431159000e3e98f610ec20234048808b011e03ec00180090072079c17882eb025a19b46568071016e099c070890e80e3023404888a5016a22a201cc00301b5002600180fb010201b47b0876103ce1d248728a6b118602dc44e400381f6000c00483fd040100267b0800d0006079c178812d05d619b407d87610116023c6568009115245dc44540098fa602340489140800714ac03c80fb1ec2000c1ff82f511fa00e421d87d30ec20234048808b011e002201cc52b1ec20ffc47e80790fa61d8404680910116023c6e68053195a002600486c5228222a2004c08d01224504490400381123d840818079000600bc21c857107ee0f942718cdc800702247b081030a5603ec3e987f300f217240468091011604ac335866d05ae00e4004886f09b60f9c03880a100060ba42c08cef199a24842ef83530a0a33cc1ab8cea814314ac01c84db011a02440a5846f1a660ba46f24009811201e40818039049e00cc16b800901760234048812d0242047c17880a11fae1bac87880ab1bbe32946278df502a60462055c0790102178408490f70d220542050c08900f2093c0198121001a0e6c046808b18d2334c2f08a6b067d00e616b866b010201e40448143015602843898121128a00cc084803902a102ae03c8089011a02440478df121ce04844a240a180f2022421a846f05ea054401c8033024202ac7ba835f019e02820a8c1590101050e295814302a211bc26d4159803e23220a8c091011e38bc1748d608287022c0478ce705d2000a01cc08100f2022401683370ae60794312820b0a86183c01c412b9ec20034176812d10de14ac07d839b09b6050c095846f068205420a5c08900f2093c019846f02a214ac2ff834d06a604940a5865f02b219c412a415980f2190c2f14151801a02340488df924ce0d4c36180e48257022403c8f610102040c0468091011604ac6848cd30bbe17841a98d0f0cee341426f8d0d0d7229ac00f88f5129904ae0448079049e00cc7b0800d05da04b4081839b02a204ac63485e106360cfa0a8c08900f2093c0198f6102060d341a981250296197c3488254829716340064145a28624ba0a1c52b1ec20bb409684db01f6050c047808b19fa00341cd8340828701e42ff8089011a0244047846f211e37c48738e6f24ce15ac4a28e0f0da2049473586eb1b5e103c63e410385aa0bb4096874b042e2f4207dc00d10621e647b080790112092c07d86d3084601e41b18089085e03b412581e705d60b548bd819f033503ee03c8f61001a03b41cd803e81db0aa40f382f105d604b416a886f02aa0de2070c6a50a05036e0368080816f022c04793be816b1474281407980f2020405a88b31296202205ac079010200341cd801526ea017445b40798102003405a807912ba3d5c4138731228624d205ac079010202d440488291eae1a544a6867d016d02d6040800d0736005403c80b50a861a3c048808f01b6171448a85f10baa156c3f240db810201e405a85430b8a25347f2808d01221f4c00789211a2e24ba05ac081001a0244047867d1b021a544138731228624fa03cc079010200341cd80b181e6005203cc0b10a8601e44138807010200341cd80150122023c4a18561071e2fac2eb40b1810200341cd9027002901e6040800d0736005434a867d204e150a006c081001a01e405a8103016102d604080e1016a003406d801f01f63d5c076895c81c3036c04080ef00f2003404080e11eae2532070c5a301b502d603c8081016a0384081c081001a3d5c03c80db129a03b62db806a81c3079c0f981f5010200347ab80db1136118c43d4079801a01e404040b78b8a150a05ac01f001a02c6464867f0d2a020203cc5c500d73d9c2a1400d81b6209c006806b0ec2022c04783290a4e01e445883611b92144c54380ed04cd01e640387610116023c459807880d7209c3e98807010202c405a806b003d02d6046808f1242250c6e489151d7619a40ba406b80d61b6440388b308d62a8c45b8c5706321b6a058c82700d6079c7b081390102007c87288c880f31b14081406b86c21b64040806b00d9003603c800d016210440078155010207a430186d9016a40c46da85c5016d02d630186d92492003c0aa80e1016a31a2070c507002d02d630182cd06c20a0c1a982348163209c30186d924921464040836100d607a40f387d31ec2023404890e5118a37dc281400d8db20d840068f1d0aca180c36c9249011a022c047890301624b5c05a82330a16334205ac0b11206180c36c92490bbe4cfc2e289e7016a0d4c28582fe816b02340458cd5199e336a058c9030aca180c2f190cd18d20d4c36c83610c8e0cf41e1400d8822020430186d9249204a40068dc903d23c54615914b2552038415589fc801b180c2bb80b5001a0234048808b011e37c467f85c50dd602c423c8c7d0896003c23d8e6f016e37447348fa11b5e107c96881511ac104a696b80f680f30df4551919105be1c9404086d9020e24c408981e9001e01e2089d191021b30ac032914a820f2a8c392837d0c061b648c882df06c20b341228fb7032a3c048268bf5181619e42e2905f04420dd2081c08101de22da07dc5951282)))) (q (q (ReplayFast.packedGroup 6 0x28442d98a48823b171445782271cfa159c0838339023241cc12981e9008e04ac00082f5013a274408e86d50caa3acc63f823b148a28a4524861103ad011e83980010cae353c87e832318fe088c023412b8c8e30140fc411d820e39f408c867505ea182c32d82c704f209bc0b18f288233182c45782f51172195c73e85670b8a089c0f4810701ee0472072ca11190a0392083c1070db2182c1b286b502324b1c166812102160cf46884121867a25fa08cc33d0256182c36c82cd011204642e281210c8a0d9409e8d1106a622241a789cd06ea4514258818f0b42247c83986788257183c08c85c523ce02242bb80a702ae0cf409e800106ce084404e881b16e104861558ef50c7904661b2818d067a07c2044c3830111040e9579212811f03e4248808e81cf07d40dd404b8daa180c344804b0a4e04dc9b1404b81b603ec0798015020624f435f8b150096234445e80b91131012e34480f30b8a4c6407380db02061ca493580fb002a046426c804b26e6089208cc0f301f60ce406d801502061a242e2931901ce1ca493586d50012012c09081190036049c47a80b30b0e0892090c08b1a9e3b6c79c81c518fe463a025c04b1f9a4a1408e411989c23a2c0a640e78b8a036c07d80f3002a1ca43448eeb225e039c9af8f6f040e105c0e0833f04ad041600a811c820717141fe852b01b6180c07987290f720814927847f1a1613347d040fb81b60082073c0590ee503866238f2481b7289c2b28309069e23d2060c00f00e902ee34c88271022352c34f800a816f0dec3c5808e816b182496a40218dae1a241b08d530cb20e0c65986f90a8e05a48e980208007000c86240b180060662003c003000d02be00184ee815b000c7c840ab8006084a051c00324d102860018f8c8123000c38a408f80063f62046c0031d85022e60e8008809301249ba8b268113041c11a408395da2bfc1608ae4810309d4664407ba0e602ba02dc00b00b62d6203ccba5277a2c8a02dc05b01b217145aa867d00f2029c7b388250efa041c56382d704220c0c1b3823480f329c405381ed1cba10c4563405b80b605bc06c8a7116062d442e28b550cfa363c15c80a680b7016c12680d914e22d0c0f485f916a2079c290842080eb0804036405b81b208f40584045840601b2005ca3317721a6441388310fe61e640058bad008a2b9c0f9846b0b2a2a545db82df01de092c8bd8b251e06066c195400b801601165dc8699104e3d8490989c680172ee457385c5008a07a43048109004e016c29585650ace002c2df40459772079c4e385c5176619f40988e228073128c009402182d2006c012400980f227044e7802113ba00e44d3804513aa157c00489e100ea271407385790a4217c434e88371ace3b1c3e8823b0cc2345c19d815f06ce4eba03ac9cf0042277402289d500f22704290869d0072269c29383291efe2622004c0750a4e2db4212800880eb008403c80e7001300844ee804513aa157c4e78079138214840b1895300ea0024371407580f202b2022c02100ea058c01c89a700ea0ca44e2802113ba01e44e089e10c66011203ac9cf00f22704290802113ba1a744c4827d1e6200e44d38075047646444cc877512e901d603c89c10042277434e80810195008603a898900f2270401089d5139e148401c89a70b4604e44f089990d363a6c13e4021804201162e2809c8043273c03c80210aca00e44d3807b008a278404182cd1881020e34d89c10a4226242fc80b914d6266203dc07900ea240a022c5930bf600e44d38627076201144cc4079807237244d34075804200e44d3821b027202740c48998808b008419e804523ce077c1134071889600fa01cc07b13ba00e44ea85ef00e2271434f851f00f20e6c4e781d1243e058c2bc403980f20e6c01c89c103a20e6c0e086070a560ff4437874f0b8a490405f92d9020900e603c807b13ba01c44e28427139e146c34f85f106c61a9c3cc844b073607440e0803906820d9c70d820d1e16375406b80750b4101e603d89dd131217cc03889c50d3e273c28d86a70f320e6c03c407b80e2020c84b89c1138a1a7c03d92bb043608ec4c485f90d4e1d942e289d504ca25d203dc5fb01062704038839b10ee027404485f50bf227544c48565055201ec051814700420d040228998811301c404189c1138a234c79887f5011200840768eb713a9022604489e1010627044c4802103da0032044c08300e2271484b869f047208f44cc8989017225d2041c52b00e2271428f869f0736020c4c480891efe2752044c74f0a5617fc1cd856507fa17148bf92d9017e18dc0e081d10209020e10d83d108a602744f08367139e00e495b8a4680e3003c03889e1011227544e788771382148404189dd0d3a17c43538739011623d416a86731e8604b44e58cac8117149c4e089cf265a057c1048a3d1311020e03889e1011227542fe856510ee149c64e80830a4e217495f40898a4e003c4e085f50aee01c44f089cf0736074406c8b6d07de1094153408183da25d2038c69b0736003c4e089cf0a4201c44c485f90d4e1e6403cc1d11fde25d2038c00f138201c44e785210d3605544ee85f10d4e1e644e792dd00ba2662038c00f073601c401f898880e3275400789c10d3607d42fa80c10a4e39ca035d15304960d9c77384488073269c0e883a0801b1a6c2a7400987de) (q (ReplayFast.packedGroup 6 0x5433f86951036211441288310efa1e641cf8291093e0dac2e49231030e03d430e878f0fc2024405180670601001e179801f0cfe1a54418879925ba19fc34a88310f3220943be836b1036185c422892b24620e7c0d781ab000e1c6c51a821121da0c0416e886c8087245c502400383e61a04021821105ae0dac0019011219204ec02a84ae80070dac16b86810aba472472d8849109621340fb81eb1ec220843c088010f3216747a0811723060e841ea814f0306000a02ac1170c32185c0a780aa801b0034037805500d201ac04f805d1b51027e037805500d2003434c88271ec22d1405380c480d739740e48f5880d30034035809f00de015412680690d3203cc41388251ec220447588a6f015e02fc2e28a77246e14b4614803c817f015453c80a7814e07b40de4069801a01ac02a824d002a0e6c034867f1fc21a5453788271ec243947a081e7025a046a057cb750be629f204fc06f000a0152037c06b001a093400f8699105201bc373805d087901be063800c80d701ac02a800d003e0034035806f013e02fc34c8829049a034437380550bea003433d869910621e6441787eb104a3ac402e88a114e629743958f4b1b1e06dc007836f14e2215c0578d1281a3003402a80c7a74e029a062c52314e502fe03580d9001a01bc02e8a7c813f003403580ef00a901be9ba805480d71c942b28577001a036c037815680d3055c0088ab4801b027c0348aa302be0df40068b59017e04c45b081b109fe14b42988abf16ed01a604f8b0d05be00345ac8901049a2d8428d81b700d2001406c805516ee14c40358b730bde03ac69b86a7107220dc7a6815f06de1e643eb86bb1a2e0e9421380ae80d7181c10d806b0d020272058c53100d501a604f806901e60362034ca7b161a2d840db800d16b2146c480824d16ee14c40588055014e07b47f788ef0f261e5c5a68f610fa61fac48c8d130cda12dc03484fc816306dc2fb81f5250e34dc7a68c5d244e1e4c1b7836d026604bc335866305b20e9484a8da5016202ba04fc0c7159e0b5c062809f00aa241405381f3263e074c3748b72818f2b3c04f80d916ee00345ac8b0d014e07642988b60818b2b3c04f80d916ee29ec0628b0d06d60b5c66080a6818b027c02a8a7b0bee2b3c0068b59049a37245a6851d0189027e567800d16b209345b0851b000a29ec04f80a7017217e46e48b4c818b02e4053409f800a012c5b0800d16b22ddc2988100801b031453d8b61001a2b3c0078b4d013e11c4004400d818a29ec05381ed001a2c340628a7b049a003c8c88b65169900360628a7b01a203cc05381ed16ee003406340d1818a29ec12680550a4e3dfc29280c7801e2d32062c0050652003c01f404581e6011202fc2e51945011e4c285f313a501160088014808716f4350818a804b00941048020804b010c34386d70c6a40843668cb1070e0092021c0db0b8d00965f98532802300940838010807b21bc41f80278c12158c084852b004e0ff410a40378d3e4c8a012c0fb0021005e6c18552802300441c18c550c4e0082008cd530a8a0e0c9d98547058a0d8436b83c719661a2437c8da701fa01141e0819b248d001610480050b1229ac2e28011000a163c0fd836311ae020c0838339002a000401b8017211641cc7d8891f020a38748348e1712ae035c20c8e18802f00140418107002a1714008858f03f60d8c46b8339000200dc0cb8d9b004a182c129803d02ce010c1cc81a7002e145a01ec25304ee27a47088c591c2e00f40234043867217140218d4f020a255c2d080d6808700542e2809d067200040a48037032e337c62c8e170086011c70886570482035c08240479b6608c420f80471a8a2842012c5c5002200142c781fb06c6235c041810703fa031406780cd01a20b3c222805f067200541cc8001004a00dc13881052116400406340c58b8a0044002858f03f60d8c46b80830b12041c81880c501be37ec2228a6b020903163058011000a40c40b38fb10b8a163c0fd836311ae020c08381fd0386017c19c80150732000401280c5006e09ac063cc591c2208c4072408380220014083815517c627ec7d6823d0c5640c406685b88023017c08381cf27420ac2002c011132e041c2e28011018e0aa400a860b06c6046445782a10672000401b809d000a015c73e86750222159c338800f01c24a346e88d951c2a0bec57d8aff0c22020a01bc037044503866b98ef91afa13c46e881a31b55031e008860b06c6046473e82a90ace03dc33885c5115e0a84142800f018e0e2c1c680e082330ff4008411186c63b6c93d8c77038627241c6835880af0b3c9c7401180ba0042023ca290be22912008c1070672004201bc09d032e08440db8ac08023182c2e28057006e011c88a90730021015e8f383d70452316c7599232808f07a42e28037008e00040cb81110412015a088c001013a08440888acf15ba12f40ff405783d217140cb81070c16281450882231492483c29889d106c60ee40084047806e07a42e2810700ae44a43878649273a034463f8ecf014e088c5f040378b8a07a404e81070aee094c4578e7d044e159c19c8001023241cc023812b023a255c44185a1006e17044f5411d8b8a22bc1138e7d0ace041c19c811920e6094c0f48047025600040cb860b023a04dc32d827926c504de35586d50caa143c63f852d140a) (ReplayFast.packedGroup 6 0xe942dd915f051e064c047878b20320dec42b8d4b001601a60078a8680b74dd401bc3c50aee0302019c03300de003c02d4033806e2ccc0378bd70d36002c004851f177e0234019805d15e6040c274403780f22a94037807500160e6c7be8033006e01a203cc06f00ea0e6c5eb8c6f1efa483c02e8af280df028c00481311af22ccc0d78c7300de214c03c81770d3e057c618800a80df2efc00481311af22ccc0d7806f013d028e6bc833f001204c459981af177e07046398bf90122027e1048aa4812301bc165874c80b731cc5df807516662f5c34d894900120234596805b0c7502360988d6f10a62bcc0a0817280eb01d45eb4079a06e214c1b3817702fa057c165928f154901d634d8bbf00ea0dac579839b1efa0174552800f172214e4034c79300d101d634d839b177e34dc007803f165900ce5df8aa5165a37247be803313a901be35282611b7a1ccc39b8f310f2e0bc40bf83a48067372459986a5026209846de84710e722bcc3f7803309d22f5a034cfef147d01863008c130e06092c0c28bf11d11013e02f8603001a01842e280690aca04247b7912f1c1601bc02792570269013e2c78f6f0aca180c65682331fe6013c03c8645075e332a037c05f00d20184035c5650212163c41f87b880d300546e4805f00c200540f486d9021a017c301801500c217140f4806b225e3dbc03793af06fe01a2037c3611ba205a40d080df033e105c6284069802a017c03081e90b1e44bc7b7920700de3ec488093af070201a432b83b3001a01d403cc33d0b4101d62718641067a34b2034c06f037e017c030804b03d244bc301801500d61b64034406f802a1b6402f80610096171430180cf019a0b448a2865b04be042c0f4912f229601ac034c06911120d84074406b8a4e2222034c01502d2301c9544061800a017e00f800780be01840038abc80c3018402f805480c73d94856406180be001c02f806115ea295434d801515d23d5c413882f0fd614e40db88cd15ae23ec29691730015018602f800715ea19ec46580150c02092c01f852b094e10bc3698f6515d2002c5e880b080bf37241468011003e116c7ab805f104e3d843d8405f80be0ca4005405f9eae209475889070e7e215a02dc1d3263d01062fb8dfc804f1d1c0be400b8082002c58e8b2300b6017c58f807526ea009a02fc0410aca04240f38e5d14d62ae202dc041002a2c8434c88270de2009e02e8a608017002c5d2802717461a6441393ab16f200a45cf85ef26e228b2013c00b174a076c34a800b174a009c2b2810903ce209c7b090e514d62b82013c041173e01d49ba8699151a209c41887f30f32092c16f805f06c6086c6e3832b1742079c2ae854b0f71002e02d806101b6002c2b2802700d2018c8f88a6b15c9018e0db812d00c60e843c98f6101da21bc15740638aca036c020806280d33d240208d3700c729ac709406180b6009c6c48041162a2ed40028a930be6018a02dc0270082018458a8bab176a17bc69b8d8900f20a3c15a8f83008217bc69b8367272e1f9c353877b0e72157c0db892504a60d8c035823b1e0a353402d800b1c260dbc35c80eb0aaa057c5d38785026621c202dc6b70daa1e0c02d8dbf013a16bc5c04061804e2eac0308a9300d20824005406980ba2b9412c800880c3009c6c480410bee0184031d1d500f101860fa85f70bf601043338f4905d60b6c3bb916b0139009e01380610082015400580750cf61a6c34c88310f3220bc3f586ef104e3d8429181b71e96488c6c7836706da0dbc381800d07c615642608063114e260404681311c01018e9ba825d08c2270a030c02701b6002c33d85650212079c7ab8e5d1c46209c0968f6101da21bc5358068804f010400a80610c06001409480f30016237c0148699104e009c548853916fd00a6002860303a9009e2bb8699104e148c378806307fa21bc0148059004d018602080550a46237c0058699104e2044048806f00c10246020805d002901d60208007003e2b8a035c36318c20d6c16a815f01e20baa030ca9100c22ea2020c041027201aa037c6a50d364024406406b80821a4416f837d15460d844718dd1066a01746d8404180d6010400f8ae31cba079c6e4806c808301ac5728bab00de0d945d58929146236240208bb503a6144a020c0411e621a742f786e680df2a4c5728d8903ea17dc51890e503161ddc04e87f700de1adc343805b027e4de45c08315176901be7a480b880d701ac6e48d8915ca041c54982af00963d2405c8a3080d700440058dc900da079c0838e5d00d336ec52892f915a5018e6a585f114fe00145bd405f80aa01b434c882f0fd600fc34890ad22ea36ec024800d01761a847a787bd11f6455c15f80e714fd015636a805504720e3c55f82df1de61a2c3c181a5006601b402f84f514d60824663806280bf149c491857e80671a2c11c838f157e06949db8ef31a4618c43c1839505be1b54302800f21b2311c0ee8dc3014a44b41fb93b705be13d4535806303c600ca02ac007003e005455e85fb00aa01b41318a5513fe0ae457482db15de363a02ac209040100d62b9802d049e0b9402f80351ced001e179801f000e19fc16b92eb1345001e17980150cfe001c02a869510621e64344871106120e440b84055800e082403a400785e619fc00f8695104e3d84003921313ad001e003836b05e6))) (q (ReplayFast.packedGroup 6 0x304718862d1c7e001c00b80a70f060d9c0408cc90b261adc01a807320e633a401b85331c7a005424980bb0c4216543c787fb0ea608dc613933d20e633a45fd8e030302060c6f18d9d024a023c027884f089e38ea01bc8e720a100d60608017014e080400c87830c5a2fec343803518fe16a42da831c806b01040308521071e010a015c783071e0ce200cc62d0daa428439480190b8a001c00b8dbb0f06002c34f800d056a0d9c0408cb717de029c0608ef107de015a00cc00d002e006401580990192035438884cf23ea002c2e28089002202340038405097a3a8200bc6050daa07343c180350546005c31686d502ca0ea4931909121421fa40ee40358c0a1b5431685c5000e020432d84cb0f06133466b92bb0022157c34e8035188e02248fc805b2416025c00580470a3607ba01ac6871fd1005e3028687010218b436a8093002e196c7f48c46802f024c3c18cc9054603fc6d34003802e01a40198209000600d4002803e806b00cc10492bb013a003c056803703ce0014003855d013e397a001c3630066000c2958037000a00d4054400380ba01a495d86a1013a00cc19c82ad0002019c00280070bea01d402280410006020a036c4bd0019015e7648074806f0d8c303805704c600dc25340698496005e00b806880d701d469b806e80d30014028c033007d013e028903700e900ce02e82cd020e1b6430380330cb6171c2d6931f06ca01ec01ec00d067a13542d04033859a1b64019810b067a0a52019c2cd02424c7a00bc0050022001c2f7869d001e027c35387cf0fee00cc00b874f01ed00ce39c800f013e372404d80330f720314096817c8067003c04f8268802f14ac1b186071a161a8c03f40118022001400b8079002200cc02e806a802f004400b80708023005c036804f0022028403480b1036e02440988008806701a400b806d002200f42d9800f0145001e00380328087001c021408b800e022a004c007001101460038050818f001c0cb40c5800e074204ec007013903060038446817f001c3b840bb800e463a05cc0070e4d02de0038e668163001c7bd40af800e2f1a056c0071e9102ae0038ac2814f001c59640a5800e23fa051c0071b2d02860038d9a813f001c6c4408f800e3e8a046c00712390226003893a8107001c56e407d800e2a2203cc007173101d60038b1880df001c5c5406d800e2cf2035c00715f501a60038bc880c3001c51d405f800e292202dc007113101560038a9c809f001c5574049800e2aca023c007117901160038b9c8083001c514403d800e2f7a01dc0071421007e0038a04802f005c01e80071792001c01d80111b36007c00b8d8910721fac0208bdf0d06002c2988da50c1e01140b583890aa9011600380111b36007c6c48d6f00750106003801f1b1200ec16b80111b3601140208f42807b3724003803c808b001c02080111b36007c00b8d89026204bc0998bdf0076002c12989591792365c02286830d4e20dc41c87390fa21fac0bc833b1a2e15541b9837110e1011600382d700222f7c341800b1b3625645e48d97035a06d49cb86a7067620dc6d2877f0ef60dc43e890e5102e345c2688499015a02840e583068083001c00b8dc9007b041c31d403b800e2bec0088bdf003e002c551815f00122f24012c1310c950086449815f0229007e1948017800e2f2400380171546057c55780090262045452281610e65005e0038afb148a001c7bd8011155e366c05c8dc9127900460038011167a008400380150022022459e4015800e29140198011167a1b5c00a800700222cf41c18783004a02747db818b08622bea00ac00715860ed431d4011800e2f240db8011071e1e0c04e8015155e03cc019821f14890056345838f157e06943c186d505be0d8c946800507a2038c4c681688023001c57d8bc91ef6058c00382d7155e012c01980110082149c58a4011800e0b5c0198ac3008207d48748665162a1ddc3bc87f70e6e1fac2c183e7195a04b43d64007802200540418006802b0054008c0110b8d005600a806b000d005603681e7000e1a644138f6105d60b542b29243009d004600885c500bd004616f8de7000f013c0088007002a464400b802903d1005e8ba81071fe500560088007020e013c0088007007a1b64083811303d100460038029002a0b7c00380050d32209c7b081e903ce0bc40969243225e19c42b4803b107a1acc4cf4007802e01140038011003d005e0228007002e352c024805500b604c4023405b800e3d5c4138f6107460bc202ac00b1eae20bc3f5801709d2011a024c007008a01a46a54045802e147c005800f1e4d007e34c8829002e1fc422086e6800f005c02e8006802301140088054802f007c02e8016806f1834609821b0496061403086d30da210d431484cb0969005e00b85771b920a32013c50f0015005e9ba80370aee007c9ba8027002e002c007806d0d2215fa00bc0490d3220c43cc882f0fd61bbc179805511f629b400b898a804f15dc024805b0bea1a644188799105e1bbc4138f610e624dd4531898307420e9414781310aae231c0134017a2be49546ad81b900fa03e4147801702b6064c29780b680b7016c34c88270756204410783e703ce1a7c005806d1a3a05b47d08cac80b7007c34c88310f3220bc3f588251d62209c179857726ea016c3728049130e29a445a8a9b0742) (q (ReplayFast.packedGroup 5 0x138c4f393190002031c00d8ecd003b4134045401b80560cf4004801b20e63f3c44b827b05ea244c082401b811632340e283bd0a62341c0224019819a037c6fd8087007a326420b4013801a136c2e2886f0016139c2729319002603346fd80870079004e19e8005029a006c01780b3010a44bc01e82f50cae0b0c8268913044900360068059000a4d6a006c4d909ae00640028bf700160cf492086030b2219d4004801d001a004c01c89e71e02364c05f8022801b002c30184d711120cfc0e080c51c2e3864006804300424f0462c4021867e07040628e1c803b002c08f9235213a3e2406e871d026a100c17a90490cea164405e86b10f2100661fe82f50051005e0608ef08017005c00c800b012a2a8a005c1b300150066005860300ba1a4400580190ee6005c2c88569004e222400b4019803a005c02e86d90031005e005802100120094026805900a60704062802d096e005c1a080bb006a3162016c0c50382100c30185c50682385c70e8c590186010c70c4021801204c401081c1018a283a012c0c5038200240988a0e8043002c3488135024647ec087813480170084005852b00561464359869100ba009400e802d00620b844848049014e1a7c41c8737008e057c7214049804a1a440f09190804b002c295805d014e00ac34f8519004a057c41c8737004e011e00480c50619009e3558019a32204e400c806504a1009602e80c1001614ac02e80a7000e00ac34f85190d66009403e80151de10096053869f05be0d64551835d06ce08ec065806a8043002c35988328017000c02e800f14d6156c003800b025a0084024869b09b2217401291ff001604b402e8a6b0ab6008426c885d004a02e43488063000e17b444481c1016e3812012c05d00aa002405c80030092003c348806305be001c00a807d0c0a37240e08025015615ec6f3855725b21c8c3f38e0702ba01041d340258d360eb46cc809b096e3d6a010c0070bee24b2005c4db000e00241f3800b0bee29ac2ad81f50b061fec3bd81312161002e02e80030092015402384db07ce003c05c802100da01f4057874b042e0024484889302be009408a800b0e7214b43f785528043017400180490d36003c02a8047001202e443383a70156029c3f382170e961cc401089088017002c013405783820cfc26c808a809f07cc003404b80fa011434d80e6801b1064006404388360032020c41d001900de20f800c806b01dc006400b8876002a015c5270015006609c81a8802f14ac05a400f811e003c04f40038412000c02585c6802b0fbc00640038f060e0c2e287830006005c00c89110e2202940038e610029006601582010032) (ReplayFast.packedGroup 3 0x28033000a0d8c001800100160cfc0e0803f018a14ac7e790bf18b2008402080371c32385c2728056800b0004100800380063724002400380160cfc0e080c51c06000400580030012013c02f801f04b200ea002c00100a2000c0028007001e003400a804a801b003c36c80071c8200442fd80170d3e00ac92440058002014405340018016180c00080050b0e0fec2019165024e05340698bd0800b4a143ab805680031714002860300060034437800b09b60cf435580130032000400d803d1f9e021c13d82f52581006e7e6801c8003002c006886f0c0600142e284db0026006419e800309ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37532 : (runProg 6 (evenMask 217) (s37532,get4 s37532 0) p37532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h84 h90 h93 h106 h107 h108 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5097 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1757,(R Z6495 u28 28),Z1757,Z1757⟩,⟨(R u126 Z2807 126),Z7378,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4141 u84 84) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1125,(R Z5261 u112 112),Z1125,Z1125⟩,⟨Z1972,Z6832,Z1972,Z1972⟩,⟨(R u57 Z3029 57),(R Z7734 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4505 u100 100) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R Z5587 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2319,(R Z6982 u28 28),Z2319,Z2319⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R Z4776 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1582 93),(R Z5730 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7153,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5140 u84 84),Z961,Z961⟩,⟨(R (R Z1839 u44 44) u52 52),Z6740,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2850 u56 56),(R Z7452 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z270,(R Z4205 u100 100),Z270,Z270⟩,⟨(R u71 Z1161 71),Z5298,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6885,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),Z7803,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z5628,Z1381,Z1381⟩,⟨(R u62 Z2362 62),Z7046,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3430⟩,⟨⟨(R u71 Z746 71),(R (R Z4831 u76 76) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5818 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z7216,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5182 u84 84),Z1046,Z1046⟩,⟨Z1919,Z6761,Z1919,Z1919⟩,⟨(R u120 Z2908 120),Z7547,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4322 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R Z5441 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2048,Z6904,Z2048,Z2048⟩,Z3246⟩,⟨⟨(R Z517 u43 43),Z4675,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5652 u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2440 107),Z7076,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3489⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z4857 u76 76) u124 124),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1651,(R Z5842 u112 112),Z1651,Z1651⟩,⟨Z2659,(R Z7254 u28 28),Z2659,Z2659⟩,Z3677⟩⟩,⟨⟨⟨Z88,(R (R Z4001 u76 76) u100 100),Z88,Z88⟩,⟨Z1095,Z5239,Z1095,Z1095⟩,⟨Z1949,Z6787,Z1949,Z1949⟩,⟨(R u57 Z2940 57),Z7613,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4447,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5481 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6939,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3321⟩,⟨⟨(R u14 Z603 14),(R (R Z4751 u76 76) u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2518 57),Z7112,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩,⟨⟨(R u65 Z854 65),(R (R Z4903 u76 76) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z5959,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2764,Z7302,Z2764,Z2764⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5115 u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1768,Z6716,Z1768,Z1768⟩,⟨(R u126 Z2815 126),(R Z7413 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z194,(R Z4146 u84 84),Z194,Z194⟩,⟨Z1129,(R Z5266 u124 124),Z1129,Z1129⟩,⟨Z1976,(R Z6842 u28 28),Z1976,Z1976⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7741 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4510 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1366 u28 28),(R Z5593 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2325,(R Z6995 u28 28),Z2325,Z2325⟩,Z3380⟩,⟨⟨(R u7 Z716 7),(R (R Z4782 u76 76) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,(R Z5734 u112 112),Z1589,Z1589⟩,⟨(R u116 Z2590 116),Z7180,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R Z5146 u84 84) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,Z6745,Z1888,Z1888⟩,⟨(R u120 Z2854 120),(R Z7491 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z292,Z4223,Z292,Z292⟩,⟨(R u71 Z1169 71),Z5303,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6889,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z430 65),(R Z4644 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R Z5634 u112 112),Z1387,Z1387⟩,⟨(R u126 Z2382 126),Z7054,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3445⟩,⟨⟨Z758,(R Z4837 u76 76),Z758,Z758⟩,⟨Z1634,Z5824,Z1634,Z1634⟩,⟨(R u116 Z2643 116),Z7222,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z5192 u84 84) u124 124),Z1056,Z1056⟩,⟨Z1923,Z6767,Z1923,Z1923⟩,⟨(R u120 Z2913 120),(R Z7578 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4347,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),(R (R Z5447 u100 100) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2055 u56 56),Z6912,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3257⟩,⟨⟨(R u107 Z535 107),(R Z4688 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1478 93),(R Z5658 u100 100),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2451 u112 112),Z7087,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3501⟩,⟨⟨Z811,(R (R Z4883 u76 76) u112 112),Z811,Z811⟩,⟨Z1658,(R (R Z5848 u112 112) u124 124),Z1658,Z1658⟩,⟨Z2719,Z7265,Z2719,Z2719⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),Z5243,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1954,Z6799,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7661,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4463 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u26 Z1296 26),(R Z5488 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2232 107),(R Z6949 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3326⟩,⟨⟨(R Z647 u78 78),(R (R Z4757 u76 76) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1558,(R (R Z5696 u100 100) u124 124),Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z7122,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3546⟩,⟨⟨(R u26 Z866 26),(R (R Z5066 u84 84) u112 112),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1713,Z6039,Z1713,Z1713⟩,⟨(R Z2770 u125 125),(R Z7322 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R (R Z5125 u84 84) u124 124),Z926,Z926⟩,⟨(R Z1789 u43 43),Z6731,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2836,(R Z7434 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5288,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7749 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨Z1372,(R Z5601 u112 112),Z1372,Z1372⟩,⟨(R (R Z2344 u105 105) u125 125),Z7002,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3386⟩,⟨⟨(R u7 Z723 7),(R Z4802 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1594 93),(R Z5741 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2611 u122 122),Z7189,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R Z5170 u84 84) u124 124),Z976,Z976⟩,⟨Z1898,Z6750,Z1898,Z1898⟩,⟨(R u120 Z2859 120),(R Z7512 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4231,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),Z5309,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z6893,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4654 u112 112),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1391,Z5639,Z1391,Z1391⟩,⟨Z2404,Z7061,Z2404,Z2404⟩,Z3452⟩,⟨⟨(R u14 Z771 14),(R (R Z4843 u76 76) u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1639,(R Z5830 u124 124),Z1639,Z1639⟩,⟨(R u116 Z2647 116),(R Z7238 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3903 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z5214,Z1072,Z1072⟩,⟨Z1931,Z6778,Z1931,Z1931⟩,⟨(R u120 Z2920 120),(R Z7590 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4364 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),(R Z5453 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2100 57),Z6920,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3261 u125 125)⟩,⟨⟨Z548,(R Z4701 u124 124),Z548,Z548⟩,⟨(R u93 Z1485 93),(R (R Z5680 u100 100) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7097 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3512⟩,⟨⟨(R u1 Z823 1),(R (R Z4888 u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),Z5856,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2741,Z7273,Z2741,Z2741⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5250 u100 100),Z1108,Z1108⟩,⟨Z1959,Z6811,Z1959,Z1959⟩,⟨(R u121 Z2955 121),(R Z7688 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4486 u100 100) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5495,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6956,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3339⟩,⟨⟨(R u14 Z663 14),(R (R Z4763 u76 76) u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1571,(R Z5701 u100 100),Z1571,Z1571⟩,⟨(R u121 Z2550 121),(R Z7132 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3563⟩,⟨⟨(R u26 Z878 26),(R (R Z5071 u84 84) u124 124),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1734 u42 42),Z6075,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 Z2780 62),Z7337,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R Z5133 u84 84) u100 100),Z940,Z940⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,⟨Z2843,(R Z7446 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4184 u84 84) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5293 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7769,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4537,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5606 u124 124),Z1376,Z1376⟩,⟨Z2348,Z7040,Z2348,Z2348⟩,Z3424⟩,⟨⟨(R u71 Z739 71),(R (R Z4811 u76 76) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1604,(R Z5748 u124 124),Z1604,Z1604⟩,⟨Z2632,Z7195,Z2632,Z2632⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5174 u84 84) u112 112),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1903,Z6756,Z1903,Z1903⟩,⟨Z2866,(R Z7524 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z306 7),(R Z4246 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5435,Z1193,Z1193⟩,⟨Z2032,Z6898,Z2032,Z2032⟩,Z3231⟩,⟨⟨Z496,(R (R Z4667 u112 112) u124 124),Z496,Z496⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5645 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2426 u43 43),Z7069,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3458⟩,⟨⟨Z777,(R (R Z4848 u76 76) u100 100),Z777,Z777⟩,⟨Z1643,(R Z5837 u124 124),Z1643,Z1643⟩,⟨Z2655,(R Z7248 u28 28),Z2655,Z2655⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3979 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5220 u124 124),Z1082,Z1082⟩,⟨Z1937,(R Z6783 u28 28),Z1937,Z1937⟩,⟨(R u120 Z2924 120),(R Z7596 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4427,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5459,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6927,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4713 u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5685 u100 100) u124 124),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7102,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3521⟩,⟨⟨(R u65 Z847 65),(R (R Z4896 u76 76) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5864 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2746,Z7295,Z2746,Z2746⟩,Z3741⟩⟩,⟨⟨⟨Z162,(R Z4046 u76 76),Z162,Z162⟩,⟨Z1116,(R Z5254 u100 100),Z1116,Z1116⟩,⟨Z1965,(R Z6819 u28 28),Z1965,Z1965⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R Z4492 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,Z5502,Z1355,Z1355⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,Z3353⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4769 u76 76),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1578,(R Z5725 u112 112),Z1578,Z1578⟩,⟨Z2567,Z7146,Z2567,Z2567⟩,Z3569⟩,⟨⟨Z887,(R Z5091 u84 84),Z887,Z887⟩,⟨Z1744,(R Z6311 u28 28),Z1744,Z1744⟩,⟨(R u62 Z2792 62),(R Z7356 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5098 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1758 106),Z6713,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7401 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4142 u84 84) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1126,Z5262,Z1126,Z1126⟩,⟨Z1973,(R Z6839 u28 28),Z1973,Z1973⟩,⟨(R u57 Z3031 57),(R Z7735 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4506 u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5590 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,Z6985,Z2320,Z2320⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R (R Z4777 u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1583 93),Z5731,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2585 u58 58),Z7157,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5141 u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6741,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2851,Z7454,Z2851,Z2851⟩⟩,⟨⟨Z285,Z4209,Z285,Z285⟩,⟨(R u71 Z1163 71),Z5299,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6886,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3182 62),Z7809,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R Z5630 u124 124),Z1384,Z1384⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7047,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3433⟩,⟨⟨(R u71 Z748 71),(R Z4832 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5819 u112 112),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2638 u52 52),(R Z7217 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),(R (R Z5185 u84 84) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1920,Z6763,Z1920,Z1920⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7558,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4327,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),Z5442,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2052,(R Z6907 u28 28),Z2052,Z2052⟩,Z3247⟩,⟨⟨(R Z518 u43 43),Z4679,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1474 93),(R Z5655 u100 100),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2443,Z7077,Z2443,Z2443⟩,Z3491⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z4877 u76 76),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1654,(R Z5843 u112 112),Z1654,Z1654⟩,⟨Z2665,(R Z7256 u28 28),Z2665,Z2665⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4002 u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5240 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1950,Z6788,Z1950,Z1950⟩,⟨(R u57 Z2941 57),Z7636,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4451,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5482,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6940,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3322⟩,⟨⟨(R Z625 u29 29),(R (R Z4753 u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5692 u100 100) u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2535 121),(R Z7118 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩,⟨⟨(R u65 Z856 65),(R Z5058 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5971,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2766 u125 125),(R Z7310 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5116 u84 84),Z917,Z917⟩,⟨Z1771,(R Z6721 u28 28),Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z7416,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5267,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z6843 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3057 121),(R Z7742 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4511 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,(R Z5594 u100 100),Z1368,Z1368⟩,⟨Z2330,(R Z6996 u28 28),Z2330,Z2330⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R Z4783 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1590 93),(R (R Z5736 u112 112) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2596,Z7181,Z2596,Z2596⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5147 u84 84),Z969,Z969⟩,⟨Z1893,Z6747,Z1893,Z1893⟩,⟨(R u120 Z2855 120),Z7494,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4225 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5305 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z436 u105 105),(R Z4649 u112 112),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1388,(R (R Z5636 u112 112) u124 124),Z1388,Z1388⟩,⟨(R u126 (R u106 Z2391 106) 126),Z7055,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3446⟩,⟨⟨(R u14 Z761 14),(R (R Z4838 u76 76) u100 100),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1635,(R Z5826 u124 124),Z1635,Z1635⟩,⟨(R u116 Z2644 116),(R Z7228 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),Z5209,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1924,(R Z6769 u28 28),Z1924,Z1924⟩,⟨(R u120 Z2914 120),Z7581,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4348,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5448 u100 100),Z1222,Z1222⟩,⟨(R u120 Z2059 120),Z6916,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u107 Z538 107),Z4690,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1479 93),(R Z5659 u100 100),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2458,Z7090,Z2458,Z2458⟩,Z3503⟩,⟨⟨(R u1 Z814 1),(R (R Z4884 u76 76) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5849 u112 112),Z1659,Z1659⟩,⟨Z2722,Z7267,Z2722,Z2722⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4022 u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5245 u124 124),Z1103,Z1103⟩,⟨Z1955,Z6807,Z1955,Z1955⟩,⟨(R u57 Z2946 57),Z7667,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4466,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5490 u112 112),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),Z6950,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3328⟩,⟨⟨(R u14 Z653 14),(R (R Z4760 u76 76) u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1560,(R Z5697 u100 100),Z1560,Z1560⟩,⟨(R u121 Z2544 121),Z7127,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3547⟩,⟨⟨(R u26 Z873 26),(R Z5067 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1715,Z6055,Z1715,Z1715⟩,⟨(R Z2771 u125 125),Z7325,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R Z5126 u84 84),Z932,Z932⟩,⟨(R Z1790 u43 43),Z6732,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2838,Z7437,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5290 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6853,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7753 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4528 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5602,Z1373,Z1373⟩,⟨(R Z2345 u125 125),Z7009,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3388⟩,⟨⟨(R u7 Z725 7),(R (R Z4806 u76 76) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1595 93),Z5742,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2613,Z7191,Z2613,Z2613⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z5171 u84 84),Z982,Z982⟩,⟨Z1899,Z6751,Z1899,Z1899⟩,⟨(R u120 Z2860 120),Z7515,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4235,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1177,(R Z5312 u124 124),Z1177,Z1177⟩,⟨(R u71 Z2023 71),Z6894,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4655 u112 112),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1392,(R Z5641 u124 124),Z1392,Z1392⟩,⟨Z2409,Z7062,Z2409,Z2409⟩,Z3454⟩,⟨⟨(R u14 Z772 14),(R (R Z4844 u76 76) u100 100),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1640,Z5831,Z1640,Z1640⟩,⟨(R u116 Z2648 116),Z7240,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3947 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5215 u112 112),Z1076,Z1076⟩,⟨Z1934,Z6779,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7591 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4422 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5456,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z6922 u28 28),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,(R Z3263 u125 125)⟩,⟨⟨Z551,(R Z4703 u124 124),Z551,Z551⟩,⟨(R u93 Z1487 93),(R Z5681 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7099,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3515⟩,⟨⟨(R u65 Z840 65),(R Z4890 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5858 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2743,Z7278,Z2743,Z2743⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4042 u76 76) u124 124),Z141,Z141⟩,⟨Z1110,(R (R Z5251 u100 100) u112 112),Z1110,Z1110⟩,⟨Z1961,Z6812,Z1961,Z1961⟩,⟨(R u121 Z2957 121),(R Z7689 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4489 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5497 u124 124),Z1341,Z1341⟩,⟨Z2295,Z6958,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u14 Z665 14),(R (R Z4764 u76 76) u84 84),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1572,(R (R Z5703 u100 100) u124 124),Z1572,Z1572⟩,⟨(R u121 Z2551 121),(R Z7134 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3564⟩,⟨⟨(R u26 Z879 26),(R Z5072 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1735,Z6091,Z1735,Z1735⟩,⟨(R u62 Z2781 62),Z7346,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R Z5134 u84 84) u100 100),Z942,Z942⟩,⟨Z1822,Z6737,Z1822,Z1822⟩,⟨(R Z2847 u56 56),(R Z7447 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z247,(R Z4187 u84 84),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5294 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6875,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7776,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4547 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1377,Z5607,Z1377,Z1377⟩,⟨(R u62 Z2351 62),Z7041,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3425⟩,⟨⟨(R u71 Z740 71),(R (R Z4826 u76 76) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,Z5749,Z1606,Z1606⟩,⟨Z2633,Z7197,Z2633,Z2633⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1023,Z1023⟩,⟨Z1905,Z6757,Z1905,Z1905⟩,⟨Z2869,(R Z7525 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z308 7),(R Z4247 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1196,(R Z5436 u112 112),Z1196,Z1196⟩,⟨Z2035,Z6900,Z2035,Z2035⟩,(R Z3232 u64 64)⟩,⟨⟨Z499,(R (R Z4668 u112 112) u124 124),Z499,Z499⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5646,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2427 u43 43),Z7070,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3469⟩,⟨⟨Z783,(R Z4851 u76 76),Z783,Z783⟩,⟨Z1646,(R Z5838 u112 112),Z1646,Z1646⟩,⟨Z2656,(R Z7250 u28 28),Z2656,Z2656⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3980 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨Z1940,Z6784,Z1940,Z1940⟩,⟨(R u120 Z2928 120),Z7598,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5460,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6931,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3317⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4715 u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5686 u100 100),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2507,Z7106,Z2507,Z2507⟩,Z3524⟩,⟨⟨(R u65 Z849 65),(R Z4897 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2757,(R Z7297 u28 28),Z2757,Z2757⟩,Z3750⟩⟩,⟨⟨⟨Z163,(R Z4123 u84 84),Z163,Z163⟩,⟨Z1118,(R (R Z5256 u100 100) u124 124),Z1118,Z1118⟩,⟨Z1968,Z6822,Z1968,Z1968⟩,⟨(R u57 Z3019 57),Z7712,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4495 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5504 u124 124),Z1358,Z1358⟩,⟨Z2313,Z6966,Z2313,Z2313⟩,Z3355⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4771 u76 76),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1579 u29 29),Z5726,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2579,Z7147,Z2579,Z2579⟩,Z3570⟩,⟨⟨Z897,(R Z5094 u84 84),Z897,Z897⟩,⟨(R u106 Z1746 106),(R Z6363 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7370,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5100 u84 84) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),Z6714,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7403,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4143 u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1127,Z5263,Z1127,Z1127⟩,⟨Z1974,(R Z6840 u28 28),Z1974,Z1974⟩,⟨(R u57 Z3033 57),(R Z7736 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4508 u100 100) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5591 u100 100) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2321,(R Z6992 u28 28),Z2321,Z2321⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R Z4778 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1586,(R Z5732 u112 112),Z1586,Z1586⟩,⟨(R (R Z2586 u52 52) u58 58),Z7162,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5142 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,⟨(R u120 Z2852 120),Z7461,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z286,Z4211,Z286,Z286⟩,⟨(R u71 Z1165 71),(R Z5301 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6887,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3191 62),Z7822,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4641 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5631,Z1385,Z1385⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7050,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3437⟩,⟨⟨(R u71 Z749 71),(R Z4834 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5821 u112 112) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z7219,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1051 93),(R (R Z5188 u84 84) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1921,Z6764,Z1921,Z1921⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5443 u100 100),Z1210,Z1210⟩,⟨(R Z2053 u56 56),Z6909,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3254⟩,⟨⟨(R Z519 u43 43),(R Z4686 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1475 93),(R (R Z5656 u100 100) u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u107 Z2444 107),Z7081,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3495⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4881 u76 76) u124 124),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1655,(R (R Z5845 u112 112) u124 124),Z1655,Z1655⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7257,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4003 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),Z5241,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1951,Z6792,Z1951,Z1951⟩,⟨(R u57 Z2942 57),(R Z7644 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,Z4455,Z334,Z334⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5486 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6941,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3323⟩,⟨⟨(R u93 Z641 93),(R (R Z4755 u76 76) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 Z1541 126),(R Z5693 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),Z7120,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3534⟩,⟨⟨Z859,(R (R Z5061 u84 84) u100 100),Z859,Z859⟩,⟨(R Z1706 u105 105),(R Z5991 u28 28),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2767 u125 125),Z7314,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R (R Z5120 u84 84) u112 112),Z919,Z919⟩,⟨(R Z1787 u43 43),Z6724,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2818 126),Z7427,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4162 u84 84) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5285 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z6845 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7743 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4512 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R (R Z5596 u100 100) u124 124),Z1369,Z1369⟩,⟨Z2336,(R Z6998 u28 28),Z2336,Z2336⟩,Z3384⟩,⟨⟨(R u7 Z720 7),(R Z4800 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1591 93),(R Z5737 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2598 116),Z7182,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5165 u84 84) u112 112),Z971,Z971⟩,⟨Z1894,Z6748,Z1894,Z1894⟩,⟨(R u120 Z2856 120),(R Z7502 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4227 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),Z5306,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z6891 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z440,(R Z4650 u112 112),Z440,Z440⟩,⟨Z1389,(R Z5637 u112 112),Z1389,Z1389⟩,⟨Z2401,(R Z7058 u28 28),Z2401,Z2401⟩,Z3449⟩,⟨⟨(R u14 Z762 14),(R (R Z4841 u76 76) u100 100),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1637,Z5827,Z1637,Z1637⟩,⟨(R u116 Z2645 116),Z7230,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1064 93),(R Z5210 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1925,Z6771,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7588 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4350,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),(R Z5449 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2072 120),Z6918,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z540 u76 76),Z4691,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1481 93),(R (R Z5661 u100 100) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2463,Z7095,Z2463,Z2463⟩,Z3505⟩,⟨⟨(R u1 Z817 1),(R (R Z4885 u76 76) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5852 u112 112) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z7271,Z2735,Z2735⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,Z5246,Z1104,Z1104⟩,⟨Z1956,(R Z6808 u28 28),Z1956,Z1956⟩,⟨(R u57 Z2947 57),Z7668,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4467,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5492 u112 112) u124 124),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),Z6952,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3333⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1562,(R Z5698 u100 100),Z1562,Z1562⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3548⟩,⟨⟨(R u26 Z875 26),(R Z5068 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1718,(R Z6063 u28 28),Z1718,Z1718⟩,⟨Z2772,Z7332,Z2772,Z2772⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5127 u84 84) u100 100),Z935,Z935⟩,⟨(R Z1791 u43 43),Z6733,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2839,(R Z7444 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5291,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4531,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z5603,Z1374,Z1374⟩,⟨(R (R Z2346 u105 105) u125 125),Z7011,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3390⟩,⟨⟨(R u71 Z733 71),(R Z4807 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1597,(R Z5745 u124 124),Z1597,Z1597⟩,⟨Z2629,(R Z7192 u28 28),Z2629,Z2629⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5172 u84 84) u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1900,Z6753,Z1900,Z1900⟩,⟨Z2862,(R Z7522 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z302 7),Z4237,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5431 u100 100),Z1182,Z1182⟩,⟨Z2024,Z6895,Z2024,Z2024⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4659 u112 112),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1393,Z5642,Z1393,Z1393⟩,⟨Z2411,Z7063,Z2411,Z2411⟩,Z3455⟩,⟨⟨(R u14 Z773 14),(R (R Z4845 u76 76) u100 100),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1641,(R Z5833 u124 124),Z1641,Z1641⟩,⟨(R u116 Z2649 116),Z7241,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨Z1935,Z6780,Z1935,Z1935⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7592 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4423 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5457 u112 112),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6925,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z557,(R Z4704 u124 124),Z557,Z557⟩,⟨(R u93 Z1490 93),(R Z5682 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2478 u64 64),Z7100,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3517⟩,⟨⟨(R u65 Z843 65),(R (R Z4892 u76 76) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),Z5859,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2744,Z7284,Z2744,Z2744⟩,Z3737⟩⟩,⟨⟨⟨Z160,(R (R Z4043 u76 76) u124 124),Z160,Z160⟩,⟨Z1113,(R Z5252 u100 100),Z1113,Z1113⟩,⟨Z1962,Z6815,Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R Z7691 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4490 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,Z5498,Z1352,Z1352⟩,⟨Z2300,(R Z6961 u28 28),Z2300,Z2300⟩,Z3351⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1574 u29 29),(R Z5704 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2556,(R Z7136 u28 28),Z2556,Z2556⟩,Z3566⟩,⟨⟨(R u26 Z882 26),(R Z5089 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1738 u42 42),Z6099,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u62 Z2789 62),Z7347,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R (R Z5136 u84 84) u100 100) u124 124),Z943,Z943⟩,⟨Z1825,(R Z6738 u28 28),Z1825,Z1825⟩,⟨(R Z2848 u56 56),(R Z7448 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u14 Z265 14),Z4195,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u7 Z1149 7),(R (R Z5296 u112 112) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6882,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7777,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4548 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1378,(R Z5625 u112 112),Z1378,Z1378⟩,⟨(R u62 Z2356 62),(R Z7043 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3427⟩,⟨⟨(R u71 Z742 71),(R Z4827 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5752 u124 124),Z1614,Z1614⟩,⟨(R Z2634 u52 52),(R Z7205 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R (R Z5177 u84 84) u112 112),Z1030,Z1030⟩,⟨Z1911,Z6758,Z1911,Z1911⟩,⟨Z2877,(R Z7526 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z309 7),(R Z4248 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,Z5437,Z1203,Z1203⟩,⟨Z2041,Z6902,Z2041,Z2041⟩,(R Z3233 u64 64)⟩,⟨⟨Z514,(R Z4670 u112 112),Z514,Z514⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5648 u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2438 107),(R Z7072 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3472⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4853 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1649,(R Z5839 u112 112),Z1649,Z1649⟩,⟨Z2657,(R Z7251 u28 28),Z2657,Z2657⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1089,(R Z5235 u100 100),Z1089,Z1089⟩,⟨Z1945,Z6785,Z1945,Z1945⟩,⟨(R u57 Z2938 57),Z7605,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4443 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1251 57),(R Z5462 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6932,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3318⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4719,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5687 u100 100) u112 112),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2509 57),Z7107,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3525⟩,⟨⟨(R u65 Z851 65),(R (R Z4899 u76 76) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5868 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,Z7300,Z2758,Z2758⟩,Z3753⟩⟩,⟨⟨⟨Z164,(R Z4131 u84 84),Z164,Z164⟩,⟨Z1123,(R Z5257 u100 100),Z1123,Z1123⟩,⟨Z1969,Z6823,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4498 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1359,Z5505,Z1359,Z1359⟩,⟨Z2316,(R Z6972 u28 28),Z2316,Z2316⟩,Z3357⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4772 u76 76) u100 100),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u93 Z1580 93),Z5727,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7151,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3572⟩,⟨⟨Z909,(R (R Z5095 u84 84) u112 112),Z909,Z909⟩,⟨(R u106 Z1755 106),(R Z6411 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z2803 126),Z7372,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5101 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,Z6715,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7404,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4144 u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1128,Z5264,Z1128,Z1128⟩,⟨Z1975,(R Z6841 u28 28),Z1975,Z1975⟩,⟨(R u121 Z3055 121),(R Z7738 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4509 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R Z5592 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z6993 u28 28),Z2323,Z2323⟩,Z3378⟩,⟨⟨(R u7 Z714 7),(R Z4780 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1588,(R Z5733 u112 112),Z1588,Z1588⟩,⟨(R u116 Z2589 116),Z7176,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5144 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z6743,Z1879,Z1879⟩,⟨(R u120 Z2853 120),Z7469,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z289,Z4221,Z289,Z289⟩,⟨(R u71 Z1167 71),Z5302,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7824,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4643 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5632 u112 112),Z1386,Z1386⟩,⟨(R u126 (R u106 Z2380 106) 126),Z7052,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3443⟩,⟨⟨(R u71 Z751 71),(R (R Z4836 u76 76) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1633,(R Z5822 u112 112),Z1633,Z1633⟩,⟨(R u116 Z2642 116),Z7220,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),(R Z5189 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1922,Z6766,Z1922,Z1922⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7571,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4345,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R Z5446 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2054 u56 56),Z6910,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3255⟩,⟨⟨Z531,(R Z4687 u124 124),Z531,Z531⟩,⟨(R u93 Z1476 93),(R Z5657 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u107 Z2446 107),(R Z7085 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3498⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z4882 u76 76),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1656,(R Z5846 u112 112),Z1656,Z1656⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z7260,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),Z5242,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1952,(R Z6796 u28 28),Z1952,Z1952⟩,⟨(R u57 Z2944 57),(R Z7647 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4462 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5487,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6947,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3325⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,(R Z5694 u100 100),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z7121,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩,⟨⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨Z1712,Z6031,Z1712,Z1712⟩,⟨(R Z2769 u125 125),Z7320,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z5123 u84 84),Z924,Z924⟩,⟨Z1788,Z6725,Z1788,Z1788⟩,⟨Z2825,Z7428,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z6847 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7747 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z386,Z4523,Z386,Z386⟩,⟨Z1370,(R Z5597 u100 100),Z1370,Z1370⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7000 u28 28),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3385⟩,⟨⟨(R u7 Z722 7),(R (R Z4801 u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1592 93),Z5739,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2602 116),Z7188,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5168 u84 84),Z973,Z973⟩,⟨Z1897,Z6749,Z1897,Z1897⟩,⟨(R u120 Z2858 120),Z7506,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z296,Z4229,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5308 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6892,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4651 u112 112),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1390,Z5638,Z1390,Z1390⟩,⟨Z2403,Z7060,Z2403,Z2403⟩,Z3451⟩,⟨⟨(R u14 Z770 14),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1638,Z5828,Z1638,Z1638⟩,⟨(R u116 Z2646 116),Z7232,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3895 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1067 93),Z5211,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1928,Z6773,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7589 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4363 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R (R Z5452 u100 100) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6919,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R Z3260 u125 125)⟩,⟨⟨Z547,Z4695,Z547,Z547⟩,⟨(R u93 Z1484 93),(R Z5662 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2469,Z7096,Z2469,Z2469⟩,Z3506⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),(R Z5855 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2740,Z7272,Z2740,Z2740⟩,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5247 u100 100),Z1105,Z1105⟩,⟨Z1957,Z6810,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u58 58),Z7673,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4472 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5494,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2235 107),Z6953,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3337⟩,⟨⟨(R u14 Z657 14),(R (R Z4762 u76 76) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1563,(R (R Z5700 u100 100) u124 124),Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R Z7130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩,⟨⟨Z877,(R Z5069 u84 84),Z877,Z877⟩,⟨Z1724,Z6067,Z1724,Z1724⟩,⟨(R u62 Z2777 62),(R Z7333 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R (R Z5131 u84 84) u100 100) u112 112),Z938,Z938⟩,⟨(R Z1814 u100 100),Z6734,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2842,(R Z7445 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4182 u84 84) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5292 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7762 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4535,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,Z5604,Z1375,Z1375⟩,⟨(R (R Z2347 u105 105) u125 125),Z7017,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z736 71),(R Z4809 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1598,Z5746,Z1598,Z1598⟩,⟨Z2630,Z7194,Z2630,Z2630⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5173 u84 84) u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1902,(R Z6754 u28 28),Z1902,Z1902⟩,⟨Z2865,(R Z7523 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z304 7),Z4239,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,Z5432,Z1183,Z1183⟩,⟨Z2030,Z6896,Z2030,Z2030⟩,Z3211⟩,⟨⟨Z493,(R (R Z4666 u112 112) u124 124),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5643,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u43 43),Z7068,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3456⟩,⟨⟨(R u14 Z774 14),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1642,Z5834,Z1642,Z1642⟩,⟨Z2651,Z7243,Z2651,Z2651⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3978 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨Z1936,Z6782,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4426,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5458,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6926,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4707,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5683 u100 100),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7101,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3519⟩,⟨⟨(R u65 Z845 65),(R Z4893 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R Z5862 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2745,Z7293,Z2745,Z2745⟩,Z3739⟩⟩,⟨⟨⟨Z161,(R (R Z4044 u76 76) u124 124),Z161,Z161⟩,⟨Z1114,(R Z5253 u100 100),Z1114,Z1114⟩,⟨Z1963,Z6817,Z1963,Z1963⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7692 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4491 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1353,(R Z5501 u124 124),Z1353,Z1353⟩,⟨Z2304,Z6964,Z2304,Z2304⟩,Z3352⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4767 u76 76) u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1577 u29 29),(R (R Z5707 u100 100) u124 124),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2560,Z7145,Z2560,Z2560⟩,Z3568⟩,⟨⟨(R u26 Z884 26),(R (R Z5090 u84 84) u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u106 Z1743 106),(R Z6131 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2790 62),(R Z7355 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5137 u84 84) u100 100),Z958,Z958⟩,⟨Z1831,Z6739,Z1831,Z1831⟩,⟨(R Z2849 u56 56),(R Z7450 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4203,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),(R Z5297 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7800,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4624 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5626,Z1379,Z1379⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7045,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3428⟩,⟨⟨(R u71 Z745 71),(R Z4830 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5817 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z7210,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u29 29),(R (R Z5181 u84 84) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1914,Z6759,Z1914,Z1914⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7530 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4319,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1205 u56 56),Z5439,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2045,Z6903,Z2045,Z2045⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z515 u43 43),(R Z4671 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5649,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2439 107),Z7075,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3488⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z4854 u76 76),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1650,(R (R Z5841 u112 112) u124 124),Z1650,Z1650⟩,⟨Z2658,(R Z7252 u28 28),Z2658,Z2658⟩,Z3675⟩⟩,⟨⟨⟨Z87,(R Z3999 u76 76),Z87,Z87⟩,⟨Z1092,Z5236,Z1092,Z1092⟩,⟨Z1946,Z6786,Z1946,Z1946⟩,⟨(R u57 Z2939 57),Z7612,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4446,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5463,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6936 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3319⟩,⟨⟨Z599,(R Z4731 u124 124),Z599,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5688 u100 100) u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2512 57),Z7110,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3527⟩,⟨⟨(R u65 Z853 65),(R Z4900 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5871 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,Z7301,Z2761,Z2761⟩,Z3754⟩⟩,⟨⟨⟨Z166,(R Z4139 u84 84),Z166,Z166⟩,⟨Z1124,Z5260,Z1124,Z1124⟩,⟨Z1971,(R Z6829 u28 28),Z1971,Z1971⟩,⟨(R u57 Z3022 57),(R Z7733 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4500 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R Z5508 u124 124),Z1361,Z1361⟩,⟨Z2318,Z6976,Z2318,Z2318⟩,Z3359⟩,⟨⟨Z705,(R Z4773 u76 76),Z705,Z705⟩,⟨(R u93 Z1581 93),Z5728,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7152,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3574⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5096 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1756 106),(R Z6455 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 Z2806 126),Z7377,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37532 ok37532)
