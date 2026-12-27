import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s37518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539307) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958095) (lf 8043735289215570313288) (lf 1958095) (lf 1958095)) (node (lf 136904835916005) (lf 8191246162823429537812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887652990688889487364) (lf 123154362794024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 1008923970718318632) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 981902374027870294) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 8191147092427720228900) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 1035937872303685643) (lf 10537312389) (lf 10537312389)) (node (lf 5033746499) (lf 8043744281021662281772) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 1044957167193227358) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 8191327254005001420868) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489035404) (lf 1053928081825529884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 8634058111277509328950) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304280612) (lf 7969885227341442498568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506497))) (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 900814488306286632) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 981894677446475848) (lf 5839167571) (lf 5839167571)) (node (lf 16040943843) (lf 828759098526138390) (lf 16040943843) (lf 16040943843))) (node (node (lf 1302673) (lf 1008900880973791243) (lf 1302673) (lf 1302673)) (node (lf 1343636) (lf 1035953265466703912) (lf 1343636) (lf 1343636)) (node (lf 66526963769429) (lf 8412724223781565628506) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 7305793449980110340134) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 1026938369496236043) (lf 10805764245) (lf 10805764245)) (node (lf 55531042054213) (lf 9150593961442522431532) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025195735) (lf 7305577260705321746440) (lf 123710025195735) (lf 123710025195735)) (lf 3293455)) (node (node (lf 53330676293661) (lf 7822239228152575868956) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270279) (lf 9150639002936354357302) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (lf 3490121))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865974057410596) (lf 1035927976698888232) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 51133264076869) (lf 1117002666804641864) (lf 51133264076869) (lf 51133264076869)) (node (lf 1957999) (lf 8781695096670051434518) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1008906378532012043) (lf 3288604689) (lf 3288604689)) (node (lf 1515703) (lf 8412535047308448284716) (lf 1515703) (lf 1515703)) (node (lf 136904298930389) (lf 8634103170363527299168) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956185305) (lf 1044936280431722544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458889) (lf 1026943869403299936) (lf 12416458889) (lf 12416458889)) (node (lf 125907571875973) (lf 8412580088802280210486) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517664) (lf 7969714090555602108424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490077)) (node (node (lf 1335331) (lf 8633941003393546321948) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 8634031095177303195712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726941383) (lf 8191102043237306908684) (lf 135805726941383) (lf 135805726941383)) (lf 3342681))) (node (node (node (lf 1122439) (lf 1026906483658555403) (lf 1122439) (lf 1122439)) (node (lf 401455) (lf 981894675969933352) (lf 401455) (lf 401455)) (node (lf 1761367) (lf 8634085149367948017748) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 999900283084193824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237139) (lf 981890277923356683) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 7896107278036934131756) (lf 1581121) (lf 1581121)) (node (lf 1558296054712647754) (lf 9150639029324633423974) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 17181802716) (lf 1044942878038360132) (lf 17181802716) (lf 17181802716))) (node (node (lf 119857371906194) (lf 1117019160485757030) (lf 119857371906194) (lf 119857371906194)) (node (lf 98531217821732469624815622) (lf 8265096208204882935862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 7231916385199915925512) (lf 1859683) (lf 1859683)) (lf 3457321)) (node (node (lf 10773348923200854310916) (lf 8634031075386093895708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1810629) (lf 8412724209487914467392) (lf 1810629) (lf 1810629)) (node (lf 62129454243913) (lf 7969669061156398088212) (lf 62129454243913) (lf 62129454243913)) (lf 3539297)))) (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 954873079682203720) (lf 14966972615) (lf 14966972615)) (node (lf 1117020816129425608) (lf 8560289130689348747284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10537246853) (lf 128649974317067) (lf 10537246853) (lf 10537246853)) (node (lf 91880723694654925561987088) (lf 1117010363385823272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 8634085150467459645526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 8781695104366632828964) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 963886877550231636) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 963864885774172204) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 6493884492663606050824) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 8781695123058330501190) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 8486511180285328752694) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 8560262102494514708488) (lf 130307766132901) (lf 130307766132901)) (lf 3195205))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1433773) (lf 1008900880973791272) (lf 1433773) (lf 1433773)) (node (lf 5839151123) (lf 8634085142770878251080) (lf 5839151123) (lf 5839151123)) (node (lf 7584194667) (lf 882806692101259286) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433735) (lf 94565516541963) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1053968763756265512) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 9150593986731289870426) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 7969885243834116915238) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805764233) (lf 117656804786262) (lf 10805764233) (lf 10805764233)) (node (lf 11953940559313576148996) (lf 9150611975841031946284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245099679) (lf 828744803935240200) (lf 122610245099679) (lf 122610245099679)) (lf 3227925)) (node (node (lf 10805829789) (lf 8412535038512355262492) (lf 10805829789) (lf 10805829789)) (node (lf 128106595147913) (lf 8043681241621995257920) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214782563847118569510) (lf 6125039685380314759180) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 774704900767711243) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 900825483422728232) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974708232082422267924) (lf 8486466160781729382484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856897071) (lf 6494001599448057430048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187981) (lf 1053942375476805643) (lf 1187981) (lf 1187981)) (node (lf 16711622839) (lf 9150404810258172526636) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1035951067114553440) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186360) (lf 7969885249331675054128) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828750302433935496) (lf 1053965467167572064) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377182341) (lf 9150449851752004452406) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321437) (lf 7969732104954111623176) (lf 15101321437) (lf 15101321437)) (lf 3244321)) (node (node (lf 3422871587) (lf 7896107269240841109532) (lf 3422871587) (lf 3422871587)) (node (lf 14698504387) (lf 8265105220901695832128) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 8560081960708442816524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755))) (node (node (node (lf 1122313) (lf 1116978478555529244) (lf 1122313) (lf 1122313)) (node (lf 909359) (lf 1053952271081603112) (lf 909359) (lf 909359)) (node (lf 52232641372183) (lf 8634103163766457532500) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792662171696) (lf 8191237162221244547104) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10182981046450943836164) (lf 1035933476472012864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288670369) (lf 8486403088396713525292) (lf 106115288670369) (lf 106115288670369)) (node (lf 14698569931) (lf 747674511809495052) (lf 14698569931) (lf 14698569931)) (node (lf 17249018049) (lf 1044943977549987910) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477261) (lf 136348502524016) (lf 33537319477261) (lf 33537319477261)) (node (lf 118210990497987) (lf 954863184077553718) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504023779) (lf 8191147077034557440008) (lf 15504023779) (lf 15504023779)) (lf 3457325)) (node (node (lf 11611185285) (lf 8265105201110486532124) (lf 11611185285) (lf 11611185285)) (node (lf 1941645) (lf 9150593972437638709312) (lf 1941645) (lf 1941645)) (node (lf 57731273269289) (lf 828753600833699860) (lf 57731273269289) (lf 57731273269289)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 8634112140179386712092) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843407) (lf 8412679177889687191624) (lf 1843407) (lf 1843407)) (node (lf 136355080093896) (lf 7969714098252183502870) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 819749693805658123) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 1053962166686400552) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777753) (lf 8634103164865969160278) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 8781442903887011250214) (lf 991351) (lf 991351))) (node (node (lf 10256777044239291965446) (lf 1035944469373550603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 6510338139) (lf 8190984947447971807240) (lf 6510338139) (lf 6510338139)) (lf 3195149)) (node (node (lf 1319071) (lf 8264916049926136627228) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 8486529194683838267446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1044961022799544484) (lf 6051198665889813790732) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1925293) (lf 94565516541992) (lf 1925293) (lf 1925293)) (node (lf 14295916691) (lf 8634103157169387765832) (lf 14295916691) (lf 14295916691)) (node (lf 7584194605) (lf 1044936278686892054) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695919) (lf 864791193073483830) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 1117021358502264872) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 9150612001129799385178) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 8560262118987189125158) (lf 2039929) (lf 2039929))) (node (node (lf 14563860617) (lf 1008926169741606923) (lf 14563860617) (lf 14563860617)) (node (lf 125907571876035) (lf 1053936878321745964) (lf 125907571876035) (lf 125907571876035)) (node (lf 1008928926708908190) (lf 8191029983444245594120) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227927)) (node (node (lf 10805813393) (lf 9150404801462079504412) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906181) (lf 8633977051981774651456) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726957799) (lf 8781370831999322030092) (lf 135805726957799) (lf 135805726957799)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 864776894657298443) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 1008911876090232872) (lf 15906218149) (lf 15906218149)) (node (lf 117112149942421) (lf 8265123246295321624660) (lf 117112149942421) (lf 117112149942421)) (node (lf 110620845065368920025317422) (lf 8560036935707285307424) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879587985) (lf 1116992771199516683) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 8043645201829859950636) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1117015860944175200) (lf 16711885001) (lf 16711885001)) (node (lf 958525) (lf 7969903263730184568880) (lf 958525) (lf 958525))) (node (node (lf 972878685320429704) (lf 1117015861950873696) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 56629748359235) (lf 8265042165009354391606) (lf 56629748359235) (lf 56629748359235)) (node (lf 15101321377) (lf 7231871349203642138632) (lf 15101321377) (lf 15101321377)) (lf 3162407)) (node (node (lf 15235063971) (lf 8633977032190565351452) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 963875880890449984) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870068535266164902) (lf 1044936278015803404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151))) (node (node (node (lf 9740205152082650513412) (lf 100059182333963) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433767) (lf 981901273039798312) (lf 1433767) (lf 1433767)) (node (lf 119311441748167) (lf 1035944470044786772) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 8191327234213792120864) (lf 958563) (lf 958563))) (node (node (lf 10537312403) (lf 105560632983563) (lf 10537312403) (lf 10537312403)) (node (lf 106115221553312) (lf 7896161321232462676012) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241869909) (lf 1044926380867649574) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 1044953873154637912) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958036) (lf 864776894657396764) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 127008023044291) (lf 8412679167994082541622) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772475619) (lf 972878683709308936) (lf 15772475619) (lf 15772475619)) (lf 3309873)) (node (node (lf 1026915284114751620) (lf 9150548916650155622428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 66527500738633) (lf 8560036929110215540756) (lf 66527500738633) (lf 66527500738633)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 9150638988642703196188) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 9150548940839411433544) (lf 1843345) (lf 1843345)) (node (lf 1630363545496281186) (lf 828753600967917590) (lf 1630363545496281186) (lf 1630363545496281186))) (node (node (lf 647199) (lf 963864884028997643) (lf 647199) (lf 647199)) (node (lf 12416491669) (lf 1035951066443415592) (lf 12416491669) (lf 12416491669)) (node (lf 53332287348809) (lf 1035945569556414550) (lf 53332287348809) (lf 53332287348809)) (node (lf 974951) (lf 972878685722574886) (lf 974951) (lf 974951))) (node (node (lf 14429708439) (lf 1117009263874179083) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 8412724198492798189612) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 6124985639985762959368) (lf 6376087639) (lf 6376087639)) (lf 3162383)) (node (node (lf 1826975) (lf 774704905331245084) (lf 1826975) (lf 1826975)) (node (lf 12101532535098123517960) (lf 8634112154473037873206) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61029942616135) (lf 7231790286609372577804) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 954863182198259752) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1035937872975020104) (lf 14698569923) (lf 14698569923)) (node (lf 15906726061) (lf 7969885235038023893014) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 963870384875814966) (lf 2214731789) (lf 2214731789)) (node (lf 135252279746710) (lf 7822239236948668891180) (lf 135252279746710) (lf 135252279746710)) (node (lf 136903762043081) (lf 1053962167089184858) (lf 136903762043081) (lf 136903762043081)) (node (lf 1693419988130267224) (lf 891813893100847152) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14563942549) (lf 119855828041818) (lf 14563942549) (lf 14563942549)) (node (lf 14295834821) (lf 7822284278442500816950) (lf 14295834821) (lf 14295834821)) (node (lf 53332690051161) (lf 828750301493461000) (lf 53332690051161) (lf 53332690051161)) (lf 3375389)) (node (node (lf 123708011454621) (lf 8043645193033766928412) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012041) (lf 8043735284817523802176) (lf 15638012041) (lf 15638012041)) (node (lf 128108608413863) (lf 828753600296828940) (lf 128108608413863) (lf 128108608413863)) (lf 3359063))) (node (node (node (lf 73735) (lf 963856091224653852) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 105560632983592) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217428) (lf 981901274516242516) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 131407344877742) (lf 8560081971703559094304) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1543675923) (lf 1543675923)) (node (lf 532535) (lf 8633941012189639344172) (lf 532535) (lf 532535)) (node (lf 52232909905995) (lf 1053967664647323748) (lf 52232909905995) (lf 52232909905995)) (node (lf 1711431637323710524) (lf 8781695110963702595632) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14698127507) (lf 125351842578443) (lf 14698127507) (lf 14698127507)) (node (lf 56630687883331) (lf 900819988549009462) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248821465) (lf 8191102041038283653128) (lf 17248821465) (lf 17248821465)) (lf 3309863)) (node (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 1941707) (lf 8486484164185122619456) (lf 1941707) (lf 1941707)) (node (lf 66527500755045) (lf 8560181039900245147660) (lf 66527500755045) (lf 66527500755045)) (lf 3408225))) (node (node (node (lf 614411) (lf 116553870016523) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 1053958868151468072) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441649815) (lf 1117009263874408532) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 963880280480464968) (lf 14295474325) (lf 14295474325)) (node (lf 1153027619828400288) (lf 8486457131592242069548) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241820701) (lf 972874284387729456) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 1071984267011932264) (lf 3260675) (lf 3260675))) (node (node (lf 10805813389) (lf 981870486713860124) (lf 10805813389) (lf 10805813389)) (node (lf 8486466154191170060422) (lf 9150548930943806783542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787)) (lf 3309887)) (node (node (lf 88858040197222780681601030) (lf 8634058096983858167836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 1053947873438023744) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642281) (lf 891813891221798932) (lf 66528037642281) (lf 66528037642281)) (lf 3391851))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 8634085118581622439964) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 8265096218100487585864) (lf 13893198023) (lf 13893198023)) (node (lf 128108608659657) (lf 8191264177221939052564) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887652997285959254020) (lf 123151745089547) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62126769446957) (lf 1026938369496236072) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 9150566962934502342742) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023635) (lf 8560081973902582349860) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 1053952271081603083) (lf 117108525670533) (lf 117108525670533)) (node (lf 6644359235) (lf 8265105209906579554348) (lf 6644359235) (lf 6644359235)) (node (lf 1843421) (lf 5460866824533992112136) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 8560262135479863541828) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 85769423487004) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 981884781841825846) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076771388835266596) (lf 8191246156226359771144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929636) (lf 954857684640038952) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6107603027) (lf 9150566955237920948296) (lf 6107603027) (lf 6107603027)) (node (lf 16040943819) (lf 7305703369191469744150) (lf 16040943819) (lf 16040943819))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 12349374612) (lf 1053967664244621352) (lf 12349374612) (lf 12349374612)) (node (lf 66526426865737) (lf 8486511200076538052698) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 7969876236634862157862) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 1035945571099918422) (lf 10134659209) (lf 10134659209)) (node (lf 55530236715013) (lf 8486529189186280128556) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025195727) (lf 7969660047360073564168) (lf 123710025195727) (lf 123710025195727)) (lf 3326223)) (node (node (lf 10625612834976808796176) (lf 7896026204447548293148) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638012103) (lf 1116992771199991862) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 8559955859918876213260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 1053942375476805672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 8043744303011894837332) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929895) (lf 6125057710773940551712) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 1026920777309929483) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 8486322023603420708908) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 1026943867859796064) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185273) (lf 1071957878195994672) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942537) (lf 1026943867054456843) (lf 14563942537) (lf 14563942537)) (node (lf 15369674949) (lf 8486367065097252634678) (lf 15369674949) (lf 15369674949)) (node (lf 1585320401457348640) (lf 8560009900915381501960) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522845)) (node (node (lf 2617548835) (lf 864776897878818844) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 954868681635692608) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941351) (lf 8560036924712169029644) (lf 135805726941351) (lf 135805726941351)) (lf 3359067))) (node (node (node (lf 1237127) (lf 1035913683047514123) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1008916274136809512) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1008922872280514644) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913457) (lf 1044936279357980704) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1728659) (lf 1008911878707740736) (lf 1728659) (lf 1728659)) (node (lf 4362575921) (lf 8043681230626878980140) (lf 4362575921) (lf 4362575921)) (node (lf 1558297154224275530) (lf 1117019159479058534) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 909407) (lf 1071964475802632260) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 8412670160794827784246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 7305703361494888349704) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 11611185315) (lf 954848890426392604) (lf 11611185315) (lf 11611185315)) (node (lf 1941701) (lf 8486511185782886891584) (lf 1941701) (lf 1941701)) (node (lf 62129454243881) (lf 8191075026037589147668) (lf 62129454243881) (lf 62129454243881)) (lf 3375461)))) (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 8634103132980131954716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 9150539933640156676168) (lf 16040714439) (lf 16040714439)) (node (lf 136355080093924) (lf 8781695095570539806740) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11610988677) (lf 9060614184) (lf 11610988677) (lf 11610988677)) (node (lf 91882494649641645491159056) (lf 1008926169741606952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076770979996205891734) (lf 1008923971792142422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958565) (lf 828759099599880230) (lf 958565) (lf 958565))) (node (node (lf 10256632915856606773254) (lf 1008922873824018516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 9150548925446248644652) (lf 15235326147) (lf 15235326147)) (node (lf 1810589) (lf 7305541231908302716936) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 8191327257303536304202) (lf 3293449) (lf 3293449))) (node (node (lf 253975) (lf 7379472334386467536924) (lf 253975) (lf 253975)) (node (lf 57729259986953) (lf 8634085132875273601078) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474179749) (lf 8781695088973470040072) (lf 128108474179749) (lf 128108474179749)) (lf 3227973))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 15772016813) (lf 1026915279751708712) (lf 15772016813) (lf 15772016813)) (node (lf 14430150867) (lf 1008916275210747976) (lf 14430150867) (lf 14430150867)) (node (lf 7315742821) (lf 891813891356016662) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 1116987273641295879) (lf 1695879) (lf 1695879)) (node (lf 3691307031) (lf 126451354222632) (lf 3691307031) (lf 3691307031)) (node (lf 12691900407449987481672) (lf 8486529214475047567450) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577781943) (lf 8191246172719034187814) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458903) (lf 117655261069323) (lf 12416458903) (lf 12416458903)) (node (lf 11953940565910847266820) (lf 8634112148975479734316) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1008928926708973774) (lf 7231799291609604079624) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277077)) (node (node (lf 123705863954589) (lf 8486322014807327686684) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564270277) (lf 8265042170506912530496) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777123) (lf 6493974566855176880140) (lf 131407277777123) (lf 131407277777123)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 819740903148535836) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 954868679756480552) (lf 11879686309) (lf 11879686309)) (node (lf 102762974726246480931749908) (lf 8634040113371674230868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211023) (lf 828753601639006240) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715081) (lf 100064618741814) (lf 10805715081) (lf 10805715081)) (node (lf 1581241) (lf 7379562415175108132908) (lf 1581241) (lf 1581241)) (node (lf 136904298930377) (lf 9150621011627589025888) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315055288) (lf 8191246178216592326704) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972865490509791368) (lf 1053965465221333003) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321433) (lf 8781388844198808289288) (lf 15101321433) (lf 15101321433)) (lf 3277089)) (node (node (lf 6644097059) (lf 8043681221830785957916) (lf 6644097059) (lf 6644097059)) (node (lf 15772246211) (lf 8412679173491640680512) (lf 15772246211) (lf 15772246211)) (node (lf 9076870068535266394278) (lf 891813890684928012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548142603) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450159) (lf 109958679560232) (lf 1450159) (lf 1450159)) (node (lf 103367511432038939215151174) (lf 1026937270790029396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662138928) (lf 8560172043696106668064) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1243039678052057092) (lf 1035933474257109003) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 141300197695665) (lf 8633977040986658373676) (lf 141300197695665) (lf 141300197695665)) (node (lf 999920078253867210) (lf 101165808132128) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248821441) (lf 1071965575314260038) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129505521677) (lf 136347495825419) (lf 51129505521677) (lf 51129505521677)) (node (lf 127007083520195) (lf 9150539923744552026166) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772459235) (lf 8560081958509419560968) (lf 15772459235) (lf 15772459235)) (lf 3506477)) (node (node (lf 15369347237) (lf 8412679153700431380508) (lf 15369347237) (lf 15369347237)) (node (lf 1062970471896088716) (lf 8486529200181396406336) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 66528037642341) (lf 7305658332095684329492) (lf 66528037642341) (lf 66528037642341)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 1035913683719208988) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101190345) (lf 8486466154184659615816) (lf 15101190345) (lf 15101190345)) (node (lf 136355080077512) (lf 8560009908611962896406) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 385041) (lf 864785690750451723) (lf 385041) (lf 385041)) (node (lf 97318457409680) (lf 119854284357672) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348821) (lf 1026938370301657174) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 1053958868151468043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 8634058105779951190060) (lf 14161633475) (lf 14161633475)) (node (lf 6510338135) (lf 8559919828922833928200) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745161) (lf 8634103147273783115830) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062975421309026468) (lf 6124985642184786214924) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211591))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 1925295) (lf 1116987273641295912) (lf 1925295) (lf 1925295)) (node (lf 14698602707) (lf 1026930673720262728) (lf 14698602707) (lf 14698602707)) (node (lf 7315693613) (lf 7305793441184017317910) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837191354318982) (lf 864791188308672523) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 135802102669463) (lf 136347495825448) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 8634112174264247173210) (lf 14564384981) (lf 14564384981)) (node (lf 13872496543863466164312) (lf 8560289140584953397286) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139159) (lf 1026940568519524363) (lf 14564139159) (lf 14564139159)) (node (lf 14295802051) (lf 9150638997438796218412) (lf 14295802051) (lf 14295802051)) (node (lf 1008928926440472734) (lf 6051252706886319079432) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277079)) (node (node (lf 12953329821) (lf 7379562406379015110684) (lf 12953329821) (lf 12953329821)) (node (lf 128106595131529) (lf 900825486107148352) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407277777095) (lf 6125057699778824273932) (lf 131407277777095) (lf 131407277777095)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1026926274868150312) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 8412697198885266473044) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994831) (lf 828759099197227040) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1319057) (lf 900825487650652224) (lf 1319057) (lf 1319057)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 9150593986187843240136) (lf 8634112179761805312100) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 893021) (lf 8191327243009885143088) (lf 893021) (lf 893021))) (node (node (lf 972878685320413320) (lf 1117015860944044043) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 47834058006599) (lf 8412616117599299239990) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345490593) (lf 7305658325498614562824) (lf 141302345490593) (lf 141302345490593)) (lf 3211559)) (node (node (lf 1368227) (lf 900805694897848348) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 9150548936441364922432) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870067985174806694) (lf 7305793435686459179020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 9740205152083120300038) (lf 105557411561483) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1958063) (lf 1008922871206674472) (lf 1958063) (lf 1958063)) (node (lf 122610110881991) (lf 9150621005030519259220) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 8560262115688654241824) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 1116998269764829248) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750441873584) (lf 8043735273822407524396) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241869853) (lf 1071947978631921702) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 1071975470918910040) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020239958028) (lf 900805692213231644) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 127008023109831) (lf 8486466144289054965814) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 8634112159970596012096) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738601) (lf 7305703368091958116372) (lf 66527500738601) (lf 66527500738601)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1116978477548830748) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101141137) (lf 8265123239698251857992) (lf 15101141137) (lf 15101141137)) (node (lf 1630363545496281162) (lf 7305658333195195957270) (lf 1630363545496281162) (lf 1630363545496281162))) (node (node (lf 647215) (lf 981879285827190828) (lf 647215) (lf 647215)) (node (lf 1507492) (lf 1053965465221333032) (lf 1507492) (lf 1507492)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (node (lf 974935) (lf 999900283486847014) (lf 974935) (lf 974935))) (node (node (lf 14429905047) (lf 981902375571374166) (lf 14429905047) (lf 14429905047)) (node (lf 46734143692867) (lf 8486511174787770613804) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376087631) (lf 6493920521460625080328) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 1035927977370370102) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 981884780365135912) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 1941733) (lf 8191246163922941165590) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 981884783385329718) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685179542) (lf 7896026213243641315372) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384969) (lf 9150639022727563657306) (lf 14564384969) (lf 14564384969)) (node (lf 141303956300009) (lf 909828291610361904) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416360585) (lf 119854284357643) (lf 12416360585) (lf 12416360585)) (node (lf 15369576645) (lf 7896071254737473241142) (lf 15369576645) (lf 15369576645)) (node (lf 53332690018337) (lf 7231844327605877866504) (lf 53332690018337) (lf 53332690018337)) (lf 3391773)) (node (node (lf 12953329809) (lf 8265006121918684200988) (lf 12953329809) (lf 12953329809)) (node (lf 8560262138234951729288) (lf 8265096213702441074752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407143526599) (lf 7231871351402665394188) (lf 131407143526599) (lf 131407143526599)) (lf 3424599))) (node (node (node (lf 188423) (lf 963856087935844363) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1116998268757737512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972894631594852500) (lf 9150566961834990714964) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1076488969238724782) (lf 882806692772347936) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 963875882433953856) (lf 10134659219) (lf 10134659219)) (node (lf 450607) (lf 864785693971841068) (lf 450607) (lf 450607)) (node (lf 12765570287955625001034) (lf 9150639028225121796196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105581) (lf 891820490707484740) (lf 2105581) (lf 2105581))) (node (node (lf 1794205) (lf 1117018059967332363) (lf 1794205) (lf 1794205)) (node (lf 56630687948871) (lf 9150485880549023481910) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101272225) (lf 8560036922513145774088) (lf 15101272225) (lf 15101272225)) (lf 3326247)) (node (node (lf 55528088969251) (lf 8265096193911231774748) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663117) (lf 8634058116775067467840) (lf 1663117) (lf 1663117)) (node (lf 57731273498697) (lf 7969903243938975268876) (lf 57731273498697) (lf 57731273498697)) (lf 3440993))) (node (node (node (lf 1155085) (lf 117656804573224) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 116555749425192) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 8412697199984778100822) (lf 122609976631495) (lf 122609976631495)) (node (lf 811059) (lf 828759099465662500) (lf 811059) (lf 811059))) (node (node (lf 1220741) (lf 981894678989979720) (lf 1220741) (lf 1220741)) (node (lf 1597507) (lf 8634031084182186917932) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 1044931878425788464) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391))) (node (node (lf 10537312397) (lf 1008892084880736284) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489772093574) (lf 8265123229802647207990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 7969876220142187741192) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 981870488190664732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695947) (lf 9150639008433912496192) (lf 1695947) (lf 1695947)) (node (lf 62129453998121) (lf 1044936278552674324) (lf 62129453998121) (lf 62129453998121)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 1008892085954936860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 8412670170690432434248) (lf 14966972619) (lf 14966972619)) (node (lf 136904835915977) (lf 8191327227616722354196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10537279629) (lf 125351036780555) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446953) (lf 1035945568885194792) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 8412724221582542372950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 1044936279626416164) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 1117002667811340360) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 8412679162496524402732) (lf 13356277955) (lf 13356277955)) (node (lf 15101304989) (lf 5903588682303826657288) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 8560289157077627813956) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1116978477548240924) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 9150566945342316298294) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304034852) (lf 8560181037701221892104) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 10920940888539839889416) (lf 963864884028997672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5704933395) (lf 8412724213885960978504) (lf 5704933395) (lf 5704933395)) (node (lf 1071986469458690250) (lf 7969786155846221561878) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695889) (lf 1035922479140667403) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 125351842578472) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 8634085152666482901082) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 8191237165519779430438) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376981) (lf 1035945568885194763) (lf 12416376981) (lf 12416376981)) (node (lf 55531042021381) (lf 8634103141776224976940) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025162911) (lf 8191020976244990836744) (lf 123710025162911) (lf 123710025162911)) (lf 3178773)) (node (node (lf 10625756950164884652048) (lf 8043600157037493141532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512009) (lf 7822320312737077985344) (lf 13490512009) (lf 13490512009)) (node (lf 108203214782563847118798886) (lf 8781316788803793485836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 85770966892555) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865974057410572) (lf 100063074762792) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211051) (lf 6493992592248802672672) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805715085) (lf 1035927978913873974) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 8633895976193365557292) (lf 12953526455) (lf 12953526455)) (node (lf 136903762026697) (lf 9150612004428334268512) (lf 136903762026697) (lf 136903762026697)) (node (lf 136904835801273) (lf 7305793455477668479024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139169) (lf 1035951068658057312) (lf 14564139169) (lf 14564139169)) (node (lf 14295801989) (lf 8633941017687197483062) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401457315872) (lf 6493992579054663139336) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178785)) (node (node (lf 3422855203) (lf 9150449837458353291292) (lf 3422855203) (lf 3422855203)) (node (lf 14698537163) (lf 9150539929242110165056) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191)) (lf 3391835))) (node (node (node (lf 1368199) (lf 1053928081825431563) (lf 1368199) (lf 1368199)) (node (lf 385063) (lf 1026930672914726952) (lf 385063) (lf 385063)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792662171752) (lf 1071957877122252832) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1220629) (lf 1220629)) (node (lf 4362477601) (lf 8265042159511796252716) (lf 4362477601) (lf 4362477601)) (node (lf 14967070931) (lf 1117021358502314090) (lf 14967070931) (lf 14967070931)) (node (lf 210014640652382) (lf 972886383511928902) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888187405) (lf 128650377510923) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 8486457137089800208438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 7453277314084833198088) (lf 7181475939) (lf 7181475939)) (lf 3391789)) (node (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613965) (lf 8634085138372831739968) (lf 1613965) (lf 1613965)) (node (lf 66527500755017) (lf 8191093040436098662420) (lf 66527500755017) (lf 66527500755017)) (lf 3391845)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 1026906484464451612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 8043744296414825070664) (lf 16040845519) (lf 16040845519)) (node (lf 128108541542600) (lf 828750302432985110) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11611119757) (lf 7516520459) (lf 11611119757) (lf 11611119757)) (node (lf 106114751783085) (lf 1026940568519524392) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061472918) (lf 9150593984532266614870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958549) (lf 7969786164642314584102) (lf 958549) (lf 958549))) (node (node (lf 10256777031044682629126) (lf 1026937269984591883) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 8265123224305089069100) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 7453115184498247565320) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560262138778398425162) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 7822194192156302082076) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745221) (lf 1008906379606097974) (lf 57730333745221) (lf 57730333745221)) (node (lf 1062977070778040516) (lf 5534689831825006821388) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260741))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 1417379) (lf 1035922479140667432) (lf 1417379) (lf 1417379)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 7315742765) (lf 972878684648833046) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 1116987274648551468) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1117019159478976552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 8634103167064992415834) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 8560181054193896308774) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942551) (lf 1117010364392734806) (lf 14563942551) (lf 14563942551)) (node (lf 13490495683) (lf 1035922479812231212) (lf 13490495683) (lf 13490495683)) (node (lf 8265145767599913156766) (lf 7305586267904576503816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162391)) (node (node (lf 12953329823) (lf 8633895967397272535068) (lf 12953329823) (lf 12953329823)) (node (lf 15638012101) (lf 8412616123096857378880) (lf 15638012101) (lf 15638012101)) (node (lf 128108608643271) (lf 7305631306099873546252) (lf 128108608643271) (lf 128108608643271)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 819740897712504843) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 963875879145439272) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400518164) (lf 963886876006727764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449960551) (lf 7231871362397781671968) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456905) (lf 100063074762763) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 7822284272944942678060) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 1053965465624068192) (lf 15101272265) (lf 15101272265)) (node (lf 1121531562716496056) (lf 8560181059691454447664) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 972878685320429716) (lf 123154362925152) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 6494001586253917896712) (lf 123710025179297) (lf 123710025179297)) (lf 3195173)) (node (node (lf 11208532131) (lf 8265042150715703230492) (lf 11208532131) (lf 11208532131)) (node (lf 15772377291) (lf 8486466149786613104704) (lf 15772377291) (lf 15772377291)) (node (lf 8781695141208057757862) (lf 909828289194442764) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539291))) (node (node (node (lf 9740205138888510980100) (lf 94560953106443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 1117002666804314152) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 9150611997831264501844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792527921200) (lf 7969885240535582031904) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1220755) (lf 1053947873035026443) (lf 1220755) (lf 1220755)) (node (lf 141300197695649) (lf 900814490990870572) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810525) (lf 792723702222815268) (lf 1810525) (lf 1810525)) (node (lf 141303889002688) (lf 1044946176573243466) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 33537050976269) (lf 774704900767809564) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 8043744286519220420662) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 882806691161735176) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 125905692565637) (lf 8486466129995403804700) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 8634103152771341254720) (lf 1695823) (lf 1695823)) (node (lf 62129454227529) (lf 7969741118750436147220) (lf 62129454227529) (lf 62129454227529)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843401) (lf 8634040106774604464200) (lf 1843401) (lf 1843401)) (node (lf 1925227) (lf 7305649325995941199894) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 954857684640038923) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 1117012562409111592) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106603593) (lf 9150611998930776129622) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147479) (lf 891813892429758502) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 116555749425163) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 981879284283686956) (lf 15235375299) (lf 15235375299)) (node (lf 6510338127) (lf 5534689829625983565832) (lf 6510338127) (lf 6510338127)) (lf 3260685)) (node (node (lf 14966595743) (lf 8486276978811053899804) (lf 14966595743) (lf 14966595743)) (node (lf 12101532535098123534404) (lf 1026920778115612726) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1062977070777794724) (lf 6493920523659648335884) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3227975))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 1925283) (lf 864791188308672552) (lf 1925283) (lf 1925283)) (node (lf 14430134467) (lf 9150611991234194735176) (lf 14430134467) (lf 14430134467)) (node (lf 15906726117) (lf 7969876227838769135638) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187857) (lf 900819990092513334) (lf 1187857) (lf 1187857)) (node (lf 101167352037526) (lf 7084369473998944649260) (lf 101167352037526) (lf 101167352037526)) (node (lf 136904298930391) (lf 1035947768579670106) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693419988264583272) (lf 8781695105466144456742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805747849) (lf 1035947767908483083) (lf 10805747849) (lf 10805747849)) (node (lf 15369543875) (lf 1116987273641852972) (lf 15369543875) (lf 15369543875)) (node (lf 1004422578034032798) (lf 6125039683181291503624) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293463)) (node (node (lf 15100813469) (lf 7822284264148849655836) (lf 15100813469) (lf 15100813469)) (node (lf 15638143177) (lf 9150485886046581620800) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 6493992581253686394892) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 1035933474257109032) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 8486484175180238897236) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994799) (lf 7231916398394055458848) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1450129) (lf 900825483422728203) (lf 1450129) (lf 1450129)) (node (lf 4362575901) (lf 8412580083304722071596) (lf 4362575901) (lf 4362575901)) (node (lf 1794139) (lf 1035953266137808996) (lf 1794139) (lf 1794139)) (node (lf 892989) (lf 8560262124484747264048) (lf 892989) (lf 892989))) (node (node (lf 1302685) (lf 1035953265466703883) (lf 1302685) (lf 1302685)) (node (lf 56630151028807) (lf 8486403093894271664182) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101305049) (lf 7453232278088559411208) (lf 15101305049) (lf 15101305049)) (lf 3227943)) (node (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 1663173) (lf 8265123235300205346880) (lf 1663173) (lf 1663173)) (node (lf 1908841) (lf 7969876222341210996748) (lf 1908841) (lf 1908841)) (lf 3342687))) (node (node (node (lf 900799099506311300) (lf 109960223064104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1026937269984591912) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 1053958868554301524) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 1116998268757737483) (lf 14295408787) (lf 14295408787)) (node (lf 140750441873568) (lf 8265096202707324796972) (lf 140750441873568) (lf 140750441873568)) (node (lf 6510321749) (lf 101166881873968) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 1044957171689521246) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020038557708) (lf 954848888546983964) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7896134315035445444742) (lf 8634040096878999814198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007331) (lf 1044936277747367944) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 56628540153895) (lf 8412697168098940895260) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 1035933474928508992) (lf 6375989319) (lf 6375989319)) (node (lf 57731139051561) (lf 7969786154746709934100) (lf 57731139051561) (lf 57731139051561)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 819749693805658152) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159128375440) (lf 8412697192288196706376) (lf 123159128375440) (lf 123159128375440)) (node (lf 1630362445917470794) (lf 7969741119849947774998) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1507476) (lf 123152819290152) (lf 1507476) (lf 1507476)) (node (lf 66526426882121) (lf 9150639020528540401750) (lf 66526426882121) (lf 66526426882121)) (node (lf 974903) (lf 1044936279760633894) (lf 974903) (lf 974903))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530236715075) (lf 8634085127377715462188) (lf 55530236715075) (lf 55530236715075)) (node (lf 6376087583) (lf 828743704423596040) (lf 6376087583) (lf 6376087583)) (lf 3244303)) (node (node (lf 1318945) (lf 7084369465202851627036) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 9150620988537844842550) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903)) (lf 3408201))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1008906378532012072) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1053952271484534856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906676909) (lf 8191327228716233981974) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 981884780365135883) (lf 2214731785) (lf 2214731785)) (node (lf 135252212498582) (lf 8043600165833586163756) (lf 135252212498582) (lf 135252212498582)) (node (lf 16711885015) (lf 1117012562409291866) (lf 16711885015) (lf 16711885015)) (node (lf 141303956299993) (lf 972878686393663536) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563844233) (lf 1117012563415990362) (lf 14563844233) (lf 14563844233)) (node (lf 125908377215173) (lf 8043645207327418089526) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332555800609) (lf 7305631303900850290696) (lf 53332555800609) (lf 53332555800609)) (lf 3440925)) (node (node (lf 15101075617) (lf 8412580074508629049372) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 7305658327697637818380) (lf 131407143526567) (lf 131407143526567)) (lf 3178841))) (node (node (node (lf 319495) (lf 981870486713761803) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 8412724220483030745172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 131407344681134) (lf 891813892027105312) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1220755) (lf 963875879145439243) (lf 1220755) (lf 1220755)) (node (lf 450591) (lf 9150449846254446313516) (lf 450591) (lf 450591)) (node (lf 1558297154291458130) (lf 1117018059967430756) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 2105565) (lf 972885284000301124) (lf 2105565) (lf 2105565))) (node (node (lf 1794207) (lf 1053968763756265483) (lf 1794207) (lf 1794207)) (node (lf 98530627489893313900199942) (lf 7896161326730020814902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248821409) (lf 8781397851398063046664) (lf 17248821409) (lf 17248821409)) (lf 3408169)) (node (node (lf 55528357437477) (lf 8412670146501176623132) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713357) (lf 981890279399964736) (lf 13624713357) (lf 13624713357)) (node (lf 57731273498665) (lf 8191327223218675843084) (lf 57731273498665) (lf 57731273498665)) (lf 3490145))) (node (node (node (lf 80999653353768227677749252) (lf 117653515862027) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 1117009263874179112) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 8486484176279750525014) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 7231916400593078714404) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 1008916276754251848) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 954857686519414828) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 1071953476190060592) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1026906483658653724) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 8412697182392592056374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 8191237149027105013768) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695943) (lf 1116998268758130752) (lf 1695943) (lf 1695943)) (node (lf 66527500509225) (lf 7969876226739257507860) (lf 66527500509225) (lf 66527500509225)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 9150593952646429409308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 8634031099575349706824) (lf 16040714443) (lf 16040714443)) (node (lf 136904835899593) (lf 8560262109091584475156) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11611021453) (lf 126450682626059) (lf 11611021453) (lf 11611021453)) (node (lf 62125695639569) (lf 117655261069352) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191327264458147414166) (lf 8486511197877514797142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16510632146) (lf 8191327236412815376420) (lf 16510632146) (lf 16510632146))) (node (node (lf 14295408773) (lf 1117002666804314123) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 8486466138791496826924) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 6124949611188743929864) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 8560262136579375169606) (lf 3227913) (lf 3227913))) (node (node (lf 270367) (lf 6715389547731715719196) (lf 270367) (lf 270367)) (node (lf 57730333745223) (lf 8412724203990356328502) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474425509) (lf 8191327221019652587528) (lf 128108474425509) (lf 128108474425509)) (lf 3178821))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331913224) (lf 981879282806915112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107619411) (lf 8486511190180933402696) (lf 6107619411) (lf 6107619411)) (node (lf 1941613) (lf 8781442895090918227990) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 1053936877918584843) (lf 1302663) (lf 1302663)) (node (lf 3691405351) (lf 1117018059967332392) (lf 3691405351) (lf 3691405351)) (node (lf 12691792317210438565960) (lf 1008926170815397978) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130743) (lf 8560172046994641551398) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860629) (lf 1053959967663112203) (lf 14563860629) (lf 14563860629)) (node (lf 11953868501719538221060) (lf 1026915280557473836) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 122610245099727) (lf 8559955857719852957704) (lf 122610245099727) (lf 122610245099727)) (lf 3195157)) (node (node (lf 10625756967207516225552) (lf 8264961085922410414108) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128107668906183) (lf 7896107289032050409536) (lf 128107668906183) (lf 128107668906183)) (node (lf 108203214755541699262988326) (lf 7969669056758351577100) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 85764591550475) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 1116992771199516712) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102762974726248130400632852) (lf 8412679184486756958292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211047) (lf 7305649331493499338784) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 1035927976698888203) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 819749697698054188) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 8634112177562782056544) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315186392) (lf 7969876242132420296752) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14564139145) (lf 1035951066443415563) (lf 14564139145) (lf 14564139145)) (node (lf 15369543813) (lf 864791191529979958) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401323098144) (lf 828752500516749320) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211553)) (node (node (lf 6644080675) (lf 7822320292945868685340) (lf 6644080675) (lf 6644080675)) (node (lf 15772278987) (lf 8043744292016778559552) (lf 15772278987) (lf 15772278987)) (node (lf 135805189808295) (lf 7231916387398939181068) (lf 135805189808295) (lf 135805189808295)) (lf 3440987))) (node (node (node (lf 1630343) (lf 85769423388683) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 1035937872303685672) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 8486529211176512684116) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 7305793446681575456800) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1243008891726479364) (lf 1026926274868150283) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1441187618913386528) (lf 8412616112101741101100) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967070923) (lf 666609718516678668) (lf 14967070923) (lf 14967070923)) (node (lf 17249018081) (lf 999907981276201030) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537319477269) (lf 1117021358502264843) (lf 33537319477269) (lf 33537319477269)) (node (lf 113812943986883) (lf 8634031089679745056822) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181492323) (lf 7969786148149640167432) (lf 7181492323) (lf 7181492323)) (lf 3440941)) (node (node (lf 15369281699) (lf 8043744272225569259548) (lf 15369281699) (lf 15369281699)) (node (lf 1810573) (lf 1008911877164236864) (lf 1810573) (lf 1810573)) (node (lf 66527500754985) (lf 6494001592850987663380) (lf 66527500754985) (lf 66527500754985)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 9150611967044938924060) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695945) (lf 8265105225299742343240) (lf 1695945) (lf 1695945)) (node (lf 1117020816129425608) (lf 7305631311597431685142) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774704907479523460) (lf 136348502523944) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 864788446912544912) (lf 1035947767908483112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798001593970114710) (lf 8486529212276024311894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8560081975002093977638) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 1035944471588290644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 7969624018563054534664) (lf 53332690034775) (lf 53332690034775)) (lf 3178765)) (node (node (lf 778271) (lf 8043555121041219354652) (lf 778271) (lf 778271)) (node (lf 48933166948361) (lf 9150593966940080570422) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062977070778040484) (lf 5903624713299868942348) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342661))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 15772000419) (lf 1053936877918584872) (lf 15772000419) (lf 15772000419)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 7584194661) (lf 999900282413105174) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 128650377510952) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 1026940569324912730) (lf 119311441764553) (lf 119311441764553)) (node (lf 1117028512710705334) (lf 8191327237512327004198) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12416376969) (lf 1117010363385823243) (lf 12416376969) (lf 12416376969)) (node (lf 117111478853827) (lf 9150620983040286703660) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708973726) (lf 7969669054559328321544) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211543)) (node (node (lf 15100813471) (lf 819740901605031964) (lf 15100813471) (lf 15100813471)) (node (lf 13490495625) (lf 8486403099391829803072) (lf 13490495625) (lf 13490495625)) (node (lf 128108608643239) (lf 7969714092754625363980) (lf 128108608643239) (lf 128108608643239)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 864776899422322716) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 981890277923356712) (lf 11611185293) (lf 11611185293)) (node (lf 119311307530437) (lf 9150548947436481200212) (lf 119311307530437) (lf 119311307530437)) (node (lf 61030076833839) (lf 7305658338692754096160) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187977) (lf 1116992772206690358) (lf 1187977) (lf 1187977)) (node (lf 2039993) (lf 7896071249239915102252) (lf 2039993) (lf 2039993)) (node (lf 16711950553) (lf 9150639026026098540640) (lf 16711950553) (lf 16711950553)) (node (lf 1153058409375531192) (lf 8781541988576371720240) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 972878684649324680) (lf 123152819290123) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 47833655337027) (lf 8043681236124437119030) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248821471) (lf 828753600028393480) (lf 17248821471) (lf 17248821471)) (lf 3227941)) (node (node (lf 1351843) (lf 8412616103305648078876) (lf 1351843) (lf 1351843)) (node (lf 129206509461699) (lf 8634040102376557953088) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076843046387410583718) (lf 999900281742016524) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 100064618266664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 963886874261880872) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 8634112170965712289876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974965) (lf 8560181050895361425440) (lf 974965) (lf 974965))) (node (node (lf 14295408787) (lf 105562176880704) (lf 14295408787) (lf 14295408787)) (node (lf 141300197630113) (lf 9150485875051465343020) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321755) (lf 792724801734443046) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875768844) (lf 819740897712603164) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393151171) (lf 8265105215404137693238) (lf 118211393151171) (lf 118211393151171)) (node (lf 15369789603) (lf 891813890416492552) (lf 15369789603) (lf 15369789603)) (lf 3244337)) (node (node (lf 15369281669) (lf 8634040082585348653084) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 1026926275673751616) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227497) (lf 8191102047635353419796) (lf 62129454227497) (lf 62129454227497)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 1053928082228723740) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646737) (lf 963880278936961096) (lf 1646737) (lf 1646737)) (node (lf 13355938164705535475786) (lf 7969732112650693017622) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385055) (lf 963864887317676076) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 1026943867054456872) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 8634112172065223917654) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 1117009264881107028) (lf 12282224791) (lf 12282224791)) (node (lf 8338874188302428700867) (lf 9150566939844758159404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338079) (lf 5903624711100845686792) (lf 6510338079) (lf 6510338079)) (lf 3326221)) (node (node (lf 1302679) (lf 8633850931400998748188) (lf 1302679) (lf 1302679)) (node (lf 12101532535098123534344) (lf 9150611981338590085174) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 128654538801314) (lf 900819985864507432) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430134419) (lf 8634112164368642523208) (lf 14430134419) (lf 14430134419)) (node (lf 1941739) (lf 7453376400973216923670) (lf 1941739) (lf 1941739))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 135252279746726) (lf 7379517379178834346028) (lf 135252279746726) (lf 135252279746726)) (node (lf 15101272279) (lf 9150621008329054142554) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583256) (lf 882806693846089776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458901) (lf 1053962166686400523) (lf 12416458901) (lf 12416458901)) (node (lf 125908377182403) (lf 7379562420672666271798) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 6493974564656153624584) (lf 1843297) (lf 1843297)) (lf 3326231)) (node (node (lf 123705863938193) (lf 7896071240443822080028) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270217) (lf 7896161332227578953792) (lf 14564270217) (lf 14564270217)) (node (lf 135805324288199) (lf 6494001588452941152268) (lf 135805324288199) (lf 135805324288199)) (lf 3539285))) (node (node (node (lf 1105927) (lf 954848888546885643) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 1053947873035026472) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217476) (lf 8634058127770183745620) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 131407344877774) (lf 7305703374689027883040) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1204243) (lf 954868683179196480) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 8486367059599694495788) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189259) (lf 9150621013826612281444) (lf 52233044189259) (lf 52233044189259)) (node (lf 761917) (lf 8560289146082511536176) (lf 761917) (lf 761917))) (node (node (lf 1286291) (lf 1053967664244621323) (lf 1286291) (lf 1286291)) (node (lf 56630687899719) (lf 8633977046484216512566) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101304993) (lf 7969741112153366380552) (lf 15101304993) (lf 15101304993)) (lf 3260711)) (node (node (lf 1859747) (lf 7896161312436369653788) (lf 1859747) (lf 1859747)) (node (lf 1810635) (lf 8412697187890150195264) (lf 1810635) (lf 1810635)) (node (lf 62129454243941) (lf 7969885229540465754124) (lf 62129454243941) (lf 62129454243941)) (lf 3375457))) (node (node (node (lf 106507) (lf 116557292929064) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1035944469373550632) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 9150639019429028773972) (lf 135804250415303) (lf 135804250415303)) (node (lf 974931) (lf 7969741127546529169444) (lf 974931) (lf 974931))) (node (node (lf 1286293) (lf 954873081225707592) (lf 1286293) (lf 1286293)) (node (lf 140750441808032) (lf 8412670155297269645356) (lf 140750441808032) (lf 140750441808032)) (node (lf 6510321693) (lf 891809491094913072) (lf 6510321693) (lf 6510321693)) (node (lf 3252619) (lf 1071978769453793374) (lf 3252619) (lf 3252619))) (node (node (lf 10805813397) (lf 963856087935942684) (lf 10805813397) (lf 10805813397)) (node (lf 8486430125394151096454) (lf 963870383332311094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 1071957875511640072) (lf 15772442819) (lf 15772442819)) (lf 3277119)) (node (node (lf 30239724199971) (lf 8486484144393913319452) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731143) (lf 9150620994035402981440) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642313) (lf 8560081965106489327636) (lf 66528037642313) (lf 66528037642313)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 864785690750451752) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 8634058121173113978952) (lf 1728595) (lf 1728595)) (node (lf 1630363545429098570) (lf 8560036930209727168534) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187975) (lf 1008900883591462956) (lf 1187975) (lf 1187975)) (node (lf 12349374612) (lf 1117015860944044072) (lf 12349374612) (lf 12349374612)) (node (lf 53332287332425) (lf 1117010363386036310) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 1071957877524906022) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 1026938371845161046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042021443) (lf 1008900882047959084) (lf 55531042021443) (lf 55531042021443)) (node (lf 105784551419033653416149022) (lf 7231790284410349322248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260687)) (node (node (lf 53330676293663) (lf 7379517370382741323804) (lf 53330676293663) (lf 53330676293663)) (node (lf 128106595147973) (lf 1053942375879884854) (lf 128106595147973) (lf 128106595147973)) (node (lf 56631493189671) (lf 7969660049559096819724) (lf 56631493189671) (lf 56631493189671)) (lf 3457353))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 11068316686594672459788) (lf 1026920777309929512) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1744981) (lf 9150639012831959007304) (lf 1744981) (lf 1744981)) (node (lf 1941677) (lf 8560262110191096102934) (lf 1941677) (lf 1941677))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 8486529217773582450784) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775456473) (lf 999900284157935664) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139157) (lf 1117012562409111563) (lf 14564139157) (lf 14564139157)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 7453205256490795139080) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693)) (node (node (lf 8265006124671624773776) (lf 8486367050803601473564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12175256455500754599946) (lf 8486457142587358347328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631)) (lf 3277145))) (node (node (node (lf 581639) (lf 1008892084880637963) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 963880277192015912) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573102740) (lf 8486511196778003169364) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 131407076245678) (lf 972878685319921696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161191059) (lf 981890280943468608) (lf 14161191059) (lf 14161191059)) (node (lf 1432179869500162078) (lf 7822320301741961707564) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 1558297154291458122) (lf 1053968764158951526) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 1941725) (lf 999906881764573252) (lf 1941725) (lf 1941725))) (node (node (lf 1794195) (lf 126451354222603) (lf 1794195) (lf 1794195)) (node (lf 98531217785703672605851654) (lf 8043735279319965663286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191840) (lf 828759097586614280) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424553)) (node (node (lf 10773096719422698307588) (lf 8486457122796149047324) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906463885) (lf 9150566950839874437184) (lf 15906463885) (lf 15906463885)) (node (lf 66528037642343) (lf 7305586274501646270484) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 9887580933094851559428) (lf 119852807553035) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416605737) (lf 981902372551442472) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068487) (lf 8634058128869695373398) (lf 135804653068487) (lf 135804653068487)) (node (lf 13651122103079349665842) (lf 7969786163542802956324) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1745045) (lf 1035937874518523976) (lf 1745045) (lf 1745045)) (node (lf 5033730115) (lf 9150539918246993887276) (lf 5033730115) (lf 5033730115)) (node (lf 1810651) (lf 130854232694894) (lf 1810651) (lf 1810651)) (node (lf 3482023) (lf 7969903274725300846660) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 1035913683047612444) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 8486484158687564480566) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 8560172030501967134728) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440961)) (node (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 7896161336625625464904) (lf 1827023) (lf 1827023)) (node (lf 108807456308923179341512744) (lf 8191237155624174780436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p37518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa84ac57700611da64078768a03302fc80c509387d23d7a848c6eb1e79423e13080c105ca0a22846c6eb1e7d422e0b180e686fb019c1be5089a00a1dd23bcc7d30ef1421e36e82f2a10b048c14e47ab8ef61eaa841c19920a1420606e8030a0ff064c059507d839a07c283dc275081a197283cc36d09151c7e030804900e9027638f809ca0ef035483ac3fd0165414606a873187fe02ca37ec6fd01011cae401872a8e3b016404e80590e3a205c3989051021541ce17281a2a0e3062c3ac506f85561bea836c7910e0541ae40887850f060b9a832c065074616e41bd471b813a419438d425384a6069a7ffcfff013941a63c987a590521e92833c26b01651c6602c809d0e32209c381806f000e3fa2832c8290f4a0efa801c09d200604323cac09d0e321c7441388170e061e54036800906b9418e032826d01651fe63fc882f20c320f4372475985561d6282fc0a50529417601a8080a09f02fc1f7904ea0b3416404e505b84e6197282cc71d0e0e01ba82bc55b08391c8e391809ca0ab01640865053814202b41495051854a0812827c22107161bde02c86f6a09b1c6404e4fe99fd207ea825c10508b9205641788150cfd412602c8211007201aa3b7c7070edd411e05e821504be1d62822c05900760e440364ff585ca0a2a3acc059201a1f4c3ac81f9002a001c7fa500d80b21c2c39a900c9fff3ffc0fe477790061dda3c5c8170f151e6e3bd879a8dfb1bf404e50438e36027281bd03705cd410680e81a2a07f1c1c389503d89de109c28784dc9fc701947f1503ba05640e61118761104140ae344902aa0030b4c13f82e684a740143a440c7818e094c8005037903a1dfa81ac1d9054140ce35a90318db2206c417882c8ec3203c3b042f785e604dc17b502f85960a72380c7010f693f8e1368fe2a05b3e842a0502b8d221ad2814c2cb0535409e41e87c5905e1f1240ec81f10391c86390809ca04b039414e47af905e1eba811c0f7053940862ec8f46a03f10040594755902e1d5280ec7490e0f205c383501980ba085480c501b80b602748018112a03300dc035471190521c4280bcf330fc54006027808e9fff40043aa475183720be237ec719104e1c3a378c7510eb21bc437e87030f323ffa80ac71d01391bde04e87190e3a1bc437b87030f2a3ffe7ff806ea027205c3ca50118eb21f4c3cc500f860211a41b2500d80d60014085500b80923dd2804c3fb0165401e801809c8df71bec04e5005902e1cc2801c7312003205c38e46fb8df61c7a3b8c6fd0ee13ffe004835e8e5b209c3964fe580d61cce04e8fe50e051bee37d873302153fce7f987509ffb209c3a84791904e1e427fdc74503493fe6050828e9fef1ccc40187569feb042c035872d1fe7209c3814ff18e8e1c9e41487269fdf1bf43ac4fed907a3fae41787f89fd31d6404e86fd0e413f9e38986f70e52039a7f2c8270e313f8e0e68204901b199c37fc6ff10193d660258f589fc30cf422b4fa5894a17dc7d24fdf86723f76283845683ab07543434fdb8c0a1b1a380c70110453f6608d82ba9faf1a7c1ab846a9fab1a9c16186ca9fa71a9c37482c70d953f467c280309f9f150434684210fb61ec42234fcd850a2c9a7e5c1cf009e07c27e4c0f71f891dce41d87729f8f03947e2c2cf05393f0e21584b30a123f0607c84589f7f0b2c7dec0ff05391ade34486b69f7713fc3704fb98d4a12f47dbc6e91f6b0b3436547b1903e1ec27d9c05103e13ec63d687c390761f0a7d7c7c3107620627d6c46b0f5a1ee641d87b89f57075c13982369f5309c411b4fa78dca20e633288391076201a7d2c6b31f4714fc7d0c81d103e1f6a7cfc58d0dbe115a7cec68d092a10842224f9b88060c341e94f998dce1b3a7cbc0a1014a14c27cac06706ee1aa41ba4f938f2e3e4640187329f1f0ddc2d6c5ad0b6e1a1a7c6c0ab00613e2e3178f898d1616147c3c6d90fce207c4184f8583a21a1a243c6a9090e019c20183769f07019c20183749f03037c21e4f7f8d021a142444f7d832a14b27bdc6e90d9d3de635186cc9eef027c05381be9eeb01841dc80749ee7132c3674f718c7e1b827b7c5511edb0ffc20e4f6b815a06fa7b4c6130c1a1a8c3434f6780c2033403a4f6580c20ecc03a40d181a20ba414a4f6381da078c0184f6184de197a246c48d0d06121a7afc55d0aae1b822a4c54f0a921b827aec3ff083a02842984f5b8912121c354852f87fa019c1cd830506ed14ae29780af0a553d461fe8f509eb3018406783af00e93d5e0ca855107fe14c27aac06107fa0e941bb4f5387fa0e941ba4f51874a10727a7c435086e0a6c7a6c1ef03ce00c27a5c63f1e93142c3704f478d121ad42c08f4590361f9641787e49e8709047a0c6d90ed2203c4194f3f8c7e3cf628186e09e771a0c0cb82b89e7317141064f3789de1372209c413083602ca79ac8191e6720ec41c4f318d063cbe37382c91e5b133c3654f2b81c60582794c6850d06173c2e4827504093c9e7938c63092e322a793c49b09423132792c6890d2e1ada791c2d505ae2b6a790c9c305a6266278fc42f086200c278dcf1b1e3b18b45574f1b83d628c278cc631050619b2106c1d304e2083278bc4ef0a1e3c5621384da9e273c4c24d849d17553c4e5d384a517913c467888b4d094a2dba788c49b093a2d42787c2830c620902359c6890d65) (ReplayFast.packedGroup 6 0x19148af8feb101219942f589550c7a45c689688a4a2df218c0828910a2d7457c4ae863512aa17ac35a516792ba457e322861a8f6f039403b86d522ce107c21684331222249424b84470f6e1d0c8af5167a28a251c27d80e522ce13ac4af862922d5459e286869122ce20f4372864109ce45bc452823112ba18a44af516f8c4e18cc316895512ba45b62b58624a2d70f344ae516985b223aa8b3c6d500ee1cec8af51658dd606e417a514581fe244425080e5227e039407f8911094245748a5893500f214fc286914510361cec3d78feb088e19e48b086d50c3a25748b1c4ff079a13aa8b0c07722bf05d4895514581fe4514488515da29624d420f8433088e24948adc7af0a2645663ec853ea2af3e8435b4f9f867a3e7a8aac56f0061454e07c8862a2a324d48a7c51109bd453603c841f085a138449a514b80f206dc21187c722931ec422351478c3a25728a2c4a122871a4435b514189fe425a89fc7d90fb61ebc89ec81d088e19dc35b513b863215fa89cc10308b944de2b7856d0061443627b910ca26b1fb441551338942111c0729131830206742a3512f885a13aa880c68309d506de2789100835706dc0d580b2a25b0b5c895c15b10c544a624886b6a24f041415051259fc21ad2891c28304893f862fb85eb1202255425f8fe0a24301e427684fb0a0224d48808910a23f1d0c36c511da0621aca88dc5071221446616b91178462229288ac1cf046d444e31b863b12ba2554882c0792209444612381dd110d443e40e87faa21b01dc16a81a102e5442e81e91070f8d44260ce82f4a20f207435b51058aca1872881c6eb0dc1440621184e0a1ff01743cc90131fde43f680a801103f543ee03c83f30f450e76182839d06e942de06990b6a1f30c041c590f786be41b403750f5832a034c39850f380b611a44138f93022543c6396870ea1df059403e50ed84c20b9416f50eb807602fc110839100dd43a62b886248e43098417287210ef20b7a869c0bb21a5439e2828180a1cb00ec1c2835f21c741b40364ec59d8e3b241c78ec49d8f0e141c48ec68a4f149c21984eaa1c318fc1f544e589ca3caa86fc5710cb943767bd8f99037d436e0668f6580963d92820c2e5030e410286cc18b0556042a86bc43309f6148427550d5860a120485250d380820202868c5590dc142562bc9094a19f16ec2e08686a1970c4418786869fe73fcc0fd417f82fe432c866c2ef0dc1432e0468296a1930ff41bb50c785d61b82862c42309b5430e0e190491fe607e2860c0d5052942fe1cf83769ff71cb47fd50bd8ad6163285dc26f052541fe031907ea173428403650b78aa206fa85ac5070dc142ce257842b1fbd42c617e835ca15f036c08f50ad834a01fc3888746a1573c8c1a550a9881212041bd50a78e521c4a852c40906e9426623e9098a147161c34350938216039e84980e69ec71c1c39490051ec601b2850c7050e2201fa7bac0cf1ee9427e01a806aa13b0ff41ba509b821a3fdc0ff4f0f821a006e7c8801a818b0314787425984b21b8284ccf8503e1424e3968724a0ef11a4089505d8f463fea82ac44301d1413e205830506ed413684981bea08f102c05950118c5e1f7a807c6370dc13ffe31d8f489feb162c1a54fe98e0e01ca7c7c30506953d8e074849502193c8e18583090d0d3c8641887dd0a7d3c3e849841c907740441af471d80ca1c7237ec0770df920de02e8fe8906b01747ff483380ce3e3a417c079209d1bc602f86f0890f121c244482d81f63d8a414c2611fe9209e1f8900e903f019c83b4817830a4152407c185208d201603b905c80df0164037406b80b201aa038c05900e101b602c806c80e7016403945838d16160a0fcc05d03f1020603b8080810701dc041436180be0d821afc05f06bd01f603b807c878301e41e0435d80be0d721b2c05f06c90d8e02f836283ff01740ff41fb80ba07ea0fec05d03f9044e02d8112821b016c086410f80b6043a088c05b0221042e02d810a877f01e41df407f80ee01fa224c68d08911136346844c88971a3422544478d1a111a1e1c07907851ad634486b48d731a2435c44458d1a1112401cf231e411ff61698f0e8b0b1a2c2c2457f8d1615fa2c0c68b0b011fc640f87f08f77207c3dd475f903e1d7a3f3c81f0fcd1f7e417882c8ecb20bc3b2473b905e1cea37ac8170de91d3e40b874e8e53205c39447a3904e4132377c8270ddd1e1641387a28f071e143c1476d8f0a1db23a1c7850e851f763ef87dc8f971f7c3e547b58fbe1ed23d0c7df0f411d063ef87408fef203c3fe47f3901e1fca3cfc80f0f3d1fa640787e88cff20ec33f47ed90761fda3eac83b0fd91dee3bd87d48f831dec3e0478f8ef61e3a3e9c7d310091fd63e987f48fa3200c3e847bf90061efa3a5c8030e951bce41486f28f1320a43c4474d90521d3236cc8370db120c641a86d8905b20b436c482b90561b62409c8330db11be641886d88cff204c33f401b8df2006a37ac6f500351bce379801a8ddf1bbc00d5041817a0164820506587fa41927a9c0671ea53d460678f509edf034c7b74f3980ca3ce2102c065040908260328208840f0194103420b80ca082a1bbc06706ed047e031811e80eb018403a437980ce0de21bdc06706f50dd603383749f070c347c14f6780923d9a805c0cf20150836032820ca12f18ec3705041a082)) (q (ReplayFast.packedGroup 6 0x23ac4af85ed1bb63e2c27b91529f1718bc345863f10623e2c3ef874103b22024886866d10c609dc046825a9bb70b548a94daf8f62229431f831907ba039448080791b5e251c27a849f229611346ed89350f660f343fb895d22be257a6d7c8c722e11ec61ee87b11222461c8bb83d51b5d3b467ce86cb0d4a24926d7c319120218244b18daf1da212548a24ed192020f7407288c71dfe251c34691951da13bfe34684f5093e3b46896844c9b5f18244b186e7128e127c6ed47b18c12258c22a83430f6225543458633020a218c6d786e70dd2251c47584f7223e44326d7c6331b5e37563198077222136be3b187ed22d11ec616b915287bb465c48083dd12221ec44a39199093e231c304896300f2375419089550c7636bc87086e1049a1ba476888eb12be0a144434daf92020f7448888c70f62251c24f8dd50642255431d860912c601dc1ed86e107f61ba4475841d01a606046d781a110c5375648083dd12221ec44a3849f00f201dc77f83db1ba9466648083dd12221ec44a3849f09ea231c346860912c601e403b88a5233225541908633232e3bfc6ea83df0dc21ba4475895f05a60a0c2f6919b90261bfc336519992020f7448888a5118e18ec81a91992336465c2c6519b80ee17544af88870c620a0433682430eca20228ccc60912c601e42b0856b0dc22574374862d0c3a23ac4af88010eda1ff28cbc90107ba24443d88947093e0f546edc07900ee0f946ed47b192020f7448888c70c12258c37387b10dc144b63da88308f6324041ee8911118e01e43d881b7126a465434686270c7e444c45287f7225a204a8cac6d322e218dc889863b12be25743fd89550aca1f9c2f683210afd45c6304896322a31b9c37047b18c12258c37383dd1222231c34687c90fee1ec449a91510da645a688986e0a2a31f243fb87cb0c12258c373807912be457c370895d0c4e18e48b888308f631f243fb88c70f620c848a6d18b12a91ec627887c70f6218248a68962918f231c2818946a29b3e748a2c9250d4a3c2e16786ca918f01e446381b71e153cc63528fb4918f231c785c4ff1269231e3e287d9093e13b4288853e87bb141c88b893500f201dc22f84590856249428c8f31118e14ac78583dd1bb9231e3418609118e258a798c6830c12258c24c8947118f1b9c79886cb118e0b448b451318a2244862778540a22f13f421684588e7b0f3486b46098c12206c81591170e7a2552304d11712aa3fac304895d1fc318ac88246098f8a01e430484ed2242251c27f91508c13445c4aa895f0bd618bc7f587c50fca18243488fe1128e44c4488912908ba116418c84910afe1acc2b0882122261bfc332864107aa1892898d11712aa17ac31787c50c121a44344807909ea12840db87df0d6624d48968823079a22943ee913110c614fc2a3850d02ce4574275512b8f5e1f942bf867908893f8688b895512be17ac3178feb0f8a1f94304807922263f84488912908ba116418c84ad0afe24942b0867909c624d41e6862509d609cc291865ea25301e420f842d085624d449284e38a32138a7f0d11712aa1f1403c81b7126a0f347f080790f8a06dc49a90d7124a125c21087af088a13e489551178c1201e4894881b0eca1f147f5914d128e44848b3911712be451449a915f12ba464e2b59191879a18948c7c273231b100432f515f8c52457a8a2c079036e1384488841f2289462e8b386e0a22f459c89091170dc14616216845ca22f1b4c03c86eb11d6257c8af895d222e1b4c36b80772245459e03c86270c6a459c4af514d80f244a440d87c50c12453448881b7126a461489688a5231307ac1505131811a44c28c2d12910361f14304914d122213d434487df230a22948c3c63112bd461603c912910361f14304914d122206dc49a873b2256443447581eb23070b2c151517589fe1a442b583cd09d645d4312518183d6163a8a6c079230245348a7893509fa45128c0c4ed09de24d4216914586861172894d12912021a448a28947094a1ada8bfc6ad057144a63489129228a251c30486910d6e128424d8911124a0cf48bec42b08b545ee19e845ea2f317e481551758c821434372517390261fdc30e516f885611628a2c6090a06450c24884151202128c48891258686117a7f0c3211fc11cf62f988868c131cf4304891109f2218c892815b12693f8620a89008c13449449a842d0e7a13b434881050c121ad435b849108ae3f7c1a189010be22552304c8630c12206a786c3430b25182639e8feb09ee251c8928935085a13b436986b100f2257c8af8fe112ba130c1e684571fbe435c1a189010c12249424e8f0ca24b1cf427984f122dd1cf6072807722ea1b5439e817522e51ede356811b05711cf639c87b7126a01e43e184e1036e244420f9145128e448439e881d0d2244944af5175a28a251c8ba917901ee218c16a909111d545e63db893501ca1a2403c8077105620c43e18741036e05d48b751758f6e24d48a289470d1201e436f895f22ea22948bb882b0df21f0c40e81b709c2244420f8fe1205545de16b9172a2eb01e431c863d12ba2554322915f0bd645ae7f59161901219923dbc7b722d6257a3dbc7b7228a251c27d80e522c21b8437588eb05aa45ce07b8862a2c31a24418874122c145ae3db86910d1201e48b9882b0df21fb440e916aa2e71edc03c863712ba) (q (ReplayFast.packedGroup 6 0x24a446d90c110f60a1475f525b8156029c03380630a6614c435292598866122a92bc06300c20aac698525589a248ea929c06500c60ad2928c3e10dc1493e69a82171a6d493610c82211c91492e125828e9bef37dc68d82191bcd492610a82111cf5491e0f5829aa48b019403182baa4870aac23652418ad2173a91fc06700c235bc10a8eb8a47b48348ac523b8156027c20e50ed830e43b2378c6f103f548e617e838106b948de0e1923584ce07ea919c023005200bc78f845aa4631e2c3d3522f88160dda916c5b9236548ae72c82151ca148a632985710b911f4e13180bb20291ea60ea82048ca30f0432887d30f51489e18a86868a4f13fc1e28526a44b030c03a5223869201442c952218fee1f2290fc06300c206f40a5521d80ca02ca90dc6930d65486621592178d5a1a1a90ac4c51fbd484e19092118aca15fa907c2c10539483631784f5093e17b4905c321225548261e683eaa3db15a48f6520789de144426d520586620d0401842498c660b4c0ee827f0491480e2619116a4030bcc13b8666a3ff353c74983851d2947f6268860ca3f719342d251f98fce202a8fbc6a323eb1ba43644ff39fe601ba710ce2105563a2a8f9c689094a13dc8eb51f18c760d2a8f7c5030dd6403a8f6c6030b1946fe16586e9237d12d625a91baa3d706f417c44558dd60b2c22a51e98cf20a8c8f3c0e5089547963da8444a3c706740a651e18fbe206c35c51dfa27e15028eec5f31e8d476e25f8456a3b31404256916ea3af441c37c50318d1240c28eac5650b0140c681891d38bf21ad289ec4f50d12128441886f90f6a44f28e8c423088d16ae2d58686a39f204c8e6c6ff0cc920364068812a397204c3f4857ea3931fdc30c50f987de43e289ad1350c31471e40986ff0cd147167b382f8a387144426e51c1806a01b481f8804a37f06cc17a51bd8e02111a8ddc6a50d9546e637f8812a293452437c512da25a111288ec689223946de13881d3040d46d613691b3839a081a8d8c54d0a6546be02e81c30ddd42fe18290bea35b0fcc18085a106c946ae03c83f10f4546a61108e9ca34f02ec0608d04a34b03ec15151a388160dea8d0c5f10bd630e28cfc62f122146762ef85e50bb230ca8ccc5651e8d465e2f58585232b3d1435a515380c6454a7e0c505095a10ac7e0518b8aca160a8c3c055215545de34491719e4a0b4c81851698cce459e37f8820a1c7438c1ae515da04e13723e0c4a90f821c328a9c067091945363ee8830a0ab010c82a514b8de61c12801c05b2005451e02a8030a25315cc88dc6ab0d0d446605280a30cb9444e1fb859906bd444605880a5040e008403a5109832e038408f500788e610241bd4297830a401c0884291852e028c1484fcf8a1602340c04fc78c8e258e2f1866692bf1b5c48085130f5a257679986e492ab133c7cc49358a26442436b84931f9d249648087af05ea1f640ce85409223158c2c049018842124c22348eb837a1ba417a48a58c8e3a7a431c5a50fab1f543f148018fba210a304c3d90dc111560de82f483731ba437041738a02115a0b7c0770c12258c88d8863126a05cc400874303720b5447586e9059a0a74072910902dd06e60b981b90ffd05ce0b986d5114905ce0b981b98e8224920b9c93508aa24443468173114a20c20b9d11300f205cc0dc890112be457c317895d22522552480c60912c6181c4804925926a446c431860912c601dc463cfc702e905ce3048963118e1b5449a911b10c618244b18077124a44340b988eb220b06744a3c6e91bb5249624889350c12258c3a187e1097a2494264c5130a7d11563048963099211542839111120324044aa4455926a229441891130ed601e43388455228d229688d88630c12258c16a82d7223223ac452895d059a441414d81eb12a924d688d88630c12258c27c84f709e624444a38935098210b47ef81b888ab446403b868b0d1a2554488856b08aa07640f582471149115630489630542163c2c9860708a6115288cd11b2232218a8a2c50522a144a62b5833b0b19444e3139112a23703dc3048fc512c544460dc860912c6459c19e86071dff115c768c6850b192406317895e918f133c4a347b18f8a45621eec42d1fbd06e6304896300f224041ee80e503721b9c4a3895f0f62244427a849f22ba231c3ec87af1fd6111c226915f08420c844ae892512aa15ac6eac6a50d0d231e304896303721b9c4a387b1122213d41ee80e51202127c8a5893522ba1b7429f850d0a2613ac49286a5090a221e1fd830d06ed1ec6480860912c606e437389470dba115422b842d085644a449a89250f8a13bc288849922b106e648081b9118e446a0dcc1b91ee222920dcc7b108aa06e44888dd5212e25520dcc7b10372251c1ee80e512021a348c384f51dfe204c19087f722991ec68bb83dc837318244b187b1114a221c16b82d310c623ac0dc8ddb859a0bd26d7c63d0dc11ec648087b11ee1221e48087b108aa18244b1888712aa1a2c3198dd5122246541908daf225a3b426eac45722521f243b48dd49b5f18241678962910f24043d8807712be221c3188281048a1d8c3f6918a8f631404463891088ab0f7430489630f62229431f8daf122211548a88daf12220f7422a87b1114a18fc6ed86e09f171f9c3fd4ddb928e36bc488834312aa1ec4452831907ba240430489630dd2) (ReplayFast.packedGroup 6 0x168a3d0c7a10729346e1f190d09a2b34546b7838f1db534561c483811ad9072e0e58503252919fe34a86b686ab06842a342eb855607e20e5c2eb0396018c02b867f1a2a4a546a0838507160e246be8d1b1bc2389471a80bf042a0f8c14c8f5f1c2e384401c83e503120d546d34d1b83960bac33f8d15252a35041c2838b071235f428691531a36348c76a4d1b8396350423482eb0cfe345494a838507160e246be850d22a6346c68f8df49a3711a428691531252346c68f8ec69afb14348a9806500c637b470e8ea31d6211a46be4d4183960bac33f8d15252a14348a9806700ca018c6a08ea91bd6386c1c7839308ca3a846be8eac9a83072c175867f1a2a4a54033806300ae350471c8ddf1c460e3c05f821504be38cc1f182991ebe385470783d50072062471b806b23561c0a6a0c1cb05d619fc68a92950a1a454c0338d411be63b14764839308ca3b346becd1b1251350612f867f042a02fc0e5818d0eb1345633f806705d6072c286915300ca018c68a8ee51c5a3a6475e8d2388d2347e10a887a9a2b019c0e5850d22a6019403183891c563a5491f846510f519fe033806300c234546b78d71070235b41f1867f2529345694a82eb03961434054806700c601840138d151ace360469784691bca454c03091031ebe236c1728d409a2b072c2868d1505d6454c68f8d7d1a460f8c6bf8463220637f26bfc06700c601846968d850dc211943738e869a47019c0308d7f1a430e1c1c68d789a3f14348a980a900ce018c03080271a42358c69684651a3e3802690c50d22a6018423183811252346c6b08e031a3f1bac6fe4d1b87c60a641f2825b112e1b842ea86c30dd624b446d8f1922ce40aa68ac2eb039614348a9837f00ce018c0308d1b1a42345469184690702347c1f18df91bfb49b443d4df98156027c6fe42eb86fe02ac054809f00ce01841758df91a42348c1c08d1f21820f8c6fed103083937e6175837f015237e41c283891bfa48ec86083e3220537e6054806700c601846fc80d102950bae1bf80ab013e019c031806105d63b2c6b78d71070235b4755841c9d970dfc055809f00ce018c030841d1d963b941c78eab1db53b2e0318061070a0e2476e8eab87c619fe7af815085d7072c33f82eb1a493a1e49485f7125938167028efb07263bf2702c38f07223c1a37ec38507160e24781467f8a1a04dc2af929483974a5428181ca8a9f02a404f8e0483971bf40e592950cfe153c7014e718422430a702cf71052537fe11e8805207e01aa6eec3e11bc5153e05480670dd637746ff854f21823b2a6ffc6eb01520e242a792629bbb01940318057017e37fc1c283891c0a08542a78eef1e0238f414c855d1d0e39c41f28039030a0d546ee4e098556203a702c54f1d5d37fe03380651bfe153c7554dff84be08546ff80bf20e137fe03380630a9e38ea6bfc06700c235a66c283811afd1bf694a81cb0cfe37fc6b4435584be070c11e86fd01020d54389875503f5380e05480271c0337943704dff8a9237be05480271bcb18fc31b82369afb019c0308d6b1ac60e1c6b34d698152019c0308d871ae6360c8a9925d070235f414c83e11bca1b6c37590c111b624a46b483e50506096c44b4de580c2019c6c18d87070235f46f1c3e30dc119fe94a81cb00c219fc2a5813f1ae53496054809f0529347627891d08cff4a540e5867f070a019c2a58d1c8cff4a540e5854b0cfd00a6014801d23e119fe033867f1a3b04fc773467f86fe0e2c2aa8559098619fc7828edf0d8a1b844aec63b0c2519fe014801d212e0d2a227c6b312ba20620e5c06100ce072c70080630cfe4a520e5c37f0156027c0e5838b0712113c7038e091a2f152c20e444f86fe48ec1bf81cb070a0e2468b80651c0a37bc6ff855b0aaa15646f180bd07c60f5470183ef06024a0426a84eb077e113c3d38ff50e0e41246f24d1780c2018c33fc54b0aa2052a0e5c0611a4a345c94a806300c2154425b814a8393072c0e4867e9a2f018469280631a2a347495292751a2e051469184670aa2247293ac0611a4a018c0ce814b0a96018493a8d24a55302ac04f853708394a9e3cb90131f224054007810ca54b14dc94a52a38aca18ac2c052a18ad2163a94fc6850d02122a3d0c7a110454a7615588cea537184c30885690b254a66054809f0c2618f414945d184ca1d622e6c5d10d02173294bc50722dd4a561bf923a9feb00a400e8ff4a14f059485352938e064a4639690d8a51f1a44372528d879a1892945c2ab04ca0a5a944c2ab02214a1e27385308e3701e4180871aa50b113c269528386020efa940c0a7004a3d240b050a780fe429c074527f8f5e1f6493ec4f50a8143de00c800721ed49ee0ce8148a4f300ec036927786521e2438252758156029c299490f921e21da8fac6a7058e47d2939c421088949c635382c3248949be14282e6a1cb0bf4872526d91b60a14494526ba4d6124c24f88f8a4d723f424a891ca4d322c414288caa4cf083c1088d66a4b302ac053806700c614cc92c8530a4cb02ac04f9264921f243c0fa88b6a4cb181c20e5263a1823b4a930c789064d497e45f894503ea220292ec06700c601846c38d3108ce360a92dc2cf24aa496c0318067091a01947778ee71c5e3a6c233925d0d461a9c49188b903ea21ea92eceef00ce3b9c0318e2f08ce123405486cb0dd2)))) (q (q (ReplayFast.packedGroup 6 0x714014838b070a1de4434814506fe02ac054809f012e096473586c521824a6420e8555218d09661f183e11a3d025e0e2877910d2051401481cb04b2025c05b80bf1b55025e0a284d9071600dc06c837f00ae36ac72c809706a2391226cc0d912b909660e28029070a072c3bc8869028a03644ae8e54838b1de41bf80ab013e07140e3c55508390716014838b070a072c3bc837f0156027c02b81c50ef610740c280bd006e036405485370ab2130c0e382591116436405e80a9013e40147c887490e12069c82482e1052a37247fa8db484b3061406c90d9200a1d240d281a702ca0b848608dc6838f14dc0c280bd0152027c00e83e521b240147c887490e1206940d3904902c60b84047829504b239f20e2c185017a00a41c58385039600dc3bc80d906fe019491d854b0ab2130c25b84cf038a071c0e483e51d49071e29b80bd013e019400e90050e9206940b1808f07d20f947538259253507163bc854b0a6e06140e580d9005201940e28dbb1d4a05947fd81c8838b1de42a58537030a12440e580d900520dfc032805707aa374c6eb8ff5111633a46df8dc11b660fbc1808469039224b439787370d721e94379879b10360efc0e381c5104e136434988149baf03646e18eb31bda43c40e44dd380ee01e46df4d5389aa0efa3bdc185017a036480c821504be1c0c383872d1ffa205c1ab835321f9025e03b81c3012e41241a7914a86a302dc01b801d004e162c6a981f10e5208e43898804812f070c1088077016e4124381872d1ffa46bc0868351012e07ea3bcc1cb01ca018c030814b0ef24a542a891530aae15743bd8029070a0e240328ea31e02153c6918ec69b97155c2ae8de29a17454c48e496980c6019c24680ab014e445c298477b83961dec014846710d2039403280631a1625a42ab8551243e454c46d82cf125a128c48484590d060af46b3c2d91171343e40e902a92d325a448e84a5059e24b24b4c06700c6123494b850d24b625a424f84a312a1342e0728dfc8ef7072c072806300c2052c43482cb013e072c014877b00c2036405480a7037e058c6858d0f007a372c3978711010601fc11c80bb051e359a6e5c06100ca43646ab4d0b86fe342a3bdc0d9014e018401285370aa2361c0c683f508d2072439b81b50ef6147c37ac4d502c107de01e807701b206146f680b90e261c3c80286f50f4607dc0854dbd87ca37426d6c3e3015602a404f90c1083a0f84881486990d20dfc055809f20ae01840e580e51afb018c0a741c9831a11a4086402986fe07246be81cb00c600a403080e5029d00a601481c90ef30dfc1f187789aa73fd421f80ea9a1702ac062407d847a01f2014c1c91a1600a2692c28305a60b9a685cd0b00ce019403181451d8a02fc6a9838f1c6634947504d53817e019c03280631c723aa4692c21504be41c2685c2e91a491de6055809f04af3d7c20e41c98052072c03381c91cba342c72b87791a5a095c1f38d1e9a5b02a404f82928ef3019c6d680b700c6383c06c80651c9e02a404f818b04ca0aac86c87590e6a08443bc8e4705be0b849254d0b8396019c03181c91c1e03640328e4f00522576949901890d3072c072884580c601840a441c9839206140318067031238ec0e5806101ca4a542a5814a83930dfc055809f039210721cbc1651fce37b20e4c1cb1a160e5c0e4431b8aaa37aa0e4c029039602f401b87490e0e01ac3a3871101ca019c032806300c2015c873895d108a052c24884c3096e133c42a885910d21a3421086950bfa1acc41088190f3e1ee41ca846f063603646f686f3039236f2685c537005202f40d2895d814e058c0128067039600a41cb816109f605946e580e506fe342c1f18dd3071e0e446eb895d1bb1342e03180610dc215640a543978a06039403180611bd6052a014c06700c2072c0318d6f1a5a03641cb80291b02354c69e8185021a40143a492950aaa37e405c8d0a9bf3155429b806100ce018c6968185034a0594685cdeb1a1537b60b28d789b07027c00e824f011d35e605c807e9aa7019c0308029028a36022a9c6ad057900a6030806706fe029c04f84911aa610fc24f8443094635e46c18df90052140c0df82d112a100a601486e105da3ddc2a986e722a624b26c1c37f1aa610fc0338061088635e401484a3093e142c1f28d8301ca06026c1c4910dc2360c2869153036a49aa6c1c06700c2360c2a98dec9aa7018403380630922039405380251b0a354c685816102f2052a6fcc06100c61244072814a9aa700f4030806700c634b406c80651aa6029c012816102c603a494887249b0b12440338063222e2424246850d0a42496c4b4c90b094a245a445c16521590e5e94a81cb01ca0e5c70084cf00ce01846c289690bfa17dc445496980ce01846c289690bf6223a1cbc1cb00c2018c94a8df901ca0e5c0a54e03807a02e485343978baa01840338d6f0152124436283970f3e208435c89691c060b1444790c111e60a146b14e0380c2019c36280631a5a019494e8d529c0337e46fec06100c6052a6fcc06100ce018c69685510ab6360c2328d809be716346f7c68508b937b692d89509bd715641f486e09bcb019c03286a90b9d072e0e58de19bde4a546efc5590aaa1b826d3c50b08b92576362895c9aff08f40404d7d8ab648ea6a0c5690b19346e2818d1a9a3f431c69245a38c8e) (q (ReplayFast.packedGroup 6 0x374e6e986710ce6187491084e09ba720ac8b987c31ba5452e2ef908b1a1f343c41f50fd886e00c287bc4a1094630a2879c5df243543c619d91eca1df0ae4871c19701c2058286cc5d50d713ec678b8fb112014346069841ca18717ac33350b790361ad2853c5eb23c1425e18c844aa09318042b490489a8318046a050278a223ea4813908b8d32191c37250719bfa199c10785a4a033406463a506f8d4a12e424250498d46172281fcbf90c8e2fca80cc64718dd3fee322864d1871376e0d68dda9feb19143268cc89fcf19143268c709f5f14442898c429f57126c2528bfe9f53108c9034f198846481c3488f189ee700c47a0c4370d0d3cd6667851119753cc63158be09e333ebc35a4f07894211326aacd5502a13c167d085468c3f159c326861e9e0319142f5844e9dfb0c847ce4efb8ba6172c30283749dcf30dc61e4ecb8c0a172a764c33b0b253b1e24f849318293ace1a381ed0b253ab60c880b29d571f7c754c81b20550a5e02d829683ef06840fb4ea7858a0ad2752c62f0db13a8e7c585809d4318a466e4e87893e128461f4e7d850a466a734c6911e8d214e01488529caf443c8af48f7805223da721c68b1c8539562f68e2482e306840b84e51988e12646024e4f8932312a726c49f0942124c60c4e49832206fa723c6290c56330a722c6290c5631aa721c62b0aca45ca71dcce50c5e336a71cc49b23ad19461f986509c6f18dc8ba47798bae1de203ec0c100f9025e05c80968b471a642d14e35a49a48aa3e9c0770fa538ce05e81a492bf1a6c4af4e05831a43ca237c69508dd35fe01f8d7e8dfb1bf47024e258c56484a711c4ff241138762ec91a09c3706548d84e1581aa0a4a708c03d21dd138e21384e29c1f13bc8a74829818220a2413c05f104d380628091da8ef706643bd44d9833213624b4d1d912d137b601e8dec81a309bc0684dff8c56462a6fec5d7233d240627a89009bf312f47984deb832a42da402c0b71009378e3738f729bc318d48b644b58dce12d26ecc0f7241d0116022922489cb066427246218c423eaa6ebc5a10de1374e33c84e09b9710346e3c27301650e762048473073937066e088a30c6a229a6e0c63d0c72255a6dfc1cd040936ee7a082449b6b1f9c2c04db38d361b926d6cfeb1012199a6d5c4bb091936a62ee81dd0c6624423cac7950006004c8714d85839a08226b2c56b0c6a163a6b0c66d22ce1ae26adc0bf0de1356617e83609aab42bc0a94d51880e09cc311865a8de343dc3784d4d95f618c463a446f892e10842374d458a021162698c5ed1a6134fe35686ab06f134de2f685e10bee335a61bc6470c8a30da69acd350bbe17e45334d3594da178c61d4d339a6230d42fc8a649a6317ec2fb8aa69a5f175c2f685eb187534b661a919d185d34ae8fc86669a233fdc0884d0d808a0ee491241f9838609940fc4d05839e07c2674c6871e4625762ba8030889f1a44227491d860a4272485c5b3245d222e0e98fa890d3162c02a81f10c260944360925090c715f4194477b880a4a1a32cc6370aee0f2c31246578cae02c432c47798ac6467c32388628397072c485849b1211072e25084971239015e2d09234805302ac04f837f083a378402b80290396018c03080e502961de41c48063070a372c71a477980c601840728d2f070234ac1f192950a0615248a98d3108c61de48a8892c8ef3018c0308d2f014e00942518d85029606d40b047278a16060203ec16500f91bce283845c82f305e40b04397821a1cbc39380ea86a313c4211844484b31ebc3ec8546838f1b9479a86b6812f00f444540578ef2072c4348029012e09643798351028a071c02b41f7a29a151a02bc03d01b201940308057072e34d202bc07b00c2015c0fb8d371a7e469c12f83ef0316015c03b80d920dd07de01e807701b2061405c81f71bd90d460a280d90156029c032806100ae0f946868d051a0e01e41f78301030a071c68480c104be15541a8846108d21e9468883bf0a96135429646f387aa09620fbc7130e2240141a8810d01360d3c0fb44d989ce058212cc77904b20dfc1ec80ab013e0d4e6ef841c84b300a43bc809709b20964434814503960364032806100ae1dec1f7830106a6354469d8d6104be0614060906e86a70364032806100ae010c1a98d351a6e097c0c590d905561bec39791a70e4e1bcc0e1895d1a650d4e02180d900ca018402b818506a6353486c82ab04ca1cbc37d87270de602e40e18d091a8a25768458d8286a706141c180d901ca0dfc05580a700ca018402b80c112ba356c36282e504c215541a9846108d2069c0d18d590a6e0594269852d1a0e0f9c8c2495d8182061406c80ab014e015c12f86fb0aaa118423492570a9614ca3bdc37f00ca018402b8d3f1aaa35940c280c104be0b941a992a9034d15560c280c12005136626c837f0156027c18dc31b0839136603c807706fe02ac04f80611a1a0f5c1ec90d108390d46397835120850d4e3a48745200a1e8c1a8c353021909663bc81c786fe02ac04f841d1a5a07162aa85591ee1025e3bc8869028a00a40e5837f0156027c1c281c5012e0f9412c8e5507d2071c68f425980ca0f9472680d90156027c80c87030e5a072468b8e68812f0714014838b070a072c01b877910d2051406c837f00ca025c7288e4d1b520d4405b8e431b5a392410d8dfe812f) (ReplayFast.packedGroup 6 0x40c4828c2d163e4e149c48af514e6318c2fe9336a71719149845389a70a2c7c34884f10846128c883880b270e19142fb8664a70f128c54e85fd0d72206c3d79303088d4e1658f8ae514c630ac32282810bf24c22616c69109de14449bd8d4d185a12947d28a7b0bfa4ada616cadf14ba302432282810bf24d5433349059f924e0c9b892f9120a2c84616895119a22a7c99f937d0c8a0a042fd86110cce4d5496f86a90d0e0b2c7a74905a5f2040c28889050f6231e453e86450bf64d54332530381ca40ba482d2f918822bbc4828a6d0c8a4df41409302a7073f249c0c6ed1ffd4d7e6ec935ea6ff0b4c755537d8c76055c9b8933f0b1a163c19a8f4ca6f713d434884a1220e1f1c8e147b1893e144427a87b123854de67f5931ea6eb0b4c9ba480d850620329bbc2c305394dd63228283238d4dce0f39330a6e304049b7c1ef05413e7624f915b1f392f1e5e382d316014db626882d185a23dea9b5c513211537e63748493093e37e460b5369850a289a9b3c28514594d9618c8350a6c748142c6536185921b329afcbc105b22d9a9aec69918254d6e1418666a6074d549815359839a173a9abc6571d854d5640488071fd63ccc37286750c314d4e322869d0dc941863ef9060a6a310cc98250f3a60e459c87953478d524d1a9a7c27504094d360e79322a69715a42c853498a1a4a3a9a3c36d0b9d4d163d892069f473e8c35b4f3788463cda2a9c11b0aa54d0e3228664a68315a488d51c38846470a99fc56f0ada4caa6a6cd4d0c5218b457e533d8c62447299dc6970d262d9299cc50b0c76008c044834723b54cde322933585024c22999c28104814cbe354853108f610342e9532d971e127c5ad4f5b82423d6a904cbbb094a2e928ebcb6109462d427d5c4f509e22f52726d2091c9a3eac8eb4f0789ea3c1a904d32f265a4822998d33126554cbe6228c65093a300a996c4970946303a825c4ef2095482661684951919475e62784991815040e1a18102a09740f428787b09da31a248eb41038a12040c216904a8207040c99743158db61632081c5090c763ffc18a8ed107d6040c996808508ae485420e86c1015648242c65331815208da997cfff1f7e1bb2996c63b0a1210bc0bd91daa657055c0185329962e40f458540c383620604061814aa64f1a5c34a8b3aa64b02c40528292a3b7476c1f5532384d608da310c6210d0d3fc60748ff103494c86322928ea63f159c3268618a63b4c7465c862d16294c76314863116254be697c862d0c522cd298dc28115294c6630086cca62f18b43148ac6a62b144c24d8801251d4c4e28480f9098e117a988c513178d4c3e16282b6a4131424342856f0ada482422e4db38a3236ca768c45f08ba1b047684b1f8c5218b458f530d8c8a206c40c8feb1e66457c26b928ea61714649475309a2d240aa983c6470bbe1992982c5cf0b9648962058374a1e318ec87843158a1218ec1a183150dc216343609224a6071754333444f8a26126c22753018a321b928f8c42723e11dfe3b3877f05ce06740c0807b04894bfe2688f78a5fb1f7c97dc77d05cd495e2499256a5f333943188b32a5ef0d5c2d152f59e0a1ad28a6c42b22994bce97985eb0bee30c2979ccd90be230f2978d2f10c6218bc59252f199b218cc5984315862a476a977c04d011d4bb627b84ef13f14bae13f8a9a82e313dc0b852e98936129460a52e784fe40ea972c2c9056d4536258914ca5c72e1416c8bdea5c31aac2ba8686a5bf14642888c8ca5bb4b7465484f3140d4b7627784f713f94b6e5c384ef16f94b662f88a48a5af17c425292cb0b014b562778978a5a726e427789baa5a340b435b52cf86321172966c31923294b2e7a286b2a5932fa427b89c4a58f1aa434352a98c564aa2962c4c708b14b0e27e842d00aa014422e52c18f8e383a95fcc5d15ea36a453952bd8d4e1a1a95dcb5f09de2d8295cd2b909de13cc4ed52b998a213dc4ec52b79f461ae28cac62b232a48428eec1d923b9479631987de8fd71fac9084e25864238943f5d1e50fd527ce27c89f2a443488435952b589e213d465249f389e213d44f952b3884644b2958c1dd1e8d4abe34882d323ad4ab61698830a55712845c352a98c5a2b523fac7f50f314a9628986e4a53b443c30b529989ea269a810c5630d2640828aac5950b1e0d1c8aa529583420b9a949c7dd09914a4635582baa25b1a3489652878d520db424252818be2389293fc433090949d60de855ea44f0c4c913526d892e1284642526b8ace193430b526381aa0a3a92ec029116911367a286b884b3096422652578a2649fc480525185b22d7a4f4c49713d1493624b8c88a47f00a447e523b8aca18ac91acf870b0148ae18980e31f1a0f4a912c50707aa0fec22b842f085a0f4a910c81b0f8a3c5a90fc3fb0839486e05283d2a4271aa42e9520981e600c28f8c51909b52006400853ea3b70fec1e94fa18a823e84359508188ae11641839080a3a317ac2f68c3ea273141c1a29138a363129424e8c88a35f00a448248d38052234a494c94d0a2624a271cc6951c71469e0678074a14f18bc85351a1894244cc35c51738c5245ca8cfc5fb0cc9467620b80b2a31710d40185037a06e1ada8bac541088e06740728fce835306a405951338a16206c41187af0fba44ca8b6c6a90909453e2b38693102a42da8a6c6a50909))) (q (ReplayFast.packedGroup 6 0x160c34892b526fe2c749b681050c6614243bf849122de117c8d8833918511dfe16981050a121adc40e92eb0efd4e1e9708030a56b1ec444d937f163a18cc63085830d162f94169815b15364ad42f98eaaa6ff1ec42b2862b0b061a4444d80f7054207647a385f31bb2294416c8a3ca653146458152d78a324752674c33308b9323601781f08b074f5408282a102b63f2444d81d91952333c9ec8583191a1a6c96f8a9f202e33422c1c10505420764284856512a210ac22e831900aa160c3f187ed263e332c3548ce8a563343c99052ad8c8a4f4a91dc42323ab206c3e284dca33318ac0ee93c2a2e3159431592b0889b11342c04bc789361284578489b978e4f548cc87b111352f1e082829d05962f1c08282a122e2442c28884ef03b214240828dd91f86475455d82d9159d475634891d5179e0b645ba51dd8c564efa8eac6330aca47548ee5171978e0414150815b03b237648b88bdb05b22e028eecf470be62932885c49b221545c67e191710d2a1a5c5b651718aca18ac7a392d70be64e5c5304bc7820a0a741658bc71f920414150917117f60b646ec8ba0a2e313bc7e493d902b60764345856522e2160491d87e30f864ca28b8c5650a2213bc9ec85090d163f0c8ee917123aa17d45e98bb5207a4c4c3e383190fce160a8eac68b05a64ab437c87cb0fce13746ff841f259d2f1e08282a102b607647e4925119762c5c5ef93d90a122a5413f877f0fce47546ff8319178d4d7e2f78a94a65340f47e18bd305a62c2a928cbdf05a62c5a8eecfc3265228cc3e385f50fce2bbc2c18319262545c652d939915112f1e54a85f52626308a44dc4a102b64dec44d8b1317b618cc16993870be6477244dc4f50942056c9bd86910c5645c49289387277e1acc0ec881b05424f247f580e50202107c98f8bc72726226c35682d30d0e2c442ba93a0a4a318ac0ad937b0be6289c8eec4f50942056c9bd8689255e293a8b8c62b09421a449e6815b26f617cc513862b09ea12840ad937b0d12293c8b88a3aa3331ec49af815b27824f546ec85650d224f8c8ee919909de49428ccc6910d1246640ee937f14954f8e2f98a4b05b228e2928d25117714ac62f992b0a7ab4f547e48103198a4f8c9f2c7b117e14f8e636868d19b62ca427a92ad0f96056c8e18cb0a7c319042e653d58f623f249ea8be905b237645c753d58f624f529efc4350ae64b1a9eec6450bde08ea9eacfc927b237649ea53db886a44a29ecc6330c562cca9eacfc927aa2b749ebc2d915914f567e493d502b613d434593d716922e845c292ad0f96470a9ebd3d705b22fea9ebc15b05b215945ef85111fda2ff29eac7b127a93fb632293531fda18629eacfc9178a0b646ec8b6aa7a717ac11d53d18f863cda9e7c7850e1d4f369df93cb83b24e229e4c4a109ea0a8407293c7a37a1ae211dc6330d16472411d8809278b3fac9d24f4583ba3d1435c51dd81ee0a848ee8a22a78717cc9df53c18c6618ac57d53bf8d663d167a291d4a77b1acc40d913d8fca1ebc8ea93af088d2f1e27a84a10d6e206c3d78901088e108c5e3913c8fa302743e8851ea777222c15b53b98c5617bc1428d2b23a94ede08093b581121c9a9d9c7e71bf94ec60ee93b0a47b127c91e50178c8a17bc372901723a94ec613f8240a75f039481a53ad80a241f29d4c28527514eae0ec829a9d4712e4366423b8aca199c11d8ea327494ea62f78666a5e34bc4314862d0c562c9a9d3c5110a263202674c157020a33a422e53118a224c429d2c5650c313e1e7c392109b770a0c6dd506ba0d619b29d1d1f90cd94e862b9932aa73f48348b051c9902615948e4539d8ace1a84321939b83ea16929ccd03d0f964ab29cbc33926254e56202852c961f2f5c1698b0ea33b103c8ce504780ce411a9c9cad103ba293a9c8d0cb06f94e3e345923aa71b029429952ad8c5a4ab2081c15b02054e2607b82a0a70f1a3427a91e0a2171a54885509789e2108c150859301ca425a9c2c27f1e854e0e21a8f4ca6fb0a0c1408a4aa6e70a1456553358c624cd29b6c7b117c94cd62ef864726694d1621a8369062d226e44d8689255e237a8e3c28305a6471a99fc2830502293a482c66726f22022081c7b1020523ee27793448f630b2c81147678c0e4db2081c10306763ffc99c863b0dda181c2c685950ada4dca081c1031f9223ec3d88767194a315c60f8b1315223a1c34885fd0d66208437f8cb9263a4cfa3b3c7b111f64e0c0818691120a2a6c6148c61163a17f4278842309461ae4883881b0ece1ebc22380e5053a0a842858fff05da07640c0938700f64d5631893378502090a482c69109de14449bd8c071f4a31d23d8c8fb1f92040c63b8c3f19761ec466748fb9f9224149aa810311f62a2c60d8b0d18a217f431684a30d72208437f8ca70c8a24e6140866691f7040c47d84a5263a4cdc35c8939104229c45798c590dfe4cfe140866ca66f17dc2fe8a92927313d498e84a50d72206c41088230f5e3fac37f9293263e4d0c31d93711272320465a933f266e4df247dcae3180223ec530862d09424df42ea8c210d7219141409168a6ab24147e4937102062c5c62d893d184632a454a862d09ea127c99f863b26fa184465e8645233e4d5440485130f5e320c99bc6a90d0e107c21b8435088a3d3418c929a9ac310d43434c2d8bf20a046b04905a706) (q (ReplayFast.packedGroup 6 0x227a766c5f92056208437f8e8f8c5e4d0a713c691005223f403280670b9a180c4a0862f0bf201842b085711e8e252432293090436083c6ae466b929a238c142866b00ca019c2e6802911fa180c4a0862f0c0a25442ea93090c8a25249f98571117e1aac2e94d0b805223f4342806700c6124494f8fdf039519ae4a688e3050a027c0548295128a178c68589510d26474c41086ff0c8e19aa685c2850bc63a3c033806324b614343238ecf1d86389c23486c51a153a3e03380651db23b342d08e8ea7e70b6447153d58c5e17e4a12828522d14e9623081cb122e124c4a852df8b8a4fca0b8c2d502e1376e3748dda8ef31a643bc407d807a01f295cc08d27a9429e31590a6a42318ac9d249f393e64ae2759c63f1d653c3631592109aff18ec78640bb817635fa711c6371c45384605c8e10a54f18f496f4f2f8d4e3cba434c3ad10d14136064904ca517017494546fb80b61bea390c1870e4105fe064817e9077016c95340578b4220ec02b5429830a501aa13c7570e1201ac00381faa3cb1a2c8f254258be61ae2a11c68b0fbd50862b98374a83f034c80f541d83b2161287bc4c31a8936260d084f70a81360687b8c07094a31826bdc6fd1af636046c44f9d89ea3e72a0dc56d066e1632a0cc6ad0915170e2e18686a4131aac2e751d7a3ae482296fc56f03ca163a7d7d2df1f5e32a26b0c6ad1ac13c862898f20a82f23dc01484a111f94cc6998849709462e9aa0ac0750295504e19b842f08b93d063548f40a8230ffc299540f89ea151a9a8c68326a150362e692b31f05485e2199216a81707d45ec4ff980aa1632769c0ad1ff1361e6c38eaf042a3b4a183c3070061502653981f518bd501e06c810ca7fb00a446982d91169475e8eb84a527f94e0e9c19216a7f70b4c9fd5383a7d64e0aa02cd711d7a085474c536d81424db2a01c0f7029d500620483769d6339cc6c48ed51c7e203c75851e18d1247829ffc3d11bc136061c18d80a7fb2d2c5a884a116b54f967a680f1053949269f28d47249239d29fdc27f047d4fe60fa85e720754fde0788030a7eb2bbc590849f15fd453e344914ea7df2c842888b16a7cb4fbc9f24875805221d29f9c275040d071e34881c69f5f144c6414c459f5e31129f8ce2f1d363afc6b98e091cc14fbe10d820f1a9d4fb66ba8ec1042a3a729f5c6ad1e813f5e21385191fad03ce2848f1f006203cc22c53e98a1a343a7ecc6ad1fb14cb607b82a2a4134cb45b54c5198a22ed45e2849f17d1314690484a309422eaa622cc450a3231429f3cc631916125461553e59d1649246af479580be1e529f1c0df0d0d4dfe348937ea7b3180435185ce8363065429941a9836206a29e2d3c51d1608646af53d58a1643829e9cd3514d630e42f38c40a79309bc14a53c5842e08846a74d0f9a1e4a3a9e1c50522054ef63228fa688831a2c8ca84411d554e662f98a30a6eb4dd4251849718294dd6603849d18954cc65d2849d176d3e1e1908f86990b040c64280f71a0a0a82959c6a90b954abe3098ef08c3b0ef430e5199860a0de2853c5650c2d3c062ed8ce28fd717c42f985eb14d5135e26b81050542040c28287eb1a8a117c2178055039e4cc23f5c4c30205135e3d892f10fd6056c26b8f0109e246648538cb9162a1a449ba50a789e217ac8538b130d72206c3b292b3152146665ed8bdd214f19142f586b9278a206a780cf01214e466416c8dd9158d4666780868b255d429e08185eb2332429c35c881b22560c8420a8aeaa33317ac34593c29e033c045fc8adb0d22466452c4f01820617ac78086b9103644ac956c321082a2ec2780d2ad15a21a442118f00a6eb4664549529d8be62962780c5eb2779135e26b8c7517822bec2f586b910361d949598a7889af15949cc937515e62bf42f58f010c8a1ae426b929ca6eb4f249e9869126e94f4e2f58283279b19148b486b8a7932ee45e185eb261a1ae29ccc68b27322bf456685eb278719148f082e326114e6634592af2731429e169868b214d4e669568bc2a6eb466453d52b383ba1ff272ac5ed0cd91fae7e487b10fd5308e3f291608fd74f64081815b27321fac5998bfb19760b4c27892b30642105461f47eba732056c9ec810318462c5c59a84f108461fac20a8aee98474f643458103082a4f0c1698c2309e2108c896832126ea3102611ccbd18460a0c3228e5523f219a29e1cbdf17fa4f0c5da5399978a31e457f8c770c8a4e6453e53c389e2108c3f553c18c8a4ee29ccc1dd27714dfe34d869d16f1112607284489fb71a8c7ed47eb864217b43f54fdb8dce132c7ed515d8d361464213915d0dc94db605285349923191411d4c85820202240da8726961f106420880b28b07160c7e18c848b0712749cb8c248207160c0818b0f0f6237645f082d9170d2c3e2c18103161e4db40ad8cad1f92336c8858fc319214db60818fc90b062c3c66d8c6902b64dec6564b0f8f624db47e18b0ea6db4db42c1810302b637649bf82d927312c3e6ec85830206056c58792db09de38e616c8bd6961f056c9b6858302062c3c71c92a90c5a4e8616c8ac09c7338e45e582d916e1311e24d8c46a7332d8c9bd8b7ca6ff2ef49bd8bd69c731a2471c4b0f961e442c5e582d316094db62c18fc902064f94975c2d91bb22e5a95ac4f116f52576342842f2609226e35486870eff15cc4ae45839136) (ReplayFast.packedGroup 6 0x351e2508a9683ef0b540fb4d13802e0d72684cd091d0a3a741088d749a13342410c82131a8d342673a821f1a9d341e6898db71a12085c6834db7843208846db4d139b92370c6894df1a78a4fb26f3ce35249e350a6a5c2130432352a693c4f509ee25d268ccdf71a32349c10a8df09a33379c10b8d18aa2315f4602550f82d609229aec69b26b9262e16982d5131554360258074aa17133c25e852aaa13140c8a8550788564b1aa82c1d9053f0b0414f550386ea1722a80c421092e111aa7fc501097e45eaa7ec4bf1a894a5e25980ff252d53ee1678ea29bcf08641108de689bb109c26e52fd83424bf28e0c0b7238107de27b81f6a9f336442be8d98a9ef114c1a554f589fe14c28aac63b22a953ce3228e80a9e318ec2c64def8a0e0d0c6f78d7ea9df17c434a92ca810f021c31f80d504b5238e5dd84f71369213e47184f7109d4b2e9658f0ca9db17c4a5154eb8c8a17ac34886b328622082503c9e509ea281a969c4f709ea27725ead2d309ee13cc5ea5215a42a0ce421791daa9d303e47e754e7845a148aa72c42d066615640b9452382be00c21e2c3c50a4613aaa71c56f03ca35fa976d2ed140613cc65254e18c523b42a6fc29b053a0144a5e54dd85ae13dc3ef50c38c5e430aa6dc1f30b49536606c818d02193df62738f7ca9af129453951978c5e465aa6ac7910f79534e836925ea9a30d3424254cf84be07eaa66c7111bd9532e0c48096a9931c0c03554c7a0da01c2a62c18b280d530e0e5892ca98301140a551818086460215ec6ab057952fe959921306da184aa5ec231046a07c29cdc6a1273552ee74e82ab1c6118862728620a97315cc34354b783ba4a8aa5ac4731f0552ce3208664a96318f40f592a0a95f18f42c754ad8a0e0d0c22b54aba7d600c29d1d3a30b0952a627f84eaa94f288c1428afc8edf51cc10d876ea51f14449474ff181b206147f854a589f614140b054a3a502128c96554a1a3b214042568fad80a6115a3a9d27308423eb230cc6450c311d3634b91d283bf1d4c3a681dea93f18ec2ca549d8bae191c34c8fa6a83f09cca0f549b84ca07f2a4cc3c9062d525e34182b69baf0fdc6eb527780760bfc93b80b700dd52561fe837aa927141c22f54918d1a13e43ef4e0b8b3a1684705548fa13a52360118074a9170e0422189c6a90f1764a438aa71566175c5564881910219b22ecd4890bb22a942ef8aa08bb317642f58aaaa913179c2f985f919a9521ea428cdd0bc6335aa42c5dd0bde338aa41c5f519b9370e10a8dc2a8e700e4a395481844201caa3fc215284d51f61658150a8f717cc4c1547987120e2c703547783a616d4103476f8ede0a22a3ac6b10c2551ce10d806aa8e30e6c48e546f86020fbc1af546d806a01b2a35c6310c5e2b9aa34c3bd09d5094e0c282530215519e0e181faa8cb0aac74a54638ad218042c7546183a6517e1388204a8bb32fc63384a119ad516e201830d06f941f683e9459857e515e028829ca8ab0e9403a544b8026006441b505f84de417c7b0401b855a512c02d801a8c97192c28a86e4841709d41055453a0ce0bca890c50f22413a8e3528ea2a8a300c4076829ca78f108424b93c6a89f17ac317868b223a19d491a544d81fe131c22d544b855a062c0865449820a445aa23c64712221f94900c809240151160d682f0a88707cc15b5441886638da3d0c7a10d6550fe1e884eaa87b06cc178543b857e0a72490c1eb124150e615f829aa86f19142b3902b286b206ca19cfeb0c3150c63fb9210a2d745ac30b542f85821eda8e4c68b2391227e24b889f228550b65338a690c8629aaa15c5a10b363ba26adc25f1ab55096119822902054fce0c880d320114f660bd8160a0b3016482c53d583aa08229cfc18d08ca501a968c3f524714b1613880b2a4bf0fbc180835ca47f0e6c86a50b9871e42e28e6c53b031238ca8dec0e109b141de0c69076a3030bf41c08443064d459e311905aa1bf18bc9cf507185563a6276cc0bf00dd3b3e7c8810c9d5f1974479925b0d4a144c46d4ea780ce018c45c8dab116910a606c842908d9359e6b388da9c7b0fdc0e180569c4f0ef43124d0b805223e24a8c06500c63abc1558e3c929b01940318ea69293142407c92c4928b131c88b4941884211aa48dc65d0a26144448d48fd89ea12849684881a2ce1ad232ec65d110122fe8de86b2913f206c335c7af24e5197647e89450cd602ac054806700ca19744a886a321be173a32ec65d113e22fa32ec8fd129a19744a089450cd61904033806500c649c4355920912a20aec15f88e31a164f5247ec9450cd616c447e88bf0582491247ec945005223f43028951113f19744a08697129a19ac320862f0bde474c8e688208cbb251432e8603247d19764a2894912a215a43358641129a02ac054865d1d0218d48c0889e929315a4033806527b1251633580ab0152197a335c66b129a25244a8802911fa389c4a2864700ca3b3c92f82cd1d3d3b3e0328063058e0ad2766c5630c5e20f441f88410fca1fc437f90709c4f019c03286050b9925264a68e27128a1a4c8e988210dfe191c740889f1d9a08c44a44ecd8c524c1a740c5f9050218c49844e27929a17e401488fd015602a4053809f00ce019400e80270b9a180c4a0862f1c4e484c2998ecd12923b3c98486e304620a4c0f8889f03ba3a02767c2810462))))) (q (q (q (ReplayFast.packedGroup 6 0x3654ab5802d2a560ddc2cb837506a6367ca968f910e1251fc6c985b91b460e4ca40552baa563e4438483a51a06407c6ca956b2a970e8c1cd8da3208a3662aa4c3a31b4554b60708d8d01ae1184087552b81c2363406b818b0215407e13587198306207a104c2a50411171e38c90592ade165c01d8da3217e36622e1c183042e08646ca95511a0516fe0128183016a407a2dec5bf0b8e1a1a1a9c35304d236921a9c25d06a600ac07182070b7a170aa7cd54b1b1d52361d1909c9fef207c6cd4ed984d655ca71ec2151db1382e1dc80d5028236840c180612aca3566137901e8bff02f40364141aa5a033c1ff87351b3601840c181411b460e1c0598d5904e636546d180cf1b3636943318f590e3e364410e85fe9ab301841ff80cf0306368c0598d9b20c609bc6c98e0b0b9a35645334141819e0ffc39a8d9b2a62363c0308183201636447fb8d9521b63664059906305fa0e041378d931b4a061c71e93ed1b1a119c0a04ff79eb2033c1ff87351b3601840c18d9905fa0e040598d9728ee54c46c780c1025e36340c284671bb60fdc7a9c2731b49376e41d835c8e6b1cd4067948c8e6b102439a8d9300c2060c06792c49ab3084c10b8d911ece365239ac40906ea12040308183019e552402bd5311b1e36340c28f5300ad0d4e1328d928307558c6c980a106a6340ca988d8f0306368c6ac82131b2e36440a3871f025e367c1d287351b1a366c3cb8f912a5535661a98d032a62363c7fb8d9f1ab21cdca7c8d8d2a56366c1d28ddaaa57558c6c982ab1b8553e61a993ed1a053fde1a9952a9ab31e6c6ed87358306368c1a98d032ac6364c1bf83b7074a0ebc6cf8d9b1b3216746ac846308ce1cd46d04ddb86a6340c05080750046007c38f81831b463d64a7c8d99015e029c20e915514ca2a941c68d31099e367a0c1c3531a0654c46c795631b26376c6ca825f0182060a6edc3b9015e02840568293218207e6846841c83070d4c68183b92ac6364c0cc8da103fe555400781971b1a060c15581f88e6b066c6c641f99fee07e20ffc3f50e6a366a0fcd5631b260d4c681900b1b22070c1dc80ad03f207fc10785971b2a43046ed8610aaab0d4c68193ed1b1a55541a98d032a62363cab18d932aee4a2a0c1c3531a06060c086957788ca54b2abac03b1fc91cd61fc83f11b4a1cd46ce435386a6065c6c64735861a242a1a9d5631b260aac1328183015e02840568735032204446c78199017a38246d08e711b2a11942348d911c2a367c6cd825507420d4a39ad5631b2602b439a8fef2aee084410a9574aaef558c6c982ab030602b42e881f9017e55d66c88d952ae7092c70a55718d5211c42dd8686aadf08641338db6aadb15c431185caaad7030405f8d8f2a62340aab4c0bf28e5559e2dc8206aacb1b8c6d25563a8c20b046cb556187ee3692aafcd591b3155761fb83f907e6366c6d08d9d074252d2aadc46906c555661da9056852f20ec14b801306ca555e2cb91b6aaab06646d0476f9a0608841728261017a36fc6c880390ede08e40e98f39041a08dc6cd85970c4643e46ce54c9a8e6364241bc24b0525001e41b87a3000e5322a95d52b1a05554e205837caa7703546ca5467a8ce5182a8bd5131b49519e1368d97019a0b1414a45ff9b320bf42ff4f55874a52347aa475585ca069a00ac18b00b60aac84d901520361d5400a81fea137003c008909aa46f0844a3351ad830e1e8a688c46108d254ea02bc461019e015c8d68d9b1a2248dc2cb859b1eaa545c6d14d119a221d5a91bd2370e3e3642a93c017003204347fb81faa35b118413385a1222246b42d89289aa4e3672888c7970f323e447f7810d1d9f00540fd405786fe0e941d78d9b1b320bf41fb85b100ae1e5c00a8ece9ea711846c681851eb236640a083a51ea505067ac8d99019e01d40a08f539b3616c43cb8d119f224a220a0c0491b224fb46c68d970282363c0c282131b46070c011890b1b4a099c8648f530b2e11841558d1103fd0ea61d485b922220ddaaa8c061019a02caaa7c3890a96367aaa6c18704c21e8a08bc413022e552e0958d96882704cc6cb41179b1e046c08b80631b3e552c05180d5019e3654681815305ca0abc16282c91b26085452d8a4d0936127452884131491552e08d811700c60a9404a83ed27da340c0a982af0566364caa58d9b2722432c2cb909d07360e8c6cc8da3208a08643818ffd2935552e1f683f72a93371c6d25547861a3d4aaa2cd97055e364a8a3cf23228d550e6cb9541855e3632a9fd3ed1b1954f605180a50cbd51de12e825f04c6364ca3b8da4aa77047c6c647f585d2365a2ffc5991b3253e41c191130fea17faa9cc0710432087c6c995379b7e3642a9ad3911b3554ce0c18189030a36846c683ff0a9611d4299483583fa20d47fe8003299154c60a08d96aa5f085c10782151b4636448058d02aa5b367ca95c1471b2d54a61c2952787aa3662a92c4e71f3536de2cd8ff31b6d548e0c784e71b413fce00180111fe554862a885328eb31d646c6551f8e4e46f2a8ec21b1b21546e6cb9519825e04cc68183891b3d545e0118f74aa2b1204a89c6e31b414fb60978d968b63168417e83f706c916ae2d885aa873f0e7c48553c589422ae20eac47b08fe0752927cacd15a6128456e4e358232053a6fbc2fd2225370e0c28467022136de13382190e31) (ReplayFast.packedGroup 6 0xe0c17e835f0f323fbc0248d9304ce015c067804b1b4607f410b82131b2a3644104c26b106d01268db81410096190403081130b9a082402481cd006215cc2e486ab28c10826320804b028217346cd83f71b463d646cc838305fa0d7c809805f2a62363c6c894671b2a55ac331821d111a061c131901482831b8c6d083a50e69015e155953e8097012c7058d948097012c2ea80d11b4a4fb41dc80cf00ea008c84e83a900ad012ea3b956b0baa03446d283b927da3634a988d8f028236841fc81851b363dd42348021009620ec6cc85b105fa364c1b2859704120a5a3acc1891b1d1d560c180d520c514f629e8d8d055e083229ec7030e5a02940c5820d054a0ac4088846108ce54d2145c2152ad63fa2144cd8d03161d620ffc389071e366c6cc83fd217d015e02b8d92828f15ac2c940d1828e033c68180d11b2a368c2008d971a3e14f46c9821504be55ac3aa85970b66366c1448d9f076a1b1430981ff0de20e146cc858b1b22070c0fd8ffd0e0651ca0ffc1ff1b42026c14542899b4616cc6cd8597028e033c68180d11b2a10046cb8d1f0a7a364c10a825f1b1e55ac3208ce71ab201cca138d5b0e161d2c04c877105ca0a223aad53d028d14f605185b50cbd051e20081831ce203446ca825f1b4638246cb8d1f1b1e55ac20081471b3e0ed4362841d0c22152c2cb85b31b42366c0ff818921fe11a4145c1331b19051e6d18d9701a2365470481471a06347c6c7956b080219046738d5900e61c24385874b0ee21d541d68d9900763d5a144c2890516069c0d186310a793d5e0c3908f10520b948208631034e14f616b853d239d1d56ab58401083a14dc0c38754828f3dd40a383b91eca008c6cf812f1b32242c6c681411b3612341c0846714bd382620081831c1254bc6c94d1f8802060ca9880d31a06347c10a8e719b26382613a921c9a3f55ac68f4e0581a61004aac4d59871e0e246cc8d9b0b6642fa68fd5311a06034c200818304e6507c83f8067005236346cd81451b3e119c039906d24be36746a887f58b2e0f54aaf439f860a0e7a068cda30802035413787f501a21dbc40fcd9701aa4304863863f052503462da8d931c16340c2cb837f075a366401d8d9701a2363c2ff82650e063b647fe92371b211fd62008f608edf140c20e46fb817a53e22dfd56b1b2a060c37d881f1b3602f46c78d8d0b7e119c6cf85c3828a365a2dfcd8d2ad636540c186fb103e366c1c580950122024c2df8da120a20ffc0328d930b861674a93911106bd16fe6c6956b1b2a060c37d881f1b360e2c04a80910ede16fcaad80650b3a364a3b7c38b0f2e1e6c7c8870d0222072415280052a711cc63fa8d8e8b7f060c05a956b1b2a35646d2881f0166366c1fd85350602367229ac38b22250f4e0c491aa86a7019c0c1919c84a714ec3aa41ff87ea366c1d181fe83ab03546ac409b9b1e340c0ea82531b2a019c6cd83ef1b3a025404d80651b26365c054809f055639c46c8829304aa0f5c68f41d583060754137905084a701941a941d59b1e340c6ca83d3012a02641f68e091b260b9429a82a503aa14dc2a58253034e197c00287490b8a16d43838d9b28f217fa0eacd8f1a060f4c0ea45359a060f4c3b78da30a5b16d410641d587da060c299877b1b3a0fbc6cd85c503aa081a1e9c27506a738246c94113830600940708d8d0226366c1a983f707ea0fbc6d28da11b3a139c7ab877b1b1e2c3c20a827504de364c6ca81411c12340a1a9c0e11b1a0d4c06b8025030616fc6d085351efa14b46d283d3081a02cc06990831b1e15546ca452d9efa16fc6d0853501c236342968d930e620d4c0898e051b353df629a852d1b26044c6cd80e11b1a0d4c37d82731b4a38162d080148df755ac37d45358b7e368429a956b0e621bee1358d948a6b044c6cd80e11b1a119c6cf84610b7e36840128535030a363c87a80b11c3514d60708d8d08c214b46c982ab0a6a03846c6835301ae1bec2df8da1004a060c03c8d9d080a139c9b680b28a6b16fc6d081830162381403c8d9d09ce14d2702c0e1203e3632296c2710a591c762028f7c8a5b16fc6d087310226366c0708d8d06a6035c012802b030643d41ff8d8f016606140678d031c0a11842338d9f0a9614b42738d9d00f21c72702c1131b3603846c6835301ae400c3ca8079070a4a22398c025030602d439845bf8b7e364c0159077203655ac6ca826d1c0a165c103501b8226366c06b80e11b1a41dc0c6846906a6406c1e99564a0ef16fc6c982a50056517a2dfc0e11b1a0aac83b8d950226366c2df8da50b4209ac0708d8d031a11a41a980d71c0a426c80d45bfa0ee36540708d8d031a044c6cd846906a6035c13785bf20060f4e01683d2a0ef512c681953120ee363a876c5a12a5e43fa83bc1131b3603846c680d7055641dc844d08921d9512eab580e11b1a06340898d9b08d20d4c016821521fe16846d2944b07a701e46ce84070c46057c1e9544b81c236341a9818d0226366c23480d7200543fe87f944b06c938160898d9b01c2363406b8025030602d405983ff07f636847028d9ca9030ffc2a5852ca03f035c1a986fa8227044c15280e11b1a0aaca308d9282270ff400f952b0226469c6814113a03e3654016952b06ea10dc230837701c2363406b948108e636840c681131f2255ac2cb835328fe16f46c95481a03e)) (q (ReplayFast.packedGroup 6 0x6600a80131b3612046d084791b3e365400380b501a6363c0c482528027365402b8d9304be01246818215002a118403787030f223ff4009821303f600641b0401380de1c0c6ca80571b26097c00a84610092340c1c48d9f042611d40098da080df01246818d9500ae364c10a8007016a546c0394057802a001c051811b00ae366c23e84830f51015e00a811b1b2a001c05a80a30092340c02b870328e654da02bc015023636542308007016a028c0248d030f22365ca8c81331b7e497c6cf8d911b3a51cc3fa853c80270fd43c88007016a0124681805906ca004c06987590f4500560898183023e551400a8d9b0426012c6ca825f0092340c10a80151b36044c0c1811f022e001c05a951b0de1012e06a8006802b104c0898183023e045c1528007016a02940248d0301a603546c781531b2a0abc1598d932722085412f81870b2e20d2004c49b09422eda003c0091b36019c0c183fd1b8e00246cd8057002a367403c8007009601bc6c9825f2ad600546ce80790092340c02c80d10012366c10a85970a5e55d46cc400781a2012c0378d9304be012468182152ad60164003405787fa060c0c5818f030e36346d08d8f0902548200acda501a200246cd804b00de364c12f80491a060854ab5801528b6221c1bf83a31b460a246db848100ad005603781830012366c0258da507fa03446c9825f0092340c10a956b0226165c00a837f06da0e8c7f98289023e171c35595232ada3e6a00acda50012366c7c180d1009655ac0378d9304be118400a95151b190346025806f1b26097c0248d03042a55ac14480990012366c0248d03009601bc6c9956b0226060c08b811f08f212046cf8da107f23694068839305161d246cb812b04a6363a004c1130306002404c810f0282118408b811e801301bc6c982130096097c0248d03042a55ac08981830de20e246cf821d00120a940fe8d8d023e11d409687591b4107f610e80491a06012c0378d93042a097c109956b0de20e246cf81850b86363a004c06f1b26084c0248d030096085412f81fd1ffa1c0c3ad879b043a55ac37883891b3e01ac004953306ca363c230812d1b1a06346d0826787fe386a10ec06f1b26084c025825f0092340c10a956b0226060c087814108c2047c1528834842716841094141821e018c10e83ef0282367210ec04b00de364c12f80491a060854ab590ff21da084e2ce80d11b4905060248d0303064024a94804b00de364c12f80491a060854ab58dd71ea5043e025806f1b26097c0248d03042a55ac6c68d970282165c1098da501a20e2c10e83f51b42026c13382150556526c3ab8ffd1f221c0c08780051c79099e23381451b3d084e0248d03009601bc6c98d8d04be0854ab581831bae0fdc876838908c211a46cf8da10a9650420a0c04b00de364c12f80491a060854ab58059028236942d083f702de001a0a0c04b00de364c12f80491a0603442ce882f1aa23672037c27100ca012cab580491a0601640c190091b3a01e40a08d9b00de0fbc18082210436368c0688d911b2e36948d98dbf055e0ac413185970b5e3634343818b202a404c1af8365104e0dfc1c4838508c236846cf8d992a9e1b14942414180ca060c83a406f80ca060c0378da107fe4b12037c04b0092340c037838b071203446cf8da50426098c18083ef00f255ac0248d0300b2044c0c190152026050441383a906c90506131956b0092340c02c90fb0e06165c8d994c880df0fbc03c8065009655ac0248d0300de03446d28263031e1bdc82c8597007246cc6c8406f809601246818183016610046d2859904c6063c4174057831e3682025cd9500960ff40c1806720cd012e02b804b1b46366c0a080d11b4a099c037876f04d6207a037c3ad1b320bf40248d03075a366401d837f07ee0d7c3cd870d00dd099e135829484cb09ac9254141809602c4055818301a24144a8b4057aaae364c2cb8057279236942d08d9b0282221c29783fd05221dbc8704213831206346c7812d1b19015eaab8d930b2e012c6d1805721760a4c6d280b10b42366c85f81410c1a221c3b7863b07d50506025954880df17fc3984057aaae364c025828d030603446d285a11fed012e0248d030226060c02585970282015c6c98755236a084c6c8803907fa366c2cc838b1b4a01bc203840d0e0636746d0879124be365c23495411a21015e02581830b3616746d28d9b04de411a025c04b0092340c0328d930432018c2df82650511012e0248d030226060c02580570432087c6c98d911b2e418c7f181cd05620abc1f685bf228e366413390e51b35099e6d284092a25015e0258da50306015c1338d9280af0a5c0258da50092340c0c1906306c6366c1c583fb1b3a0c0429a879b0e1a015c7f18d91007201c202bc0491a060c0429a879b0e1a0e2c355805700e10d8e1368718852f060c14b8d930eaa09b48da8d9104263fdc0248d03071600e41f68113030643e40378d9d0e0610143c88da106c6556c1d4d5431a210a5e0258da50306099e83382670092340c0c180b107da084c7fb821d87161bc2109c0491a061bec2df41418092340c10c821f1b2646d46c840578092340c089803b007236646c881cd228d012606780491b4a01840c184011b8d012e0c181d48093012c6d180490b2e16646cd80cf1ea901260a08d9b07ee012c6d18f591b32) (q (ReplayFast.packedGroup 6 0x124c585942f0d520db45198ac905961c642b88514860714dc0c58aff27ea124c585942f0d520db43018b2914662b2416585d50536076418187190ae236fc2e943038c5e19043338809100e1f947998581254619d4599835d0dc9062e2df818b0942124c3318b0b060650bc56443038b7e062c33185370dee493c165818b094216fc3318a330a6e1bdc927849316164fd427a82770e320c0c3178b290c062cbc1ae908b10861f742a1819d05e10d7628686a127dd0c0e250866309262c2c519827d050e124429b8303165e1aa41b6835d0a1a49fc9f7435d8942124c5858a330e322cbc2b8836d0d520a941ae86410a2b51842e9435d8d3a17547d343038d3a28cc45588af0baa191c7d3864703ea1a7428b85150e4619943cd880b0fe216a49cd830306b91c662ea8b3325f219143858b2f0ace4e6c3f8880b0cc91c2e97c8b330d3a22b429b860316520a7414d80ed01f6076444d901708664fba37dc64709ea1a348e746f7831612842df8663050a28ca331c4910cc61a8c3028fb715960a145104663892612443318ae1160e181c5828a25050a2b3c7e98abb03ea1de4378c1d92051198e7dc866326ce2b5a331c5c5050a1754510860714560b3c33146a18866458a331c62f0c8e45842e8c7e5275637f22e2cfb90baa2b2c3038ad5143e18bc2b182cf0c8e1edc3328ab510161fc49cd418b8b7e12442ea8adf1446529c143827d159a062c303860515ee2be47e98ab90d423ee4578936b0c8e3b320c5c5bf0baa17140c545a5858a1eda0c5caff15f21a4c35a88190ee63ccc41087f3178e126c511942f157207d42e886410b52169433d8303055a062c3258dda8ba32be451182a503ea17446c290288ba30b2c45245c58b7e2b7c57f8bc7144617543018af70c5e1714165855315721d3440d88210fca1bfca5994bf0ac24eac2c045c58b7e2b7c30185c52051171e09082f08b8b41f4a3045bf893e14dc252837f27ea126457882cf0b7d170e14e93ad053516fe7dc8acd05b21edc55c45b989364efa01cc0390b9516c624d867e8b4319143fc454d8c563e1a29ec63b028e14d6711804f049e012228fc33b293d104e16b82d515a51016865837487db00ac017915506950ea602990aa86f31914908436387ea14ec231835d29aa129a04ac7930e0a0d7404a806c86bf0fc429d851e86a70e3c8e6901d0bfd0ce606f918a85d744a49c34111a26e07ac08842b381ba0582158c0dd03220582157d0cb06f10a5e21d84391e990a2e25d90788027004c69b828b0be2179466a428b9a6e0a2c66e428d8c6e4a32145c57b1a6e3c02144c4a1223909c6015801f03e1097e2f786310c8e34ac6d4421f8c564722108c21f1d6a3a241088d8a843f352c6ae821f1cf107ee08081fa84a717e48e98285207108861a286f2843b5164a1c421385824692103d38327d60c1c2c9420585820a6a0ffc03101da483a0fec36d248107ee0f482a083a713e44e5418fa74e329a0c1c1992729050634182b8826718bc2eb85630cca47e42bf4117896645ba078c0f12311044e19c9492822318f42c9410f884e4b5a085c635046a481485e410786320ef495c40d185420c64a0e409b846a00c2044c10725860a82039ca0709f213dc632406f80de00c2008c089002201be78f83331b4d015e36e86db00970fac024c0c9011d00e634082b6803303749ec40139a5a38746978c4080230224995400f878e001e31b90e88007000c02582611b29000e003800f01a6000a007c04b1b2a01246818215001e364a001c0030092001c00c8d9d1b1e00e46cd80131b1a028c68180571b260044381872d1ffa0d4c7c1888708c2165c76788168033004c6c6804907e60fc400c40119b1e015c6c980131b1a0124681804b000e365400180391b3602d403580112a9600146cc852f123a165c230947f1f22205a02bc057000e028ca9b80491a06012c6ca8007016a51cc38587710096365402b80030072366c1068f390b7236940378da2801f012c6ca80030092340c007951c80af000c15280571b26004c6c680070092340c06980d51b1e203c6ca4057854a00e46cd80990026363400380b50092340c02b8d9101aa365410d9473201a1c0c3b881d30e5a044423090651b4601cc96f8da480e7001c06a8d9501a6363c037c6631051015e00380a30072366c0e680130092081c2e28da52aba034c0a5403980263634003804907ee0fd406980199b4a026c6d0400f839a001c05180491a06081c0258d950442368c91685b52ac2366a001c0072a76003c0248d030006086c10a806f1b2207346c94003800e02d40248d03002636340c580030ba2364a001c00f0092340c00180391b22073400380a30409000e0098d8d031601246818059000e02d40018fe480230124681803b00ad000e00780131b1a001c0518003002200646c881cf00de015c3818ffd05d636fc6c9406f800e028c0248d03042a08146c94057800e02d4024806b1a05006600780131b1a0124681821b0032364c15588708033003ca3040158a9a1c72007c0072a76005400782a5002636340c5800701a6363c844810a802b0a9400380b50092340c02c80d301aa363c3908d948027001c06a80150026366c23c8d9f1b2a015c6c9825f0092340c10a8007016a01bc1c98da3003207fc3a58597284d01be0248d031b2a015c6c9828b0e92) (ReplayFast.packedGroup 6 0x27c14a88ef118a21bc32392691d8523be16c884e91970b6446548e9a7fa3a8c053809f00c6018426894031a3d236e03280612491235e8128d1c91a718ac89e48b18c52190c33248a580ca01846c3484f91a623bc87688a5109e12ec46d484f914a124432e869b0a26496c47988d7109e3e8a452c65d0156029c0328063114a236c299851324b623cc24d81c712a2191c45882bd11d12296033806322a64a7c2869259114a3aba876c41511a5355e10d8d56928b03fc90148a5914a452c47448a580ce01946f292130baa229246fc5630bae15fa46bc65d11a6144c56988d7020a43b4277894511bd43b634888d321da3e8c286851311b612bc8a950ed89363f0c46d50dfa61e4422863c6950d2e22e285fc5131f4142f630985ce9afb01846be4df38c760d0c2838df2a1773e0c6f04eff867653c2262c607067a131436386db0dba3bfa284c50908bd032e06581432a1a117a853c6810d0613147cf4bc78ade07342c74b03978e2c0c24b8af49f173e2c853509f808e01d284dd2f319b647446724213842601d2847c4d3211339347784d339ba205947314d319a621fac6998c330bfa2a92698cd311882520c5594d319a6234cc2f78a6c98a3475c16c8c50a1073bd43718ef8a0ff0d2c31d92a09e773cec82382b2a0f709fc1428b34a0f31a2c3468c6ca0ef140422f50759e3e11726b0cd61295541b68368123025e0a72836d1b720ca5182834d2610f2518261eb8608a0cb1aac828506381de116a82cc123241d414616082b88b731a542dc50478d0e40e621d9038a0830a2c21a90fca07310e40185033894229ea189c313225140b624b84a11501407e16582f0a0372acc519828314b5405e5f7929d17f940363038f009f0311447c04ffda86a1ad27fbcf2719a2327c2498c789fe7330c2898c929fdf181c7514fed8d1240ca7bfcf7f25653fa605080af08393f462bb857901dd384e0c4818d1c25387e02d805d1c3d3f2e21984889f6b3be4a158e9c80d700dc05e806a9efb0e147be4f8781aa10727bed0b10076531a7bacd9d20d2497a7b2c17109ee447a7b1c3cd000d3d6e20285d29eaf131c0894f55898e0f727a9cd650676184279cc5ed21bd3cc613590c09c17382c40d4f018676364277dc6930bce1ad2767c60325413b362b3939a9d5726ec25089b49d2326141428a1a9d1318ac4134e799cf217cc2fe8bac9cf34b645294e718caa43a271ed2a726c5387605b909e9c3710ac0b94e0b8f5e3472704c0b90101238e47184f909ea26ea6fbcf3117c9376e08a929e9baf2e543158b9e9b8f2fbc3158bf89b7f109c28c846a8f4317dc3d040ef81de03f40184db78c624d6a3aac6990ea9308e3318c2291571254455428b8d520a2a1a9c03b06a5369634d92a48c3318a430c4da38c5e52726d0c5f3290934de3428d36990b15ec64244d78af6135a6cfc215235136761f79282903f1ba440f4d9b8c7e3eea6ccc24f1f9533a62838ce8878b13ec1e24d97816e51b2203c40722cd365623192d09b2713f489742b182ee0ac26c8c6352179363e21594a090d3073c4344d8d88664cba6c5c0d91ec5357631590169ab718a47f64d598c62471a6a5c6a31df51c8606087209a6f10e49a84c2d8c6230b260dc4f1238513a6274922a981b30342898c1a9a5f18942058dc68307139c0c1462380a23f42139c2730c464452696c3831bed34ae34182ba9a3f43746aa4d11a06a161208bc0ff022d340e263917a99cf09dc3364c239e96040a578c3a712152b7e816867e95a71a5425084f51f45281e30291f6915b13141ee48ab89ea4a4a452c6411a1d22362b4924120f6172241bc4f5247920d63238ecd211520be3469148905345a435a48278d123aaa40fc6a31f69202e2b1939a8ff30b5c31886f88feb0b5437c455f8abe05ca3d4c60525fd1e6630091f48ee318c4999476f8c524f323adc75b19c61934672475b8c8a191c67041df8802107201fc20f038608f401f81de8eb318ac3198ad88eaf0b04a2880fb05391d562b391fa84bf0a0412f47358c5e19146118f0c8e63189438ec2730cbd04ce32381328e33014ca7b470b87aa435a2afcf5b0abd1bee2b492c68ba3178c9ce45c585860a6a2dfc2cd05350c0e36086e083171f2c3e288310fb2059c2a041478b7e062c0a38303092617442e28ae10c0e2c122e2c5d11f721714a1787190c0e4e822e8c2cf0ba215ec24885d523761ba42e286fb0c0a1c2c38cc2d9156d1c2e14d9377275a154a37dc6fb285e0b6456146fba85e18bc37d82d505b23f244c345d18c5e124c2ea8ae1059e181458386470cce174440445c5959618142e28ad68cc718dc7a44303828e062c2df84910baa2b7c303860515ee288c57c85630c5e1a643238ecd0cce4a94845880b15e2143428887f10d4a2bcc2d1843329a1051e18184a1028e2b342508bc705b250bc55c41478b7e0c0c2508adf178e062c2ea86630c4e18bc6a68af70c060cec0a38af9144607642d2903b03ea2ae237bc4f71319198e18184a10dee2ae40c586628def0c0ca178bc68cc71a5c2ea88808a2b03dc0a943038a6e0c0c9278aff09262c2ca1793d686072bfc2498b0b031650bc5648303165e14543238a3303ea5184748826b1c291456181918e86bb18d40a343038a6e4fd457f8493161650bc56482cb14660c0c1ae86550e150d7629b8aff27ea)))) (q (q (ReplayFast.packedGroup 6 0x153e34b8ed08a634ae41de84e083a713c40e9418b8a1e062c68e93d10f59062e0c58f3689932d642f58b5a891f2ecc2f58bb485db07642e242e9803a10b427e86350ad60ba40ad82311bc208d41198621081a057c018865f0b820cdc18b42e98692488c22e429581fe0a8212cc01d207250fc018409b803a057c04d4255803a425210cca6b026f0a0c51041018c6e3eea055c0ff222d027e1998fdc80c3007408093f6803b007403085bf026d018609b801d059a0182033c5d7288d018600e889724aa007444b925b0cba04dc7bd80670a260182033d2650039018609b801d103e3ee44918f7b0baa1ba444b925b1236076448f8d9b0e02511c4944029884220ba00ec01d10ea04dc165801d111e00a404f865d1176348c69388770942018425d887b0d2a018e8ab84c880c3019c03180610776053c0a8831901ca067412c409f8cba04dc03180610baa0ed4462809f11763efc0a88d2710ee067425092f48053216401440a98c76424204fc68f248a1a5c43740658c5e1602014c01d10e900963758750803b00748d78029004a007409b81bd11ee23144224029804a007409b806300c219740148461274a134c2d888f7103613d421087af088e0394165814e805300746858025003a04dc014809f0cba505c09b82cb1e4a20843f9881b0f5e1a5c47b84f5204a111c20f867900ca029e2868fa280cb00a4033806500c6123c35488ff03ea179c9cd86e31d35027e4a688b4804b3efc09b401d804a04dc165801d0dba009e14e813905e9009642c81370596348c01288a500ce018c6d5801d0156029ca7a4025826e0b2c030806302a2007442c80ab014e009414a853305d213fc48d4025826e0b2c6be80e500c2018c0a8819d1a46007442c865d004a245c013892d12021ebc3ec912109fe24f2013c1370596348c0128917119e35f4072806100c605440ce801d09da216432e80671b5614342a087d90f5e111c20f828b12c207d42984025826e0b2c6be80e500c2018c0a8819d1a46007427688590cba019c0128dab0a1a15043ed881d1e4a44fc45b4025a18e0674033806500c601847728e991ae238b410c8fa1055611a445c401d918a348c0308065026e20ec00e82ed05de37c442c8025114a0ed4a02401d826e0b2c0328061003a009c2a786e1013e37c42c4863f03e1027e054809f04a9153e2a788da907704dc165829b1076019403088ef076a37c2477c09f0411095612a8292914b4e94a61483b826e018c030947c804b019c0318dab004a0a5609b806500c60b1469582948a63019474c402590b202ac05385310866143423088ef0cba0dfc09b806309760a2c165925920e21a3c0ce883b11fa243c01288b6907723bc1bf88cf12c207d4012c06100ca353c0338e9500c6386414d802505ba0b6c26c8d831d2e36e492f83ef016e20ea174c137114a0ba477748ef826e0b2c45d485990b22316165813690b3133442c48bb826e018c03081b31b0d225e2678859826e018c03081bd02a1215614290c2909f13f48c2484b9bce059468341cb820a142209bc1cb058204dc9fe467f89362b7a214c6971fd9067e046863f04b50246048806c826f213c16c8415109e19744258461026e124426884c7119e22dc2d8869509ea108433f881b1032208c3d787b90fba49cc021885511f211b46c48429033e424a42ac5130cb904de09b806300c2052c072867f116e018403180ff029519fe425865d0396124c48087b5104619fc42c484b826e213c32e802900c6018445c8ea7097614340a5925b01ca233c07f88b709ea128489f8d8901ee212a09bc65d039600a40338063033a051409b885511723a9c94f89690a1a22dc92d88cf11fa1284349927d118a1f6c6f2881d21b121560e58137028a067432e885510b30b3c46748558b62126c41187dd224222ec88b940f116d1c0644b8633123d0a560338063097650620e5c701109e0a54477865d1a3e23cc48481cb0d2a16c441187dd1ace383442a81a110b23622706c06300c2361c09c829c9acf23bc053809f00c601846be8d6702a123ce47788f3014e027c25d90711afa359e07b81be9a3f23cc053809f00c601842638d7d02a203e40df48ef80c61c040328d1f11de0ad445b4d1f91e6133468f42958e0223cc14a89171a47131c68fc0ff1af91c0614a884f0e02019403182b505b2233a380c7010cba23cc0328063099a35f407280f724a6347c24b867f1c5a3a6440d82ab0f5e23a44254d1f91e613346be806100c605440338d1f1b56359a68fcd670a420ac2380c84f11e6018c03084f50942347c0ce81a120e2052475780e50e01347e68f84a10a6e23cc87a8dd9248a1a3c47e885980ce3ddc72e80631c1a11a442c4d1f894214dc4798d1f21da43d486388f920462166427806700ca018c0308f7710b2383472e8e4b1a720b546919036a1eb128427a806700c612ec6d58d7d0a1a03948ef50ed9a3e213c479819d03423abc838c06300c212ec0a84eaf80c6018442c8d8781ee052268fc4a109ea018c030867f0842206c3d7844701ca49ec27a84a11e0a19fa47cd0c711f9214e8388e2c908b2114072802900c601840a880f7092212dc42988f909f21c0633f87012a012546082829c91e7494c9fe489f89f2227a474c4f92a010a5693888ef052a4972465c6a30d950a5642788e90c0a02a446580ab0cbe) (q (ReplayFast.packedGroup 6 0x3c745184c398baa3dcca78856d21f52aae66f862d165917962f286b11a6a29ac2f38c388bcb17f42fb85e51555419e79385f9205b40b48335147949217e45d9513f9ee615a42ea863b29e24a8419a90fa83bf44640ef513d81de43da89bc0ef08b940e62ea941b0b1a1a143409038a1ff359487f856b27d544be56882d71371445e19e9312a20f0cf42639106801300245e48497177527a64f489daa22325cc52f90f914c5441e2ea941b0b1a1a142b7893ca2073efc26950ff914a15b446d50fd81da229287dc1e70ead43e62898d88a1eb15bc07741bf814a02bc0df50ed85a60b544c950d9a36e154a863c4a114ed430e017802303e1425609082b4a12705340a88047234d42069748c28a0fb0afca1c907d056d41d6050938ca0e310b4343466b8cd620f2623cc4718b9419e537849b14e522e67d688b8a0c7049c15c43338a0e411c22c8457066603ba823c507085e223c077834508bd4106a86814a8b9b17342e5840928413eb67d68458981f1a442778c0ea073188c22e503787fa1012804c0ff1ead2b4e2898ad29fbb1bac17a4fd181ca483a7ddc6ab056d00e6355826f00713e8610092089eef056c8858cae9ee737647b946618a261a243304f738582176414d829d00a21aac15c80dd039e438c3bf89689ed725841754661a2b21f7c33093149eb7144c24d81c69e774b4c27c89fe9d5b483c1608ea7905a0a6a6c0ca0d0bf225f261ecc6b0bf229d25a7cb37133e2d2c575c2d5292100466988010828b10d444d4011969e0514348801115d62bb461e917114d52bae008902b169e21140a286911a222bac5348d2b85022202688c81b1fd60de2008c01116a30b2ca6f47518ea23cec4e34b4fa056206c3f28145169e08c461e92a303b240a40084b4f802205148158821046238f43098fbf0c7e42446c08a6928c240a4165824b1de20a7409e8df08c374a8c247c1d9224d0516698902b10361d945a98c330022123c0a2884515ce209c30d8b4f139e13cc27b8c1d184a1bac0808c3129e629925a7d12703b21dc45324145903630cc1188d2b028a186e60287b12922273a0a2c8191e66206c7f58145185e08c4618864526a6143430c861b0ac20ef4a838d931822146460e448f8022123c57382d70f62273a247c6d52056208437f8c3304620b8e9a18c30828b206c7f5931f011308c46184011802234445d6848f176618bc4d986892056206c7f5814510b22b2c413949129ba13cc5d28bab175202241bc8bb1020208d4a728522828b40ac40d8feb04620de45d8401182b62d4489381d9020a0a745a782e30d2e34445d99197063214240a280109a230b641714b519a622d3c0b182e32056206c41087e50f5e1f143b082d917662ea45d2862f084613c49bd8b5123aa043c5d58319174e03dc150853103b22b2c3098a4905220a0425b81b5044e3b541a98e5896a3479c6884b4f85c60b645d644c98dda308a171cb5916a6132459b862f05c62d3c59b899f05aa40ac413882109da359c6b086ff01122d4455b8db70c82191c3228ea696a33dc4a72890e969f267c16a8b590c5e3ab45a542e396a613245ac8b4f02b618bc1718691020a449c41381d916a2465c18c84c30a112d3e0ad8b5916a613243178b4f05c71a4459b82d3156e3d6c17188289eb719147a7c23116ad157e286842b0a02157a70dc4ad1c35157e8ec84ad0abd3d3627d91029e771d4427b8c029e6f0b5c8f24f298a423f2a607c5111f4530361e88624890f30342888519181d0dc6246848706e2221a78fc6ed1e913abe37591ea969f2d3c4134ead89f2209a753cb571ec62d5271ec645286138b6165916498030764072918283a7074c60089c6969f2d2c2788b4e908b2114a358c329a0f341c4e34c0189f213cc60046558ca619540594e0d8ca648a420190e8907720ec8744de78d16472a6f2d0cb1065372e1608fbc96a32d442778b4e9b0f1f9495147e38fc61fb49084d8381fe45f26bec0ff2a090a7e07f829e9acf267c27b8b509ac3267c2798b4e9a5f11741508431085e07a40f180309a5721d43148c309a47028c7b5406f82ae07ec15081e300dd004608291270e4e073c0084d1fa19e48ba685c6851eb5341e4ea84971391007600e9074961f00746e54adf803a3ab24c5c01d1e7525a600e904692c3007481c494d803a358249ec01d20c524b600e9040925300747e84623803a188a077c01d01dd248e00e8d2e923f007471e4757803a1d5a085c01d02150a5e00e82968223007408841ff803a07fa1f6c01d07d90ce600e83388eff00743bf489b803a226a103c01d040d0bae00e82ea80230074008491b803a402248bc01d228d075600e81d480df0074037490f803a539a291c01d0a45242600e913691ff00747b948fd803a4fca47cc01d28a523de00e945091e7007499541a9803a06a2183c01d060d23be00e93e491b700749c140f3803a03ca467c01d161d231600e919c917700748aa48b9803a420245bc01d240922d600e9066835700740d5482d803a20b2452c01d1e99225e00e8f4e816700740594031803a00c2447c01d1e3d21ee00e8f2890ef068493748758c5618bc61e486f8d2a125c8834859931626cc16b8aca908b18cc3178aec8cc73dc43318c8490773e0c2e9475189f213d44e64701803a3f3c9f992b88cbf03dc7e7465d9bb2273a310c63f0371) (ReplayFast.packedGroup 6 0x17e451644af93c60b545e1435596860b544d541fba40a07ec91484af03f71ac4a438b1916a630f42f98697014e1b5c2a78c390baa040c1aa81fb271207640f1894910f6371c91b92590d6e1084437881b0f8e1f940ad8dff15260c642984c3d8be6029c2a78c3d1f7e0b2c66c91b5246e3a9c9bd85d915252cc650b82d7166130f6358901705aa492a5a9cb191986029c2a78c390baa2d4c50680f7020607ec15081e310f63ddc92c4b538dae30e42ea82d705aa2c9c5f791eb1f7e0b2c6e39237053a3a9c79280e501da28c440d889b0f5e540492c4b198bf217ac0538a9715462c643d892409293223c4a4487b86da1aa4479887b29712c662fc85eb187217546c082d705aa28ac52991eb1f7e0b2c14e8c3d1d4e03940768a310c8a226c4af8a8293ff27fc16b8b1895572bdc16b89dc81eb2f2ca808bbc814f30e405385df0bf203d4520854f21e203d405384af8bf217ac61c8a3e838f19146d240f581ea40242a740f581ea029c2578d47095e03d405385eb038e30f42fc85eb09ea2a5a2ecc57306d60cb421c9498895f03d405385f90bd6115492041c781ea1a5c05385f90bd6538455140f58a9e43c42a780f5220e131c07f86df22f503d605385f90a9e177c0e392050d2e03d20e3c62921e22aa2078d2a701e222dc08840a7814e48a4053854f21e24822053c4af014e1a5c902854f0baa1ac466c94870bb21b4c978924f272e02346358dc71e4a20648998773083e19f4210925909760db414592870212143415681c703e64f822ecc697272e33646e39147246d12be05386970a9e2aac88b90f1240a03d678e90c71da1029e902854f01ea12bc80480a6895f176407ad20501ea3c9c3448aab2456481425784f70fbe206c34b90c70d6d041608291271b4e07bc5a94f9f92ca3f844ac4a31805e0c3c43d4591a27e28c2257ca9d0bce332207ac54f067a16440f381ef111e03d461c85d51f3e12bc909849115563b4207ac4ed0c7603d27cfc33d08b63e7c2b680ee9557153c2ea90f1155607ac28f5259950e17cc64952558efe41c2929ca3f24830b64529523798d617cc53d5205882a153a8f3d01705b248a2793c54f21e23c9a819ca230506292a793d2411872029c2fc85eb152e2a8c61e8a3f094248da053d24124521a5c6e380a71da1371e66c9033094217cc6354cd9a40a330a1aaccd90be62aba053d2290d2e49042a78c390baa493c61e8cc306aa1284354836d0976479c053916c86ab48a49278cc3187a49047938c931e4a206c41187af0fba24040728355205e371a927c5f30c562aba915d22b0bbe17e44bf4b6fa49e2dbc5b0524f8942126c5ae524ba8f62832920c54f2482488c87885eb1e7549164d084971345490691185df1403490427a84f91401490662f84f713bd48f60de8152a46f1a5ca70522d970e13dc4d4522b9306179c509520998724824522522998722e542f98a449a8f17e42f58d4718790d5666183551419488e91189e309ee318a911c4f509f2281290ec6950d2e2dc2909c6950d2e2dda904c5e7173548162f98a9ca3f70554a1280b2a3ef128424d8c4a96df125c5b751eb83d203ec1504ea79d4e0a728f3c68528c2173a8c1c36d023206646d55177a3062d8a623d26d188d43b650482d7164511768769177137903d607a845c92db469c4b882d312d9477e8ec899505a626fa8ecc2d505ae2b5a5b2cb4316ca2bac4d551d5971212845b251d1a1e2153a8e5cb8b09ea2d9a8e4c0610539471e4ce84f9167146768ce8b6109ee26828d4d1a9158218ac56251a98c5a18cc5c947598eb24aa45f65167a6b221ea0fec6a903f93cee9698f3b18b9349e25f83dc8bcb46a46938a728a9f153c2f250398fda4c7a07ac0f52071451e27a8ed080df04140374e798a02045a5a9c1e7111d17c621888a48a9f153c2ea918f0be2451c73c8c3916a617cc8b351858c7e42d22f8c5d50be2463c2a745f18be2451c8c2518f8ad245628bbc2d715a9451e7df854f8baa463ca58854f228e30242fc8a5ca28f153c2fe85f714f53c6e28281e7114a01840da8181008a03840a5454f8a9e3c6c61c914722ee470e16c8b58a2ef17e461c918b228d3c6e8c7902903de079c16585690baa458447b454fa31e30e42ea85fd0bee128c78d854f14b228c4522917709f213c44c1815b1525153e2a7918f23861bac7ff51c38206153e8c785f70a9e13e427a84f1140a27ec31d8f4c8a9f17548c785fd0bee153c78dc6271e364a822a7c5f70bfa153c8dac98305ae28c28d7cac705ae26ba2a7c4a30bee17f461c854f148946a627c84f512f5469e16b82d5143d46960569114a33b13e494c518f8d6234c28c2d1851cf30b6473c518b85b228da8c2cc39147e17f45a9518389e22df28bec77f0b9545a616c8b52a2cf30e451b85f1147d04fe09c813f05e9458619a94f095572aac2f385df1a6945562b49241060a4c12555d15515553dce7b985f90bce2fd28acc34329e1198627b8660a2af258427551558c5218c45955153911e44f28a4cf5902a544fe2f38b2ca18f44fc81985df218e2a62819d033153944fe2fc85e7199212846384f739ee629622c8c5d50b2243d6150856d21e93dce2ef8a549e3b3c742fc85e718e213d46644c39a27e17947b9833b227e17947b985d51872147a78ecf1d0bbe2a6427a8a769e3b2a7427a8a7a9a6b))) (q (ReplayFast.packedGroup 6 0x18c0f5843f0d2e00240538f130852238c358821b29c2270c5e1889f0632477210dd1890daa07ac35884d311c63c4c35988210f3e206c3d780e501f603b4a808111174a2eec25783191f4a0a6c3d088810732292c09284690436385a263cba5177e169c525442981fe10a2226c343109d10a61a18d7f19d217c43794063814e1a5c0048f13089a1acc40d87e500c62e9c5e59281176d018e21f844d11c6029c34b80091e26131c21480631bed131e34b8f1311c622ec359881b0f5e389447186b310363ddc0318bba889b1a5c004843f01eb03fc78980a70c3611343ac8fed01ea1172226c0a701fe11347898bc9174e2f2c4db862b01ea47ca226c0a701fe186c789844d098d186e5ea884f0632465466c44c781fe029c78986b3085218ac2838ce91a5e0d14487929c889b03fc359881b0f8a03d45f0903d052a47ac5eb81e302be33a401840f58daa159481a844c801303d421f8697014e1a2435a881b10421fcc26380090c362f4487a81eb0c7a2934767928c8c37238c34b86b510421fcc40d87af0b2248543d788e30b22200c92585d121e2477a2c8d18901ca03ec07695010c35131e07a845b81fe131c19e8d0308b648cc36f8685086222942c940f5887e1a5c05386b5104203d45e58e3d17a103d605386972012002447188bb0d6a208c3ee881b0f5e4804a70859117c203d40b385468b23238c34b80a70d6a206c7bb85909c4b2f8407a81670a2619fa45dc6b5103626dc4de8f77136914160b3940e855326cc4db89b5055226fa247c971138617444df443f891e14140da92a5087d135e8b088a5117510fe7128697014e135c21f920526621acc40d87e500224a045f794e109e2056c5eb44d7891e03dc88484152552030c5de933109ad030e28281b5098614240619040a55306d47e74e25891e14140da8e25254b105407b8181221201140a592a18c76377a8eec63b2536527a0cfc1d9033d46868788bbe869314140da80f90986340c28491090692030ca0a4e258d2e029c35a848f0dae44c48d09205266247747128bcb02b64a760878bd6a40b105424751a1814e123c8988bbd0d2e1ad440d87e527964a8a898c505036a03e4261818107ca142248fc0f72311123e247861d81ee4624081461b8c7a242448f8bc31496180c2e88bbe891f123c30d80a70d2e0024359881b1fd61f945f08df70aca3c3418c861d09ad186e0538697091e002430d9131177a2f2c14484212552453e04691a0a263029c359881b1fd64814081461b814e002408186d50d66206c7f5914f011a2ef45e584212341123e24793971e25123e08280a70d2e1acc40d87e5091e186c5f0448f814e1a5c35988230fba03e424781031f9e056c0ce913117ad123e34b848ea3bb029c359881b1fd62eb490284d6820b0d0c082448f891e4772949c0a70d2e4a4c35a529985a62642949c59117854a362e88bcca51301446825285954618bc55748bf8cf222fa941c29b03b209027a2c62d1e8949f693889ae947328e4575896e99cf28f4673896ea4f707640f592a3168149c6142876ea4db07ac6bf5269a9e62622932c5692a0d49764a7910d10cd496e7a0889a961309fc584525985022b3a927c6b310361f9478683190aca18ac7f5861d15b51d560fa8754a4971a244b88a512172287a2d3c56703ea0d5c2d34ce789ee47820cfcce7033d49063149342a46f18b43148adaa4571bb46cd52298cae3bca90acfed29c218b456d521388ba1d64a4889bca4130e146ba52058c56453a474c0e511d10aa621086970551453e2b292cb131b0c6430e454f85aa0b4c4c6446fa18e153a154c567229e0d5c2d382a908dd4806053881b17862f9c27a8f7717dd46d616a82d3130d43d656789b7179242e631694dc9aff43d46bf48ad915a46d2136c0b7217100e6136803880231ac400846638a16198a6dfc69b1b7d20d634c8834a27f18a489f48bba2c222ea0fec60303f9237e31788dea14f181c8534f8186123e028b0c56d22c141e6344907899d310bc67451d189de14fa8d0c4f5234144ce27a91329fcb01647f2428989ea0a228dac507242945ae314916aa173010485c4d8d8d0a36326c5c0371b1520d62f7883487db00841f6435f83120d7a8bdc0c12a99451e24e94eea27f179ca1b48ef91de0a6a6ebcdd70c5e18a45c9461d8c3a4ae24f4c9e90942126c4eb511d85ae2bea712c6d7294619dc712499d933a0b5c55a5107882626ea863cacf05ae26da80bcbe5178224045e74f778842234a793cacd05ae26d2792cf2515b20b5c4e04f2585a60b544cb4f1d8d06342a768cc4b021e315a6ffc10f17b510a688e84291e2107ee0fd8e009b8f10cc44d4da798c213dc4f04d8183b20a6496785849887275c2798c429a8f351c27c84f11349351e5af84f3134133664de84f717c130f64d484f316f92d4e4de84f317ad2c665b184f5170d26ae4c384f7157d25265b384f1170121ee95d84f5256921be32292008b2334445e0454f976e52444db433f89f226da197c9ad09f22d9a0fdc33f065e03bc44794fc81e31a2437c8fed0fce19d434a86970afe2dc2053c1fb01e2029c298c2cb248d029e07880a70a9e14c416b87b12455153e8e881fa868325d416b8a2281e307ec053854f0b2218f42ea94b103d63dcc2ca82d5068203c4915459183f6029c2a790f11ee60b4c298c5910bbe) (q (ReplayFast.packedGroup 6 0x24192810323390aa60538009003603d436986d7020648b44d58f4519cd03d607a8325233a2c6434882a8864b4a5c07f8f571e2103d627686b901ea206c07f806f0fca48b478683191a5d03d635c881b1fd61f94369919d163215944c68f0c8037002405386b1003610a421f844b01ea475c87891d50d263fb4316832481eb0024053801b087e112c98b91e08037141407a8009014e197c744801a8cbf03d400480a71bae47822dcc1a1281d141607a8009014e4a5c07f8f571e221ae48f088230c5646a43ee8b41170e2dc403790f9135103d600480a70d621b5422580f50a0a006c5b791d70b72128459f82d5134e03dc7e7879f23d64e2414e812b0d26078c49691d48b731b5459c82d5134203dc7e7879f23d64e2414e812b2676078c49645058d72206c3f28505167e2e1c16a92a32796269a282c6b10d72206c3f285b90daa141432f867705aa26a446984232456269233bd1eb1fd61f945a0927b11a60a8420f80ed11364c7c5a1465fa29e197c33b82a902b62df22dccb3916c60b5495193cb1341141635c881b0a0a16e433e82d513523ddc4d1467d96823ddc59d45b9811a453c379867705522dc2282cb3916c62d7416a869505522682225c103063d03d694b86d500de03d2212cb3905aa2682192d3c5157d0c7e8da899c81eb002405380f505aa0a544d189a7135207642dc40f5a64e402407a401ba5562d8a004c2d90012006c56c8697014e295c5fc86311a550a266d384f509f2280a00dc43f05b2006a0edc62f15d5006e004801b17da00243ac89c117f218bc0a98bc109f24ab4225415381fe130c87b8153208d006e16c801a81a3029c413401b80121d645f6801b13822f9427b8697014e1ad40688bc1051218bc5fc40d1a3d603fc94b829519d22f3c0f1803102be37fa00dc9c117ca13dc34b80a70daa47ac52b86b51036206441187e50f5e1dcc3ee80d1178212848958325063e14145e08be511da405c4808447083e19e433e84250b0207640ed82a1003603b40fa889b17e5034628380ff01a234ba225c697014e1ad440d87e508964ebc2c2444b8fca1ebc2bf867908951d6616c846f00121d647e18bc117f21a5c0538be509421acc40d88210dfe02348998679033e247c5f6419f8fca18bc0cf85808eb300245e7875908de2f923acc0090d2e029c24d86b3011a01bc5e086f3884244ca257c43329510e660228d4e80130b6400442a98c561e7a004c6f3095e0e640049297014e18ec34b86b10d6a206c41087af0fe60aa435490f10ad23d04343841f086610d445282a123ba039418c88bb0896425c27c89b88de712bc1cc80092712079c0f786b1020623cc0ab9161028a105430844af801212bc1cc92970d2e029c35a881b0de6484c5de46f38d2e002437992970f424a4a379c4af00124a5c1cc87590d2e029c47186b51fda200c688845c895f0e646428ad517de53cc5294399887e0e62247c4f9091d0e6600486f3014e1a5c35a88210dfe12bc34b92970f420e62379c0a700124a5c68186f317de2f8431489888de71a5c35886b510421bcc94b88e30dda366c683842319b2128471e8be69a0f38f45ee4d03814e0e6634b86b50732208266cc6b311a6206a4c4c6970d6a206c7f591eb26f64c7c5eb8beb02be371a379c91f0d2e1ac42378fc30472262466c86290f3e48ac379479f8d6a206c7f5879e99b32f9c5f784a1249d262635a88210dfe206c3f28bbd178639140cf92a28e171c2c70d48bb8d2e1ad45e186290b4d1e86a76841500210e661cc8bbc8f3f15944c691948de72f845eb865f8846453a30dc3db21ad17c644d86108b4f208437f93428b2306d407b90e722121054a6044418c561102237c1b50cbd10fe0f591eb054203b430d8110818703fc88480c28767141c1a181e703de0072004c2d90011086e35889d7093a341a0d7cc4d093a3022065c04521b6096a031c5010986018c22f83b30195002634b843f001206bc2f880a70d6a206c3d7821b246e11bc2c885a709f2227ca48950106320b5c072936f0542079c281863b0dc2015c0878ad10792148a2d3cbc3159a53cc5254591938649a44b8448f89e226e2154c5a7091d086e2c886970d6a0aa410d863d03d615a42c991eb054203b430dc335089308b4018421b90421fcc10d86f2855318f40f593310d2e1ad440c87b910421fcc40d87af136e26d415484210ad2164c18c84490541164634b86b510421fcc40d87af099a186c2c890f10b4f48dc2d394911006469c2e891d88b2307ac31e8ecf0b4e13e42c886f397a24a34526461b936e26d44e18971091e125c30194b113120a441408ed48be3130c28080ff2249169e5e18bbf0ba2292a263d4e3208e52b210dc8210fe6206c3d78697098e13e4a8080e52311032e28084c308be018c0659148835f086c5e581af177a029c34b84970d66208437f84afa4822fba10dc697014e1ad441081af04360044a7683999c7a2f0a10dc415001106be004843f098603fc280845908be251434b831901fe029c8ca8b53208e054c3ac845d1fd9054e0f182a080c7130c6a28153029e10c40d7811e80130024789843f0d2e029c34486b31036208c031842911c6086c87a8399246e3fb21cccf27220e22ac42c421b8d2e00240538f130d66206c03184290f5e086c5e48bb703d647ac15080e501da3c1c18c81108437) (ReplayFast.packedGroup 6 0x63e9d3818e83f307e4149444b88963b720a3c455028d0bde27c84f113f9051e165814705ee134c72681df0c8a3bca17bc4d31c9a334464f85131dde41d47b6414785961ba409f8f7b0b7e207c2ea81d90cae0a742f881471fea3bcc67f8d7727ce18a417b8751184e2734033886f184a1f7c0f582d715c90bde1c783891dc64664775414785961ba409f85bf1f6e0a74072881f0cae3dec2ea868f091618a42828751186e3bcc67f860d03d6051c17b82770cce202485c87df1392257c4e345058c5216fc0ec8f7b0baa1ba4282849f0932312432180671f4e39448a08c448a0b3dec28283e307c206e2245c2cb0b7e207c7bd848b18123fec6fc8ef289170b2c24585050b161832245c49f0932313217ccf8721a20be20c7cc8b0a32063a0b4c68b0a99018e031816905963efc30e849105ea339450c8c770d26122c923865f112e2ac459982d70502524440486f319c21d6c4b146f38c060db4354888d250d122e349861d05ea1054165829d19ca336c24882cb091633843ad86570bae182c77c448ba85e03ec07682cb06da1dfc354829b0de6407ca2281211b56122c49681cd1b191bce7f194bf22320822349cfbf0c3a0bd463b8c9d09261a4a30ec2cb053a187417a845509760b2c3ac84bb06da1bcc07d80ed285e460ca308d8d11351d663ad92288de73bbc8b684331e69187681782f5193a039430e8693882a333a30eca191f7e31dc21084f922b6111a17ac2cb0dd20a6c17a82f3037608220b4c0631f7e05a430e8c771d0e19f622a8cce8c3b3efc7dc8455084b109460a8c07092630a2212c4251d8e125464444259c9e31820b4c027187e3394165861d02d2109477841698baa0b2c0138169143231dc32f84f90d1a33949238b3305ae466c1408ab08c3b0b2c0b4861d053a19de07684d68c3b0b2c01381690c3a225c37d86108cbf491c97c461d804e186e22a84d282d3009c165909b255e009c61f8a1918ee13e484d8e3b19b6482c3ec83210596184c770861b096e333c1a4940f02d236f230dcc3f18ee336c190909b1c7613e464e84d31dfa42443d9863f0fd22ccc2c281dd1561009e37482cb0c36009c7bd461b9f720b2c09f881f0b7e195c779860d0b163b9c282c5051db917c609a91c48a0b402ca4a844b9ae20e147724441884224d4417413f9f8a1ba409f44258bf62ac21a4c68d10261fa4190857f0cf244b2031cbfb17f20d2403182cf0f522fcc32b903f084a2f942208bcf0926144c5e08ef71eaa14aa220cbe51fde2fb452b88350a7639940698e48884b0b3c3d48bf31e5e2d1452b81f51d3e0e566c2829a80c70d245d8806317ca127c24c8bc1252e2f3a031c2cf09223cbc25a8f99179e12545e080ff00c50d261a482cf09a21ea41ca434986921b9c16784cf0d961a8c1cad03f24510d265d88bf913822f9427b834917da295c2fd82cf0852491c5e08f2515b21a34140863123350d265d88bf917ca270427b85ed0c5e0cfc5e0920b106e0c8479c879d0a1a0e541a68f9d0a2240fc5e78bdb0d4612f493f433f859e3ef2197c6ad096e046c794432598b213cc4f1401d9bde0d0c283863b2826476c027801d29c601220cfcbbd092e2f2a07ac97909e225d2078c9b509e62ee2037c33f176d006e4bd84f315150026004801b00de03c407a8429065d03d600d800901e201bc4d680a70d1240ac40e843f158a1fe45cf40f181e2002400d806f135a03d419784f3128a2e0207ac01b00121a445a2806f135a0b540538dd71fd903c6004801b17162d1403789ad09ee06840788b670942068427b80a71e0a1ae2078cb8b014e4a5c1928b750d2a42fa037c009003601bc0da80f1069203d44a480f70e4e186c30e40f58012006c0378b9f0d222d14053846f158a0b4c3188fec81e3002400d8b9301ea01be004801b014e2e2c5cf806f16ea3f0c5b391cb094203c4562844b0c624782078c91f0012006c5c5806f16ea3f0c5b384a123962e7c5c980f1158a112ca2781dd148503c625080a70d72453c40d88210cf21bfc0cf406f8012006c5c5849b014e1a543598103011a01bc3798b6680370024053801b01e2109422085f10da614146a390d708660ef437d8691216e3fac9358b648be3002407880a70cee141600d8441096e03c435881b501ee4ed49c485051e3600b421a85f122c1141620a801a8883197c078801b084a002433e80a70eb210548e3850516d22ae434984408eb3471c369918901da03ec34881110d6a0cec40d8b4f14721d6427c84a324f91d665b492710d272d7424e8b4a8cfb197c0788009014e19de21f831f262e209a32fc0f10036187695085908a0b13e4922927d12dd1106141876e884b10a407843499f860d22078c009003603c4212850508822d8c27c89a88883002400d80f1084a141405386910d6a208436b861d09f21104a7589ae8c3b38f45b445058012006c07884250a0a056c8bb450581ea006a212c4ed0986251473c80ff08be0c642128c3d1eae35848a38b6d09e6268a212ce79082a030a078c009014e03c46eb882681e3002400d861d0012006c07880f50a0a109230ecb4105aa0b4c4d4846f1581141634887a081eb11bc64240f18036130c28080ff08be0c6473c8009014e054c7ab91a901860c7c078401b81ea006c00484290c3a4672154c9a709e62dea07ac01b0012029c07a82a90036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168e84584630b45202e2b192f6885f1774405409f885e027a262d0a70989326e3168ffc991b13c491d4c8b85aa3d92033c62f00cd313e0cc8532987f043c625492d925a3fb261ecc3d0bd64e6261eca2b0bf22c9a61dc6eb096e49d261bc42d223530a605291191a15309e1839156823b047415c4c0da06629ea5fcc6411c4d24f68d89080896710ac259893c97db46dc87182b4857b437c15e4a6f94ba12745374be7833202ca1d8c3b109a52f965a282a083031b840c081b50dd92e4e1028b92973f477c792913f10052e4e81482a10d6200241ae8d6501da03ec11a8307168a22dc6f083090b5618425b7c4a306a12db62ea8d65014d2bbe577901a8a2b14549424b65914a0d725aecf2b21c6122241dc57110752bbe83d8bfd20f62bba5a7c1dd17e12d1607680fb006120a631888288fc71f8c9514b3f846e3caa58cd35f19792be6346881295df0a0456e4ae58c0652c256ccaff1616124c5904ac58c6218bc51541bb8c0606ea1a5c1dd06952abe7a9835c889b03fc089401d889a007253cd24d18c1295e6628a0f03422fc207ac0f509e613e45384a39a05a2a7c544849314f9279e33b8bd51fd9278e19e944c90530a0441449df8baa364405343498bda0d224e6ca1909ee333a406c631101927060ae89b5845223124d5ce3b0c563a824d3cc7709f228624d1d22707d526769d986f8931b1a345de4989989e31cc1ab8c0a92eb3254636890119890f461e8803092c7326c6398493199525769f180309293158489d43d192c20f424a3c255181a00c249ad4430ef106be0d784970946305a496c675069510362068730864b0c9427c84f113f519de33b86310c662fba33bcadb0c5e2b5232fc65f0cee2b72469c237056519de32f8676846f02b411b480d85a62032465c3e51ebe439a45dcbfb05aa2862031c063166a18bc594445988b245bc341895c911b141c807484b89e213e44f34837837e434241ad21f07d50dbe1b787308edf10d46ea47519fce4062379c6830d020c5a33bc2d513350f461e88316891f191463c4367861a0d9c39842f785ee316c27989e481e3123c078454f8a9e3c9a32fc2d705a627120fdc88f03f5149e37386ca86e717dc8f0434b8d1648d219ccb3305ae286217ccb3505ae286a178d09505e103364ef82d715f1018e318863319b9009e16580cd08aa009c7dc8063285e009a031c06305960ce444383fd0a5e0be420e86db0dba03241f54339804e018c1b983390596434417843398cbe018a0e8c58b0c1d018e165902900c607a419c802703a20bc429390d080c70b2c031829c83a3009c7ae883505e1018e0e886110cee40a47df81d10c220b2c031834b105a1bcc37e813906720bc2031cd311b0a076430882cb218620dc6f882a30ede212c44686b9103620843f280630dfe4a8c3a8488d8946535a425cab314fa2a7c553875b1e7120de12590c286734c947c341d1804e1aa4165829b053a014419c81e703a2073485e4339867203b444d4835853a048409c848c8ba71aa43bf85d2903f15ac31a89228dfb35ec37e8d2109151ece2b8879e8f43212c68c479f9e820514018479d910e48bc6f0439781b20e5a3b7c1e929791456315862915490a8e0088a6c804f009c07b82cb0a2a009c1518f672879145601391bf0a2a009c71691028a2b009c16581b30a291d661fe841c804f3efc0134751a4822a92379c01114da2bbc61a8c4104be30ea30ecf83234637822cdcffb1dcd166637488ca8897141c1f543cf8a561d42179cd15089506b60d6859b0b3a3baa0d6ce950b323a7a013c2f320520b2c14e80ed035a135c5a88026835b0b2c0d641bb9f0616cc6f041ad8ede18443ac85890b0e07bc0f3802711ee08cc30e81bb035a02cc32983cf0c4918763ac81e703de161c3b7861111ee1e740f586f30c391e7614e91290d56262a379c0270de61dbe01387590b0e162411986e9053a162c0f781e711ee251c09c81bb035a1b2c0598683079e248c18b4759804e184c16694de8ea3121c77746f3a3de134a10ac6f324ce352410a8e7e8de73a346ab8e768c87014c1a545b7a92a16dca46461b8b161d422f8ceb91d6e0e146af44259c5e0aac74d4027804e0bce16580cd819a0bbe067871e828f4dd464e8c77092a30fa031ca9b155e29e49068aa2804f115481482cb05de0a7407684d7004e186c16582f30c3a0bbc031814721361e72179d43b01da051c03182ef004e109416584d721363bc2177c0270c360b2c03186130c221bcc30e858b0b1207bc17982ef0c850bce03182cb0be20bca379c2cb0de617c41784063828e0b8435880628c370b2c01381470c36115429886132136423a30dc2cb0b7e3dec40f81eb0c19009e013861a8ea332341a540278922009c0a3d029028e1dbc3a8879f01520b2c3ac479f8ede07bc0f5858b0b121e7c3d086438376023c0de82cb0c8643423d0c1470d6217c230ec61d05e11e7e0a386b10be2407a3cec1bd09a639341658ef08edf11541658751028e51d43acc0a70d6242223a8c1470d62186a379d43b0242419215dc6ab02460aea349c24b2699197e1fe8f86819b0a8c023813500ea033480f4405a1963e34202464387f6421c1f545b78b6e432a30ed0531aa917c630981eb1c2a02c422a8f868a9b3e2c9514003806e00d40014505817a069a245c6fd1ad10a4e342868322cd) (ReplayFast.packedGroup 6 0x4bc30893d31cc504be5358a671cbe33ac25a8f991a42297c9ae85d5146e191c2108e650416468c7258e5d0b3e04bc15388148237397c08d855914da1a8c293411b9af6046c8494d7b804e35ea6bbc2d9149135c66b88d7707fe35c26bdd18b149135de23085371fd214ca6b8c5131cc135a66f083d51b21344e396879108d20fd468981c895fb2bf4142828115992bf657e827f1785358681b86fc9aaf2c245128a4d05062a1a584cb0924b22f426aad00124de2bb269dce67071634ea6a4c1f5132935163738f3e9a6b140c8074d2f846e0582693c63b1e792c261428b089a431a9c2934d079d2a0fd474d4ce981fe53fa356c29d00a2079c35688da994b180436443d187a209fc7e643d194560a0c552436783de03b4484858d03ce0d9c1e8873486cf180ca2d83672aa63782356c56d023b1ab408e8030993718f42b781e50b25140624d92b6866f14042619153111e0cdc22b4c3d8c76464a5f6c63527852f965598631146503be077856f22b12e662b3913481df45840778df296df33ec8cd49e78792279a57dc05500612a6e0ad853c94f315ac1464a2f8c62178c3238a2e94df18c4517d1b91271285e9b28d90940734d43188629145d279e21c84ff282213aa4ccca5b05aa26124cbcd310c263a0a4c8d487028234c239acbed0d5643ba083c735020e45aa4b6c6450fc504fe09f8fd28cf344b433c8de68def1bdc57a84f91321248e2e1855283ef18bc0fb491d8c9a41821a4c62f069119ae3358da48fd7191c8e7404f8d3e191c3f54049809e0122465cf83123a0faa3f5c51320c1112e024844a8e7b28a424d8a248def13d437b45a39f561cf22acca6f092e128c52f44839b32388a191c637079a103c39886851a8a458a145c22b1189050608d8141051504ee31c831321d104be3f7883d0b45030e7e180c281c325b42178009025e124431b80650a161ac42bd81b5082a1064008861301ee4edc0c088cb00ea0f6c37e814b01c2065c12a8922825f0194097846f12d904be217813b12da01940da82910a6e002431b81630d6215ec20a84190022184c3f58ef11daa39cc06080f7276e232c03a812f02964e248848483213104ee4b68065085e002431b85591e9104be37e8f03025e04ec19183211c7e3fc4703496d885e002431b80650d623c7a45fc3cb00611cf65dc84ef1775122e8fb8a78885f1ec4032441b87960cb42bb934486cf0dac1b34413846a00c21e2d3251ec10df63488880869719343f142218c660d2a032c6b10af6019411085eb23cd088635880650012088411885710c6e15ec21783c50dda403c276837d05b240ac40c8f33103a1a444f384131aaa44ba1e2c06500120884118842f2056206c3f2848b05b21ac4032857b00120884118842f29be08d411994612056206c3d787e50ae219dc1e280f1104e44bc2a7810f191a2dbc863850d10b252fc1b68653083510be31b86b1079a0404738815d119e1bb2110c065001208c435880650d221ad441087f300120884376900f09da0df4217806500121ac411086ed201e13b41be81010d2215ec16c89e686fb019418f8d20844308841be86910d6a206c3f282d9091715ec0328009046a537c18f8d210da60f146a3422186fa019434886b510421fcc40d87e50af6002433b822129be08d41e280f11fda10be401896d085e477a1e2c503052a130c8238d8086fb105403280090c6e1ac48c8868522c61cf488483c50aee0df435793d50ac20a4434886b510361f942bd860b002222fc16c831f1a421b4c2bf83191c46152c6f5804509163ac245fc065001218dc8c885790aee1584348857b0cee3d1c1eec1d917c908865a18ab51b5228d20a2c3dd097e352204dcce9085a088404d40658af601942f585f3014e47bc3488983153a13dc0a286b710363cdc1188c3c828b2a742508cce80cb0194815881b0fca265a032c8bf1a5e11544cc8fbf2056206c3d787e5051226b416591eb20520a7475381d901ca280c0328c751da237f40a28c6e80cb4dec2508447197219e40324a0390421fcc54d8ca5199a10bc0878cc7028a32224d6c9c1004d266622a8b8b13322e049bd8d06933315ec6eb8027059640a475381d90bb240845cc48bfa056206c3f288bf132f1bc495145a78b4e40aa45fcfbf132e2664697857b25e2115458e84f70d222bec25082cb20520a740ec80e5117e3d1a4ccc027132e15ec69792f12056206c348868b05ae3cdca6e949109e626b42b29171133229ec5498d27153926b6815881b0af634bc978899705ae524434594dd1e6e009c22a92ed1eaa31824ccc6911935265e697902b135a265c6888998935b34bc2bd92f1205620643dc88210fe61d8434886b11aae26b44c08a17085e0774740828114223d1c11186410ac219e40f994bf13de115450185130936490a6abc6911a2245c44c14c9b8c8a326a6aad28f0c8218941de92c09a574a3c5fc920685530aa427b8d2a9a930f348598d931a8b0664a084d2f8af62d4200dc01b09ee4b52502cd2f09de13cc5024d2f994e13dc4fd4d2b89de2692690d02b10364794413862f158d34662168d15851a458c32093e88827441c209929896df0c845b74d0ba23a27820a2c02d0289341e7df8b66883712dc246841b023202ca681ce0b0d71252670d8949243110be323842e99cf40ac4108cd98dfe4c1a667cfbf14f5)) (q (ReplayFast.packedGroup 6 0x15ec3458544893308345fb82d91bb22e72155ccd7155a08345fb823119c6521c670875b050a36b41bc42118c521a7428893bc841b200466b8aad09320bc45ce8231041a368430588430eb6195c0ec8eb504220a8415581231c81210e5568da1093208c4670875b0fc5200629884999f7e1ec450a8455199613dc59782d705e22e74639868d004e2ab434e8ce30c62537441e854506761264670875b26a6149c28885d5196e16c60af84d6893318ec50a84f70d1a20c43e5856b0a7a126465b4545955a338c1408cd703ba205227dc4fb0a4230ea24cc5111f522fe483042f186ce50ec15f9439236e1a4c178442789322a5c213897d09ee2a9454185131002308224ccaa5152e2a0c6108a971506124c53a85451f7e294a213ca971506109c24d8499154d109e5528a971506144c24c85b1038e36949b58aa30c822a8400383bd079a2a3421388fa8b632a9c5418a97107e20742d84545907e20745418a970a8a25f424c85b1154d151642187dd0a2613dc0d0854289332a5c54185131832299424c88ab14ea2a9461088430fba15140ce94e89843071c1188aa291573064532823111562a8c42181c7154930661188aa50a26023431f8aa3115a071c53a883d1086108424984f50f5e1f748ba4c178d3619149804c158c524ef22dac0bd20b909d62da82752365304e23183811b2a1e5c3df84a898234f3c03f4c09921253c25d9c46109aa14aa5acc10306cf0afc1b394de969b37648774aed857e1cd21b3c2350c6a15ac013943b057e50e446d80dd116e37641b34a6b897a082a52fc6e71e5924e6318893893a735946c8805503ce1eca43acb4d10ea274c16c8dd916b121d61e78c41004e2ecc16a8a5f185613dc6088875104d297e1e78c41004e2ecc52f8a6b079e31040138bb305aa209c27c84f3181225146104a6b982221d65358c33108a08c443a4a6b879e31045358027176640ac4108761172627240ec8aed052209fc16c903b044e10a45ac81f300d250bc160829d056a06bc093940498230f3c62080271766297e61c91c292a30b3c4a84923859e4ddc2e2892327b620b2236c6a30c190f3e52f813f17661a9c1648f2f0f6e0ae40848bff079e3ef460443cf9856094c289869b092610841e7846d02b61eec4e987db1b112ffe093829c974f4c648db4b4d804e2eca52fca5f16b12b863518ca494bf009c16c8bb2939307ac5c9425394be094c60989c9182217746aa829b03b2537c1a58c14939335549238ae1004e2e9c1698d5504a64d7416c8b4d05360a740f780dd236e2424a4b8dd91f7a4af44e48bff183213e461c8fed0c62305a6aac2c11aed2c26326931f0ff60adc3f894da84a735545848c17182218bc6c182530c8208c460a83791fd620249d48a5e9b07360c5704dbd8c6617bc49c4d839612304431982530c82009c52f8ba703ba305c2f78d83127136aea2182229613094c3208d7714be2c245708dab18323a0460b4dab8d5615a430082c3053632940f381ef26821b6c4b4858d1f024dda6c1c2d3101235c63b28770905317e44144b0983d652c43008b93183120eea30883a92bb029c73445c98c52029c9c542539aee009c5d38a5f0d5635c44ae8c190b9218d45c98691107607640f98253182d25766b8802714be0b0c09d8ae116120a444ae8c1103ba39ec6c0c1cf28ae07c24aed0bb209104ee16185710d560a74117813b0b8a01444ae4d71804e2e9c52f8c151b0235c43008c171822191417693b89ae3297c60c8d7115c253cc60b4d81982a360460c80a72056206c3f28d831822369e9518d8d83b208126c1c6ab004e2e9c52f856929622e4c2e58ae103b207cc9734d81804e2e9c52f82c3182e0a143228ec31df20a442f794b1182135de5a6802705b22e9a6b8c0271ae208c40044d718d6208140f585c9982e306452f8c110be60044309902b10421bfc6b886410c8e19146098c150ae21aac2e585c903e63e0c874863915c20a040ee903a9ae318bc2fc8667050a35560138ba687a30f445f78a5305022b5258acb1504fe2a4a10ccd5504320b9a0f6c1ed03ca00c2001c00300d9083e02f807907de405201fc1c3007e083ca674d698c0252ba69ecbef141a06846614d3b8d224b32695c42f0011348665b8b8503ea2a521c1cd3b07060e4469e4ceb893648824cec62f13392db631b9190902b18c416b8f428b3f2b94013459da3f252da293c2d714dd12fe2b590f10c76103c398447f8c763b2223dc1dd148d044e25f8112888b11fc23d8f84883f206c40c87c51e6634aa105c6a50d9907e62d991a2815b02bc05080ad21820ed40fc411b8236082c534411b823617542ce8a6d14d618a42d3420b804e08c4293412f804e35da08dc59d14da398c61c8a3705b2046c5248fdd14c5046e2ce8a6d1cc6029c0978c390ae234c431a858d0632046c2488a370d2e1adc40d88190f5e3ccc1058a5d09ea11141a8841f1c6e2982097c59d14da04bc533420b8b3a398c8c78d30823716745368e631cbe046c1058a63094234c48c78a5c8b3b1674267811a8b3b298c6b88a5f1f72292416c87b7146d149e5248a6b052228841418e52854f4f8c3b788a48417299c08d8a631cbe29b424d84a114be29740978e630c1e2e4c2c58d82825f175461c80a700262db46c28d691b22392c827820a82373ef408d812f14b9082e2ce8e5c825f) (q (ReplayFast.packedGroup 6 0x3a5c30a83f107810e7e229852f060a51c41cf80530b8216ec83f8471088902066a78035010115566a78035073a020674a91ff0716014c74e80bb010239d411c858b1a090e761398e9906fe0e742398e9303f20e4474e4273871e0e4c1c48e931d3a0e7c74a40a181a6392c0c387090e96034c72580c91b72035474580b5014237a40b2907281431c1438880d71d3e033c6a780c91b72035474580a104c7470405d823904e639d2050c7050e22033c6a780c91b7203547458e9704c63a5405083a3073637c474990d324ee02ec11c857b01bf4a2473a40a19d2e098c74a80d71d3e028401680df1a3d098e38180cf1a9e01640648db900ee034c72580d51d160fbc8bd40a18aaa1c243a587050e22035c74f80cf1a9e034c72580c91b72035474580a104c6168c29b8e330a0a21d40b1828302c2434c86b94711d25098e6cf839f1d26098c43a45a39d32035c74f80cf01a6168c74c8e4b02a2298c24085e58a763a6a2d1d1a303f2094c2e086cd14c6126c53645558b46188474b85e50aa9188606b8e9f0b460e847c19571110d17960698e4b016a035474580cf1a9e1c0c02c826107a5173ea6687048b473a540678d4f00b2034c72580c91b72035474585a307de341c74b854b0ef5168e381807722f50fde68981271c31035e0678d4f019236e401a80b507ee173c8ff806d01ae168c74d45cf8b9e3a6406b85559d36152c239907484c70a0486940d781aa3a2c13180cf1a9e01640648db9006a01dc0698e4b016a0fe40c490430f461c443a28fe501ae37a40b28e1104fe068a06bc0d31c9606240648db900ee033c6a783f9016a035474582630b9e3a641fb8e9300b21f4c38390eb1d3a0ed42f291ff0c4201440938e190b6e118423884770aaa3e1406b90cb006117966cb8d4e8b9f0fdc74980d51d16098c0678d4f00b203246dc803500ee034c72580b5071e17fc38185cf1d360fe40c487a28b9f033c0648db901a6392c1fb8e931a9e00d41c785ff0b471c0c06a8e8b019e353c02c80c91b7201dc0698e4b22f6028405183f31d2e139c4678f96888b4f8c31143f781aa3a2c0678d4f00b203246dc803500ee034c72584451d2a0fdc2d18e99071217fc8bd87028b47111474a83f701aa3a2c13180cf1a9e01640648db9006a01dc0698e4b016a0eac2e785e520861c443108fe5006a367c2c585a3218608e4040462180ee353c01a92491fc917960698e4b03123a6c2a590748b9f034c72585cf0312061474d85d388ea38622e7c4451d2a0fdc06a8e8b04c619040678d4f00b203246dc803500ee02d482187111fca0eac0678d4f019236e40698e4b01aa3a2c6cf92490b1601542d1802d0ba612f430745a38e3237b46f4444581aa3a2c13180cf1a9e03246dc803500ee034c72580b5014a0e6c18294711f2a1184222839d08f211c474d8e1907f206247f285552492035c7c28afa888b51c41cd80a5060a3e5406a8e8b04c6033c6a780c91b7200d403b80d31c96168c86a8e19088a0fcc1ea8e96888b06142308305016a3f942aa924901ae111457d45a3819e353c0698e4b1d32118406a8e8b04c601640648db900ee02d40508e9b0a760fe40c4905d0fa2058c26a8b5c8b3b2f1c9a742158d1618bc41541078aca041a01cc215076200e40ad82d90b45085610a803902b621ea2a2c6010d850ec63d8803885130b345038026842b376401c40cb8d4e4b92039c5cb0b9e102c82d4039a44600e432089f30c8e19145008f63051100e601c82151e76019403984ed01960a241d888e30c421bdc91185e51b7a17bc2ce40cb8072085479d806500e613b48ce86370372032a1d8c03905b2467210ac2150c7613b41d881b900e50ec64f99223076219043228a7905110ec64f9815f0762008c27ec8a517250ec61d884ed13e618ec0af86e11212164c4e48483914a0f2402b43b193e600e48ce92230d3a0cd41a3890f0dee20a42f2425982be14f411a834704b1085601c919d01970b6447140398196280491186d3007201cc0f2cc3919cd032e27e803900e630e491189f30da6032c79d943903b21a448cb8f4706321594241828881971794355803900e630e491189f30c7643c42b4854504ee0a0437b8eb312d2485c64d81e504024a9c1d88e4d0196085227ec4fd0bc915164f986d327164c241448641079a43a227ec8e3007201cc61c922313e61b4c14286ed271604041444039a446179442191f511c60a1427e8f3b0bde0b0c2a28ec100724302421c2c30bca13f479d92230a8a181442180272446179437b828109fa3cec0ee86a7052239ec861827126ee188c2e194969087488c27e8f3b0bca13b431088e304620a2432293ab277115162f786a71402210c2a286f69087097c50045458d32158c369823116120a2227ec5e509da27cc31d81b909fa1b0c16185448d8718ec3538d4121e215a41a3868712d22f1c69b4545a446238c1428a010c8e178c77c905f1d8113f6276863b0dc21a9c36086c3174e0ada24cc6a705861b248fe8fd485571a8c363420d855610fc10642ab99ae0834671862f05550ece21684fd013e3eb4487420d893228541d984f918e608345fb82d91b962e721d9cb2f041a2fdc67182910766076414d82d905822e721d9c54519ae08345fb8aad04fe126450a82d510021a3467a8ced18e60a641d948018c623d0a2a2c499142a) (ReplayFast.packedGroup 6 0xf6c00281831d26005c1bf80191a9e04f41dc83a502463a6474e8e951c32119c0648e750afa0bf46dc804106521e1c3c8911306c23a7c2cb8d50819300646a780ff026a392c00b83a51d2a04f474c81231c32119c1dc8e9d008e060c06480df20ce05f464f85ef0bc63254878896282fb1ea47bd86cd0d0253c40be81b1190e06844f641b18bba178c69e417d979a17745e540df92ee28e45408f7b03422932064cea3253e53c44c894870526496a00cc01701920dfc6dc8d970e0a1c4400283fb010200640c18e93002e0e8c74a82fd06fe365c3818791076a3a646ca8e9b002e0dfc05b81831d2600148e09279047215ec13884d8819303b40348081019237c41048d08819336e400283fb0306005c1bf80c900a2037c2bd91c10472341206fc37f1b2e1c143c480b71d2601041bf927906560bec17e88a51d2a2a5c1d08e99092612845418ea3154d03261bf8db91b2e1c143888081003339d48e080bb04723a2c82988b4800b001400c81271d3100660c18e93000a048c6a7803b002e0dfc00c80df1b7203242ff839f02fa392a064c005032e1c143c480df1b72006474e808101fe001409181830922005c1dd8e931a9e00ec74b82ff06fe03240d888631ce9032600c80050246060c248801707760ff406f8db91a9e3a4c0b1817d1c960d4c0648e9a8363048c06d92ef018e20b46f88369219628e4353811e81bf006474e80050246060c00b8d4f1d263a5c17f837f016e470493c82390af615f406f412184ba02ca00cce97002e0e8c74a83ef03063a4c00281231a9e00ec17f837f0242392c2ff87030f221e146ca9239077e2ecc74d40059d2e060c749801706fe386400283b507460ee474c8e951a9e119c01d827324be36e43cd870d0bfe3dd472584d503220062002ce191d2e060c749801706fe3a740d88e99000a013402380511b72353c73a8d090afa49da0d8c1831d26005c1bf813d0742353c74a83ef036209cc7be8db91be234240bd80c68363005c1d08e9507de04f46a78e9d00f2060c749846108d23a6c1ff826d0362392a136c3ff00b6020405e8185208a1c0c086c7a304ba2f9a002ce19002e1244002846108ca119c74d8e9507fe0e940d88150800b386474b81831d26005c1bf826d074a3a5492f87930e2200140b1817702f6392c6dc80411af1001600b837f074a3a5492f87971f2204d472581851b8604341528005002e0dfc92f87970f7e1e4c3c481831d260bfc7ba832909aa019415984a903321792136c4910306005c0408d4f07760ff4136815103220ac472488f91382015a1cfcd4f00e2365c6f88d09018e36e2136c1831d26058c136830382f636e20c1c01707560ebc1cd81831a9e3a5474c8e1908ce16ea0c1c3d5002e0e6c74a83af1a9e0eac74c837f1d2e065c1f28db904e6118423194111d3503262408532802f11dc2e78477027a188423b81271c32005c25e825306063a4c23080c905fa0e7a064c0ff08ee118409e8d4f06063a4c01d80bd00da1c143c487030f0a0324248803901ca0c9c21084470f5a1ee40c18e951f063a5c2d6848707e2354a2d6ce9508c2124474d8941200e139434790cf0b5a17320c1c477027a353c1818e93007602f403687030f0a005c6898e9b2a1613546ce81831d2d032623b813d1a9e02f41818e9308ee04f46a7803b02c605ec6dc807f0e261c1c3108d96802f0c0c749847701fe04f46a7803b0272392c05e81271c32134c230862100da1c0c3968817002e03242d14621860602043ac91fe8b47184c6988e9c88ef03fc23b8e991c9a009c2a98c5088ef188435880811d3611dc8dd86db0dba1ba42d1865ba13e353a2d1c4611d363a641818e93010200ec1c785a31c9620d47f4817d2099168e29d87c10bfd11de3588e9906063a4c2d184771c95168e09a81211a9e38641c7846504a511de1818e930a76304c74a8f831d2e0bfc1f88f511a9e00ec1c780bd00da121c38184d5073b1e141df43038102014c23b8e950b460c0c74c865b1d36118c1ce465b8606168c1ff94110362066c849430388ee3a541f183e101fe168c0938e19027a353c26986211d3611a4129838b06063a72310c0811ed9168e2d1813d0b46118423b8e9501fe12f42e045cf8272392a2e0cd4f07ca36e41ea8e9704e60e2c74e83ef060217041b285970c2117066a780530f261c4440282390c360a6a2d1c46108ee3a5474c85a31a9e16ee1f283d51b720a9c74b45a380a6020403a455587ca36e2297c59b0cae3a7a1cec25307120e72238c05308e23e3a23bc0ff00a63e3c06e8471860a229414d4445aa1a05421d3c46108ca0dd42048e9a873f3a5417f8f831d2d0e7603a8d4e854f0e24139d4d31b2d035e09a8e4a819315ec93c40b5874e11dc2388de4814b1b8c74f40a182623862040c0b501aa03240678e8b1b72353c01a80d71d3e0204ab4806d1c3a39d41398d9f280a028443491fe8143035c74f80d51d16033c6a780c91b72020470e8d9f006a02d40368273280a034c725818706fe55a473a80a501460e740fc85b312163a6c230847908ee221c32d86110c1a0bec1888e191d2e18541f882a7078237a43d39005280d020606b8e9f019e353c0698e4b019236e406a8e8b016a029405187030e0a1e1438880a106fe09cc74c85cf1bd2155474d8081073e3a4c1c88e9d0b66242c443865b05f6)))) (q (q (ReplayFast.packedGroup 6 0x1e40c3826905fe00146f48443008640543c58326814b01641c780bd0e660322050d0d50299006674d801901020ffc68b404d817202f41cc8db880330eac0018e9700323a541f7805f00f2020474983ff076e0ed46a78e9d017a411438181870219006604084090a960e8420e4003809a000c1d080a1296a3a6a001c3db1b72000c72580051bd205941ea8e930086013405680191a9d02860018e4b009a05b40bb872f0e22028204cc0591c3200560988d4e800702940268143002a118403d807707aa3a4c02680051bd202046a780b70006100c186847308f22b7c74d8e1904ba05dc06c818d1f22400c38483f9208a3a7c5788e9c8007353c23083d51d2601340028de91d2a47fc00187030f221cb485880991a0e501c2e94019a3fe005a00ac077009a00146f4812d1c32036400a8e9b031a23f412e816d1d2a341c2348019200505b602683bd1f0606c40b641bd839211a439b879b2161013602680a587b636e2026ce99000a37a403d803d009a392c05c8165038a3a6c1ea8e930886547c70c8ff10a6e1dea026c3bd009a029474d85510ef5013602683a5037a3e6c11988fc847b0c342018f831f2a08f426c8fcb02c108f618684031f2a221c7c1802b003e038c24487b32a4901360268e951d3204a470c83811d2a0bf40028de9088600f4233823d247202641cb423d888600f48344209a73e3e4c6ca41c5800a37a401e8e99017206240b2853b215906f60028de901020f6420184e71d36107429b8f5f2996392a052cd4f016e02920d8c3a11f0605dc39787110362028472541b187b636e400cc0b7003105b61d083a5014b3a5c74c8d4f02da00146f4803701020f6c1eb83d507b236e4749838f00da005c382816302ca1c447258e49219a3a2c13180a482db3a640028de91a9e00dc29b841507b60f54a498db91d260e3c221806d002e21d48e087050e1205940b68631247a1e243df8ba5065612ac14185eb20d506160028de9006e0fec1fe8e971d2a0e2423194d300d9060e0c1837f1cea08f4745826b0472009c931418380fe00146f4803d002d05f60948e1882ef00146f4846108f2536470c4123800a53146f44111800a37a40b2803d1c3203640c280e702221ca40748ded012e1c3c29b84930f0a412c6ce8f511d2904460028de90e2637b2073c0051bd2036e06c8165007a039ca1440ad800a37a41ed80a11b721c4c38880770172401405681312a8e38642309428815b00146f480ad0332139ca40846108ea035ea148e18815b3a5402f80051bd2020474d8d07031200ec821940704ba38640cb891a814300146f483db1bda36e2026c3d51d25010606c81c88077118c23480a11d3100660a18d4e800b001406b8e1900823a4c0568e990246353c1c780c90222392a002c04d1d2a0ff406b8e1901b6010474980ad1d32006400285370e121efc0bb803b06ea3e54230847d0246353c1c784a902fa3a7461c80a70c4601946c88d0914c905f606b8e19009a3a541ba847d106500ee0bb87050f12013474a82fb06220c3c0be8e9d00823a4c06b8e19015a048c6a7803b1d320e3c194857b1ed105f600280ad0082008c06b8e1901b617547cc8c090b4505de20a800481af010474980ad1d32020406b837f071e196a088c019000a02046cb8db90aba3cfc97740d780b6035c74d818d0222006409a8d4f000a06f40c8804d1d2a02041fe855d15be09748268db91b2e02dc38191ab0c123a5a088c0ad0212013474a80810221035e084804d1d2a02b404080d702230544023945481af154400240c9807617fa026c0410032001404080c91b72013497780d71c32036c0888d45082a168a06bc005015a3a640208e930702119c06b80df882a094a06bc0ad0212020400c80c91b724bbc31f834d000a152424640c9815a3a640208e9307020d3400c8005082a032470c846704a612342908525056503260028415008201ec28180ad1d323a4c1c081230192353c74b83eb016e0fbc31b90e50b2e14ba064c0ad1d32010474983810032048c6a78d970e061e446ca91bd1d3501060568e99000a02040648e9500be0f946dc807707aa3a5c1f780d70082353c6cb80b7054e1c0c23184671d3638641ff85510336392c059825d2359035e0648e95015a3a641c4807e81930374056800528e20e6c25a847108a252b42d140ad800a035c06f80c9015a3a4c0298453060a11c47c785030c76232c86485691e8102b60bb8081000a04f46a780df1b7200d405b807700b2035c29b855b0a960ff47258e9b031205f474b83f105fe060c28281b10f4e1eac3838717015a1c8a0d8c2e11d2e00641df84d505660b947698e8a830702dc01a818900b202043a487470e8a1c1c38891ab015b411470e8e0904ba09e474e80b3015a3a2a0bec00501ae032425b8f8282ef071400240df8102001400c81c525dd035e0648e95000a04f42a58e9b01ae3a4c2298127099e386423485c081af00142ad8e4b0a963a6c09e8d4f017a3a541c2803b00da0fdc38140c9899a001200cc019060501fe7ac8d4e803305dc72580c91a9e0064749800500fe346c74c407f82c600d405b83e300fe152438a8e9b0e964732064c0191d260106040813d075e048c09a84448033006405b80b901ae353a00cc1771c9601040b180050a6e01fc38a874b030e069200bcd97016e4282002c0f7000a) (q (ReplayFast.packedGroup 6 0x386400c8365009a1cbc3d283c10c2a017c2cb865680bf3a540018e9706020fbc70c801906ca013439787a50782193474f404d8246386200cc0051bd21e5c7c894c4802b386474a80031d2e00146f48d4f006e0064026801524bd013600c80051bd2353c01b8e1901b2000c74b8e9506020fbc02f800b1c9601e41bf838907163a6474e8e051d3e00ec74d818d03923c3c397873703821e943cd83c106ca18543279003017e02dc7458db9049a4c8a01dc00b1ede392a00cce191d2a118423484671d363a6400582671c9500563cb879b1f221c3404894068017002c0c480031d2e00146f480151d26010c00c806900760dfc1db83a11a9e3a5405e806d0e0e083a01dc0690032002c0c480031d2e00146f4806b007636e405c8ded012e1c4c387850f200a0f4ca148098807701a400c8015001606240018e97000a37a40498e95009a083c03f90050075024e049806880ff00640028de9002a3a4c021800b0312000c74b804d041e404c383807e80d701a40018e97002a3a4c17f80051bd2002c1f880a51b72024c74a80a100d501fe036925f00fe353a049c0810125029617f8ded279e0efa049c3fd063501ae00c80031d2e002c1f8818900f2017c0269042807747fc098803b01ad01a600c80031d2e005474982ff00160fc40c48079000a37a474c8443014a353c03484d500d603240cb809321c6142405683811d2a3d4474c80151d26000c74b82ff000a37a4221800b00d601e41f88189003202946a780c9032e024c03484d521c61424056838d1d3a067468690e6815b002c74c853b00060204129836318063f6474a84b522ca302c004881f002101ae0018e9700f20054749800b07e2062400c80a51a9e00146f4844305fe0dfc1d283631d2901a60018e9700f20054749800b07e2062400c8e99014a353c0028de9088614ec03587bd015a0dfc03484a6815b3a640018e970016005474983f105fe0324049835f0f9e02863d283be8127118423191091d2a0ff484e837b061e44a2035c0031d2e0054749800b07e20bfc1ce40198016020403584610032353c034807f291e3a5203fc03b001501a61d283b71d2a118c74c401980d6024c12e80051bd20054749804300063a5c00583f1003201a41bf806d0e0601fc74a90e508c6344c74c8e19076a09840cb8e9d1d1607540d6407f800a37a404083a107fa3a649cf8e19032e02ca034c06900d6118400a8e9301420e448ff8e9d07fa01fc1bd40a1802a01a412e80051d26002c0ce808101423a541fe80b3032e0522050c09304ba000c74b83f121ca165c8c68e9f0c9221d203fc5b301d101ae03581111c3101ae00a8e93000a37a400594290032353c0738db9008a00146f480d900063a5c1f8837f074a06f474a40199f221c248028749012609740028de9002a3a4c021800b03120204034806d00d647fc1bf83fd083a14dc03f81a6802b067400280151eb2052200ac01506fe00640018e9700160fc40c480791eb2353c02c80bd032e02b474e81211d32028408f8e9509aa0c04871810d0b6a083c29b850f20260d942cb86110d82308a090c0bd00b2000c74b800b07e2062403c80810a76061409085b4823f028474a811100063a5c7ac8d4f017a016400583f103121c6a088c197021b020412e80b3080203a61348e9e815b0e4c1c58e991d2a028623c947080ff0b8413d90c11d15005600c807f1d3202840cb801500063a5c00583f1031200146f4808100b200dc05e806d0e061c243c8878507a61d2c12e81a5016610041fe8e9f1d2a0c0492f946f0a1e193c1e140a1801600146f48e19015a353c01b80bd00da1c0c3968d13014102b60018e9702221552050d4291d2a1184a38407f8032002c0c480051bd214ec03f80370bfe40747194019800a37a40b28554801706740018e97000a37a474d80191d32002c1f783f31d2a3a7c05680a11a9e00dc2ff87030e5a03a4749839b21aa0c1470c83a7285103a60ce8e9b0032000c74b800b07de3a541f98e9f015a3a640028de90142353c01b85ff0e0a1e2422182ff064d02860ce8e9b0032000c74b800b07de3a541f98e9f015a3a640028de9074a028474984430192066c24090a9213a07e47bc802d24663a746058c39023d032600291e2815b3a64002837f01423a4c1c68e9d03f212040a6400b80163a7c00c8e9b033a00140408b0f0336053201ed1811d25002e0c380031d2e01e40028de904d2002c74980ad1b7200f405c80e900fe016406440e9800a37a40568db902ca02e40058e9304d2061c00c8e991d36000c74b807906fe03a46a780590712405474a8d8b21aa3862074c0ad1b7200146f481650172002c7498269030e006474c8e9b033a000c74b8079029a48fc74a805f070e410c74e87112016060c70840c98e6617fa056c00b07ca3a4a005c269030e006474c80031d2e01e40028de9088602946a780ad00b6002c70c8e031b7203240018e9705fe00146f48043064e1e1c3c687850e560efc07484d502c6438a056c0031d2e01e400c8e99030e09a40528d4f000a37a405680c91b7202e4a66904281930dfc02240ad80063a5c03c80191d32061c13480a51a9e00146f48443063202b405c80c11b723a2c68683e91d3a03243c387911a5a3a541d28f6707ce39d42ca845f2a2103260018e9705fe00146f4844300860c9a056c0031d2e) (ReplayFast.packedGroup 6 0x29b443a862f104e184c151808f12e613cc5308a6d0af634c4815887501363444534408fa056206479988210dfe206c3f288750c5e198c36d89491d1e094c534808f14c24c2c32086470cb2299c35585711c1a540a079cc39205502260e0916901123cbc0448875184a0b0c0de8a65053a03946ec89cf05aa49bc3be873b02e102261708875186a1a243488c3901e61ad437681c5104a20740de8783011234943fa8ae71e96273a0e2cc2509de13dc60e815b139d06f661281a10cb903ce3488c39037a02247f680f30383009c5d641bd90ea30e434886b5037a1b4c43a86910d6a208437f89cf09f213cc6028c1d05c6026e2168d151252026a0dec15b02aa30749868c310466233a079c2d501e6273a044c875108a18a404440f398721a4435a815b037a30746878c8d0c8230140e08253095a48646c78e1b0616075c07941c190323ccc40d87c509c6043c1de8875261a422c6188007185d06f63718c390d221ad441086ff08de2b9c6db8874836b08a446741b197120b645f141a7aa0200620d2c62f0c8e20e20cdc6b51036064e3b287fc831b0cc48f641878686141c4479136830b0b6452241839ec60a5c2d585b080af015c693413790ea04dc524417f8596000a0bec395014105e630094b082ef357c3628d6a82db0b3c7bc41598c8e177c984414f9cde39ac1c28d4281d703ac5644149867a277a091c33d024504ee30394fa8247180c6c841218c020aaa08fc367085d04467fc858e821b18b4413410b8ada164a083c2d9172d03f60d68fb481d711ec5cb40e984b6022c22440e78c8a041a06bc5ed18290326249868d1e4103163458f891062379c0ec87b523d102de34f835b128102b6211841e814b029c8ca408f885a056468c913904a9007600e83430c76141c26180fd013e131c8ed808f2436112a050c1f5000502664f8835713a90256353936081270b04a6f4061a5720f2c11780608123432c24240818c06042a01bc6a7006e01ae3d4805fa36e0ada01bc6a7248e017c366860d12460a6c0f181e9053a03b4353924707521014175803700be01ac09d82751f7501ae0ec806b05e61c7c8368c2880d730141e78ba52782301a02fc29d0d4e418a01bc6a720c61b3200cc05f006e04fc5dd801915ea00dc02f82c305360764125806a80e30a142f7862f28461d746d5403796c201c4a04803700be0b3403fc395000501c602f8289006d01b6167829a80d7318c0358a7300322bd403685d50bde52c462e406d94e60a1402f806b0d46006457a806d03d63f549bb82c303c607a436481ff0c0a461c09e90cb0be2300a036ca73050a017c03582c91d821ea430086c11806317475e806d00e2357c15d937680e318bc1c793a280db080c100956720da3ae41c48d5e80d729cc02f8c5f00d61ba46318bbb0bc60a1432382d916c20b240368ec304ea3b02036c0cb00bd01ae02f806b00322bd41649247093101ae02f8b611b0a5024167800280bf017c62e8c65009a038202fcc650032272457a404d98ca006457a804d0462318436a8c390b4e318a026cc6300322bd4632804d0c5e272462e404d9872017a00cc02b177601341b3802b1776006416b87b113b50066631801900d631942fc8a7280d729cc631802b1776178c1448c5e8033318c318803900321be40158bbb004e2d84344868b18ca317414494610c0e5024678401994e600ac5dd802716c2318c11c881d0fce1d346328289059a317ca048395257e181c00c404d80d6319401c804d18c618c4068406b80562eec026806b23ea17541638c6118c600e4322823b18ba1e64539865719fe29ba026c239009901ae5b08c6118c600ac5dd80390c8a0a241668a7318be195ca0483950bc633cc537404d85ae040c4ed402b809a00aa034c2cf0075013602680690c62318a034cc6518720b4c02fc039104d01366318039007b0b2401dc28305a60b8411c829b0522076467a8800806f2eec015c2d916c1006616882cd0079005658f8b1d0c623332005c2cb005a00ac47b4005968a0a72001c03b002a000c1cd8e92800700ec1bf80051bd200646a78037002a002c72583a300061c146cb8071073e36e46f883e902fd000e0028de9007a3a6422180191a9e000c74b82ff007600dc1bf9260807b00ec1d08014807700646a780150016392c040803d1d2600ec1c7804d1d3100ee00a800b1c96020401d804d87fa415a01dc04d000a00f46f48e931d32110c00c814f022a38d40018e9700763a6c1f882ff1a9e00dc0058e4b064e1e1c3c787850e1a0efc6cb84d502f236e2026c00b1c96013402f8e9b032a1544a08404d809a00f474980191a9e002c7258081071e415c74c405f809a00646a7800b1c96017c6cb80c51b71017e0018e9707e200540268375005a00f474982ff0016392c3818785077e13540c88161036a121a026c3fd002900f6040801507fa002c72583e304ad00660058e4b02863d640058e4b02fa3a647498015074a00146f48443008603640058e4b01d61c94396939f1ede3a6a00ac0190016392c00a80031d2e3a5418080051bd204a46a7812d006e3a6415383891b7202541f28789007900660058e4b002a064c74a846100323a642318e9b28223a5400c8e9908c63a6c00585511c9500660058e4b025a005674a800b1c96386400a801908ce050c74c40199d2a000c74b830107de))) (q (ReplayFast.packedGroup 6 0x31c463385131aba537c63740df81561ba42cc91bb1f7e3122055c6e90d9e17542cc91bb0156009c2df860703b2326464794df192e361c0ff40aba04a166405280ab08aa3322055c6e90b321b3c81280270c0e02940558455197d02ae37485990d9e175481280270c0e16fc0ec80a508aa037c95180aa81bf1ba43f281ff0157537c66340a592021ebc3ec84f50926144c8828540811b124c27a86e9059a0a740728924806b175c2ed8874803b0294055808d092e127400e8415180d007604680ab082a037c3148695092e00d400e821a811b037c01a808d189618a44eb80ab0d22105400ec027003a029c99882d51fd9023604680aa81bf02ac20a81ae806b00d4055c0a501561ac4053848b1472037c6958c4713922c0ca798ff681bf376410280f313d2076440d82d70fca2c0c95189c9188d02ae00e80a701562724052848b1d12311a055c0a5003a029c245810d1605029607f8fbf241e0022046c4a301bd007600e808d006b124401a401d814e02ac00e80a50382125c07c81c10d2a1ad441086ff1d1e0c9207ccc5709e62782052c01d0156023424880f90d2a12740a38113014a0c6407f90768227044c4e84147893a13cc0a38c1f022703fc089414780ca029c34a86b510361f946be92a281f302ac07c801d0aca0194369829f03b2257200ec0ab092200740e081d3028e27aa0e9c1c109e6051c63d41c19096310a00ec01d015602342488497093a07040e984f3028e098e1318cae838307044e589f519d227620e0c1c103a710540e941c1814e051c50685192561051e04f94ad086213f200ec0ab011a03e424b849d028e13cc505801d13c1051e20a8c1e81f327bc2798c7e8157124435880f9038202ac0a341c181f2009c0e08559266209840d740f9882a023607c808d0072070624880aa81f300e4248944901f24e5c01c40f9811a00e42768491127a03e422f82ab094a0702155c6910632029401c83430b05023604680a71a1e4bb43228a04811b0aac15d8539007213b424880a7123e023431f809f0562160c8ed8d3b19110aee08182aa856312749cb848685574bb4131818e837b06f451e42a7823621d414093728547537c34942938d16263213dce3f1de2049470341f989ee144c0fc850084eb25542368a5e84e70b4c31987652a1e508a138c68b202109b661c86b484d747e449c426783d61712131c6290c2a029c2d34261850a08ea01bc2c3006d07162b58bc3159a18c45258afd174a17ec1308601177e07140f781e70522402c133826306ae2edc352876f11fd099e2b5861d0ede1e72131cd631d8a1b142f8426186fa2f1212dc6831e1506f651a81a112dd053e1c1814e830b061c52c81930309061e0c38ab3037a2a7437482cd1f722a1c12d8fbf076229ec249829d01ca1104a6f851484b7061c5598767004d064e0c38ab3027e29640c9942f150d064e0c38ab3037a2a740c98493067e29ea0c9cdd91306064c549818715661a9c16182b704af0a7414d81cf236e057c0288f6a832706f454e81a122421f643e2903c830f06f454e8257150e144c24d818701e6206c41187c50fba064c52c8d891306056c81e8a928327061c079881b0f5e095c54381bd153a50ec0728901199d061e522819304b6009c2178aa5222e061a12dca7b037a2a7412b8ad3150d095e0de8a9d04ae296401382cb1f7e50bc53d842f154a2e4c0f3889703de23dc2b6836906620c5c4ef83bd1e320f24549425785b250bc52240359bb2164200bc035002d095634b8828849b14b42ce423b8c2a172210cc69519d5072616981c881873764061420f89e24312101c5751f4108062b48d68801f194c00741ff8c5221ba0c5c4f1031507e624d866083af0ba46c941d58be63d120e4c6312245071602a861a837b115452c8185038a3cbc55980f310361ebc1978a87037a260c4a282c114f623a414e41c5837a3cbc55980f313062a4c27982c1021e1edc54341bd9bb2291422a819385b229620c3c9c91726079c0f7863b0686061c225802d07960f24697412f8ad218f495381110f3d04b631883728237009c524918b1bb2046a047c12d011e17146bd412d811e046c4a88027149204bc0f581e7144204b48e481930baa16243008875228a00e440686410cb250b20c9c1e7023604b48b091c8825f046c047868d12a2297208dc12f146e046c2e2808e825b0b3c047411b92e6064c2ea811b004e292404781a1037a298a08dc0271492064c2ea808f05b228dc35382c3012a0ae4096811a837b0b3c4aa4193804e29244b9808f032606845318f2f2315064e0138a4912e60b540ec808f032607ac044823114d24e3c27b8d4514c5064e43a8a4912e60b54510821903261df209bd40d1bc1023e0138a6d038a25cc04781bd2056208437f881d144229243448875026e36dc31887f902b24e2c32084f314ce29a47b18a60837b29240de8a6c81372724044408f949207144b982d50136298c53689c9011e02220e2ca491bb2462a0b8cdd901c1026e536853702e207143768fff14da026c15141c5893612841298fc314b905c65318a6d02e221d20e0c49b04a505c6524897309ee05c40decc39231505c6524897305aa209c3188629144208c4534409b81e6208c3ee8a491bb20b043db9110811f29b42bd8d3110ea18bc413808f14ba13c427c8a6102b625ca047c57b1a62) (q (ReplayFast.packedGroup 6 0x10e4219842d02ae00e4045894b124e144c34d8116811700e403c915f0c8a1fdc420808b05aa217c6d2885a811701e48af87ed0c52390c415868d121e3acc4864087828a13fc31f915100f2057c043866f0cea1a6434e816f030e022c04f9129007223248b988cc8117057c043869d0d3205bc0c3868f0cea19bc0a284ff0c7e454403c815703ae00e48b981de810f022c286814509fe18fc8a881ed0072027c043890e813f027c0ae84b113cd07b610d811710ce253c92e81a103d9045e03c81170b42457a08bc86512960684110408b828a13fc10d863f22a2057c27583c902ba055c08b808b10ca252c0d084f7044344340f6c7430fc2150a0efc145043621944a588c9221a15143a18ea512ad045e27f81450c7e45440af84eb0792045c0ab41d7810e49520c3c14504360b5442693770b8a01441754157828a086c03c8867129e259492e82d509ee1cfc72187f712b2187c0f68186822f13fc0ae84eb028a086c31f9151011621944a582d5034213dc88685130e86249c3f081571206151c24f81171225055e85989130d1a1b64317813b12ad022e1e484ff00f218a48af86451fd6202448789b5028a086c31f9151011605ac03b883703be19a41728db0810f022c31f84ff115a4b0c1a280871069051610d886b0442055c27b84f912a624640a288af09860eca0a2c221043621ac0ab84f912321b4c0b588f512d601e403b828303921d8c3b687ed1022457c4b38145079a241c0eb8e5512b5055e110816b11ea25ac10d886b05aa01dc0ab88af0c6207243b587690e8205d488680e512a6480c57c891882af09cc0ab826884e71a2c346895b24da2462134c16b11ea086c43582d5223e05ac47a821b10d60b5403b817501ca483c16c88d0844305ac47a896b043621ac16a8079127e13cc11088af0462259c3148dd2844301dc0e482210f861d8a110c079040219cc270420185a601dc100421b9f92086c6ec88d0843705ac7e482d911e908063188dba83ff0b6445e41d580ee25940e488ec83271a8c7654187840205ba0b5c45502d60bd40c98187125e169446882cb204640bca3090e3056606642124187830e05ac17a8079127e3efc48c93031f61064e0b5818705ea144449f418792a60b34144813f072a220c0b780a1118105ae17a816b0f6221aa0b5c95302d626b4457416b82d618c44b5416b85ae13dc03b8fbf12321a3436c87430eda05d4600824682af08c44b5862912cd032e5ff9050805700ac0ea820c80573764079942f030e055c5c981d910361d94065802b132a1ff4509402b830e055c065802b02d609fc141819282d728b41428b2c80572e4c0ec88250f06206c3b282f1030e477c0658c3905ce06840ff8b1b190e08fc214816b02ca4f1c01541ff97261ac487d84150c2245820c3c9c903fd055e0798157104a1e0c40d80cb1bb250bc5838a8513da061c647415783fe03cc41287831036032c1788dd923be088410d826902ae09cc5548b2b030e2842139c0f30d2234445969171032509a65b685790aee1d5a110c81b0eca043c36984f3132a25fc9d88a088437206c3b28b11151e32ac13f82d303ba18cc12041ff9bb203cc41086ff1036032c118815703fe2aa466f8a1110aa18bc5758dcb0ea107fe079881b0fca30e46d34157954233541308cd2819746dc0ab80cb0419055e1788157040a07ac5f581d9187203cc40d87e5254608c45f9415785e207fc5f181571e5e08320abcad714aa055c61c86b117ea182c148828105823b020abc0f310361d9456b8a551726079c0f781d917ea53cc7408bf30c8215ac31a88db179a1dc436b91df021e2f640ab894683ff2b5c0ea820d01e6206c8db81ff0aa62f320ffc53702022fac5c981ef03ce1a247ad864122162f640ad8523137e4ffc85c8bf283ab0b0c02fc6a700bd074e24d86b90a2620643dc844f04d21a442778dbf04323f5c7d2834f0ca104060708dcb020107066e58064835f1bb444641478be617ac0c24101820210bc11c857b2872087468241018d6203840a38239035e0b4c0e086ed03a626ec4b8854f03aa4dec79281011371074e35884c88383376475541af987200e43198826828f058c0328633028e0b5c61c81d9035e209a0a3c16300ca30e416b8633125a00e47df8146835f0a7c01c414785ae18cc0328c39125a408481584f7007218cc40d88250fca1e0c2c08561028e061c5ea8c3717c5061e1399000828f00e400d8c371531044e5ad82d9176904362b185dd044102ae4d5891f25f1019e1668066814b10cc795408d8b16461a033c8eb021a16fc0ec80ab0dd2023403386cf004e181c2cc8fd3072a46ec05280a11505029608685bf03b202ac374808d00ce1b3c01386070b323f4c1ca90251f7e044c05280a114e9044e0508a96821b16fc0ec80ab0dd2023403386cf004e181c81286cb0d0646ec7e98b7111d62e1c0528fdf16c5023608680ab204a1ba436785d5022616fc04681d9028e3efc052834b18e9051e2df81d9011a23ac0c3811301561ba436785d51fa633345c687550faa4a8a089c08d0af6537a046cfbf011a1ba4367802711d6181c661408d821a1ba436791bb0a6e009c3038c6b1fe60232086c0ab0dd216648dd8fd316ee0e54050818681bf13b422b80388157115406f80ab0dd21b2c34786830b321b3c01385bf0c0e07647ef801914ee) (ReplayFast.packedGroup 6 0x486043802500ee07244518b9303ce07bc19b411f8382021a08bc637078e10043124091812203a6118809e81231f1404f807901d202440ec8117036e047c44e81831879047e0ec8765004a01dc16981c9047e09fc0c241178eca009403b889505a608fc13f887881d31d94012807701d2045c44a824910f1045e0748765004a01dc08b81c90492061208bc0790f8a06dc012889d02b622a40ed884881d31d940128077114607244ac409f81d2021c01282e10012027c4b28087004a0b8400486b100ee03cc40d873b0eca0724453863f022e252c376910d1e92219208bc087004a0b8400480f310361f143f280e90c5e029c03c811710ca056c49b81b709c6244c4a48926822f021c01282e1001203cc40d80770eca0724453863f103a03a4317868915d61fd448984f3216a24dc21694e5022e05bc970913c822f03a43178087004a0b8400480f310362bac4898689103a1fd42798937085a1f940538949124e20843f988df10160c64700890281d3021c01282e1001203a44ab80f310361d940ea89c9114d03a6043802505c2002407487fb103a03ca074c087004a0b840048121010e0094170800901d205bc03c895901e6206c3e29341022e24ec0db84e3122a49944954117810e10ec21c84fc81d301e430f408b8c521f7a012c11f022e0094045808701d2256208fc087004a045c0c286910d6a17f44ef833b10e9045e0458087004a045c13691d30d6e1ad42ef816f010e029c2ea842f004e22144e9814910fa125c43c41178d22021a074c0f3085d0096045881b1fd600940748f9f010e047c4ac40e990323ccc40d87c5103a021c01389c91726079c0f780e912760a5c0548e37129e22a4043868912ca040c85c886681d301e40db92c1122a07ec4a740258116009440d80e9022e021c21781450462255a0a2c087139203a208bcfeb00f2457a074c81b1fd601e48af8087085e206c3b2811712ae229c3188087172622240ec80e8822f021c21781171146370440d87c500f2051444e81b7112a42d43758e0f1141051640c8f33010e047653c84ff0c82056c9a48258822f021c217881b0eca207403c80770c62045c0ec80e9048e221416b884717da220c960815b10fd045e043842f103a01e45c988c3110a0954320864723de05bc4a18f63258224ca012c81b0eca022c08b8239057e50e40ec8024822f022c40d87e5022e18bc7f58fe1023a021c61c807900ee087415f94392876078c0ec89110b0205bc2b086ab0d0e05146e6817b1315051635593e3062600c208ec087023e229a08bc81b0eca021c08b82bf139250e40ec802502420d9c453402580ee18c40748243048e09dc16b8847004a2d6208bc76500ee50e444281d926aa04844ab943b01ca50e415f821d114637040f18117124225342bb811c822f1f143d7807909c624cc7a6894312023efc48640e980ee4cda045c08700ee23c408b80e9112618c4439828101e6206c3b2824303b207740454121810e01e472b80f281d323c403c812110363fac8af80e88243021c0798117810e002408b82311125045e04388b30d2e23c443991d310361d9403b86310502091412182d703b24e24428409f81e6443c7f040919726021a045cb9311cd021e048816b0116021c44982d7028a0b3c439809f0e7e1da414d81d90ee223c204fc08b02d6021c048889305ae01dc04f80e501fe05d427c88d8813f3f140a240918116021c0a282d5012221b416c88911e5e228488681a10e821e0493788a88123027c04882d910e1027e13f8145059e021c0b5829100f201dc6e283db1d7502460a2821b0d4e0b0c15c82b704ae438a045c16b04362144045809f02d6086c4288847010e212413f809110ae1a340a2807900ee0b0c43382910402371475d803907be454204fc16b0436214404888570d1a021c42484ed0402219a048c33f0289022e16c884c810f022c043816b022e027c47280910032372c16c88c0812324c4279816b11ca0b540a2807900ee02440db409f824218e404f4121828a1b9c08b808700f204843ff87cb03be055c0c384f3036e075c16a8dd31c8618a44ac41d7828a1b9c0b5918511b1061e043816b00f2238449982d51c8613b47b84121828a1b9c0438079030e077c8af861f03ae05bc090893b098206dc48a41df80f224dc27981b709c6137c489855f124d075e03c81d6830f01e43e18157030e075e8af8f9e830f021c0b588ed126e255c16a84f3042a25920abc1450dce349a08bc08b043601e442f81570f921fdc08b886522be219a0abc1450dce021c10d885d00f206dc8c28856822f086c31c808b10be027ea8481448117021c10d816b00f2022c428885d1c1e0b643e4884d0fee051410d826705862184a6f8fe110c9022e043816b00f2022c16a88e11c1e1f243fb809f01d308c4476409f828a05ac03c8fe10c3e239c0bc816e811713dc043814502d601e403b808b11c2383c048c7cd0e86231a045c4f7010e051403c910d0e721f0c70781ff04ce0b0c49994df1c8624da043c231028a05ac03c84ff0c7e454404388e511da23c4314915f0c8a1fec3fb8feb0fce210440481c711ba1a942198873233e057c46a808b097204ec2ec809111ce05bc2868da2811718a431f814502d621cc8cf88d50276239c2f792a30cce076413b80e8810f051427f821b0c7e454404386850876))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac44e480ca818f02c45df8bc3159a18c49be81588163031c5e280b101c22ef2058c0c7178a27240638bc516721a5c5e180b1174a17dc35a88210dfe00242b88acd17260714525937d03b224e481d864103e604da063ca4b01622e945e1812f0072031c5de85ed0c5e0a4c06b8afd23363f242a740d7818e2ef4097801901ae05b61188bc081af2ce434e80b1174a2f0c2f6856501ae1914108916b0a1a144c5dc83bd095e2eda097c0c7177a1b9c525812f1a6a2f02097cbc301622e942f686450a063dc4566826b296d031e0588ba5178605b400c8039149617ec3008b390d3a031c5e08629182a08442898bb9176e04bc0ad829115fa153c5b7416d8dce04261678ae0818f180435180b10c6a3644063824d13a64552063c56928c2172a058cbc30162031c5e281090c8219143238bc1177e15aca3081928213031c5e280b102762edc08486e70032292c59c8da5107e1fc48d08bc30ba240345e04109818e2f1405884d10c0e1b1c3408efe818f292c0588b931786031c5df86471d0207ac56640c7a1e202c65de80b1018d032e5de80c781c22f12058c4d101622efc302816c81632ef45e185d70c5e2ce4525825f159a08c40438bc0813b27245de40958d560d9c44582bc80f3315c3228c5880ab43c400940338a32355a017c4a500310096012928a805b00943904021804a0272009c2c10536515c01080130c221aac0168021039a16bc4b486ab169900b601080131f761842009c6a7056e3cbc353802d0536078c8368021236e16bc009829d00a225a44a682390a56121c6b991c1049e373a016c02d0d4e170c15b402d82de009c1488013054e0a6c01086a7002607bc0f3858712d23cbc29584871d7d0086160829b005a0254160829d01da008426b8d3080430b0414e80ed00a2372c019801310ea00b404a8dd90236009c0108ef11aea00bc11c81e300aa3b041428bb50efe25349984055818e47046e84033805a025416080130236009c9e98021236e3cc46f8402f85220a9c760402d805a0b04065402d805a0b0414e82c1024e0ad2016c6ab236d004e160802f002600b403c82f30536483c0938033014602c420e4033856a41948d9402fa41e3cbc009802d00f20bcc093906500f2004c01680330c223b849048ee8802708140b982c1005e0424016805520b2483c07280ff024e42ac35386ab0c1e004c0bd4173805e0b04842802f05820424016817502e63c8c353829d040a039409381d1006605ee7748d75071209ea0bac6ab1e4605ce87d8204806730e40b9820c805f414435582c1236e0ad2016c0330622008c017894d005a0c3c175949480670b0401941738bc217a40c240cf8f3e15a40f840339a7e427401990c880f3033c03c4033a2fe00cc15b416f8d5a1712002c573000905361a180da828b10d41b4906e828712ec9a3836d1bb61dfa098c3cb097d04a6151829a823f1a2c3468b6281b71b9c260825b02e5036600f800a81770a6c0e7879e81732c545ee409799524bf45ef40838bc624e203fd33f26d22b42033c4d100cd01f62b588870f3a0dbc8d14075859e09d202dc1f5059e01fa023c6310342537408f4041859601fa01fc2cd051201fa010c0cf004100ce23e85bc804300940228dd100ea1c7ca8680471d0a3b846fd80211dea00cc77483f500821c4c3a4803f1de204c40a18e311c26398c69980d908d202e403e8e110346400c760823905c20974147403f85fa110c1c0820906c638c40948e628067008477a8075008e007ca868045007e00cc7708dfb1de2016c0948e31273e1cbc3d2819102c208f426a8eed05fe0fc41df405b9bf63bc46e88e63031214ec04b403f80ea011c6fd8023008a374409881431c62398c01f816f06e900fe23080da8067008403a80471bf61c7c01180451ba2020c1bb837520da11840198ef10262050c71880db1cc500ce7428dd10b2e000c01f8ec1092200cc0a68119116900ce0d4812904de3dfa010c075008e543438f8023003e0114019932d004100ce6fd8ee102c634cc0a18129032a3bc4718816109b213544278eed00663ba41c084671ee900ce0ca814321ba04a4852940121ae41b494894bb23ad00860128075008e37eca868ee10e3e3a14019802300420ffc05d8ee906ea12042399401096638c4778934b20da016c06c844320aa277400189c70e4a070c18e86ee817701d40238dfb2a1a3b84019801f004201146e882fd0176398c05c819902c2136426a8eed07de30441df40bb82863bc4199948a8107058c0588075008e37eca868ee10e3e3a1401980451ba205bc77481451dea01043898ded010602ec73182391d8206cc1474041a02640146ca8ef102620104718416f88161024841416b84a234120abc60b08fe184201eca71027e2ee40ab8039006e2bcc01e8c5882af1b9c2658fd4828b0ffc5f340b587fa02d42db41219436191450c411f8efa3492086c2d3021903a616b810c813f0a047a140918bc62412043c75526f21fba03cc71f042501de46d8b92804b021c03b881b01e601e443882d9004901e601282d9119a021c03b881b22f101de03b8091013e009417080870d6206ba03bc0e901221f143b2802500f201dc08f815b224e3f040ec81210392227427188988243009403b88a927f6061208fc02505c2021c03b811f0242200c4548959030a2e4c13f81d9047d) (q (ReplayFast.packedGroup 6 0x5d40d18123131e25e44fc82d313720d9c4d2817f032627f408f81f5007d05fe09189790346263c16989b9004e27ec14086d502b243c408f4123834605d416b82d516262b441b38635004e2af40cc8b1728c205fc08f812323da07f45798319113e2c020bfca2703ea05fa0ccc2d705aa2b4435882890332047a0d1c1751392491c11889f919760b541668bda82eb05d40d181af02f2167c4fe82d517bd06be0d181750daa06bc16a81b3152a2f7c10682f1170a06a465e41b3a48e099c1668bdd17b2293c0d48b3c835f068c0ba86d512f227dc4fe8267134a27ec0d4c5e3010d068e0ba86d50326047c3268199131e25e44fd819f850202420ccc2d705aa2c5c5138ad1027e00fc0fa8abc8327064c16b82d5162e0a245684193931e27f41698289137105d630a86d50d222e4c4e480a703de079c6978b3f0d6a206c7f5931f023e4d040058008823f2c4416b89f6822703cc40d87e50c2a029c0ec92a3022627d416a8aed17ad044e36a80f310363fac30a89c903ce4c7c59f9341005504265898b11227e289a04dc2a500ca0b6404d8bcb021202c4210819f137a13e434b86b710361ebc22380e5113e0c6400482a1021e14d45eb4109854a002414a823502124b0c11881f082130a94004823505b2019404d8bcb0d2e2f5c5a9810f0d6e1244199409b854a019416c89bd0012026c118845c81370a9434b9297016213e45f7800914a640c41188676811f2d040ad8ac10c620b4c3488a3f206245dc96d80c3082a4b6a020c1f5008102260738c84810717842fb820c806b123c63b4011806a004404186e7059e133c36586a3004e2ebc00981128107004c013808f0022020c5d58109023e022404d80bba7be3f141678b4501f615d405d411b859e29aa04dc9b309ee2cdc34e801104a6144c04d8859059e046c118829b10ea2ec40ec8d5c8137094c289868b166e1a7400886a3013621d431790610c82191441d8bb0823f026c008808328c618042b48111023e05e40f380ce823f0044041809b1a821804351946122a904267e48010811f0b6443a808f010604240ba801102f20cfc044811f0072204c71e8f4e82eb004416a899f02f208c408d808916ae17bc073410990ea2adc008833f059e00e401d408f81060b6443a80110c5e18c40448179156d020e01a8b55004e0b645d74035804e020c2cb88750cae166c01a8109011e05d467f40358106165c2cd8875002600d436a81930236178c0488087050a2cda0c9c9d105aa2ec2084c0130106042201ac0130326020c04d80110a1600d40dc82d91761064e041803516ad023e314819300fb40e4415403590ea01f448f8089006a039a041c23100fb064c2cb809b0022023c170819910ea068c1698283035e1a6432382d902360a442f18a2f0352020c3468cf519f601f440386c519ee3ccc67c86e50a1a118c129914d00262d2a0d7c875011e068c14182d305c2064c2cb86570b36046c0d4c5e314de0a4467e41a3811e0b640098ab68333023c0c985970022022408d810d0026016c55b41958c8e4d6a047c027011e022456581930022046c0748fc91365023e2cb80110026023c02d8b368327064c08d82a50b2e016c008419389da026c00880130dc21b9c01c89511acd026e04d887482eb0b3c008409b82ea026c01380130212004416794de82eb026c01380130c6a04265d882d916ad026e013801302361b7c36d86270022191404d80891b5e0a9c0488109175e044e16c8b5482131b6c084409b8c8a026c4048feb2421026e08d8645004e189c9d48dbd0c7e2b2a008c1130d22026c0c981750dae1b54013811b032a056c9c4801126e2079c43a82a723a605640d182d3175206645d741a382ea1b5404d801110ea044c0138195054e0564348811b23a64e240f393710326056c36b8ae315d2066608787b304a506561188192813705d4089802700262164032809a8327044c0c4c027002600220bac1750023044c0098010830f14448e8417b8bf2066a0bac113004e004c4e48b93011e07640ba8acb166e21d43a68d71103505d60898875011e17e45c981d91392004c34882d903362ada0b9c7fb06f1044e0138013022505be190849f0cf100be251802e82db083c78a8c4c826f07645c9412f9e46268a075c027002608e41488aef132e03ac16c8b4f14b5032e95381eb2312163c2b68b44818f032c5e682d9018d032e17a820d0196321c09b8c8f085e03cc61c881b0fca50e40ec92a3025d04de0658c87193208344e48a85160e53cc097d1ef192d032e7df802b041a312425091430196323c5c981e703de1abc0978c970c6a15ac056896918f904be1068a850196323c4e48b0729e63262065c20d0a6e032c62484a101c203cc40d87e51872009ca1c943b03b2039468192a318fa0c8c64b40cb9b960382063c02b16e502c60588037178a03cc410809d178627245de8e3d02d900de04e80b1006e292a04ec0cb018e2ef4566809d177e02c45e18a4b05224df42f780d78586004c3028ec081972f0c566863101622f140798c3910421bfc9be866c818f02c404e8055177d02765e18647016202745e286a70b2e46dc972409d816203cc41086ff178630e404e8acd1272292a04ec09d178602c40638bc501960bb43bc40cb81621a9c0f992e4818f18bc0f240b181622efc0638bc51672016c52540c7818e) (ReplayFast.packedGroup 6 0x2e03c800b00ce002c19f803f00b601ac01e800b00f201c47ed803700fe00e404b868b05b22b449c98633009e3d0a04bca3b157a2cf45bd827f23ca068497d407f80fe2df2038c03d006e01a4038806b00b6025c0628bd901e203a456840c5812e01c401e806b00b60b6455e8b7f1a8e03a204bc03d034501c619f800a80d7016c005803712f227d44dc898f04fe0b644d2829113f6097c2f780d713ed016e00582cf001601e43d4800b00f2019c01e800b00d62cf4527805b17b101ae00582cf007a01c404b93ab00d5025e01e82d916fd01ae01e806b0d1618fc005803f133a13b416c9151055101c60c28cb502fa2e0a01ec06b001601e401b803f027e0b0c35385c526ee07640728097067e00f424c86e70072031403889fb194e068492b87b7190101c60388935151d03165ee893517b1025e00582c30f5201e2035c00b00f200dc04b82c30d4e01aa04bca8d16fa01fc02d8caa80ff0a2471c400b8016025c96e803719621a2c54a803f00fe2c5c31981dd10261da43b88cbc80ff002c01b8cb100fe18bc65e407f8016025c96e8ca900fe2f7c01f8fbf18b603140648c82818b002c01f80371962025c96e807900fe2f7c34582cb1d4e204c3fb841b19764f7c98f820c812f105403c407f80f210540058a9500fe2c5c13f8037196218cc170868b13fa00fc96e809680ff002c01b8cb1007e01fc65492dd018a18ac06540c585c24b8ca178dcb1906032462d407f801600dc6588079007e133403f8a95018a202465e862f27521914065c231197503161388cbc80ff113417b4079801601fc03c40b980264b8a03fc011006e00fc19f82cf00fe02e424a849f0196031463d84b51941032e53f84b51515031600885f500220c8416782750072329c31780c481730b3c19f80270026004401b803f14e2314c05885f50d1602e43518a5f18b200e43178e7c80ff0b3c19f8027002600dc03f8c530162276405c868b0d46297c62c81f7003102e65388b5f00b6315203fc0270026068c013801300fe05fc4dc407f802201fc013803f09f2032c16c80b8819713e4008807f0bea0b3c0098037007e05a4a6f8b8081730d245ee407f804e004c01b80699c722df2027c07f017100de01b926d006e491c167804f001632f2027c03703d6002c01f804f15ca147c19d860706ba0bdc62d820d0eb632ec34686291731013e01b800b0026009c027817925c5013e01b81eb05360b3c31e8611019500de005803f006e013c58b8a95197a116c17b8c5b0d1a28bc878820c809f00dc01f8607098a04ec80690f1082a4c7401c852b00d2013c3468a7118aa31142f18d00809f013c0638a7f145e2c02027c7df107a013c65181c71965013e0278a8b145e2c32034c03918b2320465c8cb5031e1a3434d891c806f009c0058069006e03d4078833f17bd03d60058069006e03d421482f681eb01a401b801301ea053416c8d4681eb0b641544069804e004c0d1404785b2293a01bc0270022002c01f804715a22f745ef85fb00fe18c419f80370d1a466a023c00b008e01a42148c5a80d3004c16c8b8300d22af2023c63b004e004c005868d25c60b645c189a5157a011ca848b7a80f3004c01392e280371054009400b801615ec032809300160194079881b1fd6006c01580790c564c7a03cc00b00ca03cc41086ff10362bb401f89f915222f6c65c862f10aa52446e580788037002c03290e320c9002e005801b04c632b200dc00b0312272400d80a72056206c7f5931d19724c7c8788cb480372e4c0f389c911a62cfc0c4803f263a034407a800921e20424054801a82134c74084828129e6056465940f5939250ec9a0807f02b200aa005c123035e03d4005811e81eb048c0d786910d1200fc089809b172627240ec807f0326293c513819b1002052407a4193813617e487881928227048c0d781b30226537a0d9c691172627240ec81b3149e289c51d8c39033506ce4e4807f03662b4459e863102b2015401541b38d22474c41287830bf22e4c0ec89c9007e066c937898f0342105458641af8d22004400980270bee06bc5be8b3d172627240ec819b157906be013809b139201fc5c981d90d120b644dc8ad1102a10a407841238246009c00981748347293c16c8a3a83331b8c2d44193a0760b64a05417597ba0b645c14123823e048c005cb9303ce07bc25f800b117d048e5c98bdd02620b6487d8b82823f537c5a8809b02270b045be403f807e044c16a812317ae2d44091803f195e00fc091811f1962029c81588210dfe1b549a18cac8247044c16a82d7023e00fc0918b17152a2f7c5768b850d3a05d414e829b29be014411681d928c232ec125800311ee3abc69093df1f5e357465e41758246047c08982d505962f7a091c0650e6a0b040324113823e00fc4fa89fd00ca044c57689b882270b4c4c7811f13fa00fc4fa8065046227e40898204823f048c4fd812305ea26e408f82c302fd047e01f812313ea0bd44dc811f0536537c0ec93c113f1048e17a803f05aa2f5c35881230326047c1188bdb17ba17bc0b987e725460764036412382460bd44fb82d517b1048e17a8123137205d40bfc2d9134905d601f812313ea0b0c2e286a702ea27ea091c2f5023e00fc36a82d503322f5c2ee8123058617143538bdd02eb076449a4123967a021c1188bda823f293c16a8978807f))) (q (ReplayFast.packedGroup 6 0x54c83c8c6d000e13cc16a9491105620f43f680b301da08b4118803119b64c7c10693df192a305c66e40b3a41e041a056cb2900c602b483c8dcb020d02b6048800709e60b5405c4091816602b40ad8a0f05aa2514636907909f202e459482d9012102e6553938505b207641028b96816733140598c9505b22e5c0ad82e114ae3f4492b8dcb18d902ce16c942f172d02b603180a1846226aa04ed3df041902465cb8cdd154e0a140ad8a0f0462336c4d5864501220834355809d101219a204ecfeb29221864636856120e1025e0728974811f372c63540899986324c34a8ff31f4501fe06c816080eb1144321406f9a92261a02dc05b0c7a4514027405b809e01bc02d403780b6013c01b806f9f92431a01bc06f179608c4936803680df293402d806f218e023c642406f97a217bc0278d45179208c45e78645067e0b3c058829b1e720764008834b0f52031a02dcbd100de1054037900900b62f2c52685ef0c5e1a2c02780390df209c440987e70ebe202403a8acf1aae0774a5b8223179e07cc04440759c7a08c45e7406f80b62f2c52685ef0c5e00440378bc900ea02c401c816e80eb0cfc027406f80ea013a02dc04f067e016c01bc04f17a22f3c32282cf248e0a446ab80371d8623bc32b860122c1016e0278bd10c6a4034008805b059e004c52685fb00fe02c4037868d248e2b3c1488d57145e3b0430080c680ff2cec526804f1afe0d0c6a0807e80b7013c31a891f228a056c5e4852b26220b3c1488d571d7d013e5e9802f149a016c567804f179643c4063933517a1013e0a3804f1d51016e5e889c91796293431780e101e6206c6c6805a811f2f442f78acf1aae0774027875d1036088c0f9808f17a603cc070408f809e2024044c25f1b7a031c3208571001e19646a5404f8fca07746d4804f018d01fe03f80c680b7013c81080c6809f1f940448bd10c5e161418c804f00b63f6c00880db064202c202dc7e517a218bc2c292a3179e2f24047805b0522355c4a88bc901620c840088605001e056c62793111dad016e951805b179d023e317868b136e5374047404f81121f949518bcf17a6013c080808f84622b3a027c57b082a004c02740898bde2f4201bca4d01621a3403789b7159e431c5178527018e17ec01b402f802600ba03fcd85014101ee0dd861c80e32db4146823512c216aa034c4ff000d015e5b389a121722ae2017c04f006610a40174033802217f42fb8184805f013c4e486910d6a206c3d78069004e0a44038802f1d822bf4606402f8d62013c4e4818900d22e4c0f79023004e079c008858b0c2214f406788f70796015c017803280e31ac40c48b930022128c03d818300e100ce003829109a614ac75e80331ddd01ee2b58b6d0c22285c003407191ae001a034d02b10323ccc40d87af009e27245c9818903de079c31a856b004e004408e800700d2027425184f106a20c642c68071009e062431a856b0b1a40ac5c981e703de272401386b10c22033c03d8c2d021e2b3a03dc10f17a101c63588611019e043c5264069809e27245c9869100d201c40c24079944602b4514407183b2066c035c2d9143901a6027818920562064799811d000e2e4c34881d900d2066c16c804f13922ae400884a310361ebc0278b9303ce07bc0c486350ad6272435884f106a2043c18c8abb0b1a1ecc3084069809e2e4c013829900222e4c0ec89c9052201a416c8ac680d340ac412878310361d9416982d9200209fc5b4819d094608fc120807b0da61c9c4d781a102ca2e346fa93c7096e2dda030c1550ca9013e070804780d2009c00486b11a62013c030809b1352011c0d08b87098608d41994061804e01a416c806080d3009c35880091a62013c30a80111682026c0618fc317c22f2c0e9806782b6001a027c02700121ac40088d31009e019c058902b04622b545a0869714a6056c0038c8d17de1b8c4144067804e004416c804f00c30024118808f1729013e04d89a916822d8c27c82d5094600241188ac1025a2e52023c09b205620943c18b41147e00248008231158100fe2b58635022235941e68a79039e25842069162801706948454007800e3f240054007800e011c030803f0011011e01f804f14760184023404f800e01a4033803f00c217e40358b3d0d2e27240278ad10c622202035c069000e17e4033803f2056206c3b282d904622af409b87fc80d300fc030817480cf00fc03380e1000d019e01f806900c31ec4005403f9bb2002a003ccbd0016001c658803f123e018431d833b02064f0c05c4061807e002c0038cb1267201842b6856f11e501860038cb10c7616342ea859303b200fc65d86450016247c58b863102064f0c9288bdf050636dc4048765048100fe005803f082e103c030403f800e32c42b5800b022e00fc01386ed0832018611981550165001e31780070fca01ac03880110bda019c18c858500c201e2033c06b00ce01e61188b1680cf01c400885ed007e1b6c00387e50c5e002c03080670b0901c6005840f082e10548fd406b801632ec58c808880cf0c8462d80270396130c78f40618af60764075405b8b0a0c6403040079632002c003805b01ce32ec030c22b00c21c0202dcb17101218bc02d400790120c6431783d5268619940998cbb0c82001c106405ba63619b201fc00b0cc63ffc658403d8642004201bd0f10021) (q (ReplayFast.packedGroup 6 0x134661820f1726236c0c74019987201949bd821918d601dc6264015805e000400a8019067604c406c8b64803300544e480090032007456182d915ad007600a89c9001200648ef8b9303b21a44017801d05b226fc7b98bf5205618c440d9009292202c200ec00900662d0c0bd8b9a803300545c981d9001200040f380d7139215ac348802f06fe00cc2f38efb10421d843f98019003a07d411280bf01d22bf4010933505b209e44e184f916da001c0878c8d0a36066428e8794804300544e48019005e2e4c019801d03ea179c77d81d910421d8411280bf10321dcc3f9869106fe0b6456d82db05ba191c8a5939b0b5219ec1fa82ad08d21e5200ec019006600544e4801d266a09fc5a3401d958e0a1455a4019802a27245c981d90066179c81d93f901720c7c0198efb104a1e0c0048019266a26bc5a392951719006618f8ac700de2ad443b8abe802b003400480332912006401790090072002434880650d62005459190ed28ba4cf466a401580ca00cc00e80151581007600480330082026a00cc00123de0024019806501362b045c88015a66a2e52004c0e700022d4407380650012011c804801523060554032809b13522d8c5b8815d09f2125c003810f2285005600480e7000201940238233118900361188000801300040738092800300247df800d01ce0002006c0011392003400e80b90002029c0198689020640ac40d80150daa00845988057266a006458e405794222caca6e8cc68043040c36a80a7004246bc043801919910086081913f003253cc58d4015820600e434487df002a00660178b9301ae4dec19d80072282057c241400d803a02e401c80a700661a2400c902b103620843f9800d0206015c3a88d4d0fbe03347668d0a803b0024017800121e20bc2004c0010c76000405c8033003a13b44e4802f001203cc40d868921e2402428584ff000e00845cf87de804300549bd8d4c803b1ac405c86ed0dc100364e48001805e40240358001001a00cc00e80b9014e019401c80211556209a010c065004200e4032868900b203cc40d87df0b4a117202cc03900ca029c41389ff05ae12845928ac122864dec043881b1032001c5918feb1e6610cc35486870ac22c9c99086450a1a185c27f9468803b0004978400d800201ac0198065001a0164978801c80b3117404a82f0803b007405391e100ca016427c8af718d253cc635405980ca0086505899329e62832006c01d000201ac0538065243a1acc40d87af001a00e401092f1104d008603289ff1556008416b80cb160900860328ad313d500360328415008d000603286b10002003463480b919824dec0678006801b01946e59009008d000605c80a7205620647998691047200cc03c80d1054a022432593210476098428b828704fa40ac410876100ca0b7c3ba87770e9e008402e8059000200340f08224811301ac03c80d10d62023c250937b000e48ac0328a0d09ee1694044408f80f2019404780d1814e40ac40c8f3300ca00240688007251e19149bd8fbf18d503464d68008819713dc289867f02ce540203cc0a72056208437f80651986391c9a1406b9bb21ec4004403381b6272406d807900d6001c0ad8185006640ac41088190dfe3ccc017811d019622c44c0406b81b601ac28880d101d61294008900921e229dc8a5818481d7303c03540d1a6f601aa056c15f114901e6056862701b601ac29b80332056034400890090676061450186310ad601e454d800681a301ac25280db006640ac40c8f33015a1b540c28a030c62303c0fc80ea8067277c19d8032815b01ac27b869101b602b441380d123e617542b58eff002102b60b180db05ae03c401790f1015a43cc0c240f1805e036c035853709421cf41a0842b13c5036e03580db2286208c3ee80f500ca03c40ad897c81e3019406d9143030a208437f881b01e201ac34494dd145608c40539241154503d60c3800681b701ac03284a50942036c00840f1830a14541188ac481d72894a20800681d3223c4f140e7a1e200ba070c6a1000d01ae03280e101ce494c07080e7139203a40358a1e81d31a4401781851726076400486350c6203a44ef91ed2056066c4108cd914a903a619d802e81cf00bc06c80e7172627240f388b7030a277c22a8a291f7e00e4344902b103a1fe43d8897a81cf00bc0328415152d0386070943b01ca3efc079881b0f5e50bc22a8a810072069a070c06501c202e454b40e1805e10545c981d9139230e40c28a290d22066c52840dba01229d206bc1ef1725032e878897e8187208c3ee80c280cb038461c80f310361f94032820503b24a8c90780e51bb2032c01790090d6250bc06b8415019d035e00e881b0f5e001c68e80f9187d033e6cd89ad0dd902be7568659051602bc38e40cb84620192064c68116d903162758006818712842dc40b9882a00ba059d42f000e1444994406582e215ec03282c11b020812056c9c91459027624a8010812f0a940be820c8123025c0488bf10b4a2e5c06c902f05962a9c81480fb28c2073c001803103ea027204bc09701222fc481792892051025e11880ad198a32540488bf119b633740e3883d1f7e40bc3d78096815b02448468bf0812302449758a0e81430b4c0319384812302441708cc505b22e5c0b18a57241e372c0728c6d24ae50bc64a4091815a0284056809123d6) (ReplayFast.packedGroup 6 0x19143f18565043e356c4af94870082050402b40d18246002c068829b248e07640488231002a1914092810f043d0346068804705b20b0402040d18dda3dc40348231002a034421f809081a319142b28e3d108218647f5880900ea034428893530582026a092c5ef12d9048e7a58123081e105c8fd4123804e3f2437641118f863ccc2b8807701b204441de86250c823692090c647030900a604e8028823b015c9ee80d8822b00ac9ee801c822301dc78b80d880a7008c5208b9b0bde2e42011c0230bc617745ca4023830a175c51f401f8046007c9b7805316c904261bf832880230e14008410186ae004207fc5fb002103e62f6801081eb135421e4007879a001a077c15d000d033e1e48006817f14a400340b582be001a056c439000d02a621d8006813310cc003404589260112002c5750009020e1d080b480eb18bc9d4403f892600fa038c30900e90116368818a807f13d43354033a39e199433894331011002e01f9009001602fc276801328c2130c21480ff0c261162005c03f01de00fc08b80bf0122002c70d870b0632001c27981330191002e0488117008a001c2798033000e13cc01f90090022176c28c800b0191011601f8945017d00fe04180bf008a024404c803f21e201c427c80a90026033c03cc2d9012901c605f80450122026401f90f10152004c057805c808b011400a80ad03ba01c406184f9011d01c605f807901e9011605f8415017e18dc07a8099002610646ef80f900e2011471140f9863204cc08b8f6302ba1952056c099017e17bc32292a327721f944048939015a13e402e908d018502b6047908d016101c600880bf01ea13b4369841100e218dc31d83e307b200543098d3121ae1bf49bf837b213a28c4275850d277a026600e84f9019101c603880bf01323d7c849409980e202fc208801101ea02641e483d505e642747ca8433022a0a74311829a80e302fc20c80f5010601c4092812b01320ef41e483cd07b6005488484fb054209940ec9461015a02443098d310a9a1e8408e4099a1ae4422038c0f9053204041ea80bf01ea026407c805309da03b42a484eb184e0fb4342815708220424038905a8213518478e410181ea03e405f8099002213b40808299253615248808d608203004407a83c91f061bf430990fd253503e605f8f5f0295026686b8521086612dc1b84083819613e4015403f81f210a407a8611007e03a430880110106045c05f80f5002a195c08090d7292a3c2408884f90131040608b85670022020c1de916a81f3105405f40efa012184407740bf80724024013801301f20b6403784f7005d02e63eb853e8167030c0d0807e815f0b640174009a31200241178b44814f39743628e6c8033053c00840158032402400a80bf0026048200cc01901ce029c00380152456029c003807982ba06d200cc015017e048400c80af00f2005405f80a7000e02cc1428ead040a0b0421c91290d2603a49ab40af81721a3400a812d0202042409180af002a02fc00c8d8d270904b6053806682430b6405740a78242039c00a80bf024201e416980b909e21a343ef882b10121f0c00c82d9015e004c9c28035111607640ee80a7012207f428f81170baa06540594121824202bc091c01505b202fa090c121087e036a090c0b909e21a3400a8dd9020220ac3e18035285e029a01ac51909b900060008034812f000404b40a180020282048c0010121047e0008ad8823b000409040ab800202aa04cc0010131045e000820c822700045f2411180022622087c0011331042e000907a821300044d341078002197a080c001117503e600092c881eb000417b40638002018a079c00105f103c60008aee81d7000474840e980021d6a073c00125f1036e00089aa81b3000464f40d780022de2068c00117d1033e0008bc4819b00045fe40cb80022612064c0011435030e000899a817f00045fd40b9800231da059c00119c902be0008ba0814f000464e409b80022d2204ac00116d5024e0008a9e811f000457f408980022cd2043c001164101fe0008adc80f30004599407780023342037c001171d01ae0008ac880cb00045d1405d8002271202cc0011615015e0008a88809b000451940478002296a020c001148d00ce00089f0805f00044d8402b800229f2010c00113c900760008c78802b40a400a86930f620b2ca22807e802b005484680ce802b000400a867c803300045584017800232147ff8090802b005416293bb0d560bc200ac0010a6e040c5d0801515620004165902f01b240a404b80fb234a226c21982b2802b0b2c00080151f7a31da00ac001193a108424980010a6e040c19c89cd205e039497c882e801b000459a86451665002631d83350215000600a8001005e00245c980d703ce04c44794009802a003400487b10521002600487b10029002603280090d62521c81588210ec2182c006802f06fe00540b1803307a24e240ec82271b32005c6e44015805e00540048001015e0054004802b005e1054000802f2012005407988191e66206c00480650d1200645b6811d079a13fc064868509d614348a58b271986283463594dd018641f433b4019802a00cc00c93350166452a00cc007005e40240008065003215ac00e4019800e00040179009002a019400c83bd097e0076661937b18d5006600380f310361f1403286b10032)))) (q (q (ReplayFast.packedGroup 6 0x2c0588033011e045416c8091012a015400f403f85824a0a00dc0610065001e0038063012218ac1188014801308cc07080bf1189001e004800700360036019800c8037001c29880008013189c00d4007800e0054316807d011200cc03e80150c5a14c4044400780fa1b4c313856b0012007406c8421007e140c00380430b26146402786411b6620f43e284db077a0122027c07d0012007406c803f000e14642b586d30c4e196431283bd02da1f1c3dd804f0dd6033416c806500d24d0408b8415020202746df406981c603d2027c03f0a06189c370404380fa002400e80d9007e001c36983190676027493987ad0f86010c1de91f080871b4c03e80d90632007419d809d24e61eb47998009007e001c6f086411b65001e28186d30c4e001c02780691bc2027418c8335068e1a6c32092730f5a3ccc372850d018a02a4209403f80fa036400e80090c4e01dc02180071bc219040348319007d01a6003856b00d2164c024c3eb00360122027c007097d010e03e8ff700ee007406c84210c2a15ec369850f009e43c408b869f010a02dc2358359008649cc3d687c309b60ef425f40438a1e108429f87d90f5e1f1448084db00860f049188108810b143c3dd87db23a1013e03e807701b2143c7fb801d0ad61b4c313804f063253c430881110171013e03b80d90a1e49cc3d68111009d01f6317862901220054004807d0c5e024431480150c62023c042802721e212fc08b83bd204e001a042c0f100fa14dc31480150c5e0244318938102260a4405980850132045c0df83c70bc6396425f861080fb026c03e862f0a62024204dc07d0c62189c848808680fb18c403e808708220266318807f0c5e024431480150ad61b4c3138085022e2abc398864705b2079c0f7800700d6081c8ae8058810b18c403f862f012243c4009813280fb18bc0488629002a00260f5800880eb065c0c8815080e71464063406781fe03e4213406186ce50e417882bf28761a4c35585c7057100f6814803384620054019803d087e036c21f80910aca1a2c096800b00e61594096810f052a17bc0b981d91b6900f6019843f025a019c03e8075007a0b54057403d812204b408785ef002a159406d80b100c21f9c2bf8415007901f6019843f012200542b280db0d1604b4005807280eb03440194067806610fc04880150aca036c345812d0016019c039c8130fee1862033c12d021e0b040954033887e036c04880cd0066004c09680c90d163f44645841500ed01860b980cc8003005c94b8001022e0034178806700c20054073801f009a06a4035401f81d2039c00a81170016067c015805b0d1a007a030c001001a0bc4039805b00ea0b5c030802e80eb0004006807300b60bc403a4073800200341788073009a01d6030806a80e74a5c0008117001a0bc40338027001601cc042807500f9021651781f50d1a025203ec63100164a5c015868d0fd501ce94b8001001a019c318811705e20284a308027001601cc015868d0fd601d62ea8f01290d01ce517828119de0f14679406785e2061403280618596025a00fc117002a039c0748b98801b000408b800b020e03c4148800d00c2061404480cd021a02442b5801f006608d44a640618016000408380f105220034033868d00c218c4031807f0ad6007c11a82d9129a01aa033c001252e02c416c90d9012901860788107022e002c40986ff00c20484023866705b21754a4390ff00810186005810710261bfc7e3400d822e005407380e90cae33f403e4001801a1bec03380610001019e00f82350f6500060788107001a15a4354800b252e039c44581fd00e6004c2ea80010067019416c80cc80030054019919b0d1a0002006d3df00164a5c048907900c6019c00a8085020e204c03c87e90dfe003403a8c91008e175469882d906da0104101875680eb17bca5b400d809a003403a807e810b019c9ef86a900c21a1c2ba8b45205d018621b809900c240a2033c063252e41e49ef94df046a0b2c07880670016041c1ee8f4280f3061404480cd03ba4e12033c07f05b21d5c035402180420b5c0474061839e08dc37a405b809a0b5c065404f822e1a7c0808752802f005c00dc7b101ee003c9c481e726e2006c2858f1f030223cc20a808522c2196403086108037019c00d807909e21a340968103278602ac02d88130dfe20ac3f68f33002a3764007804f01360334322931f022e15a4354888b00e6175407886668137019c00d807909e2376400a868d026e04143228d58809f013c04d810585b2019204dcc170261013e0668c17009d016e0968103278602ac00a8dd900ce006c03c84f1001e04dc16993712712033404d804703ce19140d488f3022e45749ef805a80370414007c7b10992005c9e1812d00360244642813705a60334023825f022e08cc00781ab0275028632381168037024403393c3026e18cc345913100f2006c27880cd008e077404f401b825a019c09b807909e2028416c801b0081005e36d812d0c6e005a09dc12d27124edc68241378f6204b403f8dd902670b64035407982664f0c0588137002601e2050c09120f207740504137882a04ce3d88f1e82630b6406b412d88de048a092c0d1024a0b2c095c29b248e076404882310bde25b400a412581a2009c80481230016024c0158511059640a4817924703b208c40728091002a) (q (ReplayFast.packedGroup 5 0x424a007c001059e0a6c7e280fb067e073c6828d99168a003c365808d244e1b74870400f88da0002006d1090d4a02ec08c860d014a428a005c0a31a461c7c0a84007800e34e2004c4530119001e00080110106029a000c0010852003c0038009020e002c048868b00c601e4004800d00c6001c083800b01221a2c078919a801b00048048d30801300cc003cfbf0003002401580150c8a0084346801d001a006c00380010052005c02c869b0a26418481780e512bd005e0068027002e006c004802b003e01240148537002e006c000800900560054010868d003a001c9ee811d00b628e4790402980560054004801d006a00a4049802f27ba024201ac01b001a1154043402f8056003401380170012006c22a90f1003e021a015c021001a47bc01780170036000402b8a39005500be00686f10012003400b801b000247bc346801d000e00bc01a8059023e00aa01ac2d7013d00be00b802e805700bc006902f01ca0d9c00e801b000e108441782d700d60034817902900360b2c013802b00b500be006902f20520b2c1b38027019600bc015c097006e537a010c00d006a00541b380950036009c00b80210056023c004801d000e0b2c8179029012e076401b9079013d00de31a818d21f900d60068027002e006c0478009003a185408a8049003d007600684550071006e004800d0c7e009c848812501de26d2004c00d0596002400b80f31d4e002400b80f3001a009c06481850036019404b801d000e4f7c1b5857301b200a41968077008a02b40678316801300a403b8039003a1a34006800710621ed400480d926062402004c01d0d1a00a401c800700ee20ac3e18c1b000200f40ec801b005200e400e868d000e204c3f4800d004e07a4a3081eb0012024400a92a30baa050ca43402988aa00360198007002e002c006801d0192022406682d50d1a061408582d90db201943b6803e801b00340588017001600cc047803b05b20b0404a400d8086005c005868d001a017406580eb0066041c061880105b228bc0ec81dd005e045c04880130c6a3b3a006c043002e001c02080470d1a002c019800d00fe041c0788037145e045c01480e5054207647a140298d1a20ac3e18035005202d47a1808103ba0242020c017009e003401980f105aa1a3400b800b000e015402682d91e8636340204055808608d401980f1002e002c00382d50d1a0b645758c8b10123f1c08b805501ae01bc20a802880ab004c102875721e2430a027c0e505aa1a3400b800b00660a8414e80f103b20b044008132809343c40484043802a191400b800b00861a3400a8033020e022c404800701e219a2021c015002e) (ReplayFast.packedGroup 4 0x1b84a52900b00e9001600082cf05360bbc00082cf001a0014013800701a625547244007802200041678007000a005400586c90c121bcc00082cf05360a7402881cf11ed002e000800f059e0a7414d800d00160014013801328c21b9c0c28fe9037a42bc07694bb039e135c0338fb2802b000400782cf053a0a6c0098ddd0dce3fa485780ed2126073c35e89168023000400782cf053a00340038005003237741ea83e10dce3fa4a0880dd09ae1bd403880c4801f001408d8000801b3f24000400b80120bbc0008013059e0024002802728c237c406a8264801301b4000400780020b3c000800514d6000414d829d00a200140099461000e1a8ca4a4007a1960abc91280dd22f90016000800b0d8a1afc14d829d00a212f40768005039e1012002c00100161b1414d829d0d7e002409e800502723f24009812728c2000c24885d509ca00440038ed927e2003469481771ade11a4060800e802338a46b68e5b1dbe3b6c23480bd001f0fd401240058002002c362829b0d7e1a1c00285870c19003600180111c563ae4a32880e80170004009800b059e3f24006829a8017000401382cf1f8a3f2407d80ed0536003c0f581e7114a162c2c485870ede0054005911500f6005c37086bb244e012a00bc0010dba1b2c45f86f2802b000416791510aae))) (q (ReplayFast.packedGroup 3 0x614521896d084d000e000820b22123de414e829b039e3ecc0949461000e014c4298003030a109c2eb8001018e06c4249833f14ed000e00182171c41002e00086dd053a0a6c0e78fb329be001c00280dd00a200c40729461077a1dec2749227060e101c186814511721a8c35d80df2212048c067800d001610940d680728017375c005802306aa374a006d109053a537c00380e528c252ec6eb800b1ba603f41aa400980020a7414d81cf1f6608a4028800501ba00c48dd86cb0d9e442434186810011002e5b38b8b1f622dd2004c3a3075a402c18b88fd02a1001e00086e7001200142658de30c0e0a7406e805102d6) (q (ReplayFast.packedGroup 2 0x402f800380020014268800105360a7402881cf01ba001400188b70c0e242418a86ce8007000414e80dd0536073c02880311b3205ac00486dd00061aec097400380020024005829d0536073c7d994df02520764a30800704163de48848657000652ec70f800d1be23b0477c8eed026a0fcc0168e62801b) (ReplayFast.packedGroup 0 0x4167800105ea000400180130f52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37518 : (runProg 6 (evenMask 217) (s37518,get4 s37518 0) p37518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h31 h63 h64 h76 h84 h90 h93 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s37518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3809,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5664,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2694,Z7155,Z2694,Z2694⟩⟩,⟨⟨(R Z270 u38 38),(R Z4162 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1195,(R Z5158 u84 84),Z1195,Z1195⟩,⟨Z2233,(R Z5793 u120 120),Z2233,Z2233⟩,⟨(R u121 Z2955 121),Z7519,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4495,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1672 1),Z5277,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z6701,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z7812,Z3337,Z3337⟩⟩,⟨⟨(R Z704 u94 94),(R Z4917 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1820,Z5484,Z1820,Z1820⟩,⟨Z2582,Z6865,Z2582,Z2582⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5061 u84 84),Z989,Z989⟩,⟨(R u57 Z2086 57),(R Z5684 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u85 Z2758 85),(R Z7238 u28 28),(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u71 Z320 71),Z4227,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5178 u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2254,Z5817,Z2254,Z2254⟩,⟨(R u57 Z3033 57),Z7605,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4599,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1726,Z5296,Z1726,Z1726⟩,⟨Z2428,Z6741,Z2428,Z2428⟩,Z3388⟩,⟨⟨Z774,Z4956,Z774,Z774⟩,⟨(R u104 Z1849 104),Z5504,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u21 21),(R Z5097 u84 84),(R Z1098 u21 21),(R Z1098 u21 21)⟩,⟨Z2147,(R Z5705 u120 120),Z2147,Z2147⟩,⟨Z2825,Z7292,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4343,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5216,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2280,Z5839,Z2280,Z2280⟩,⟨Z3114,(R Z7695 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z589 76),Z4650,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨(R Z2477 u64 64),Z6789,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3456⟩,⟨⟨Z811,Z4987,Z811,Z811⟩,⟨(R Z1894 u38 38),Z5613,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2656,Z6968,Z2656,Z2656⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5130 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨Z2879,(R Z7450 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4439,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨(R (R Z2320 u13 13) u61 61),Z5864,(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7746 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z4702,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1789,Z5466,Z1789,Z1789⟩,⟨Z2507,Z6831,Z2507,Z2507⟩,Z3512⟩,⟨⟨(R Z889 u26 26),Z5017,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5632,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2672,Z7049,Z2672,Z2672⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5669 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2713 u120 120),Z7170,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4175 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1203,(R Z5163 u84 84),Z1203,Z1203⟩,⟨Z2238,Z5798,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7566,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,Z4554,Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5282 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z6720,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z7832,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨Z2599,Z6879,Z2599,Z2599⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 (R u85 Z1051 85) 93),(R Z5066 u84 84),(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨(R u57 Z2099 57),Z5689,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z2774 62),(R Z7249 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4243 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5183 u84 84),Z1355,Z1355⟩,⟨(R Z2267 u12 12),Z5821,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3058 121),Z7614,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4610 u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1735 u38 38),Z5301,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2440,(R Z6754 u28 28),Z2440,Z2440⟩,Z3415⟩,⟨⟨(R u76 Z785 76),Z4960,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1854,Z5590,Z1854,Z1854⟩,⟨Z2638,Z6933,Z2638,Z2638⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R Z5115 u84 84),Z1102,Z1102⟩,⟨Z2160,Z5756,Z2160,Z2160⟩,⟨Z2832,Z7412,Z2832,Z2832⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4355,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u76 Z1430 76),Z5220,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2284 76),(R Z5844 u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3119 u122 122),Z7714,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4658,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1758,Z5441,Z1758,Z1758⟩,⟨(R u104 Z2482 104),Z6802,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3471⟩,⟨⟨(R u1 Z825 1),Z4993,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1902 102),Z5618,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2660,Z6990,Z2660,Z2660⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5134 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2207,Z5775,Z2207,Z2207⟩,⟨(R (R Z2902 u40 40) u64 64),Z7465,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4450,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1649,Z5253,Z1649,Z1649⟩,⟨(R u77 Z2339 77),Z6049,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u126 Z3303 126),(R Z7752 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z666,(R Z4722 u120 120),Z666,Z666⟩,⟨Z1793,(R Z5470 u120 120),Z1793,Z1793⟩,⟨(R u121 Z2535 121),Z6836,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩,⟨⟨(R u90 Z907 90),Z5022,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5636,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2676,(R Z7097 u28 28),Z2676,Z2676⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,Z5047,Z973,Z973⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5674,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7198,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5168 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2242,Z5803,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7587,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z518 u12 12),Z4571,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2404 63),Z6728,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3373⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z4930,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1834,Z5494,Z1834,Z1834⟩,⟨(R Z2610 u122 122),Z6887,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u93 (R u85 Z1058 85) 93),(R (R Z5070 u84 84) u120 120),(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R u121 Z2119 121),Z5694,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2787 62),(R Z7255 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4318,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z5188 u84 84),Z1376,Z1376⟩,⟨Z2271,Z5826,Z2271,Z2271⟩,⟨Z3071,Z7628,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z581 76),Z4623,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1741,(R Z5307 u120 120),Z1741,Z1741⟩,⟨(R Z2451 u127 127),Z6761,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3425⟩,⟨⟨(R u76 Z795 76),Z4964,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1858,Z5594,Z1858,Z1858⟩,⟨Z2644,Z6945,Z2644,Z2644⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1109 85),(R Z5120 u84 84),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z2171,Z5761,Z2171,Z2171⟩,⟨Z2848,Z7421,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z368 71),Z4363,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u76 Z1439 76),Z5239,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2288 76),(R Z5850 u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3190 62),Z7719,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z597 76),Z4666,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1768,Z5447,Z1768,Z1768⟩,⟨(R u104 Z2489 104),Z6810,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3498⟩,⟨⟨(R u65 Z847 65),Z4998,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,(R Z5622 u120 120),Z1914,Z1914⟩,⟨Z2664,(R Z6999 u28 28),Z2664,Z2664⟩,Z3754⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4131 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5149 u84 84),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2217,(R Z5780 u120 120),Z2217,Z2217⟩,⟨(R u57 Z2935 57),Z7483,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4459 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5268,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2354 62),Z6441,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,(R Z7764 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z675 u13 13),(R Z4908 u84 84),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1805,Z5475,Z1805,Z1805⟩,⟨(R u121 Z2544 121),(R Z6844 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩,⟨⟨(R Z913 u84 84),Z5027,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2680,Z7105,Z2680,Z2680⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z5052,Z980,Z980⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5678,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z7217 u28 28),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4219,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1328 90),(R Z5173 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2247,(R Z5808 u120 120),Z2247,Z2247⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7593 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4583,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨(R u63 Z2413 63),Z6735,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3382⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z4934 u120 120),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1844 u40 40),Z5499,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2619,Z6893,Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5092 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z5699 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2807 126),Z7274,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4334,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1390 u89 89) u95 95),Z5212,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨Z2276,(R Z5832 u120 120),Z2276,Z2276⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7690 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4638 u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1749 102),Z5433,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2455,(R Z6783 u28 28),Z2455,Z2455⟩,Z3451⟩,⟨⟨Z800,Z4983,Z800,Z800⟩,⟨(R u104 Z1863 104),Z5609,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2649,(R Z6961 u28 28),Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R Z5124 u84 84) u120 120),Z1121,Z1121⟩,⟨(R Z2185 u122 122),(R Z5765 u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7442,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5243,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2306,(R Z5857 u120 120),Z2306,Z2306⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7732,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u77 Z632 77),(R Z4683 u120 120),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1779,(R Z5451 u120 120),Z1779,Z1779⟩,⟨(R u104 Z2497 104),Z6815,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3505⟩,⟨⟨Z864,Z5013,Z864,Z864⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5627,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2668,Z7020,Z2668,Z2668⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,(R Z5153 u84 84),Z1183,Z1183⟩,⟨Z2224,(R Z5786 u120 120),Z2224,Z2224⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4478,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1658 u94 94),Z5272,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2367 62),Z6517,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3323,(R Z7768 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u77 Z680 77),(R Z4913 u84 84),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3611⟩,⟨⟨Z938,Z5032,Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z5647 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2684,(R Z7130 u28 28),Z2684,Z2684⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z5038,Z961,Z961⟩,⟨(R u71 Z2016 71),Z5665,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2695,Z7160,Z2695,Z2695⟩⟩,⟨⟨(R Z272 u38 38),(R Z4163 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1197,(R Z5159 u84 84),Z1197,Z1197⟩,⟨Z2235,Z5794,Z2235,Z2235⟩,⟨(R u121 Z2956 121),Z7520,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,Z4499,Z484,Z484⟩,⟨(R u1 Z1675 1),Z5278,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6713,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3351,Z7813,Z3351,Z3351⟩⟩,⟨⟨Z705,(R (R Z4918 u84 84) u120 120),Z705,Z705⟩,⟨Z1821,(R Z5485 u120 120),Z1821,Z1821⟩,⟨Z2585,Z6866,Z2585,Z2585⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z992 u28 28),(R Z5063 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u85 Z2761 85),Z7241,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5179 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2256,Z5818,Z2256,Z2256⟩,⟨(R u121 Z3046 121),Z7608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4602,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1728,Z5298,Z1728,Z1728⟩,⟨Z2429,Z6744,Z2429,Z2429⟩,Z3390⟩,⟨⟨(R Z779 u12 12),Z4957,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z1850 104),(R Z5506 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2634,Z6899,Z2634,Z2634⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1099 u21 21),(R Z5098 u84 84),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z2151,Z5753,Z2151,Z2151⟩,⟨Z2826,Z7398,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),Z4347,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1424 90),Z5217,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2281 76),(R Z5840 u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3115,(R Z7696 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z590 76),Z4651,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1755 102),Z5438,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6791,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3458⟩,⟨⟨(R u1 Z814 1),(R Z4988 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5614 u120 120),Z1897,Z1897⟩,⟨Z2657,Z6969,Z2657,Z2657⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5131 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z5771 u120 120),Z2194,Z2194⟩,⟨Z2885,(R Z7451 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4442,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u31 Z1608 31),Z5250,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R (R Z2321 u13 13) u61 61),(R Z5866 u120 120),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7747 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨Z1790,Z5467,Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z6832,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨(R u90 Z895 90),(R Z5018 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5633,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2673,Z7079,Z2673,Z2673⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u84 84),Z5043,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z5670,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7172,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4178 u84 84) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1207,(R Z5165 u84 84),Z1207,Z1207⟩,⟨Z2239,(R Z5799 u120 120),Z2239,Z2239⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4562,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1695 65),Z5283,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6724,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3357,Z7837,Z3357,Z3357⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4925,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1828,Z5490,Z1828,Z1828⟩,⟨Z2602,Z6883,Z2602,Z2602⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1053 85),(R Z5067 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u121 Z2112 121),(R Z5690 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2777 62),(R Z7250 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4245,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u31 Z1358 31),(R (R Z5184 u84 84) u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2268 u12 12),Z5823,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u121 Z3059 121),Z7615,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4611 u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1738 u38 38),Z5303,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2448 u127 127),Z6756,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3417⟩,⟨⟨Z788,Z4961,Z788,Z788⟩,⟨(R u104 Z1855 104),Z5591,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2640,Z6935,Z2640,Z2640⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1103 85),(R Z5117 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2161,Z5757,Z2161,Z2161⟩,⟨(R u63 Z2833 63),(R Z7413 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4358 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5235,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2285,Z5845,Z2285,Z2285⟩,⟨(R Z3120 u122 122),Z7715,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z594 76),Z4659,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨(R u104 Z2485 104),Z6805,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3472⟩,⟨⟨(R u1 Z827 1),Z4994,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1903 102),Z5619,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2661,(R Z6994 u28 28),Z2661,Z2661⟩,Z3739⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4115,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5135 u84 84) u120 120),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2210,(R Z5776 u120 120),Z2210,Z2210⟩,⟨(R (R Z2903 u40 40) u64 64),Z7466,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4451,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1650,Z5254,Z1650,Z1650⟩,⟨(R Z2342 u125 125),(R Z6309 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3306 126),(R Z7753 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z667,(R Z4723 u120 120),Z667,Z667⟩,⟨Z1794,Z5471,Z1794,Z1794⟩,⟨(R u121 Z2538 121),Z6837,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3533⟩,⟨⟨(R u90 Z908 90),Z5023,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1975 102),Z5638,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2677,Z7100,Z2677,Z2677⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z974,(R Z5048 u120 120),Z974,Z974⟩,⟨(R u104 Z2061 104),Z5675,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7200,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5169 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2243,(R Z5804 u120 120),Z2243,Z2243⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4575,Z519,Z519⟩,⟨(R u65 Z1703 65),Z5288,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2407 63),Z6729,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3375⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1838,Z5495,Z1838,Z1838⟩,⟨(R Z2611 u122 122),Z6888,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R u93 (R u85 Z1064 85) 93),(R Z5071 u84 84),(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨(R u121 Z2121 121),(R Z5695 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2790 62),Z7265,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4319,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1377,(R (R Z5190 u84 84) u120 120),Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z5828,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3092 u64 64),Z7630,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4627,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1743 102),Z5308,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2452 u127 127),Z6779,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3427⟩,⟨⟨(R u76 Z796 76),Z4979,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1860,(R Z5595 u120 120),Z1860,Z1860⟩,⟨Z2645,Z6946,Z2645,Z2645⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5121 u84 84),Z1114,Z1114⟩,⟨Z2177,Z5762,Z2177,Z2177⟩,⟨Z2863,(R Z7434 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4422,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u62 Z1515 62),Z5240,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2289,Z5853,Z2289,Z2289⟩,⟨(R u62 Z3191 62),Z7727,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4667,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨Z2490,Z6811,Z2490,Z2490⟩,Z3500⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z4999 u120 120),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1923 u69 69),Z5623,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2665,Z7009,Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4139 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5150 u84 84),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2220,Z5781,Z2220,Z2220⟩,⟨(R u57 Z2936 57),Z7484,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z473,Z4462,Z473,Z473⟩,⟨(R (R Z1654 u94 94) u95 95),Z5269,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u62 Z2358 62),Z6445,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3319,(R Z7765 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z676 u13 13),(R Z4909 u84 84),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1808,Z5476,Z1808,Z1808⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨Z917,Z5029,Z917,Z917⟩,⟨(R u7 Z1993 7),Z5643,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2681,Z7121,Z2681,Z2681⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5054 u120 120),Z982,Z982⟩,⟨(R u104 Z2074 104),Z5680,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2743 u21 21) u61 61),Z7220,(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4222,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5174 u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7594 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4590,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1714,Z5293,Z1714,Z1714⟩,⟨(R u63 Z2415 63),Z6737,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3384⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1845 104),(R Z5500 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2620,Z6894,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1087,(R Z5094 u84 84),Z1087,Z1087⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7275,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4338,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u89 89),Z5213,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u76 Z2277 76),Z5833,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3102,(R Z7691 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z586 76),(R Z4639 u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u102 Z1750 102),Z5434,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2461,Z6785,Z2461,Z2461⟩,Z3452⟩,⟨⟨(R u76 Z801 76),Z4984,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1868,Z5610,Z1868,Z1868⟩,⟨Z2651,Z6963,Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5125 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2186 u122 122),Z5766,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2874 u120 120),(R Z7445 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4434,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5244 u120 120),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2316 u61 61),Z5858,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3201 126),(R Z7741 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 (R u77 Z635 77) 93),Z4687,(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨Z1782,Z5452,Z1782,Z1782⟩,⟨(R u104 Z2498 104),Z6816,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3506⟩,⟨⟨Z868,Z5014,Z868,Z868⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5628,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2669,Z7023,Z2669,Z2669⟩,Z3760⟩⟩,⟨⟨⟨Z247,(R Z4154 u84 84),Z247,Z247⟩,⟨Z1187,(R (R Z5154 u84 84) u120 120),Z1187,Z1187⟩,⟨Z2226,Z5790,Z2226,Z2226⟩,⟨(R u57 Z2946 57),(R Z7512 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4482,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1659,Z5273,Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z6525,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z7799,Z3324,Z3324⟩⟩,⟨⟨(R u77 Z683 77),(R Z4914 u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1816,Z5481,Z1816,Z1816⟩,⟨Z2560,Z6859,Z2560,Z2560⟩,Z3613⟩,⟨⟨Z940,(R Z5033 u120 120),Z940,Z940⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5648,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2685,(R Z7135 u28 28),Z2685,Z2685⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5039 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z5666,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2700,Z7167,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),(R Z4167 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1200,(R Z5160 u84 84),Z1200,Z1200⟩,⟨Z2236,Z5796,Z2236,Z2236⟩,⟨(R u121 Z2961 121),(R Z7529 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4506,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1689 65),Z5279,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2390 126),Z6716,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z7815,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R Z4919 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z5486,Z1822,Z1822⟩,⟨Z2586,Z6867,Z2586,Z2586⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z994 u28 28),(R Z5064 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2093 57),Z5687,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2766 u125 125),Z7244,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4235,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z5180 u84 84) u120 120),Z1341,Z1341⟩,⟨Z2259,Z5819,Z2259,Z2259⟩,⟨(R u121 Z3047 121),Z7609,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4603,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1732,Z5299,Z1732,Z1732⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,Z3412⟩,⟨⟨(R Z780 u12 12),Z4958,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1851 104),Z5588,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2635,Z6900,Z2635,Z2635⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1100 u21 21),(R (R Z5099 u84 84) u120 120),(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z2157,Z5754,Z2157,Z2157⟩,⟨(R u63 Z2827 63),Z7400,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4350,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1426 76),Z5218,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2282,Z5841,Z2282,Z2282⟩,⟨Z3117,Z7705,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z591 76),Z4654,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u102 Z1756 102),Z5439,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6795,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3469⟩,⟨⟨(R u1 Z819 1),Z4989,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1899 102),Z5615,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5132 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z7452 u28 28),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z440,Z4443,Z440,Z440⟩,⟨(R u31 Z1614 31),Z5251,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u77 Z2334 77),(R Z5869 u120 120),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7750 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4711 u120 120),Z663,Z663⟩,⟨Z1791,Z5468,Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6833,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3528⟩,⟨⟨Z897,Z5019,Z897,Z897⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5634,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2674,Z7092,Z2674,Z2674⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z969,(R Z5044 u120 120),Z969,Z969⟩,⟨(R u71 Z2023 71),Z5672,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7192 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4179 u84 84) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1210,(R Z5166 u84 84),Z1210,Z1210⟩,⟨Z2240,Z5800,Z2240,Z2240⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7584,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4567,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1698 65),Z5285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3359,Z7838,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),Z4927,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1832,(R Z5491 u120 120),Z1832,Z1832⟩,⟨(R Z2607 u122 122),Z6884,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u85 Z1054 85) 93),(R Z5068 u84 84),(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨(R u121 Z2115 121),Z5691,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2781 62),(R Z7253 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4246,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5185 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,Z5824,Z2269,Z2269⟩,⟨(R u121 Z3060 121),Z7616,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4614,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u102 Z1739 102),(R Z5304 u120 120),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2449,Z6757,Z2449,Z2449⟩,Z3422⟩,⟨⟨(R u76 Z790 76),Z4962,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 Z1856 104),Z5592,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2642,Z6939,Z2642,Z2642⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1105 85),(R Z5118 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2162,(R Z5758 u120 120),Z2162,Z2162⟩,⟨(R u63 Z2836 63),Z7415,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4359 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1433 90),Z5237,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2286 76),(R Z5847 u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3121 u122 122),Z7716,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4662 u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨Z2487,Z6807,Z2487,Z2487⟩,Z3489⟩,⟨⟨(R u65 Z840 65),Z4995,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1905 102),Z5620,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2662,(R Z6995 u28 28),Z2662,Z2662⟩,Z3741⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4123 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5136 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z5777,Z2212,Z2212⟩,⟨(R (R Z2904 u40 40) u64 64),Z7470,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4455,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1651,(R Z5255 u120 120),Z1651,Z1651⟩,⟨Z2348,Z6357,Z2348,Z2348⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7757 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z669,(R Z4904 u84 84),Z669,Z669⟩,⟨Z1799,Z5473,Z1799,Z1799⟩,⟨(R u121 Z2541 121),(R Z6840 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨Z909,Z5024,Z909,Z909⟩,⟨Z1977,Z5639,Z1977,Z1977⟩,⟨Z2678,Z7103,Z2678,Z2678⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z5049,Z976,Z976⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5676,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2719,Z7208,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5170 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2244,Z5805,Z2244,Z2244⟩,⟨(R u57 Z3021 57),(R Z7590 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4579 u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),(R Z5289 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2409 63),Z6731,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3376⟩,⟨⟨(R u71 Z740 71),Z4932,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1839 u40 40),(R Z5496 u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2612 u122 122),Z6890,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 (R u85 Z1067 85) 93),(R Z5089 u84 84),(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨(R u121 Z2123 121),Z5696,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2803 126),Z7268,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨(R (R Z1388 u89 89) u95 95),Z5209,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2274,(R Z5829 u120 120),Z2274,Z2274⟩,⟨(R (R Z3093 u28 28) u64 64),Z7632,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4631,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u102 Z1744 102),(R Z5310 u120 120),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2453 u127 127),Z6780,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3428⟩,⟨⟨(R u76 Z797 76),Z4981,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z1861 104),Z5596,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2646,Z6948,Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z5122 u84 84),Z1115,Z1115⟩,⟨Z2180,Z5763,Z2180,Z2180⟩,⟨Z2864,Z7436,Z2864,Z2864⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4423,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 Z1516 62),Z5241,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2295,(R Z5854 u120 120),Z2295,Z2295⟩,⟨(R u62 Z3192 62),Z7728,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u93 (R u77 Z628 77) 93),Z4675,(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨(R u104 Z2491 104),Z6812,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3501⟩,⟨⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5625,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2666,Z7012,Z2666,Z2666⟩,Z3757⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4142 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R Z5151 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,(R Z5783 u120 120),Z2222,Z2222⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4463,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5270,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u62 Z2360 62),(R Z6493 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,(R Z7766 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z677 u13 13),(R Z4911 u84 84),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1813,Z5477,Z1813,Z1813⟩,⟨(R u121 Z2548 121),(R Z6846 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨Z926,Z5030,Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z5644 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2682,Z7124,Z2682,Z2682⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,(R Z5058 u84 84),Z983,Z983⟩,⟨(R (R u104 Z2081 104) u120 120),Z5681,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R (R Z2744 u21 21) u61 61),Z7223,(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5175 u84 84) u120 120),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2250,Z5812,Z2250,Z2250⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7595 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z535,Z4594,Z535,Z535⟩,⟨Z1715,Z5294,Z1715,Z1715⟩,⟨(R u63 Z2417 63),(R Z6738 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3385⟩,⟨⟨Z758,Z4953,Z758,Z758⟩,⟨Z1846,Z5501,Z1846,Z1846⟩,⟨Z2623,Z6895,Z2623,Z2623⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R Z5095 u84 84),Z1088,Z1088⟩,⟨Z2131,(R Z5702 u120 120),Z2131,Z2131⟩,⟨(R u126 Z2816 126),Z7287,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4339,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1393 u89 89) u95 95),Z5214,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨(R u76 Z2278 76),(R Z5835 u120 120),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3103,(R Z7693 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z587 76),Z4642,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1752,Z5435,Z1752,Z1752⟩,⟨Z2467,Z6786,Z2467,Z2467⟩,Z3454⟩,⟨⟨(R u76 Z803 76),Z4985,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨Z2652,Z6964,Z2652,Z2652⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R Z2187 u122 122),Z5768,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7446 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4435,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5245,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R (R Z2318 u13 13) u61 61),(R Z5860 u120 120),(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,⟨(R u126 Z3202 126),(R Z7744 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 (R u77 Z641 77) 93),Z4695,(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨Z1787,Z5464,Z1787,Z1787⟩,⟨(R u104 Z2500 104),Z6817,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3509⟩,⟨⟨Z877,Z5015,Z877,Z877⟩,⟨(R u102 Z1957 102),(R Z5629 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2670,Z7031,Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨Z268,(R Z4155 u84 84),Z268,Z268⟩,⟨Z1189,(R Z5155 u84 84),Z1189,Z1189⟩,⟨Z2230,Z5791,Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z7514,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4486,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1663 1),(R Z5274 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),Z6529,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,Z7801,Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z4915 u84 84),Z689,Z689⟩,⟨Z1817,Z5482,Z1817,Z1817⟩,⟨Z2576,Z6860,Z2576,Z2576⟩,Z3615⟩,⟨⟨Z942,Z5034,Z942,Z942⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5650 u120 120),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2686,Z7148,Z2686,Z2686⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z5040,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z5668,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2706,Z7168,Z2706,Z2706⟩⟩,⟨⟨(R u102 Z289 102),(R Z4171 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1201,(R (R Z5162 u84 84) u120 120),Z1201,Z1201⟩,⟨Z2237,Z5797,Z2237,Z2237⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7561,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z486 90),Z4507,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1692 65),Z5280,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6718,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3353,Z7828,Z3353,Z3353⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4922,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1826,Z5488,Z1826,Z1826⟩,⟨Z2590,Z6878,Z2590,Z2590⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z996 u28 28),(R Z5065 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2095 57),Z5688,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2772,Z7247,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),Z4239,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u31 Z1352 31),(R Z5181 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2264 u12 12),(R Z5820 u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3048 121),Z7610,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4607,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1734 u38 38),(R Z5300 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2438,Z6746,Z2438,Z2438⟩,Z3413⟩,⟨⟨(R Z783 u12 12),Z4959,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1852,Z5589,Z1852,Z1852⟩,⟨Z2637,Z6913,Z2637,Z2637⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4051 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u21 21),(R Z5100 u84 84),(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z2159,Z5755,Z2159,Z2159⟩,⟨(R u63 Z2830 63),Z7404,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4351,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z5219 u120 120),Z1427,Z1427⟩,⟨(R u76 Z2283 76),Z5843,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3118 u122 122),Z7708,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4655,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1757 102),(R Z5440 u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6796 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3470⟩,⟨⟨(R u1 Z821 1),Z4992,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1900 102),Z5617,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2659,Z6984,Z2659,Z2659⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4111 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5133 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z5774,Z2198,Z2198⟩,⟨(R Z2900 u64 64),Z7461,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4447,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5252,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u77 Z2336 77),Z6029,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u126 Z3302 126),(R Z7751 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z664,Z4715,Z664,Z664⟩,⟨Z1792,Z5469,Z1792,Z1792⟩,⟨(R u57 Z2518 57),Z6835,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3530⟩,⟨⟨(R u90 Z899 90),Z5021,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5635 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2675,Z7096,Z2675,Z2675⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5045,Z971,Z971⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5673,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2716 u84 84),Z7195,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4182 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1229 u84 84),(R Z5167 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨Z3018,Z7586,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u12 12),Z4570,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6727,Z2402,Z2402⟩,Z3372⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4929,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1833,Z5492,Z1833,Z1833⟩,⟨(R Z2608 u122 122),Z6886,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1056 85),(R Z5069 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2783 62),(R Z7254 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R (R Z5187 u84 84) u120 120),Z1375,Z1375⟩,⟨Z2270,(R Z5825 u120 120),Z2270,Z2270⟩,⟨(R Z3069 u127 127),Z7627,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4615,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1740,Z5305,Z1740,Z1740⟩,⟨(R Z2450 u127 127),Z6760,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3424⟩,⟨⟨(R u76 Z791 76),(R Z4963 u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u104 Z1857 104),Z5593,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2643,Z6942,Z2643,Z2643⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1108 85),(R Z5119 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨Z2838,Z7416,Z2838,Z2838⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4362,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5238,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2287 76),Z5848,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3123 u122 122),Z7717,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4663 u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1767,Z5446,Z1767,Z1767⟩,⟨(R u104 Z2488 104),(R Z6808 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3491⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z4996,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1909,Z5621,Z1909,Z1909⟩,⟨Z2663,(R Z6998 u28 28),Z2663,Z2663⟩,Z3752⟩⟩,⟨⟨⟨Z164,(R Z4130 u84 84),Z164,Z164⟩,⟨(R u71 Z1165 71),(R Z5148 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,Z5779,Z2213,Z2213⟩,⟨(R u57 Z2933 57),Z7472,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4458 u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1652,Z5256,Z1652,Z1652⟩,⟨(R u62 Z2351 62),Z6405,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z674 u13 13),(R Z4906 u84 84),(R Z674 u13 13),(R Z674 u13 13)⟩,⟨Z1802,Z5474,Z1802,Z1802⟩,⟨(R u121 Z2542 121),(R Z6841 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3547⟩,⟨⟨(R u90 Z910 90),Z5025,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1990 7),(R Z5640 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2679,Z7104,Z2679,Z2679⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,(R Z5051 u120 120),Z977,Z977⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5677 u120 120),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2740 u61 61),Z7211,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4218,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5172 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2245,Z5807,Z2245,Z2245⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4582,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1706,Z5290,Z1706,Z1706⟩,⟨(R u63 Z2411 63),Z6733,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3380⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z4933,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1843 u40 40),Z5497,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5090 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u121 Z2125 121),Z5698,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7272,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1389 u89 89) u95 95),Z5210,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨(R u76 Z2275 76),Z5830,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7689 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4635,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1746,Z5431,Z1746,Z1746⟩,⟨Z2454,Z6782,Z2454,Z2454⟩,Z3430⟩,⟨⟨Z799,Z4982,Z799,Z799⟩,⟨(R u104 Z1862 104),Z5608,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2647,Z6960,Z2647,Z2647⟩,Z3715⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,⟨Z1118,(R Z5123 u84 84),Z1118,Z1118⟩,⟨(R Z2183 u122 122),Z5764,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7437,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4430,Z387,Z387⟩,⟨(R u62 Z1520 62),Z5242,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2297,Z5855,Z2297,Z2297⟩,⟨(R u62 Z3193 62),Z7730,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u93 (R u77 Z631 77) 93),Z4679,(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨Z1773,Z5450,Z1773,Z1773⟩,⟨(R u104 Z2495 104),Z6814,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3503⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5012,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5626,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2667,Z7018,Z2667,Z2667⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5152 u84 84),Z1182,Z1182⟩,⟨Z2223,Z5784,Z2223,Z2223⟩,⟨(R u57 Z2940 57),Z7497,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4474,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5271,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u62 Z2364 62),Z6505,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3322,(R Z7767 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u77 Z679 77),(R Z4912 u84 84),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1814,(R Z5478 u120 120),Z1814,Z1814⟩,⟨(R u121 Z2550 121),(R Z6847 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3610⟩,⟨⟨Z928,Z5031,Z928,Z928⟩,⟨(R u7 Z1996 7),Z5645,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2683,Z7126,Z2683,Z2683⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5060 u84 84),Z986,Z986⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R (R Z2745 u21 21) u61 61),Z7225,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4226,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5176 u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2253,(R Z5814 u120 120),Z2253,Z2253⟩,⟨(R u57 Z3032 57),(R Z7596 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,Z4598,Z545,Z545⟩,⟨Z1720,(R Z5295 u120 120),Z1720,Z1720⟩,⟨Z2423,Z6740,Z2423,Z2423⟩,Z3386⟩,⟨⟨Z768,Z4954,Z768,Z768⟩,⟨Z1847,(R Z5503 u120 120),Z1847,Z1847⟩,⟨Z2629,Z6897,Z2629,Z2629⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1097 u21 21),(R Z5096 u84 84),(R Z1097 u21 21),(R Z1097 u21 21)⟩,⟨Z2136,Z5703,Z2136,Z2136⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7288,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),Z5215,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2279,Z5838,Z2279,Z2279⟩,⟨Z3105,(R Z7694 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z588 76),Z4643,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨(R (R Z2475 u40 40) u64 64),Z6787,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3455⟩,⟨⟨Z808,Z4986,Z808,Z808⟩,⟨(R Z1893 u38 38),Z5612,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2655,Z6965,Z2655,Z2655⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5129 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u122 122),Z5769,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7449 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4438,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 (R Z1574 u29 29) 31),Z5248,(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨(R (R Z2319 u13 13) u61 61),(R Z5863 u120 120),(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,⟨(R u126 Z3207 126),(R Z7745 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R Z4699 u120 120),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨Z1788,Z5465,Z1788,Z1788⟩,⟨Z2503,(R Z6829 u28 28),Z2503,Z2503⟩,Z3510⟩,⟨⟨(R Z885 u26 26),Z5016,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1960 102),Z5630,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2671,Z7046,Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4159 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1193,(R Z5157 u84 84),Z1193,Z1193⟩,⟨Z2232,Z5792,Z2232,Z2232⟩,⟨(R (R u57 Z2948 57) u61 61),Z7518,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4494,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u1 Z1666 1),Z5275,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6565 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3335,Z7804,Z3335,Z3335⟩⟩,⟨⟨Z693,(R Z4916 u84 84),Z693,Z693⟩,⟨Z1818,Z5483,Z1818,Z1818⟩,⟨Z2581,Z6861,Z2581,Z2581⟩,Z3616⟩,⟨⟨Z943,Z5036,Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5663,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2689,Z7149,Z2689,Z2689⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37518 ok37518)
