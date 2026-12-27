import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s18681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8053587996) (lf 90117) (lf 90117)) (node (lf 12416589989) (lf 999873890375893000) (lf 12416589989) (lf 12416589989)) (lf 7449862223) (lf 3227941)) (node (node (lf 253969) (lf 94565516967980) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 101165136805910) (lf 16040452263) (lf 16040452263)) (lf 6510288969) (lf 3539307)) (node (node (lf 5838921751) (lf 1035927977370370102) (lf 5838921751) (lf 5838921751)) (node (lf 12416630964) (lf 936845485422542896) (lf 12416630964) (lf 12416630964)) (lf 127558718357668) (lf 837769590141796363)) (node (node (lf 4362346513) (lf 1035947767908532314) (lf 4362346513) (lf 4362346513)) (lf 98531217785703672605851654) (lf 811059) (lf 9329115232))) (node (node (node (lf 1335443) (lf 1026940568519524380) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 7674512144379207122956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 62127843385361) (lf 3375413)) (node (node (lf 1433735) (lf 1035926877187342388) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 7231889373497756303386) (lf 3557187603) (lf 3557187603)) (lf 794653) (lf 3473785)) (node (node (lf 5972959241) (lf 102262635233338) (lf 5972959241) (lf 5972959241)) (node (lf 35738356211743) (lf 936857580050448454) (lf 35738356211743) (lf 35738356211743)) (lf 8781695141208057757862) (lf 981886979388424203)) (node (node (lf 15235063971) (lf 8634112179761805312100) (lf 15235063971) (lf 15235063971)) (lf 48933703852103) (lf 2023639) (lf 94562295316508))) (node (node (node (lf 11074183301) (lf 128650377510940) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 738667310608580620) (lf 24741897609229) (lf 24741897609229)) (lf 14698569923) (lf 3522881)) (node (node (lf 11879456909) (lf 8633913996089433210934) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 127555698163744) (lf 169328347856932) (lf 169328347856932)) (lf 6510288977) (lf 102258473926667)) (node (node (lf 2214830107) (lf 119854821228608) (lf 2214830107) (lf 2214830107)) (lf 5033746499) (lf 131407411962027) (lf 109960491696200)) (node (node (lf 15369281699) (lf 7231799291609604079624) (lf 15369281699) (lf 15369281699)) (lf 1044949476249731208) (lf 16577716415) (lf 1035926877187244060))) (node (node (node (lf 900799099506311300) (lf 837764095133827116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 1044923084412551188) (lf 4228259887) (lf 4228259887)) (lf 122609976631495) (lf 3178845)) (node (node (lf 14161207443) (lf 8634040096878999814198) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 891802892078989348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007363) (lf 819749693805658123)) (node (node (lf 12819112095) (lf 109958679756872) (lf 12819112095) (lf 12819112095)) (lf 1614019) (lf 13503521126143666798638) (lf 1026940568519524363)) (node (node (lf 10847144907794593103878) (lf 7674593206973476683784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027366541) (lf 3244301) (lf 963872580610506780)))) (node (node (node (node (lf 286731) (lf 1026930672914726940) (lf 286731) (lf 286731)) (node (lf 12416589961) (lf 5534689831825006821388) (lf 12416589961) (lf 12416589961)) (lf 16040730831) (lf 3260711)) (node (node (lf 385031) (lf 8634112148975479734316) (lf 385031) (lf 385031)) (node (lf 35737416605713) (lf 891795195497594902) (lf 35737416605713) (lf 35737416605713)) (lf 6107586587) (lf 3408241)) (node (node (lf 963857191810515078) (lf 8043681238323460374586) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814629402) (lf 936857586492899398) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 13208400242012121219110) (lf 100062001020939)) (node (node (lf 10805821584) (lf 8486529214475047567450) (lf 10805821584) (lf 10805821584)) (lf 127008023060679) (lf 2023635) (lf 125353386180708))) (node (node (node (lf 2483101701) (lf 119854821228572) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 8781316788803793485836) (lf 129204227498147) (lf 129204227498147)) (lf 114912791167120) (lf 3522869)) (node (node (lf 1695919) (lf 8412679166894570913844) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 1044928582373425178) (lf 12282405043) (lf 12282405043)) (lf 12913153249393488019486) (lf 3219847)) (node (node (lf 1261056276323008520) (lf 8634112156672061128762) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12819325111) (lf 127557308186704) (lf 12819325111) (lf 12819325111)) (lf 128108608659657) (lf 1035930177937129530)) (node (node (lf 12013887651) (lf 5534689829625983565832) (lf 12013887651) (lf 12013887651)) (lf 44535120437257) (lf 16577650871) (lf 1026915279751708700))) (node (node (node (lf 1105927) (lf 810742497369554988) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 765688908372852748) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1720468) (lf 3227975)) (node (node (lf 11879587985) (lf 981884780365217846) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 891800693055733792) (lf 101716973740197) (lf 101716973740197)) (lf 1859683) (lf 125351036682247)) (node (node (lf 1946329101) (lf 7516979264) (lf 1946329101) (lf 1946329101)) (lf 15235326147) (lf 130857656139946) (lf 109960223391816)) (node (node (lf 15369347237) (lf 1044917586049024008) (lf 15369347237) (lf 15369347237)) (lf 12175328519692063694858) (lf 3195139) (lf 837769590141796380))) (node (node (node (lf 352267) (lf 8043744281021662281772) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 127553281654804) (lf 7449468971) (lf 7449468971)) (lf 999917328870719638) (lf 3514795)) (node (node (lf 1220629) (lf 8634058111277509328950) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 891803991590617126) (lf 105015777091735) (lf 105015777091735)) (lf 8634112179769926238370) (lf 981879282806915083)) (node (node (lf 14966579355) (lf 8634058128869695373398) (lf 14966579355) (lf 14966579355)) (lf 15369576645) (lf 16040943823) (lf 125351037239303)) (node (node (lf 12282290339) (lf 936849886690279432) (lf 12282290339) (lf 12282290339)) (lf 13557596300) (lf 3260687) (lf 1035930175722176540)))) (node (node (node (node (lf 1106053) (lf 981902372551442460) (lf 1106053) (lf 1106053)) (node (lf 1044936280432230564) (lf 6124985642184786214924) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14966972615) (lf 3244331)) (node (node (lf 1187975) (lf 819754095744565300) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 127553415872534) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610245066907) (lf 3539313)) (node (node (lf 1543675913) (lf 981886979791339578) (lf 1543675913) (lf 1543675913)) (node (lf 104466155454634) (lf 127557308973136) (lf 104466155454634) (lf 104466155454634)) (lf 128108608643239) (lf 1035927978913873974)) (node (node (lf 1319056) (lf 1035953265466703968) (lf 1319056) (lf 1319056)) (lf 8486430125394151096454) (lf 1728691) (lf 1053968765970890854))) (node (node (node (lf 4630814725) (lf 7516979228) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 6272586616372495335436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12470404365078690807826) (lf 3391803)) (node (node (lf 2214731785) (lf 1035926877187604532) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 747685504979615776) (lf 12550856883) (lf 12550856883)) (lf 122610245099679) (lf 9060614155)) (node (node (lf 120407194820755) (lf 117654187327552) (lf 120407194820755) (lf 120407194820755)) (lf 12819292319) (lf 128108541542600) (lf 119855827861568)) (node (node (lf 29140078338083) (lf 666607517547266056) (lf 29140078338083) (lf 29140078338083)) (lf 110514274869385) (lf 25233924184) (lf 94566053412892))) (node (node (node (lf 581639) (lf 819749694476828716) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 5903633724897170210836) (lf 96768634470564) (lf 96768634470564)) (lf 1761367) (lf 3195211)) (node (node (lf 1812127763) (lf 1053942375476887606) (lf 1812127763) (lf 1812127763)) (node (lf 101167217918116) (lf 1044949473497317408) (lf 101167217918116) (lf 101167217918116)) (lf 6778806307) (lf 126453166161948)) (node (node (lf 4228128799) (lf 125351842578496) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 1957999) (lf 1026938372113596502)) (node (node (lf 99517413499013) (lf 7305631303900850290696) (lf 99517413499013) (lf 99517413499013)) (lf 14698504387) (lf 3449251) (lf 981884780365135900))) (node (node (node (lf 1400971) (lf 8634040091381441675308) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 693636811892932630) (lf 11879702699) (lf 11879702699)) (lf 9076798001593970114710) (lf 3539301)) (node (node (lf 12147925139) (lf 1035927976699232310) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 792726998811541546) (lf 135801968320663) (lf 135801968320663)) (lf 1603336999258325028) (lf 819754091852234763)) (node (node (lf 8191210140627843104918) (lf 117655261151318) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1876165) (lf 1076488969238724782) (lf 126452897726560)) (node (node (lf 8486322024707295297670) (lf 882780299661443080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436465223) (lf 3490073) (lf 109955995140124)))) (node (node (node (node (lf 1597573) (lf 1053959967663112220) (lf 1597573) (lf 1597573)) (node (lf 1044936280432214152) (lf 7010429357724455305228) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 53331750412361) (lf 3522861)) (node (node (lf 1302667) (lf 963869282075672628) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 7453223280784909303834) (lf 1466419) (lf 1466419)) (lf 122060489179290) (lf 3375481)) (node (node (lf 5972877321) (lf 1026922976333529146) (lf 5972877321) (lf 5972877321)) (node (lf 855786745484361882) (lf 1044943978355015748) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407143526599) (lf 100064618807350)) (node (node (lf 3422855203) (lf 126451891093600) (lf 3422855203) (lf 3422855203)) (lf 1646665) (lf 8121147447) (lf 128650377510923))) (node (node (node (lf 13221568645) (lf 125351842578460) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 8781343810401557757964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728659) (lf 3375425)) (node (node (lf 5436088337) (lf 1035926877858742324) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 891813892027105312) (lf 12550824083) (lf 12550824083)) (lf 14967038111) (lf 98965375057948)) (node (node (lf 981886983952621706) (lf 119853210615872) (lf 981886983952621706) (lf 981886983952621706)) (lf 175926223028256) (lf 1630363545429098538) (lf 9329049664)) (node (node (lf 10773132750418740527108) (lf 6051207670890045292552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 128107132035209) (lf 1958079) (lf 963869282075574300))) (node (node (node (lf 1630343) (lf 8486322023603420708908) (lf 1630343) (lf 1630343)) (node (lf 96768634421388) (lf 1044917586854330388) (lf 96768634421388) (lf 96768634421388)) (lf 52232641372183) (lf 3244369)) (node (node (lf 12013707411) (lf 8633977046484216512566) (lf 12013707411) (lf 12013707411)) (node (lf 101167217803412) (lf 7453250307880231714852) (lf 101167217803412) (lf 101167217803412)) (lf 15772459235) (lf 9060679708)) (node (node (lf 6375596055) (lf 963880279473832008) (lf 6375596055) (lf 6375596055)) (lf 55530236715075) (lf 62129856897071) (lf 117656804786262)) (node (node (lf 1368103) (lf 7305649318299359805448) (lf 1368103) (lf 1368103)) (lf 8634058124478159274122) (lf 3178761) (lf 1053942375476805660))) (node (node (node (lf 11611021453) (lf 8634058105779951190060) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 738672808166719510) (lf 11745452199) (lf 11745452199)) (lf 66526426882121) (lf 3457383)) (node (node (lf 3691175955) (lf 8486529194683838267446) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 101166881636400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 127558718603460) (lf 98965106982964)) (node (node (lf 2214830097) (lf 1026938370301657174) (lf 2214830097) (lf 2214830097)) (lf 56629748359235) (lf 202317723467824) (lf 9060614240)) (node (node (lf 12416589991) (lf 891787498916200456) (lf 12416589991) (lf 12416589991)) (lf 6375989323) (lf 3277083) (lf 125351036977180))))) (node (node (node (node (node (lf 286725) (lf 963880277192015900) (lf 286725) (lf 286725)) (node (lf 12416491657) (lf 127552476348424) (lf 12416491657) (lf 12416491657)) (lf 14027448523) (lf 3162407)) (node (node (lf 253963) (lf 94566053838892) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 127555698081814) (lf 16040583343) (lf 16040583343)) (lf 8120967257) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 1053942375879884854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 127555160703024) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 900819985864507403)) (node (node (lf 6509830161) (lf 1053962166686449754) (lf 6509830161) (lf 6509830161)) (lf 98531217821735768159698950) (lf 679987) (lf 1035953267681312868))) (node (node (node (lf 1597587) (lf 1035947767908483100) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 666609716570521612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12396644407632502259728) (lf 3391797)) (node (node (lf 1695879) (lf 98963563216948) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 7305676349792728727578) (lf 3959873587) (lf 3959873587)) (lf 191321466421276) (lf 3506553)) (node (node (lf 1261056276323024916) (lf 8486529196882861523002) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 11732412989545260630046) (lf 1044949476047454278) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9076843046387410583718) (lf 102263641866298)) (node (node (lf 11476983971) (lf 1053967664647323748) (lf 11476983971) (lf 11476983971)) (lf 44535120453641) (lf 2023607) (lf 963864884028997660))) (node (node (node (lf 13221666949) (lf 128650914381852) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8781388846397831544844) (lf 26941055082509) (lf 26941055082509)) (lf 14698569875) (lf 3547567)) (node (node (lf 14026940557) (lf 837769593765707830) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856916) (lf 1044939577892519968) (lf 169328347856916) (lf 169328347856916)) (lf 6510288929) (lf 4295196683)) (node (node (lf 1946378261) (lf 125351037239360) (lf 1946378261) (lf 1946378261)) (lf 13356277955) (lf 131407411765419) (lf 1026930675263766600)) (node (node (lf 125905692565667) (lf 7305586267904576503816) (lf 125905692565667) (lf 125905692565667)) (lf 1663051) (lf 16040845503) (lf 1053941275965161500))) (node (node (node (lf 1138699) (lf 8633913990591875072044) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 7453250299084138692628) (lf 7449485359) (lf 7449485359)) (lf 122609976533143) (lf 3277151)) (node (node (lf 12013756563) (lf 963870383332311094) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 936838888352776228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15504007331) (lf 837764092583575563)) (node (node (lf 14966595743) (lf 109959216627784) (lf 14966595743) (lf 14966595743)) (lf 15369543875) (lf 13503521126143398363182) (lf 1026940571136852058)) (node (node (lf 10847144912192639614982) (lf 747672310840082440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 13960298692) (lf 3162383) (lf 981886979388424220)))) (node (node (node (node (lf 548875) (lf 1053952271081603100) (lf 548875) (lf 548875)) (node (lf 15637881009) (lf 5682263784414951669772) (lf 15637881009) (lf 15637881009)) (lf 13893198023) (lf 3309863)) (node (node (lf 647215) (lf 819754092523339828) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 909809594007109654) (lf 62126769446957) (lf 62126769446957)) (lf 6107521051) (lf 3441009)) (node (node (lf 963870385950048390) (lf 900822186498523194) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 108863999901766) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13208400238163494748198) (lf 100064887046198)) (node (node (lf 1319070) (lf 1026940569861783642) (lf 1319070) (lf 1319070)) (lf 127008023044291) (lf 2023603) (lf 125351842578443))) (node (node (node (lf 4630585349) (lf 125351037239324) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 675616915825278988) (lf 129205167038635) (lf 129205167038635)) (lf 1728595) (lf 3359031)) (node (node (lf 7600842271574581133446) (lf 8486466143189543338036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 909828290133966874) (lf 12550840499) (lf 12550840499)) (lf 12913148743045081579550) (lf 3416479)) (node (node (lf 1269787) (lf 981894675969933376) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 127558247759960) (lf 12819325103) (lf 12819325103)) (lf 15638257893) (lf 102263641997370)) (node (node (lf 15235113123) (lf 5903624711100845686792) (lf 15235113123) (lf 15235113123)) (lf 48933166948361) (lf 206716307161176) (lf 1035922479140667420))) (node (node (node (lf 73735) (lf 8412526040109193527340) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1044928581433901068) (lf 97318390292645) (lf 97318390292645)) (lf 14094467220) (lf 3260743)) (node (node (lf 14027071633) (lf 100062001102902) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 909815091565248544) (lf 101716973740181) (lf 101716973740181)) (lf 6913040483) (lf 125351036682251)) (node (node (lf 10477894764999764770828) (lf 8053850176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 13624729795) (lf 130857655943338) (lf 109960223457352)) (node (node (lf 12148056197) (lf 6272586614173472079880) (lf 12148056197) (lf 12148056197)) (lf 99740291233317385788735498) (lf 3227907) (lf 100059853537308))) (node (node (node (lf 614411) (lf 963864884700430380) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 6272586621870053474326) (lf 4228243495) (lf 4228243495)) (lf 1108007568553951382) (lf 3391845)) (node (node (lf 1946329107) (lf 981884781841825846) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 936839987864404006) (lf 101717107859607) (lf 101717107859607)) (lf 1876069) (lf 94567328907308)) (node (node (lf 12819095703) (lf 1026938369496318038) (lf 12819095703) (lf 12819095703)) (lf 15369576645) (lf 16040943791) (lf 125353386082400)) (node (node (lf 15503515811) (lf 101164197281800) (lf 15503515811) (lf 15503515811)) (lf 13960249484) (lf 3293455) (lf 1053944574500093980)))) (node (node (node (node (lf 1138821) (lf 117654187327516) (lf 1138821) (lf 1138821)) (node (lf 1044931881714614408) (lf 6272559594774731063308) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 16040714439) (lf 3309867)) (node (node (lf 1302673) (lf 8043618184630142189620) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 1044957169407737878) (lf 11879702701) (lf 11879702701)) (lf 120410684874907) (lf 3359091)) (node (node (lf 5972877333) (lf 8412697184591615311930) (lf 5972877333) (lf 5972877333)) (node (lf 104466155454618) (lf 15570763864) (lf 104466155454618) (lf 104466155454618)) (lf 131407277777095) (lf 100064618741814)) (node (node (lf 1335331) (lf 125351842578528) (lf 1335331) (lf 1335331)) (lf 8486466154191170060422) (lf 135255098540210) (lf 126452897808486))) (node (node (node (lf 9463472261) (lf 8053850140) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 828747003226963980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1761491) (lf 3309887)) (node (node (lf 3288473609) (lf 1053941275965521972) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1044926383752790048) (lf 12282388643) (lf 12282388643)) (lf 14967070927) (lf 9060679691)) (node (node (lf 120409073868947) (lf 1026938369496236096) (lf 120409073868947) (lf 120409073868947)) (lf 860289795624386718) (lf 1925227) (lf 9060483136)) (node (node (lf 55528894275619) (lf 1044916486537379848) (lf 55528894275619) (lf 55528894275619)) (lf 128107132035271) (lf 2023663) (lf 819754091852234780))) (node (node (node (lf 1122439) (lf 7896026213243641315372) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 828744804740546580) (lf 792728653582860428) (lf 792728653582860428)) (lf 52232775721031) (lf 3244363)) (node (node (lf 5570256915) (lf 100063074844726) (lf 5570256915) (lf 5570256915)) (node (lf 101167217918100) (lf 999887084515426336) (lf 101167217918100) (lf 101167217918100)) (lf 7181492323) (lf 128649974218763)) (node (node (lf 2080595991) (lf 1053968763756265536) (lf 2080595991) (lf 2080595991)) (lf 15235375299) (lf 62129856929895) (lf 1035945571099918422)) (node (node (lf 125906229502117) (lf 7674566185375712411656) (lf 125906229502117) (lf 125906229502117)) (lf 15772246211) (lf 3482023) (lf 100062001020956))) (node (node (node (lf 1663115) (lf 981879283209945132) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 828750302432985110) (lf 11879702695) (lf 11879702695)) (lf 53332287348809) (lf 3359079)) (node (node (lf 12147925125) (lf 1053942375477149750) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 127555698245674) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603336999258325028) (lf 837768490630152203)) (node (node (lf 2214846493) (lf 117655798022230) (lf 2214846493) (lf 2214846493)) (lf 1613957) (lf 62129856716849) (lf 126450683084811)) (node (node (lf 12416508069) (lf 8191237149027105013768) (lf 12416508069) (lf 12416508069)) (lf 6376005711) (lf 3162395) (lf 117653516058652)))) (node (node (node (node (lf 1204359) (lf 117655261069340) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7231790286609372577804) (lf 1400875) (lf 1400875)) (lf 62127843434569) (lf 3178801)) (node (node (lf 1433739) (lf 981883680853590068) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 6272640667264605274138) (lf 3691421747) (lf 3691421747)) (lf 120410617757850) (lf 3408249)) (node (node (lf 2214764553) (lf 1035930175722487866) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 936856480538820676) (lf 1564735) (lf 1564735)) (lf 135805726941383) (lf 963872580610506759)) (node (node (lf 2886000675) (lf 128650377511008) (lf 2886000675) (lf 2886000675)) (lf 44535120453701) (lf 7986798679) (lf 9060679792))) (node (node (node (lf 10000375941) (lf 125352379449372) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 6272631652368769122316) (lf 1417261) (lf 1417261)) (lf 14698602707) (lf 3408193)) (node (node (lf 5436219409) (lf 98964100481076) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 909828290536620064) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1004422578034032798) (lf 100059182235659)) (node (node (lf 981886983751221386) (lf 1026940568519524416) (lf 981886983751221386) (lf 981886983751221386)) (lf 175926222913568) (lf 1630363545428901930) (lf 963880280480464968)) (node (node (lf 10773348923200854310916) (lf 6124994647185017716744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 936859236700815496) (lf 1827007) (lf 981883680853491740))) (node (node (node (lf 1122313) (lf 8633895976193365557292) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7453178241490100633620) (lf 1433647) (lf 1433647)) (lf 65426780905495) (lf 3342675)) (node (node (lf 14161191059) (lf 963870382258569270) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 765702102512386084) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 8053293067)) (node (node (lf 6375858207) (lf 981894676372734024) (lf 6375858207) (lf 6375858207)) (lf 1459205866317692932) (lf 61030076833871) (lf 117656804851798)) (node (node (lf 56628540137507) (lf 7674584199774221926408) (lf 56628540137507) (lf 56628540137507)) (lf 14027415749) (lf 3211529) (lf 100063074762780))) (node (node (node (lf 11610988677) (lf 981879284820557868) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 747680007421476886) (lf 12819226795) (lf 12819226795)) (lf 5973401673) (lf 3391851)) (node (node (lf 5838659603) (lf 8634103147273783115830) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 7674737344151785357360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 127558718603428) (lf 98965375418420)) (node (node (lf 4362346525) (lf 8634112172065223917654) (lf 4362346525) (lf 4362346525)) (lf 56630687899719) (lf 974947) (lf 9329049696)) (node (node (lf 15637815463) (lf 1044943974328483848) (lf 15637815463) (lf 15637815463)) (lf 7449731147) (lf 3326235) (lf 126450682822684))))) (node (node (node (node (node (lf 548869) (lf 981894675969933340) (lf 548869) (lf 548869)) (node (lf 15637880997) (lf 1071931485487562760) (lf 15637880997) (lf 15637880997)) (lf 14027448519) (lf 3211559)) (node (node (lf 385035) (lf 8634103141776224976940) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 855766398478565398) (lf 1450033) (lf 1450033)) (lf 8120901705) (lf 3309935)) (node (node (lf 118209782145171) (lf 981886979388473402) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 909831590682116158) (lf 34638576050203) (lf 34638576050203)) (lf 61029808136231) (lf 963870384875814966)) (node (node (lf 6510092321) (lf 119854284406874) (lf 6510092321) (lf 6510092321)) (lf 127007083520195) (lf 1666396739890462770) (lf 1035953267949748324))) (node (node (node (lf 1597603) (lf 1053962166686400540) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 8191020978444014092300) (lf 102816082665643) (lf 102816082665643)) (lf 14027448521) (lf 3424565)) (node (node (lf 1433759) (lf 900818887963639860) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 7453250302382673575962) (lf 3691405347) (lf 3691405347)) (lf 1826911) (lf 3539321)) (node (node (lf 1261056275651919880) (lf 8634103149472806371386) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105015911309487) (lf 999907975236354118) (lf 105015911309487) (lf 105015911309487)) (lf 9076870068535266164902) (lf 102263910301754)) (node (node (lf 12013854883) (lf 1053968764158951526) (lf 12013854883) (lf 12013854883)) (lf 48933166964745) (lf 16577781975) (lf 981879282806915100))) (node (node (node (lf 13221798021) (lf 8053981212) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 828755799320117260) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14161584277) (lf 3227973)) (node (node (lf 11879456905) (lf 900819985864589366) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 882793493800976416) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6510223393) (lf 117656804573212)) (node (node (lf 18143888187405) (lf 126450683084864) (lf 18143888187405) (lf 18143888187405)) (lf 13624713411) (lf 129207851638955) (lf 1035937874518523976)) (node (node (lf 12148121765) (lf 7674521149379438624776) (lf 12148121765) (lf 12148121765)) (lf 12175256455500754599946) (lf 135255903944894) (lf 98963563118620))) (node (node (node (lf 106507) (lf 8043681230626878980140) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 891794095985967124) (lf 3154468903) (lf 3154468903)) (lf 135804116066455) (lf 3318163)) (node (node (lf 14161240211) (lf 981884780768084022) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 7453250308979743342630) (lf 101717107957927) (lf 101717107957927)) (lf 15772442819) (lf 900814492534374444)) (node (node (lf 10671579287) (lf 981902372954128470) (lf 10671579287) (lf 10671579287)) (lf 15369543875) (lf 13503516619794991923246) (lf 1035947770391609434)) (node (node (lf 10847144912193109417990) (lf 792708307113869320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 114362766885004) (lf 3211535) (lf 102261024309276)))) (node (node (node (node (lf 548899) (lf 109958679560220) (lf 548899) (lf 548899)) (node (lf 15637880969) (lf 5903624713299868942348) (lf 15637880969) (lf 15637880969)) (lf 14966972619) (lf 3326247)) (node (node (lf 81605370723245044590002182) (lf 819754094670823476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 936831191771381782) (lf 62126769446929) (lf 62126769446929)) (lf 52232909840411) (lf 3457393)) (node (node (lf 963870386419851398) (lf 963872581281824826) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911276715) (lf 127556637884486) (lf 105015911276715) (lf 105015911276715)) (lf 131407277777123) (lf 1026920779659116598)) (node (node (lf 10805821584) (lf 1053962167626055770) (lf 10805821584) (lf 10805821584)) (lf 127008023109831) (lf 1859795) (lf 125353654616164))) (node (node (node (lf 2483134469) (lf 126450683084828) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 6051225687487578062860) (lf 129205167055019) (lf 129205167055019)) (lf 6107619411) (lf 3522871)) (node (node (lf 1187857) (lf 981883681256456244) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 7453376403172240179226) (lf 12148170915) (lf 12148170915)) (lf 122610245099727) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 109957605818432) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 130857453863000) (lf 12819325087) (lf 12819325087)) (lf 15638257865) (lf 102263910432826)) (node (node (lf 8338730055520019054755) (lf 828743704423596040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48933703852041) (lf 25233924214) (lf 1053936877918584860))) (node (node (node (lf 188423) (lf 8486313016404165951532) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 792710506137124876) (lf 97318390292621) (lf 97318390292621)) (lf 14094467220) (lf 3293511)) (node (node (lf 14027202705) (lf 1026920777310011446) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1044946174962384928) (lf 99517816152213) (lf 99517816152213)) (lf 7181475939) (lf 125353654517788)) (node (node (lf 2214846491) (lf 1035953265466703936) (lf 2214846491) (lf 2214846491)) (lf 14161600707) (lf 129207784521898) (lf 117656804655190)) (node (node (lf 15369412773) (lf 7453178234893030866952) (lf 15369412773) (lf 15369412773)) (lf 14698537163) (lf 3318163) (lf 900819985864507420))) (node (node (node (lf 1155211) (lf 8412679162496524402732) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 7305604289999667413014) (lf 7449468967) (lf 7449468967)) (lf 1108003719927611542) (lf 3424613)) (node (node (lf 3556941843) (lf 981884782378696758) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669479) (lf 999890383050309670) (lf 135802102669479) (lf 135802102669479)) (lf 195719848542276) (lf 1026915279751708683)) (node (node (lf 14966579351) (lf 1035945568885276758) (lf 14966579351) (lf 14966579351)) (lf 13490495621) (lf 16040911055) (lf 125351037239307)) (node (node (lf 15503646887) (lf 127555697967112) (lf 15503646887) (lf 15503646887)) (lf 1695823) (lf 3326223) (lf 102262098051100)))) (node (node (node (node (lf 1204357) (lf 1026938369496236060) (lf 1204357) (lf 1204357)) (node (lf 1044936279761125512) (lf 6493920523659648335884) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 16040845519) (lf 3391789)) (node (node (lf 1433745) (lf 837768493180338228) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 6272613645666841002010) (lf 11879686289) (lf 11879686289)) (lf 122060489244874) (lf 3391859)) (node (node (lf 2214780937) (lf 8634058113476532584506) (lf 2214780937) (lf 2214780937)) (node (lf 104466155389082) (lf 130854232637528) (lf 104466155389082) (lf 104466155389082)) (lf 131407277777063) (lf 100063074762763)) (node (node (lf 2617548835) (lf 125352379449440) (lf 2617548835) (lf 2617548835)) (lf 8486466157489772093574) (lf 8121147495) (lf 126452897874022))) (node (node (node (lf 10000343173) (lf 1035953265466703900) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 7305604284502109274124) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1794259) (lf 3326271)) (node (node (lf 5435957257) (lf 98963563479092) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 792721501253402656) (lf 12282388627) (lf 12282388627)) (lf 14967070879) (lf 94560953008139)) (node (node (lf 837756402512576650) (lf 1035945568885194816) (lf 837756402512576650) (lf 837756402512576650)) (lf 35738356162593) (lf 61030076604459) (lf 6442975243)) (node (node (lf 55528894341157) (lf 5682272789415183171592) (lf 55528894341157) (lf 55528894341157)) (lf 128106595147913) (lf 2023615) (lf 837768490630152220))) (node (node (node (lf 1237127) (lf 8043600165833586163756) (lf 1237127) (lf 1237127)) (node (lf 96768634470540) (lf 7305586274501646270484) (lf 96768634470540) (lf 96768634470540)) (lf 52232775720983) (lf 3342667)) (node (node (lf 10134659219) (lf 7896107283534492270646) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 127554086961184) (lf 828761849185206420) (lf 828761849185206420)) (lf 7181459523) (lf 9060614172)) (node (node (lf 4228112411) (lf 963880277863219272) (lf 4228112411) (lf 4228112411)) (lf 8338874188302428700867) (lf 62129856929871) (lf 1035945571368353878)) (node (node (lf 125905692565637) (lf 720650713075810312) (lf 125905692565637) (lf 125905692565637)) (lf 15772377291) (lf 3514795) (lf 1026920777309929500))) (node (node (node (lf 1155085) (lf 8412697176895033917484) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 720658409657204758) (lf 12819243183) (lf 12819243183)) (lf 66526963769431) (lf 3408231)) (node (node (lf 98966046916740) (lf 100063075106870) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 1044946175633473578) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 195719848296484) (lf 963869285364187188)) (node (node (lf 4362346527) (lf 8486529212276024311894) (lf 4362346527) (lf 4362346527)) (lf 15369543813) (lf 202317723713616) (lf 128651921014880)) (node (node (lf 11208532105) (lf 1044942874816839688) (lf 11208532105) (lf 11208532105)) (lf 7449747535) (lf 3195163) (lf 119852807749660)))) (node (node (node (node (lf 1597575) (lf 117655797940252) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 7305577262904345001996) (lf 58827831877675) (lf 58827831877675)) (lf 62128917192777) (lf 3211569)) (node (node (lf 1695883) (lf 98962489475124) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 7453232287984164061210) (lf 3959857203) (lf 3959857203)) (lf 794715) (lf 3424633)) (node (node (lf 5972959253) (lf 1053944574500405306) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244535) (lf 1044949475913236548) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266394310) (lf 963872583899070522)) (node (node (lf 11476967587) (lf 128650914381920) (lf 11476967587) (lf 11476967587)) (lf 48933166964805) (lf 7986667575) (lf 810742494416699420))) (node (node (node (lf 11074117765) (lf 1053968763756265500) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 7010501415318493364236) (lf 26941055131685) (lf 26941055131685)) (lf 14430134467) (lf 3440961)) (node (node (lf 9731940489) (lf 837769592691966006) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 936849888300892192) (lf 1482805) (lf 1482805)) (lf 53332690018385) (lf 100064886702108)) (node (node (lf 8043618172539877081226) (lf 1035947767908483136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4765294659) (lf 1630361895557480490) (lf 963880280748900424)) (node (node (lf 11611185315) (lf 6493929528659879837704) (lf 11611185315) (lf 11611185315)) (lf 1044945627757707400) (lf 16577847519) (lf 98962489376796))) (node (node (node (lf 4899020805) (lf 819749697698054188) (lf 4899020805) (lf 4899020805)) (node (lf 3288719403) (lf 828750302298767380) (lf 3288719403) (lf 3288719403)) (lf 103367511432038939215151126) (lf 3359063)) (node (node (lf 10403111059) (lf 8412679167994082541622) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 792723700276658212) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 810742494416699403)) (node (node (lf 10805829787) (lf 1026930672914923592) (lf 10805829787) (lf 10805829787)) (lf 13490495683) (lf 61030076833839) (lf 119853210615815)) (node (node (lf 56628540203047) (lf 738665111585325064) (lf 56628540203047) (lf 56628540203047)) (lf 14027415693) (lf 3227913) (lf 102258876825628))) (node (node (node (lf 774698310208405636) (lf 1026915279752134700) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 7453250300183650320406) (lf 16040452267) (lf 16040452267)) (lf 8120901719) (lf 3441003)) (node (node (lf 3691241495) (lf 1026920778115612726) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 891809489148756016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1044961022799544484) (lf 1026919677798285323)) (node (node (lf 6509830173) (lf 1053959968065929302) (lf 6509830173) (lf 6509830173)) (lf 56630687948871) (lf 974899) (lf 9060679776)) (node (node (lf 12416508041) (lf 936823495189987336) (lf 12416508041) (lf 12416508041)) (lf 6375989319) (lf 3391773) (lf 128649974513692))))) (node (node (node (node (node (lf 155659) (lf 109957605818396) (lf 155659) (lf 155659)) (node (lf 15637717129) (lf 1044957168468213768) (lf 15637717129) (lf 15637717129)) (lf 14966989007) (lf 3227943)) (node (node (lf 647179) (lf 1026915280557473836) (lf 647179) (lf 647179)) (node (lf 62126769446959) (lf 7674737329858134196246) (lf 62126769446959) (lf 62126769446959)) (lf 1794139) (lf 3342703)) (node (node (lf 819742003734659206) (lf 102261024358458) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629418) (lf 891820490707484740) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13208400242012121219142) (lf 100064618610742)) (node (node (lf 10805821584) (lf 119854821277786) (lf 10805821584) (lf 10805821584)) (lf 127007486189767) (lf 2023651) (lf 1053967664244621323))) (node (node (node (lf 7158066364012550996100) (lf 119854284357660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 1044916486805815308) (lf 102815948431523) (lf 102815948431523)) (lf 14027399313) (lf 3473717)) (node (node (lf 1695903) (lf 963869282746941492) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 7674611231267590848538) (lf 3691405331) (lf 3691405331)) (lf 53332690034775) (lf 3187075)) (node (node (lf 1261056276323024904) (lf 1026922977138868282) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105015911309471) (lf 127556637098054) (lf 105015911309471) (lf 105015911309471)) (lf 9076870067985174806694) (lf 1026922976333217803)) (node (node (lf 15235080355) (lf 5460866824533992112136) (lf 15235080355) (lf 15235080355)) (lf 48933703852101) (lf 16577781943) (lf 94564442800156))) (node (node (node (lf 7231862348606289805445) (lf 6715425585324827770924) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 7453250294686092181516) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1720516) (lf 3162439)) (node (node (lf 14026940553) (lf 963870381587300406) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 7674737335355692335136) (lf 169328347742228) (lf 169328347742228)) (lf 12986944728738332016672) (lf 9060483100)) (node (node (lf 2214830101) (lf 128649974775872) (lf 2214830101) (lf 2214830101)) (lf 14161584323) (lf 130857656139978) (lf 1053952273028038728)) (node (node (lf 11611185285) (lf 675614716802023432) (lf 11611185285) (lf 11611185285)) (lf 12175328513094792527882) (lf 3187075) (lf 98964099989532))) (node (node (node (lf 221195) (lf 900814489917128748) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 936830092259754004) (lf 4228243499) (lf 4228243499)) (lf 1108007568553951430) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 8412697182392592056374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7674737338654227218470) (lf 105015777091751) (lf 105015777091751)) (lf 15772442787) (lf 963864884028997643)) (node (node (lf 12819095707) (lf 8486484176279750525014) (lf 12819095707) (lf 12819095707)) (lf 1646789) (lf 16040943847) (lf 119854284357643)) (node (node (lf 88859811120685952352403462) (lf 891813890416492552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13960298636) (lf 3244303) (lf 1026922976333217820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109959216431132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 6051198665889813790732) (lf 828759099600830600) (lf 828759099600830600)) (lf 16040714443) (lf 3195179)) (node (node (lf 1187979) (lf 8412535051706494795828) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 999881586957287446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12765570287405265141786) (lf 3482023)) (node (node (lf 2214780949) (lf 8412679170193105797178) (lf 2214780949) (lf 2214780949)) (node (lf 105015911211163) (lf 114361558040656) (lf 105015911211163) (lf 105015911211163)) (lf 128108608643271) (lf 1026920777309929483)) (node (node (lf 10805821584) (lf 119854821408858) (lf 10805821584) (lf 10805821584)) (lf 7896134315035445444742) (lf 1859763) (lf 1053968765702455398))) (node (node (node (lf 2483200005) (lf 128649974775836) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 6125012663782550487052) (lf 129205167022243) (lf 129205167022243)) (lf 5839151171) (lf 3359035)) (node (node (lf 3288473613) (lf 1026919677798645812) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 738678305724858400) (lf 12148170899) (lf 12148170899)) (lf 14967070935) (lf 117656804573195)) (node (node (lf 85232590957989897410068490) (lf 981902372551442496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12819292335) (lf 15638241481) (lf 109960223064128)) (node (node (lf 1351717) (lf 7305577260705321746440) (lf 1351717) (lf 1351717)) (lf 128106595147973) (lf 206716307161176) (lf 94565516541980))) (node (node (node (lf 319495) (lf 6863008545114027376684) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 101164465717260) (lf 95119232770189) (lf 95119232770189)) (lf 1605780) (lf 3342663)) (node (node (lf 1204243) (lf 1035927976698970166) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 936836689329520672) (lf 101716973625493) (lf 101716973625493)) (lf 6778806339) (lf 126450682527755)) (node (node (lf 2214846487) (lf 1053967664244621376) (lf 2214846487) (lf 2214846487)) (lf 15235342531) (lf 1071985919098699946) (lf 1026938371845161046)) (node (node (lf 15369281669) (lf 828750301493461000) (lf 15369281669) (lf 15369281669)) (lf 15772278987) (lf 3326211) (lf 963870381587218460))) (node (node (node (lf 1269899) (lf 8486466138791496826924) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 7453178242589612261398) (lf 7449600047) (lf 7449600047)) (lf 1108007568553853078) (lf 3457381)) (node (node (lf 3557007381) (lf 1026920777310273590) (lf 3557007381) (lf 3557007381)) (node (lf 105015642742935) (lf 127554489614374) (lf 105015642742935) (lf 105015642742935)) (lf 195719848542244) (lf 1035922481355735084)) (node (node (lf 14966841503) (lf 1053959967663194198) (lf 14966841503) (lf 14966841503)) (lf 125907571875973) (lf 16040911023) (lf 125353654517856)) (node (node (lf 127005875298467) (lf 855758701897170952) (lf 127005875298467) (lf 127005875298467)) (lf 5436465227) (lf 3277079) (lf 102262634922012)))) (node (node (node (node (lf 1335429) (lf 1035945568885194780) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230536) (lf 828743704692031500) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1712209) (lf 3440941)) (node (node (lf 1695889) (lf 900818886352961588) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 7453205266386399789082) (lf 97318457409680) (lf 97318457409680)) (lf 122060489244826) (lf 3252619)) (node (node (lf 5972959255) (lf 981886981401952314) (lf 5972959255) (lf 5972959255)) (node (lf 102816283967642) (lf 1044946176975650878) (lf 102816283967642) (lf 102816283967642)) (lf 135805324288199) (lf 100064887177270)) (node (node (lf 2885984291) (lf 1053968763756265568) (lf 2885984291) (lf 2885984291)) (lf 8486466157489704943750) (lf 8121147479) (lf 128651921064042))) (node (node (node (lf 11074084997) (lf 1053967664244621340) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 7453178237092054122508) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728707) (lf 3350935)) (node (node (lf 3288604689) (lf 98964100350004) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1044931881311010848) (lf 12550824099) (lf 12550824099)) (lf 14967038159) (lf 98959536390155)) (node (node (lf 981871590588432522) (lf 1053959967663112256) (lf 981871590588432522) (lf 981871590588432522)) (lf 175926223028272) (lf 1630363545429098570) (lf 126450682822663)) (node (node (lf 55528894275589) (lf 5903633718300100444168) (lf 55528894275589) (lf 55528894275589)) (lf 114912455598217) (lf 1958111) (lf 98960341893148))) (node (node (node (lf 1368199) (lf 819749696624312364) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 675621313871790100) (lf 95119165653132) (lf 95119165653132)) (lf 47834326425623) (lf 3178833)) (node (node (lf 10403094675) (lf 900819987475267638) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 1071984265401319456) (lf 99517749035156) (lf 99517749035156)) (lf 15504023779) (lf 9329049628)) (node (node (lf 6375596059) (lf 8412679177889687191624) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 62129856897103) (lf 1053959969609433174)) (node (node (lf 8412526040113556504708) (lf 1044923083607244808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129207314768067) (lf 3547567) (lf 1035927976698888220))) (node (node (node (lf 9887652990688889487364) (lf 8486484153190006341676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 1044923084546768918) (lf 16040468655) (lf 16040468655)) (lf 6510288983) (lf 3424615)) (node (node (lf 1237015) (lf 100063611977782) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 909828291610361904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108474425541) (lf 963869282075574283)) (node (node (lf 6509830175) (lf 8634103164865969160278) (lf 6509830175) (lf 6509830175)) (lf 15369543813) (lf 202317723713584) (lf 128649974775819)) (node (node (lf 15637733541) (lf 7674737322161552801800) (lf 15637733541) (lf 15637733541)) (lf 5302214727) (lf 3244315) (lf 6442975260)))) (node (node (node (node (lf 1204363) (lf 119853210615836) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 7453151215494289850380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 53331750363153) (lf 3244337)) (node (node (lf 1302663) (lf 1026919677798383668) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 828755800259641370) (lf 3557187619) (lf 3557187619)) (lf 745501) (lf 3449251)) (node (node (lf 5972860937) (lf 102262098362426) (lf 5972860937) (lf 5972860937)) (node (lf 35738356211759) (lf 127556502880324) (lf 35738356211759) (lf 35738356211759)) (lf 9076870068535266394278) (lf 963872580610506763)) (node (node (lf 12013838499) (lf 8053981280) (lf 12013838499) (lf 12013838499)) (lf 40136939708425) (lf 2023655) (lf 819749693805658140))) (node (node (node (lf 13221601413) (lf 126451891093532) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7453223273088327909388) (lf 26941055131661) (lf 26941055131661)) (lf 14430134419) (lf 3473729)) (node (node (lf 10805715085) (lf 8412553067204515938358) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 101165807894560) (lf 29140480991253) (lf 29140480991253)) (lf 53332689952801) (lf 102258473926663)) (node (node (lf 18143888236565) (lf 1053962166686400576) (lf 18143888236565) (lf 18143888236565)) (lf 5033730115) (lf 131407411962059) (lf 109960223260744)) (node (node (lf 12148056227) (lf 828744803935240200) (lf 12148056227) (lf 12148056227)) (lf 1044949476249747592) (lf 16577847487) (lf 1026919677798285340))) (node (node (node (lf 9740205138888510980100) (lf 8043618180232095678508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 720657310145576980) (lf 3288719399) (lf 3288719399)) (lf 103367511405016791359471638) (lf 3391835)) (node (node (lf 12013723795) (lf 8486466144289054965814) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7674737337554715590692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772475619) (lf 819749693805658119)) (node (node (lf 10805829783) (lf 1053952271081799752) (lf 10805829783) (lf 10805829783)) (lf 125907571876035) (lf 110620845065368920025317422) (lf 1026940568519524359)) (node (node (lf 10846928735012479320070) (lf 7305658325498614562824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13624713357) (lf 3326217) (lf 900822184887795740))) (node (node (node (lf 139275) (lf 1053936877919010860) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 792716003695263766) (lf 12819226791) (lf 12819226791)) (lf 66526963769417) (lf 3457387)) (node (node (lf 5838725143) (lf 8634112154473037873206) (lf 5838725143) (lf 5838725143)) (node (lf 12416639157) (lf 1044946176036126768) (lf 12416639157) (lf 12416639157)) (lf 125909249589412) (lf 98963563118603)) (node (node (lf 53330676293661) (lf 1026940568519573594) (lf 53330676293661) (lf 53330676293661)) (lf 98530627489893313900199942) (lf 811091) (lf 8053850123)) (node (node (lf 15637880999) (lf 1044949471886704648) (lf 15637880999) (lf 15637880999)) (lf 7449731143) (lf 3195173) (lf 7516717084))))))
set_option maxRecDepth 524288 in
private def p18681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1252367c6cf0ee514ee03580690a752fae5d5833897d30a2c12346198c3209225f3c371088d2f96115854897c7136427d4be184560c425efc29d06152f76035806917b11b3e25086ce97b71a7433e4bd9899a14f25ebc5a10b892f56027864d0c922e3c2f3800903c12f4e03680bf01551a461c0869100bd2f4626f8546895b12b45e7c43b09292f360b280dd02692f2e2488b38979304d409c80e509292f1e0af818e959b139c566451b8a32146c2c94bc5886a126a5e1c0a5030d2f061a7834d0b252d0e0348267060a2d0a5dfcb9103c12ef62028390977710cc2234bb785520b425dac411072d2e8e1d78390973f05b40834b8d89b213e25abc05517452d4e243812e8d5b05bc3564b4989be15324e6c43316ed1a360b580550d191ab61418b488d5704544e64307853a0c1a354c405071d1a9e16086230c760cda34fc459020519fe2a684d909ce075a2eec5dd00bd195e32b867e8d2f104c1a183908d2b0cf41c04693880a0e5a304c16b0c111a3e2dc854a868f0d241a3859285f705840c342f385e6162c17d4687973e0e02342c04f0d29079602781e48d0701645a9400580a2001233fc0b5176d19e620084aa8cef0fc45da422184ca0882339c3ad16ad017e025805e83bf013c0ef407780ca01da096c067025904be033812e870301441c043c780d60f1a1bfc05106fd0e0e028838283c7013c0f141e7809e079a081c04d02050f1603583c4879301ac1e4422380d2088a1e5c06b079519b634f86768cd31a7c33646158d5618522fec6ab0bf9172e34b85ca8c031a5c30046438d4e2e32320c6430c8118a632186288c33190c30c46678cd2199a337c68f0cfd199634786788cc71a3c33745858d5a161231bc6ad0ce510c631b84308cc318dc343465b8cca1a122ffc6830cc5172635485c88b9f1aa42ff45858d261612251c661094510c632d8430801f173c00745cb8b96003a2e4c5c9001d2d860388b6096cb01c45b241f180ae07c211cc071047108c60388230846701c4119423580e208d25a0c071168108de0388236872301641c8410780aa041a086c05502190186029806080fb01b403e410b80aa042a084c05502112ce60378b38826f01bc09b413580de04d209dc06f02750e4e02c8392872b01641ca438f80b20e3a5a6c34b16992cbe02b8b2e8d1b0a0c346460980aa1822566c4e5004d187619a8acc8c1f1874307439780b20e5a319c6650c65195631b86548be71a9c2f94ba382be02aa5a1cba3044517a60388b42876f00e41db41e1809e0782046c5e901191a4632385d88ca31a443218641067517961a0808d0ca217920f2c1e501192ee6066807104e202aa2f1c04b011a178c35385d900be000c34a46518d5219441e243d980e60f625dbc3a90845007600e83d897670fbc025834117652ed60258bb387460e0200ec01d015517b62f6808c976302342f186a70bb2017a5c6c5e301191a565c681e08c3f1aac34a85848c07177430f41e58c0607925c9c00f011a2e4c2e446138cca184a5cac0711729191634b86448c9f18dc3274baf97560cea5d6c5dd0bc1087e034821e8c631aac3184bab8d3a18f232fc6ab0cbd1a7634f869c8bd717ac0464ba9853a0b0a5d3cb8105812e9614e82c0972f02fc5cb468d881202aa2e3c0bd0b8d024e04980990d192e8e0468b930c1d181e34b86068bbb1a5c2ee4ba180ca090c03b4b9d970216b25c1cb830b59186e30d829097370d5c223422180d2013c0cd8b9d04421814305c6a90c1d180e5cd86068b9b013c5ce45c780da00cc03e40058c06182c2e385cd0bb2193400245e78bce0232002c00500bd192634b8648973f182c332864c973b066c0f0461d8d5218725cdc6970bcd0016002838097330d8c27c4b9780da1a322fcc6830bf12e465c886028beb1aa42fa4b95833a08e2323c6a70c8d2e4e35485e4827301bc09c460981aa041a2f7c5ef0d0618225c8c6a70bb12d2e0398b4a971f1734305467b8d5619ea5c6c60b011a17342f5413d80de037409e4b8b8a5e13e230dc08d0c361a9c2f1468d807601f22e9c5d30d1918be1b884f88c5b105c1f1462180de04f22ebc5d70c59069e310862e834b06940d38592971316542d54b6b96d618ba5c3c29d170b16bc5c1c2c317031a6c311c6ab0c452dfe21a8b768ba31a742e8863d066d2df6142833696f70aa41694b79886a11225bbc367088d2dd607482c296e703a42244b71830a0ce25b7c33905c218e631c862b8d5a18aa312c6250672174431e46218d5a18825b6c29b058517c608082e08bab17542f84b6b8d5a1a6232ec6ad0cb92da634f862496cf008401184e888bb167423b810108b92d9613d823096c70a340c0833a96c309e41194b5f87aa0f8a5aec313062e01c40ce827b04651186231846101cd2d6e039840b06960f625acc0d501e92d5e1d089fa96ab192c34185ee96a70e4428bc50f0a2e164a5a8c2ab05a12d3e04e80a3004d067e0cf81a10b252d3602c840b071d2d2e20683d8969310540554b478b0e16342354b458b4225ca0c8c091013e06320c5c1910126062a237c407085111a6237858908d10ede02980c7076e01825a1c27d04692d060d18230967f16b42778b3d8d3619ae355866a9677165c23e85ae9673039409b4b378b3216ba59ac4370872009a599c28b0af12cc6151831d060d2cbe0d1827903e1) (ReplayFast.packedGroup 6 0x162c238405d831219cc645805d01f20de404f8091031e1de21bcc4a518420e6463d40f980b2014c2528c2100aa27dc4fc89c3097a11543a6405d80b2015402e89c10a4901762e084a51842015c02a83fd13d20e941d18aeb151a2c04102815908b202cc57186af00ba06545b7837901f119ce1cc80a3012219cc21485c180b217044fd83a507462c3a4fdcb0b075a2c22339cc8b0ce501de5d6807693e72c641d58b2693df0e7c1d28b1e93d30e944f44779894a308402a805313aa27f44e384bf08b21d32339c28500b2014c10589ef0ce627cc3bc89f693e70e944ff49ef93de27a43bc49ef80a6280a4f4c3a31651279e0cd868493830eb408c8a868b9b09942e649af8ace2f423bcc05914aa082c57d83ad15f9170602c805313ce27ac1d089e8873b27ec1ce89f488b716645ce8b6c883f168c639418998fe06243be805900ae107c1d183a51636321c3b889c113de1d342cb85ab0d361a8433585d313e6167c29385510aea1de220fc053083e299c501441f98fe06243be89af00aa014c5338a01138e107c2228c870ee227bc3a6845708b617042d5805900ae1a6c33589f30a4e164c2b382990eea187c26683710ed5321e1bd8a6496370e7c1d18399163531fe02c8053190e299c4fc819118fd321e0c48c871917028c04883990851299e0c48a670ef9322634d862316d9321e3be80591642299e23c8a6599061d3252acb23075a2c9a4d7c05300b2299c4d7805514aa04645324a67990e0e6463683a50746299a643cbf900a60e6463d89b0984b16ac5fec5850d3127ce1ab84c909ee13b43b54419832227520c4c1890732028c0488429083112ee2c6858708d9107e051809f00a6111c2198435097628041ce89f288331064029841f13f903e612f80490bd62e3c07c81de94af045453f418994ae0e9420c8399014602442148055151a027c048811503122b3a58dcc6d1635295e20f852580b2149402c8055022a2a224f8c75b13df169461249c18732028c04883a508522ca2292c1911591148608a8a9088e714942c38520883f11fc2398c830eb510660c8841f075a106402c84c5159126ee08a8a56937310cc5fe479b87aa151a20fc4810832014c02c89f888330e8c1d0805313d627bc20e879b074216c435185d50d620e6c1d18419083e0e6404f809100ae014c4dc89e313e20dc4298820b040a140c4f289dd04be0654342814f031e27524dcc05700aa014c4dd89c1024e0dc40bb85310416081428189bd137232160ca8b6e93df014c1d183a114051c4600d801101e9170602b805313c601544e385a30b7a167c2e086030e2227ba641c5a11849320631182c09883132c2764a53988216c2348c1b509e918963128ba880070034001869081fb01540298a5281f303f407c8b92960f0e8c1d48b068e230b743884c7f80b201541d18a89022a2b22353c29b0d4d28166038c128c0701640298a050a0a27e2148c603052131f602b805500a6278c53d8115156131ee63d874d09021cea63dc47708f61cfa612c05900aa309263cc367077926fe4f58117137d294e2f78a53135a01540298c77821e26fa529c0550bde014c4e745ef8bde045408d8a528bdf29740888a728207079c2f7810298eb188c1614ac385ba2b0a639c05700aa0ca415882fc98e3016402b8c6f89ae148a636c0a3012210a25b7c25f0d09001600281e082a7054c0aa8b6e8c7318e419c46598b1a16440d6465384720ac41894645832a177613681e08847108c2ee8658806700cc05e806088972cd4225435b878a0d6c322865298d7104c1c8454f89be153a634c4910c41319e246812e98cb056c1378322817f02fc03e44ad879a12b2631c377008213fa630c18518bf2fac2d84c5d80aa042400f80aa98b71a6c33584ec8d2710cc2d4859287830ef434983c098b313342764c57887612546058470858b315c33184ef0af616042d68b810589315e31386a1058a31562be85ac98a70f541f44c0398060b0a628c2af01e20b5a1b7c55309a614da1afc35f06de009a5a4c07300e22d22627c6690d15313626684ef180f301c3384c4b80da01c40e982569893071416c4c4786d60ef25dfcbbf00bd3116039806f0931310e0e684fa98831a6c3118ba8987f198c3134c3d853603bc161456387f6158c32d85ea96d32da45d245f1899a13ba2cec59d0be12f16039806f1789175e0e2825685c3166417085af0bae1a921f3c42907cd06a60d481ab0b2530ee2c981ab062d2e8e1a18ba298730fec1a08505070530de60783d8986b06540dc44a9897a12a20b0c0c902c202aa01bc03700c130ce5968aef0a0a2c9a618c4f5185f2cf42d64c2180aa3082279c4cd09e5307660e80ab00de0c5a616cbdb0a7130ae2bb8c298ba61a82613cbeb166d3096219846c9847288c08c8a089843016423440cb819602fc5104c1f84ea0cca60ec07104f602aa60dc591089130662e485da982f0114013460f89c20a3e2d3859284bb0974147860f043d302e2058c0a982b0c3c5b2463d96d218f2609c4cb09dd30460e282d0981f10ec24b4c0d81ae04d2605c34b072130262c48446980f18a41604c0586ce113a601c58109d93006155831697ff10d42264bfd86e211325fdc43308952fe6219844897ef0f5424d4bf586e213fa5f9c22b062d2fc61ea849497df10d42234bed89ba136c0134773886a)) (q (ReplayFast.packedGroup 6 0x120c242874095bb07a40d64adb88fa121439e44fb89ba070c27d4a4d856a1882524c43d06a926b62d48d0c848b087412245ef8bde273c63b89ac94831694633466180de01c418b424180e6198211fc23f15e229341208adc847f08fc11e8243149108fe520823f15b5357e13882349abb05940844a5f833a08da169c2ab05a526ee0b280dd020d26c60b386208cc30d140134635936e297c4dd89b08ac315843308634936f356c4db89c69ab7043c08889d49ab309ec11c4d5785f20bd40b581089aab10441c8452195aa14845014d5387a20f8a6a8c5a71a8e164a67ac48319e9353e17c8d4d81c2164a6a5c5a918cd352615682af004d351e15982b5004d351662882d7055a009a6a1c5a9087e0ad42c94d4181b2036c2c94b4383362d0a69fc5bf0b2534f62c8844688cf11b45cf84669a7701743724d3986860e4a29bc4cd0a6d00de10b8037042134de68f82d09a6b0d5c4e04c618aa63182699c47d12d534c61ab83bc9a5f0d842234c07980e13ba696c58d086e33aa695c5a50b2627ee27089fa8c23138c3084d29886e3482693c1011501115622a84ee9a4b0a2c59984c50675348e19485a313ed34861b0844c9a3f06fc0e580269a3b169c0f684e1070a148a68dc6150c75183e21e860e88ab198c22a4c258b32309229cc21b0aa214e25b7c5ab167a17c24fbc2b113ee2dba00ec073003934661e183e49a2f03a40914c4f989e316268ac4cd0a7130ee61d8cce989b06d462646518ca215e2647c425191d344e5e083969a23165c4294d0f887a327a316c3c30c59343621e8592894f0f0c1ab83e288bb10b4253845c9a170a2c2bb461183d6148a10fc1970b96184410f44fd89ae13f2684c5a70712148a147c4d7051d341e0e785009a0b0a2c2e84c2d985a16b2681c1d90536166416f43e780da01cc047809d07cd3406679831099ff13740e084fe99fb134c2a98538914f120c23e88a699f70c4c18a807119e533e60378071062933de2198c9e99eb11f4242895499e70adc15c802699e310745994c9999320fa2677c28b066d236e2cb859911b533b62d381ed09ae14ac28f4b758856160c5ba4ceb8a46147c209838e96eb2dd42264ce985620ca41894ce78436339615883290621338e145841d161527f62cf89fc99c3009c15b89fc990303bc1634b8197020b1a348cb3f0d36160464042c5836a0b14074869119bf0d5c2274691836a30c43488c078afa301a66eccdd196312846584cdd9306127c4174cdb987a216a459cc3d11f51f0e3e184a11165210e250884299b3169c66bc4e30b25335666a8987093e20ca66ac49d19a7128441449f793ee0c42668c37307d5333e18b831304f608ca3ddc7bb199b1ef424f88ac8f77127425087ba999723bc24e88e699931fd424e87f6998f0ac43494cc58b1e0c42661c3570899330659e85aa997f03a45b64cbd89ba070427d4cbb8b4a164a61fc44706e603d2279cc3f09e51f1e45b84a10f8d02de05b8c84997303a45bc4cb7886a32d60228041089917462e885ac99670ac418c4c2f985e3162658c49d1049309614d8c24995f086c12b46378c6e1a62656c4cb0b2a2cfa5bec31b16f930fe61f82c69957169c17c4ba7974e2cda654c5950b59329e14d82c0994b103c0554ca3850a09421a9c35309d1125e2218133092d2e9e14d8ba686a30d440728b4f07b132861ed8403088e10dc21a83d8993f16842c94c9d880610a264dc5a50a4d23062d8869b0c462ea4161829b11812e065c085b099330f6420183ea992f05f43fc4c95890612144ae4c9381ae03d2613c31d184d324602e874a8e5f0174397474780ba1d1a647c4270155323621e8026975f2ebc2d74c8b8b3216b2644c35307b1321e1948c868c03134c2ca8600990f168c2e24b1b881e09f458d4c7f8b3e149a58dc239004a0f621b7c59516360dba63dc2f718e7059406e813698db2e9c2d84c698e9a0cea633c43f0b2518f631e833a97bf0e2457d41a797be069c5d24c6186f6141a62dc52b09f530d631482c29843322459b4c0d86ea075427f4bfd8a5a11ca0d1c1a304f208e21d8c3b104252f6e14a8258884702d42114bc7890631825a1c155168512a61f984a8974303245e349f3805a2e824f7c9ef13e519e60ab8c66878b00a461a416184ea05820adc15b0cf103061f783c4807f030401f4bcb85560c42533c16914cd2eb60b48bca968309e45a0461980ca01a436986b50c321b2a393cbab0e4d000e28280029757019c0348bde8d0306d4124461997ba06d430c868096df0ac417a4b6181aa2fe258dcbdb0b5d2c662c78522961715e461485b0961302cc001400585560c4a001c00300092bee2d0843b095e119a546c4af181d2a1e18b824b16b9299e0728c6894ab05a460649fd8b260d1c4fdc4e3004d0f1619f83c48773031c1dc806093ef068c5b049e989ca0f4c2a349c5845609424e1c5cf0c0900fe126803f00f927062ca84cb18b616b2300cbfd0b59177628285dc80bb01541cc8c7f00ba18041d283a318da2a324dbc11b14e9180602a8053138e0e8464589c4823b04744db45e18bc218040dd4419892e0f620efc60503bd017602e811100ba044c20c477981d22fea20cc05300ba043c20c474d975616c2357c28b067519ce074844e8b83167c63845258b1a113222ac6a10b610de616d81e48313087459840f98b22) (ReplayFast.packedGroup 6 0x305c4d3826b1432006c0b08a0d04ca284c1368a29004208e419982b5186e172e0708dc4811328441368a29081e287c2098a1d0682105451282651426097c50a826b14320224042825b019e00842b482330472092c181830f141e282c0ca86790bee172c0148dbc977309b45148dbb08122ee261bc5bf0a82164a32bc5ff0955190e207853f186d12f602584bd07e602d432186569b930ecc354426784ce284a05ac0b51b79371e50d8ba3144d371608a8a089b8706a411c4b5384720f641818b529b83308c4d34dbf816636f2173c2e7143136ee6dd8dbd8c9a269a325c5ff0c9536ee5118c230242057c5064db9942a36de0fc8a1696af104c1cb40c981922d5a6dac3b5144d040e182812e800f001c00481029b67170c5124d4d81be35325c8cb9100bd36c628a8a26818f288406580c7141a269c0908a229b5f285c0f98a0e9b4f14cc11c4da59b5e283a60bc053018a02aa5dcc25f04ca28545dc8a12982b1aa41d98a26868f0d1c60b464d9b4e289a322cda50a0a19345c7864496cb02d402f49e78742288a175c2eb142d114e2298a2285cf0b9c50b461b809e17b43428655001a0f2a303c06913cd157e28283ff0c92181c1c0830d801a1772110c23d0441064e12f804f0d0a17ac30d81930336196c11d8a130abe30545b28533061a333a6d7c203142d0ee60b58107002a288c1d083a51442269c1dc8a269b5b0e945114dab9b56062c5064dab829a26ec5054da98bba28726d3c20d142d3696282833d07fe0e0a528cca90c6e2942539cabf139e04645394a518996142a08fc119023e04845284da388ca164a6d0c43b17e12b0e18b816706212ace53b8ac31565367e07181349b3b031c6b34cbb886632ea24dc07300e201bc18c859109352cde59b8b6b1661175e03680710bad366e1b88d4a8ec70dac5dd46cd8ec6127c3664d9980da01c412a4d9786ae2eea6cac06d00e2095a2a7c07300e2153a28ec58b0b1e147258cc58b163132ce038806f065232ca600c07100de30026c9c02500460aea292c3710a4a2fd26c8c59f19ad30d662c8c2f0ce215f461a4d8f804611046b6c49b1ada1252066c07904ae096411380cd19a2009a6c6ccc118b1362e6c5891109421f8a6c5c49f093a1f92664ccc90942127c49c4d8999f6089c6804cfb804e04cc67d4d8786c20f441f441c389ba070c5fa4d85838a09426c1c52d16992e761e18536841f076410741e3832a078a218c599173a329a007c431001d07ee0fd8c9a97d716645f54d818b4e0bf2616c4d30aa630b26bfc4df0ace15226bec25116fa2f2a651c31d16620cdc10d8ca29af730bc1ab8d6e9af30bd417c816b1a9e1a4c0844adf886a112452ac49b14aa12524edc9db074a2b7a317c52b09ae18ba6bbc0e917f12e665cc80269aeb167c2b3851e976f2fe4554c043088d2a0617f8bb694af0f441aa45e180d2019c554400387fe000a1cac27d0471090e2028394815f0bcc2bc402d805a090c2f080ae937f26fc0908115150126f64de812114ad26f64de811713c935c601080f49793350407a4a6d82ce0c3c5e449b5936a29c41d28a6c91ab16642cb88d486130a8c1844d6d82d204d20b6c16d0219097603480671461065e0cb823d04b920b641681850ff5357606e8d5c9ad7102c1a583969ad32f541c0800b8016316e0068684985306140be87f2980f135c62d4be5880215925e7c04d009e0b8a129c253176300cc1074b8981aa042a584c16b02191a46348857b180d1a4634885ac852302cc148805e95a72cd42234a658c522e923bec43f08d919be26686630cde35a42774045808a09023bac4af179d1c7612f8b0882bb057409a801b17a51c460258bb08d3f0fdc1a0837e82b3056434f46f58a5e2f8a362c4d90a91107e38886f50eb6085c24185b10d36188c20f87110d8a1bd220fcba90e3a107c61087048d8b03bc3624771831e06143b54711842e11dc388476b80b2015453a845915911cfe0748bfe8e6704540c78ad288af115c2c2472380b2015c5fe470789be2f9237cc31d0df107760ee850881fb168c048809f031e0c0400d801101ea03f2343c3ff032a1a1a37cc29d06111b1e1ab84170775085e10b8a648b8310ec257847085e730a42d6421780ae085c3b880590efa017439f852d08e60bcc3b5859700a6159c3ba8d31185d0bce10b87710a56170210bc6c71712085c3be8b3b0d36188c17f86f90122027c0c787070d8e014c0888ba91ad50446088810f13ad085e383877d0b2e015c02a8053042e0bcc142831b0ba21cca383cd6d0e0e1df42cb805d0e7e14bc3b58d710e461be26b9c29d0b0935c602b805505fe0aa42d182f88e471df42d6869b0cd6132c27683570d32107c3918d6f8c460a745ba85849adb04043634b8982021c1a59ecc13167a2e22363c77d00aa11f40c88a750e6605ec3634d6b883e1c8a388c05300aa064438886349833306402f42df85460c7416f4d699a2a06bc68ec21b04a1194e13e81a90ca52c6e2968d1c93e7150c58d40af815e27ca2b1c06b0ac5054e0a681528d0f141434385dc8c7b18f45d44d67806a01826b2c57518522cea27cc4f9197a0d7a5f5cbeb0b592e160778b849ac70f3424a4c4389ae310a6b0c5491682149a6a5c06d00e60fa2686c9ef140531de082846d1aaa11aa633c2f703e60bf25cccd471a952bc626d8b988e83))) (q (q (ReplayFast.packedGroup 6 0x6c6dd80c1015602b40458a11009e019c04480cf0046008404685eb0bf2196c3038565142614cc5a9416d820628740ac8a1f01820374505806701be022401185031ad60e44513846117460ecc1da8a23144a286c51084bd134d040e0638a29003e006c6dd80c1015602b405a8a190116284406e8a0b011214141ff810282b3031c514801f003636ec06080ab015a02d450c808b14220374505808907f6056450e8505020705b4506814d020505b6056864d0196279c00189a682b3030407080df004605640adc3970b3e164c2878a2682b3031c51483fb003e006c6dd80c1015602b40458a11009e0374505806701be02242288461144a055c24686570119040e03381e51ad20b6c1dc40c7803e006c6dd80c1015602b405a8a190116284402780dd1416019c07080df0112033c01180210b7e170c2c98a2502ae031c50f83f9091a02342f685f90bfe195433c84ab0606114408182391426181c2818570820714cc26f83cb16ae0d0450e40c78a7e1062060c08b1422040c0608a1307da013c06e8a0b00ce02240ac8a1d0822102c2098a25143e28a40ab848d0a6a17b432a80c682b3056c510808b1422040c0608a1307da013c06e8a0b00ce02240ac8a29082a103c5128a1f02ae12342f2415983360fb406e8a0b01121774282860d0c0e193c0ab8159144a0d042068a1e82b7040c0608a1307da025c05a8a190116284406e8a0b0112007c202868d080e28745148a250a0a055c30341038c9a269c05980b1142a2e8450640c1816a28640608a1705d236aa060c3ed0116284402780dd1416019c044808d0bd6179c2f685f9171e192432a80c11452040c2058403143a2884282830d02b30fb44f3838082070374505806701120fb40458a11009e02342fc85ed0caa030451485e70c92025c06780150042287c0818239060619e45128411080e2874510850506822ecc1c089a707320182081ca1f07da019c044804f0bda195429980c7091a28942088a1d06820f1a063c3ed079103061f680cf0042104c20a840f143a289450f848d0cf20d040ac40b58116284402780dd1416019c06f8089019e008418d8155018202d406385f902060fb42098415081e17b450e8a25143e1954246867906820c140b683ca8207031c2fc80c1016a037450581550636022c508806701c2037c04480210206140c28d8a1d04ca284c12d815b0a66150c5128a1f07fa123430d426582aa0224067802303360c1430385cd025e0fdc3028487143e182c1ec85330445056e12d854104c9040e06385f9018202d406e8a0b02aa0c6c0458a1101c2037c06780230042056c1738267143e09b412d8b4b1426121c08142678046030417380b501ba282c0aa808b1422037c070815b018e17e418d80cf0042099c12d8a13060a122c0974267809e14cc2de85930a82099a173c0c1016a03745058067011205540458a11009e008c06f80e102b617b432a80c70bf20c6c0678021144a0b9c50f848d0cf20c14509825b0a8214cc2c983cb068228742328b5685cf282c20c826d809e14cc2a182679686284a0adc15b144a0ff41fc8a1d143e2d5c3218da282b7056c50e826707ee287a0adc46316ad031e06080b501ba282c0aa808b1422013c03380e101be022400d801f1b7602341f680ab02b6289406383f107de287450f84630a3635aa063c0c101ba282c0aa80670112022c508804f016a023400f801b1b760fb406380aa84cf15c429f82658b7a164a0adc3f3018d02d600d801f1b7602b405a80ab08122882060c0dd1416022c508801b003e36ec51480c1015a02d40558a21080a101c2018a1d144a287c246845302b505b6299825b1425056e61c864b02b5030651480dd141605540458a11009e019c044826704da02342f385ff0c920304228816d143a141462d838282db114406e8a0b02aa008c00d801f1b76118c5128a23095228846478bbc818303745058067011205540458a11009e09b42f686550bd6196c011816d144a09942828a1d144e35ac1c98dc9143e0ebc510848d0182286a132c08917ca14cc132416d84da008c5da8a1d02da022c508850501ba282c033808902aa0de2136c0df01ba10041ff83fb144a287450f84611ad5099e2cf826684cb037450581550636022c50880df0112008413242678a0628a406e8a0b02aa0c6c0458a1101c2037c04480210b26137c132c25b1426181c131c0df01ba008c00d801f1b7610041fa83ff144a288450e8c8f08c21aa212dc3130471022e175808a82b30f2c1818da68117038406f802103e236ec08685a50b261444513408984b6022c0ac8a2900420224131856703e1098e0448db7142a0984173415982b20222045c089011628a40acc2631b71022e044825b019e00840458409082610542078a21143a289450f826503e20b6c4f38267141211640ac8b550d3d099e010808904b609940f880dd01c20bc41778a190ca6099a132c56d0117022412d8db10ae1022612d8023002a006c00f8dbb142209b4135825f04ca28a450c8a1514262ee4510808902c2305c50689a70bee33cc18785fb150e283c2e185710052289425f85cb0116146c50e83a3084517ee508826b143209b45148db314220994509826d1452150c50f853304d628642fb830f14160c0c04580cf091a19e42fd8655079117de508825f142a36ec00f825b0112) (ReplayFast.packedGroup 6 0x6440b646c5882e02ba356c05900ae30ca34fc41702ad114e1b584528d2b085c34a849d0e611a565bf872e8d1b016402b84df0ace31fa33cc5051511196e3cd858d17e1195e21a8b388cab165c2cc870489eb330c27a465383022ebc05981288837155420d85748c9b01940358a368c9716a423684bb0b2218f2324cb210ae62bf2321c06900ca01ac523463d935a2e6231dc5930887110c22080268c432c542b98af8832f16542a98ca90c3632b41f986a1032e174c05d85748c37165461644ff89b213fa2acc4e70452152212ac22b04a9039e099844301cd12c62ac8b46826304c42588c0e85df367c177809f031a3522305c45119ea11dc4b1460784561b122ffccf512b212044b944ff839213fa2fdc22909ce2b722fcc229035917de3398ba88beb0de429345ed888e113c2f3c43901e917965f3858d17e9178e4008185106517765bc8cd48b9b1284458416982d204e22e5c82b093e25fa2dfc807093e256a2dec33b175e18ec2be8c748b1703a44dc4571822e26a22b6c1ff05f9159600f80f48abf059407a45599aaa12ea0e3c1bd038e009a2a0c4a10f9514fe2ca8a508a6b248425087ee86130c74184451194c2044453b44f982fa1ffa25fca9514d604544e544bd915e1efc0bf889e896b06140bd87e4895710ec2578a8d0b422f3423544a980f603d2249c413128e05ec417448d8fe20614403448b8b1616446e144658b1e162c2c881a903460e5428f42ef81c604ea0c6c3d11b1d058e0b1818c84ff0bbc13f446189be35d2229c4d917150976032825c82cb10cc5db413d82ca04f2211c2b51a9d044e0898d5a88330acc66c435189260d4220acb9f17ae042a186c5870b1e0c32209c17d030a1ff2207c2870ab215da206c31d080d102e0808264881310cc23840898c9e02220f7c1ef0359101e151859c850314bc14044038b4633a4158832918f50fce61585ac87370e6c1f943698a5e0da21ffc0ff01f62e4a1fec47d1a4d0fe621b825b1a410fce265850687df16544e0835719521a6c6b7869887b3169423643cb87aa15342a5858d0b6e12521e4c4b5093212540b385890b890f1e2d18d568773137c2718238876b11b406a8466876708bc0d643af8546187a1cbc4af1b410bce2ca82f30ae90e46070858d17ed049e026804b024d00960128cea871f10d41ea8a5508990e0e1ea8a5481931364070808118a6067401e824f01910da61b48500826b04d409d816909290de65e0838e866702545e1427f82d609fc199436d81b632321afcbed03a613fa1a0c1d31a890c365e0839285e31534175c3df04ad09f666084f484630094118823704fa27a2173c22b04ad0a0e18e817b17d50a0627c8cbd17da0d7c683427986e61132136c17b01de18f2131c59513021664472859712ca098c136895b090a165c4b2859911ca16544c0826319da25fc2be857b0b62115434d81af0cd6188c54084ed115a0d5c3bc82c284e305ec62f426d871207b45fe42658b62048c2ea86a284c715441318265130a260c138895b127209b4350826684eb071454042718b2e27344b2426d8ba615dc142828b10e619bc060897e84cf12142d842658b2a2602131c5950ace260212dc023003203d2039c07300ae0a0465241e5908a03bc45d41e382d218820e8c2b11499066e1b383ea808f0db4023419389be1364298416d937e29ca0adc29b170905662198be682af154c2ba415580522efa097c22b0a99043601384e7045e0382081c0f3196e02b2070c3d50a99032e0e880f305ad032603e809501862d7c11940c787c60fa4061807c8183072460340b581ae04da056c2ab05ad02361a1838e805700ac1d48b648117078c0148b9081130fc41cd86948103136427f404f8c9a269c0278dbb18462fe4084400b97aa002c1c1404f809e19346e0404f8116013c514827d1426025413b8a15144e0a0c50c8a1701ba282c1828dbf1b76081450780ad032d013e045804f142a09c41398a131422020430280890a061732044c0810c0a022c0278a1504e628441388a13033636a4045804f142a037413a80df0aa202a4011839708c22f5a040c0dd1416022c0278a1504ea28641388a13060a09cc508819b010202a404480cf0046182c2fa8223025e14cc29a848707b2287a027c04f14220374505808b04fe286413c8a13060a02546dd808d015b0cd40c38a0c811b36fc0cb8dae809f36fc040808b015203745058067004602345128401009e269c05a8a1d015a140c6da8390815b36fc05640b59b7e1414056cc851b49013e040804f01ba282c03380890bce19242f58b8f1b7602b450e85050bba079400682db0706114408640ad8102037450580670112022c05480e101be008c05683990d06289a056c5e30e22140c0158dc6811b008c04683f507fe288450e8463182902366df8dbd0102013c06e8a0b00ce02242f3808b0152008c0468a1d1b5a157a046c463072e0e3c28183990bc5020604580a9012a037450580e101be0224011801b003e02040ab8155144a2864356864d04fe28a44d38a11011a28746d680028117037450580e101be008c0608103143a022c0ab8a25011b118c0ad408b803e006c6dd80c10156023450680cb018e28a40648a150ae60fd405680b51432022c50880dd1416019c0b68192811b031c514826301ba282c0a6816d02b2287c0638a29003e)) (q (ReplayFast.packedGroup 6 0xc59a420182fe1aba0edc4e51a1d06665328670831f2d34293416d82f603bc31241638a3211c20a9c2e9161104b6145827510cd03461518309063a0b840a9833901a2050409685f3094504be2a88b9c821b137c6b040fd863a1a9a03ac41700ea346207dc1ed08c103861158cc5025d02ee5f8858d0175034e07480ac81770f540708a6d093102ce0018bf702660432051c22b0795028615c82ab01e9027e0018acc8123000c25784970ee616845e28435088e2bec021834519c2302a02ec5670e0d01660018d3680af000c0df8d1f09ca18ea02ac60b0bfd014e001806d004e2cd469740499a9a0422015c4d318c1007623e840a801b003416b401b98360b5a008c5531a15003e035806714dd00362c8844c800701740518091001a003c00e80030e8a006c214801080071a540b6805d001a003c00e82050a5a1e54008841719061d4c2cb8b3b08fa02bc35086a3050e0a342e986670aea000c01580488007016402a8053000627e422c89c68007016402b805500062ba45448ae10202022a001c05700aa000c22c8a7a8093016402b805314022bb40018b248057105c34a84a5042e0614263401d8e9214b43c9401b8a5a1d2a008c16d00ba0034007802b0416028c050809f0122016402a8011009202cc1ec843b0d1a007400d40b38a5a1cea024cc830ea500ae295852f0e8900460078011005602cc007805900a60eec1ab852d0b2e16b435085d30d3619ac006805d00b2015c02a80530d9e1e0c398847d09da15dc2ba84d1099e02ec02489f913c6271c1f880ff1909012602c8055009200a45b28c190bb203ec3238677151102ce008800f02da165c2d686a50c82082c02c805301660eec1ab847d03b619242a8800f0d2a05b42d6869b0c6219ac105800d00ba015c02a80530092081439186cf0f061bbc398878f09da2714264858109a2133c2a487290d0e086c18589e314f602c40688029183102ce007802b8a621a343a34011801e05b42cb85ad0d3619ac105800d00ba016402b805301661d0c23e85f1185e00442aa8649067a0e04343864f13c62bac2ef802a802305b4007820b0b5a1a9432081db002102ce02c805307760d5c617852d0f050046007816d0b5a1a6c33d820b00ba1d0c37282051a3a3452007c00d00ba016402b805500a6034c23985510d1a167c6388523097603f400783bf0e921cec3a3874308fa165c5b78a9115de280c1f981010166022a007c0fd00b2015402b80d30b3e148c25d868d18e211cc2a8805d00a6105c007801102c61cec3ab874f077a15d41ab8c4e82c7105c6b24011813e02443ac801108fa063c3b5400f801e01540298b2b15260464503401180221a52007c41701fa016402a805701a6167c29184bb0d1a11cc2a88b1900ba014c2e18d810402058c3a483bd06ae003a0b1c05900aa015c29184bb1632360432a84730aa201740298163033234c439d42018caa1e5c0b18756801f016402a805701a6167c29184bb01fa2c646c08655033230bc007419980b2015402b852309762c646c0865518e211cc2a88163185e1d3a0b1c47d0b5e1a842e9857481fb016402a805701a600342cf8523097611cc58c816d00ba1a5404880530e961acc3ad83bd077e0f6c07e81990402058c2e1863518fa36041808719059e040453c8a8515162a2453a819506420c7c1fb81810d09080604f809100aa014c54787331401066634a809f01221dc410b40fd88ee085a069c00d0f2a1a5404f809101a5006e04f8091031e085c006805d0d2a061400d848308ee27c200dc05900a631f44ea8ac915962ad41fb871c8023061410b400d8d2a0034008817b0db1004600680fd02da027c0488055003600440c38c0501ea273417f875b0e32040410b847714e903f6648800d82da01742ca800d001e16b4352864103321d0c17980fd040207240ed8d3a81fb015c0298be3042603f43a342f382da081402e85e50e850666397852f001a06620edc69500aa014c14589bd0d5d066634a816d013e024402a805319061d3c23e8217031e107c0c289b705fe102c38640fd850a1e6a069c217031e120c0c28ad4801f017402c80530e921e242978c46801b165434a816d00ba01640298049099632a434d86a10d3218c4332862b001a03f469a81990a0e142417f87490e261ac41de81db040a270459f833d00620bcc395831d05460c241d7859d01a6122400742f38d2a02b40748c830eb21b540dcc47d02f6102a07ecca90d4a19040b680fd0601066634a816d195200343518667013e024402c80531a6a06641de83bb040a105c10b818f090606142638c7d155e2b24562876b0c89066602e8748801b1a540b68ca90d3619ac26584eb0a06016402b8053182613b40d7803106ae1fbc18082bd0d5a0a14146828b042614c41dd841705e6155c363855119521a64265859500ba19e4301805f0bb2176c32385cf03720f14006819914a2115c1bf460380ae014c30189e28cf3016402b80550cf229ea363c483042d1ab665486a10ba613ac2ca850300ba15dc36385510a621ab423e8c830e751fbe0b68ca90d4a190417f80fd80b2015c02a821701fa107c236859105fa0c6c5b886948f3716542a983f28ef303a4292473198621e0a397c05900a631e2382c35717dd1b1e02c805313821b1c05740b1816202cc5d741918d3a16b20b6c05500a6) (ReplayFast.packedGroup 6 0x91e25087ce843b21fc25087ac80eb09fc13580748283177c3f340758116121403a8bc5086a101c5bc40759992362c66e85b10d361a8434c866b0c2a18c433d85d30c5605043638689099a316410e828b16660d5c29e8075048d0b66301834505b10cae011838b087909fe219827f18020aac19543b18c062fe213fc26b011618142428585090a10cc1d8858f055e19541c5841504fe0d840c68a491b160f0c2d8869b0cf62f6410e86898f3e128442b427f8716167c2cc85ab1b1a1a6c34c83570cf618ac52483c30a6e154429381d904fe10242578cc905be362a20ac6c703c2063466486b305061ea213fc27f08291956156860304f20e02322c4331976364416a84e10c0517a62f48605895633722f4c5e90b0b2f142c28cc91b161acc18e8bc70dd517a621983b107b30ab415782cb04f2348401343b188660cae65d8d910c890a8e196832b05450d760c6838084d70ec41358c0116360bfc5bd8a8101e20d12135c52d07620aac1ec8c0106ce09ac21a8bff06ba16766c8860284d7337466482ab1802113c22380f301e216242c68437042e0d140f581ad0a3e086c2a8826b1996345433e867b0d3a1a242d68d0b1a2109ae2cc85ad0d361a8c335867b0baa14e4217826a8a730aac60085f1099a06bc0568c5101e610ec2c9821703d606b429c851e8b0b1af4250870a880f06340798603070236420a0c6b306120c746138141080e1e8a135c26b05c5135600f8644876314b423982ad09c606fc0f581ad076217a4604851e88e70d9c5bb8c051a9610dc30143b18bd2357c1d8847288831cec1fe40ed81da0652217c4831a650b8e32a896a84d70404171882b0ff212740c2826b10410b8e250849f128625fc0bd826b9a2e2ffa0f0c7e7094224620cac62b02021674171819504d6078430285c909aa10bc2c2435d89c20e141ae844114ad1cc62cf87308e8710ec324473b82162e2421c84488e6723d425087da83131f6c42087af0ffe06243f6471d8e3a085a398c56f0a3d1ca647a872911ea11d4471472f81d23012395c831093e2612394c49d0942209c3ed87c517fe03a461047238b2e166447144a986ce2ddc6028b7f086e10e42548c988e3b089c2444719974a329c45f4713820225b2386c5950e19039e15c80e6876b16941c48433076a2fe221ec43d08cd0f662d283890c22333c4dd83d9175a11a2386c5970b32237a383c7d70ddf128447846e5934623f444389270d66254236cc03304251b5625089428d8f1f5425088ee8d67087459b46b1868a02b20e8c1d105f91ab66ae8c668687135c637834319d51a9e2578c568d2b10fc342468d86ca1a3226ec4a1116907360e685e4892b10e426d43c1878210dc22344438886125226dc1cf0382009a22cc4db09ba180a1b1c36308b11a3626b8377064d0d0630183408d0f13646a146858b5231da33cc17b105919de0bd8bae8ccf2734045465589422052327c43514a9192e10b85928c9310d42c94327842e0fda13dc27b07710c9619283270155191e6ae80048c8b163427084490c0703cc301463d9552112231dc813093e2dfc4b24639893e2592312c94309421fe21bcc40506f104ee06b813a8c431a6c34c83671add182e241847d12e111de08284768c0703c401345f3893e26222efc49f1225100e3fc849f1275015e2d1832900ae100a211c4231aad170e0f68d0888b30dfc22c441f887a107a24cc3d3018d0fbe3108b0e851b32fc5fc425f82822faa11bc1710155063e0c78bd0841b06a411b412d98e60bf2048c4cb07dd022e2e1808b025a17cc04884a1093e258c452895b01de2fbc24c8357014630d44af4091811604b40c582ab1802128424f895b02f610d45bc8bef02060244078805505c205562988ad4825b062c406848d025a2afc56a8531040a07fc105820d0a062abc5588ab513aa097c0ca828d02a9022e04585c38bbe1fc2263c0f1060f10cc20f416d863a05b2097c2170891022e045896109422032045c08b00aa04b4250849f0956256a096c80f0906201a045c5c30116128424f895b02f62de407484ab12c6170c4aa83070b2e2ebc0968b871149022e0c5880f091a04bc26385b115aa2afc3528531040a07fc10686410a062abc55889d516c6022a02bc05713ed17fe0bd86ae8beb167c21d8592860f170c46a85ab0d361a94250849f0bb218c432080d0825f202409787f084a70cdc18382850436094a097c80f100e16c45e3849d0d360c6c402867b072e12bc3b9880b025e2f5a2f9c80909422572263c807098e200a2efc4a1125917663e684a111ad170e3ef84a1121515de14982950155145603082128a1b14542868d788aaf025c05381868aab12dc05544d186ae2dd461244c7863a061431c840689470f544d74499914a0b14433448983d61962225c58d0b2217d21f2c07d07c9000e001844a88ef000c3254471800618ea221c00308851166001863c838f000c0e3434180060d0222bc0031a890d7e001835e86db000c1b6443b800627ea20fc0031a550d1e0018346808b000c022440b800636221fbc0031aa10fc60018cfa8797000c5f640cd800603321dfc00315a50eee0018d008503000c1404241800609021c0c0031a910dfe0018d46868b000c68f42f3800633ca170c00313f90a8e0018c1c82c3000c0b0428780062f4a055c0030155009e0018026842f)))) (q (q (q (ReplayFast.packedGroup 6 0xe14074828b003a21c21cdc9a5051622220c2c7ff030a20c2157c2af071307242f242f998a20be4079800c8683312c57884fb0a020ddc1a042af806e14c4157808b006e14c438685ab0d42199434d866b038a0e241da818b15aa0e6c24943b591fa23e447d802b11b90e6e62c8357001a03cc0c48061088e343421b839287130714628810b011600dc298870d0b561a842e986650d3619ac0c58ad51522124c1c382cd859a05ec64b8942870f31641c4839b070e13e44a4439b8ff605f438943898cf20e1c0c2810112e10d361ab8393069a111a141c837129e25dc141817b124a034e069801c870f154c1cd8156870b2694420897d138205ec1ab801d06bf03a400643598b2219521aac52d0b85001e04280068663019c32640cd811e0332025c04b1831056e2cc815a800f020c003430589360fc217ccc4b06bd0bd667c840a85df33e41dd402b8b3600aa076cb89021610e4226402f805e18ac14d8bcf01d906ee4e181ba85c30d6426784ec859b1fe40c2882a806f009401b852d055f0c04589429585261f2c0be88ca852705ec132c1850fa5094e0bd81850f7900de01283010a0600dc0c58b13157e14ac04585b10d3619ac12980a104ca1b1c0fdc5b10d4a190435085d30d3619ec33582c50be231645ee81b310ba21443cf86df10a606dc1ac841b16c609c40bd80ef03f509962d8869b0c461a642cc8c21194e0994077802f0c560a6c5e788150c3203b2132c5b10d36188c33584cd09a2316211bc88b1122211c2ff87b2814316c434d862301420b1445988368143336c3d6403781820094180803703162afc2d8869b0d321a9433586230c6218ac32080a101d22de41298265046e09f666f8c5884cb104c4b788f3123a10344a3425384fa1f0a050c5b10d3619ac180818b157e028413e8c2114a61f2425088bc846f1c640d781411996100c37c8b37060a340c12941fb8b7a099413083fe814323043e14037806e11242278591087210dc33081fa806f009418085b10d36188c335818b157e0304074823704fa2e0461082c3035e15f401b88ef030a233201bc0a118b20d5c2238729006e1c7213ec4bd18b2091e38287ba846f1f0c2098c2111e507ee0e383730e39028600980a10cc107ae3e18c2111a219dc3ec41ad8a5613f20c4c07917b505c600c807b0086326201bc07b008609641f582850d89009601b81c5004a02b41558c0118a203cc38e85f482d7127c4b488e9003a05ec49f413b8b4a163c1988380812f096412b82930471009601b85d701820094296808b038a314409d8433012e12145fd80f308760c1c32a818d07160d541e18275038a03046648cdd1b1616c434d86a50c6219ec3208ca30d8e2f6429b821b0aa207ec128413b806e175c0608275004a14b404581c5012e12142278bef088e03cc2c68591086e085c0f581ad043616c434d867b199233746c58b370d8e2f6468a83c30aa20f8c3548c7e80eb127c3f540498b220f62012c0370092175c0128c49182203cc2c88d2f070100962eb81c518a201d42cf8097001a03cc165843b060e0094039409798a20d841b9838105c2111422b4075838a068c0fc825080e7167c0c44049806e071462882750b3e01240858367001a3654079818b087601d42c8846507020bbc1288385052a1474291835500e616dc2dc817080eb07146288d9506ce0034079843b0b3e19242c9813b08e610dc0f5861119321cc428f838700f216dc2dc823680930e242198466806f00dc2958c42808b164421c8437068a0b5201bc0450552169c17f81ed05ea0be40b580370092169c15482ff03da0bd417c8d7909c20c6c08282470e722f1c3bd4045806e0114391859f0c1616ac34d86990c6218ac04b807518020aac1698b5101e603c40df81898876192a04bc037008a182c39185ab0d3619ec2cf827d0312300415582af015a3144079843b0c92164c2038cdd088a085c0f58096855f06fc0e582cf025d09f601b860b0e4616ac34d867b0cd614b40c48c0105560d9c13e80ad18a203cc21d8649080e14e466e427d837e072c16780028313182c39185ab0d3218ac34d863100eb01d4250818880eb25c44a488f5081a247a022c075076a022c01b8433090a01145a882d10b622dac1f281890caa128424f818d130901161da808b090a10cc03a8037035e06fc0e583c70dca0fbc15782cd089a0d5c022827d0eea1664475849d11e90fbe65d84c908a90f1e60082ab098e0b4a03ac3b50116121403a82ab0bd101d621983b50116121403a80371b220f1c1f28603015a17a21f2c7390dae1c5c60082830e5901d61da803703960b2404584850b621a6c33581af19761324277878d0dca0c1c03a8b5c878f138468743318716149a13fc2a90b4e0bfc0f682f9020a183c1a2426b835e0b3c27a405981e2016203ac133080d00de03a82ff03da00dc154859f05ea0cc417c8049878e012401084d4806f01d4135808b090a0aa430782ff03da167c17c810505ea0cbc123808f013a0a5c21480370a1a0fba123c3450c8901d6135827f00ea0f942cb8599048e236a1f2ccf50b560aac60083e5086a040c5bc8bef01e20b821f2c69b0cf619ac1558c010b3e337420385f118b214e40d7835716a202b4628844703fe03cc21d8217012f06b410d8bd91a2a0f0c2a8844b0a4e025c20283e4880f172c24e84a11041) (ReplayFast.packedGroup 6 0x7400687d9094223ca006c01d005a00341b38bef19950036014804b003a00b401b870d0b561a842e98707001a1a240088732801b08ec38685ab0d3619ac62c83570be200c40d783990d4a190435185d50d420a4c006833b067203a414282610cde154c14881288053012c00e802d073200dc38685ab0d4a190435185d50d42199434d8623006a223c3ea870f11ba23e40bd827101de194c069833b02520b1c0918261005203fc38840358602012c00e802d073200dc38685ab0d4a190434d866b0be231640188357088e113c21c80f5095200d401d823713d6293c16280b100ee017a02dc7b309422232025c01d006e1c342d5869b0cd623444668c5906ae1f2c5f7849f11910076016801d005f14bc01b836b078214041018b12803b00b401b870d005e01d400e804b00b62dfc201405b8b561a6c3358c5906ae17c4018867b17ba1a8433280d301d6134c1cc86a30baa111c227842b01d20ebc0cb81250ffd012e3f9849f16fe24ba00ec05b006e00b401780750e1a028402585ab0d42174c068801d0602110200ec73b020211040bd8a91003a29d410280e90292050c1998557015a28ac0ae8a7081a31ea40088838814316ac35085d301421284435801112e102863d18011103501d602d80370e1a02843e18075021603444a7410b805e049c08587fc824f00dc386805b00ea028406887c2821727041ab844f17de03a40b540d18e761c342d586a50c8204042208a9104160e144208a7f05161eb203ac5ab0d4a190440c834d126d016e01b802d005e016c03a80d1021618940e283990e1a16ac34d867b0cd617c462c8bdd06ae00c42d586a10cca034c07586a30baa1a6432e812706be0496080801d024a05cc0bc8710824f04043fb845d0fea2ffc074801d024a060c0bb871082171fcc250893081a3071438685ab0d42199407580d101a6012c628810b0b561a8c2ea81010732006c53c80e9003a04940bd8175030200a4365871080971c3402540d389a6156c1be8506809716ac34d866b0be2316401883570cf62f741cc8447089e10ac074804b0c0103460e283990e1a0b8c2d586a10cca03ac11d86a50c821a8c2ea869b0cf618c433585f118b20d5c01880d30942127c00680d101d205ec48681291afa0cec10d8cfd0521034e2d5869b0cd617c462c80310d42199435286410d4617544098c29184e1f8405680e90246034c09440eb89a615740ee40d389a62f1c19d831f05ba0a442a9850880b7016c03ac4a90059016e0e28283005e132c0e2802d006e1c342d5869b003603cc4e08357088e2fbc2158591075e30440fd8075122900be01680370e1a16ac34c862b0d36188c335802f01a6016c07587fb093e2dfc49e40eb8b561a6c335867b0d461754352864101d6049c41a84a11321049e2d5869b0cd617c42668c5900620d5c36783990b561a6c223844f085603a430f804b854e0a942d586a30baa1a6432e8101003a117c0928181067a012a075c86f126a205c4ba817b0be21abc09340d38602110440b815b1155016e11d80370e1a16ac34d866b0c461a64315802f0d9e00b435185d5057a0714628810b03d6034c3fd8737129a17c462c8357006203ac02d844081d703a407582d70532065202dc10107320074092817900b6017c1e085db03fe173c1e28a7a81a700dc38685ab0d3619ac31186990c5600bc0f581c5005a034c62c8357037234f460840d3906a05540bd80d283730714335870d099a31641ab800d01d203cc223842b03f60ebc0dc87e883f7111c0e28c0103fa07fc0fd821683fb111c1e0821703fa07ee113865883d7205c250896c805f20f44a989a10f2225ec0178c3d02f61f0c00e827d01d206fc0e582d3042e09aa0aac975081a248a0a5c25104b22cbc5d8402f92f61034494402d806e1c342d586a10cca0994017815503d600b446288cf118e00ac469402d805e176401b870d0b561a8433282af04ca0c0401781550d3607ac35286410c461a6411b83bb09a607ec1b88b750c3e35cc14c829f06e213ac38685ab0d4a190435185d50d42174c34d86230bfa05ec13880ef06760c6c1638129005a06bc0a58bf502560c341898b0711862ccc42741fb8e1a16ac350866503f60ed20f5c3010e1a16ac35185d50d42199434d86230f8623fc46888e111b203bc5c2817b06f60b1c0f581290b02142c0d7828500b6083a0aac7d905121f32017c2af04ca00dc38685ab0d4219941e38155005e0e6c44b8899114200ac451402f84ca00bc180818b02f62afa1e3c7c301420e6e5d38c21035e1de2017c26506020abc1e3802f0f6e1e845d38c21053631340d780e90a4a1fe2017c0370e1a16ac34c82af04ca0c041e3802f0d42062c55f848d07360612017c6cf0f82205c5d3802f18410f1e0c58493157d09960e68264870f2fd46cd84590a490d3643885ff12f909f64bd8953081a05ec069892884cb00dc0aa82650dde1284363849f13821c1447242658116062c3e787d70faa1f2c13289c106f60d34564415582aa00dc0c5870d0b561a842e986650d3619ac298808b15aa0b341c38a91171209f20aac18b006e124c0aa43bb90b217fc48042898fb61f3c01587d6824f05ec138833b024e0c8418f8289047a2f642b18d148737174c33285530056342c3d1438582f60cec1c288850d5e268a1c2c39b138232b41ab81af001a)) (q (ReplayFast.packedGroup 6 0xd9c06341778b462d9c2748349069e031c6ab4115801a00c42d182a9042a06fc0e5820f003e023c04c8d57030e04240fb81f50229050e1ea8d6c818f07d40fb8177077a022a02cc00d055200c402c80258b4e07b401284df1af1016600682a90062031c6008b5105a6069402c40c7801a168c15481f1042a06bc0df81cb0462050c10b859316ce0d4c1a380c6846310d4324823106a62952118cbc50c922ffc5b3834683e307c410a81af0462050e0a18b3d0da2127c3b24231801a08540e581bf0062083e154820f042e03c422441f1842a072c00685a3055207c40788b78842b2a04006420f8b46027c2c98d7903d2085a0f8cbc5051106962d18d2319d20ca40ed86ac82af055c316836e80af2d4460082a900ad04ae1ab810d882e2d7a05dc49f0fd900b6184812b16610036002800d005a159c2a780bb032e01164f48358805b001400681f10062062c08685a1086627342988ac1059a062c5608cc90cf232b44e081af06ae0114118802d034a08520f8c005001a080a0bdc43503e22f142cf84df0caa1922018c2ff000a05ec018820f00aa02ec5bf810d8e1a04342d6420f939a10cc5fc87410c7a0b2c078809f193d0786242808a82f70034002403185fe00c416681e10d8e309c312403185fe001401880bb02f6080e1ea8ade82f71c342d7810d8d4a190434c862b0d42174c6648d8b021a128424f80b1081a2392086c10d093a1e946928826821b02c420687d2806300144e6843307ce01242d881db193e1a6c26484e70cd6180c01884ec8177167c2b38bd104e6360c086400d855602ec006831b05a60c441178c0101e6083c30140bb8556003418d8313062208bc4dd818b017602b41018205022102ee06b80f304c9003605d817b001a2fac399417b978e05ec3e98689093e3414472839711b505ee5e3859917d634140bd87a681770aac05d8311045e0c4c6648133020609961078264817702ec66441f3840a07cc23040bb8b7602ea146c357071d04ae10d812b072105f60be85e2835710cc69783b0816b03440d58ccf04fa02d2144c09f0c910a0e0be880084fb02941198ac284ef12844cf427389be15245a0851e84d7302c34b854684c3180c1b08260823711245fc85891a59044608d8111136509a60998cd484cb300430186b0808b352c022426181e60efa022c045089908de64e83e88463171c6ce83ea843f2f045a78d1283d7139411881ea843309dc14b402d843200b410a417d82fa05ec4a54211800a3352107c361093107c601181f083fb26ec304831283f713940f541f187ae35b20f5c3d30a9907764ca84a1107504564f68ac1022a2a0a0eacb49037105ae298816a8237144408d811514b1074e0bb8d0c8373137c520841f004d065e26f8cba82eb05d40cb83ab074e27fa0cbc9f5075a2c720cac9e516020e8c57e4175963e2ca41d48a02822304444e4405580aa33d40ba415382a6191a0c2c9dd15c60e8c5704183830627841d089de83070e941d68ae68303278c57483a315d505e660082ab08e105de4f7839c82eb120423d897282e72cb45818573165105ae4f68b1107462c320aec97302fa20720aac3cb06fe1a4a0a5c6370b590526335867b18b2129c29b4143978a1b3209fcbd91a2a0cfc1fd835a825306bc12441278fa6127c4724125835e1a42085c52506e2070c0ea8002820312843e240ff97ba14dc5ec8269043d03ae18e8309027e2faa069c2b7044e034618b8ac3016901d621881af0bc90016002847d090601d40ac8cf506d62fbc058c639102501d60028483090a11f433380050c7633d201bc1d3070d00c61ab8bfa803b135c65d400d82f60612002c00d000a007446885b10d4a190448187d902f61abc19d885b050a00c401a8301120623442d886a50c8205ec357803710b500d606081c904a22cbc0a5852f042100c6002801d0b621a6c335800d11f600c43e1802500ea23fa018c5b10d36188c3358bbb17f20d5c0748c02803b0014018801d0b621a9432082950d121abc3994031801a00c401a803798960714219834105f20ddc1b284f70702327a01ac031038a00940068005003a16c4352864105260cec1428d8504b22cbc4e685310db100c6006800503160c042d8869b0d4a19ac3118641006a00dc060801d0d8e0a4c0c489cd18b20cec04582850062096401989ce806f003400285b10d3619ac31180350d4a190418080b1006e0a4c3b1833b050a052a058c0050602062c006801d0526273402fc531158100d60d781c90be21f54640888e800b00d405880050b3216ac352864109260344357821c800b017c0e28387006a02c4006805f0926309c0c5802500ee16642d586a50c820ce418d8005179626ec5978ab3139a14c2068c99b09422102058c0350b3216ac34d86230cd600343fe8c3d0f8600944a98bbb06ae31040e6894e81432d9c64f40778fd6128448e40759b2e310202fc599006a16ac34d8623001a0a343e14035806a073401a800d0c5e16642d5869b0c461d8c02f87bb0b162db201bccc90ec6017a01ac00d006e009401a89cd080e017e2d086a713762a3201bc00d006a00dc025c7bf094222ba01bc5990b561a6c311828c806b16642d5869b0cd6365c62c4031873e0ea455c8abd071a10a2017c4b90aa900b613981f0805329a4501811b15a90036016802f001900762a088ca801b) (ReplayFast.packedGroup 6 0x3445b8433088e0d5c5fc80e902b2265431e812d139a1e042d4837f023a00845b08177006211b40cb81ed1b0205bc208899d0d0613cc0d781b5110615dc0c48514823b00342198c3f17f1044e31a811f03a6044c08e41d3823e15c44d5417582ea0de40e941ef8b1207ba0fccad115ae15cc55b41f78b1a303410b41f5837a136427f8c0d06c507ce6b582431a720f8a0f5c1eb004e136c1ba808083e304b42f2849517cd06ae2d381aa837b0acc0de41ef8b1a164421141cd856a03540e641e985622f820a4c6750cda0524345869e83ab139425841d185620ca45f041bd837a17ea0e6c1ed1955072e250849d08ea20420d5ccab01aa355a0a9c2b102a5063e0fd836107a6093c1f4417b96ee179c602412b83ae067433f406d8966358a02dc9e90a9208bc013402d801a00b2022c1b5038900b6002805b00da00b402280ef08b5030e694843504f202ca022c5990b5a0b14218869b0d4206bc33585d300361ebc0e283d5008a26bc1ab8c410f5500b6016806d00b6166400285ad08b61a6c31880c3199203ac6c540c38b3216b434d863108b603a424383d5135e030c07584a1123634d40bd40c38942241c0488944805b01b402d8599000a14cc2d684310d361a64318862b005a33246c5831d05be2cc404882210ba100b62cc85ad0d3618c41ea89af018600b43f4828d1381030e3ee80910ff501b602d85990b5a0014036812b0f761a842e9869b0cd60f544d784dd008a0d5c62085cc808b0f545af8c531a96105c06185750aa2196c1e4854b09660112095c06d00b616642d686a50c821a842e980050f6e1eec3e283d5014626bc3ce818f166604ac4e0406d80b6001403685990b5a1a6c31881ab093e224c44d831d04be0c220d5c5990b5a1a6c31884a1112a00b444e406d80b6166400287b70f6a16b434d8631005a1eea02dc05b058a00140d581cb0d2206bc0e6801b093e215200dc22b05ce01ec03c81fb00da0bcc1778ac30546006c1e7854a839b0b1400280a30d11072e002879f0146049a0d5c12700b606ac00283d5135e128445e809111e106ae3e48127000a0f544d780910fad05e617381ab00f60bca093c127094205e20e2c1bf093a127c3d341bf90e612843d241ad910212843d74179893a1f4207dc2b702f101262d1856701f607b4296804883572f845be89c4834b137c1fb418f8f8222e442682011161063626f835482f72ffc488415b88fa056a0bcc4e7076505de011869481e7138c079412d886e34ba029c03b00a5032e06585a709ae14ac0f681ad19da0d0c1bb8d43025a023c10c851482d72f1421a8bef08321a320b2c2410885058e25b857682ab165c2ca875482a707a41d94137885a35ca099c13d03a104b61bb836502a9040e113832681e70acc0f740f197f20594219825b0d0a03d2065c36b0a5213f2062c0c504b1031e11582f0816b04b418940ad84520bc2050c50f097501ce6058c6b0a95015e2c685a102c61712024c4df031d011611680aa803715ac2b480aa801b003400d8c010556011417f85a703da32ac5bd8a8101aa09fc6ab40458196015c546805700360aac006859f180226ec09980490089015e006859f00ae032c00d82ab1802003408180f10e85015e006859f00360b4c0a98057008b006c05681cb037e3004006817909c2011202bc01b001a0aac05681c505a607cc5ae81bf04fa2ce4224404981e60c1a00dc01b01962f1402481c518223144156818d05b101260658b79019610d4006859f00ae08345e280f101e60d740244057819605ec0064049801a10ec2cf80730b2606fc244401b80920b24165801a80930034065818d086a2de45e2859c805f1cac250849d104d0036024800d1502072c17f82750556168c1948ce900ae037417b400d818e073402482ab180200340e28189015a07f405085a1139a10cc3538c9f01a603442748225178200bc20440a1872e08ac068400d818e16840e68049055627342198c9f001a028461d89bb0d4e02d409b80ad037e09f2006c00d072e3352063c00d039a031c5f780ca81cf1ec42508882818f0d9c69c80c680930124006816a809301240df80cb031a2f143018b78809300340e6804901ce032c3278d6b16fe031e0c5808b0a6201540bb80c7164d05de298805515a901260068049059e1772024c00d009205ae2558cd480930034024815d96fe3352024c387001a14c40c58055009104ee0478060822b05ac04540e798360b52065c00d19a9031e0ae828306f619e2050c43f0141016613b8844809305f456a4045815a039c1a240378b0e16cc2a340259362299c2e2400d801a09d40e280050bae00942b38037008a0b4201bc00d04ea001401285670ab2137c2cf85d7038a27a401b846103f2096403d84571a82009a01bc00d04ea001401285670ab2137c2cf85d7038a14b410581ff031e096403d813b03a9009600681c5004a0b441568c490bae0982018c02706da03542354025804a003413a80050bae0714628804905ae032c04f803103f217e41304031801a09d400285d70092032c0e282591b0a08a459780310db100960068275000a071401285d70a62082c12c8d8500f608a4018c367077d009601b800d839a00c400682a9004a01640638215037e06ac4e68740818f00c400682a90b46016408a8215037e072c0bb8d790b2610e410b821f15b6))) (q (q (ReplayFast.packedGroup 6 0x1ac0348105027a01541c58b5b15ea190c0508513007a00941fb4055827a048c02a410580ce01a454f82050bc103e6241876c81e3129424740e38e1e329c37e40e18e4e1bf206fc6e30c2a0194034812881b30194034824881a71b0c2508734818b00b4058403380660042060c6c1093e1c8205ec6d309421dda058c6db09421dfa056cb0515760cd457b40ab8a0a28d202fc06500d2017a04bc0630156019c034825d153e0a1c05e82e9097d01ce18486f080bf2fa468d86ae80af08ac34780e0806b0b1401a404384521f0a01ac041008616c435286410d42174c00680350f6e0034692810080870104006803509d611d423f808b139a1ee2020c00d058a004201ac2c50942075a009c0130ac900ce25086b68063076c008401f808602cc1c14019803200c4011801f1b3200342d080d28063015c00c801f1b3200c4011805f0b4200344e68165008233dc5e48097004e037c0198bfb04d603e42db854707b60dc408a403382ca00cc103803500e5025e00c85a1086602b45fd401f8046015c00c85a1001a27342198bbb012e02b40208cf7003e0aea020c4d9032601ca00fc01f0032273467b826b01be010407c40ad833e139c05640978062008c00c805700be16844e685671afe153c26f85590496009c0588d4102ca062c01985ee80e705940c58ac102fa00b4166403180ae006400680230866005c00a82bb193e09e41b9803080bf00340874057803208ac02e85a1139a008c2198397003607ec65a82ef00e616ec204822b18e62fcc18a82b9065a041a00cc023000a0062020c4b902c500660118165012e006403785a1001a273421983f90082015c07a8027026a2fec0cf81a905d5015e00683f9137605f40c581650b4210cc01080d701c629744dc8bfb193e0794274805f095a04c42e084af0eea1a0c28c805707b6307c0fc405f82d204e40b38056808300341fc806f031605f417982690866327c18383cb00bd00664e68433002e005400c8373008201ec1f58cb5019a08da04bca8d19a90106219807b04f2010404b403380660314030402380462fe2018c0f5008200ec12b854507d1008e006855f0866111c1b380c10046041415a85a918cd008e2d48023003e005401085bb0061030621f8105056a005401085a9001a1df40788197039a030428b851b022e0edc104817b00c2096404a82330116036411f817303590366240848501b1045e15a800d01e204142d4877d087e008c00f8015004200c420881ed05fa145c109816101b7148408b80da8073113c01c812e81b727240908a7681a7137c195843317f2065c31e81d31a820bcc15d40b181be290202ac1e308d1014e22781710bd90116022847f08ea072c5bf816e808b0154058812d001a165c23c80110b7e2ddc1b38c0501b603a42d68b830d360a7431180f7058e06bc64c85e500a6101c069804480ab2dfc02a41db975203da0ebc00d00210756151831083872e9407b419988a600120bdc03b02f50596006830082a706646094123802a0862086c4e702a500962c480248217366c08541039b3607c2065ccb30205030606080ca81cb31140b2402581ca0092064c32503d1004645b810d115e004445880c9099a1f0c2518ccc8193043445780c9024616c434d866b048e13b2091c48511490436091801180221bec08688af03860dc40fb8446821b043433186a1195222da086c247188103265bf87ba802322dc42481d51162004445780c90f8622d430d879b047a32b2064c011115e07544588595116a27040eb8357015e04343dd401180221eec1b880c880230754458859510921f0c44e85ad0d42174c00888b483ab22d4424862f113a094c0ea874d0d5d055e2b38cec824718bc458410f9b26076a07bc0f716fe362a07bc921024603dc0068895021e0e6c45e410f81ee18bc48d891f1242048c07b810f121a16542d586a10ba61c941b8815719fe24740fa868703d5043e49081230b2a16ac35286410d32197435086650d36188c006889501ee242c1bd802b123a13645fa8907035e072416082c710c2160c357810f08bd048e07b890b08f6056448640f79216246400688951242121401689070b621a6c35185d50c46168c3f284b5031603bc138812305860c6c07b8ad5157e0a642b6424186d614a45c6422598a610d45ff822517ed08c61928004816b0ac405a40c78392031a116c70518b1040608088b484532e6c62c42258076324a110c81d06f6203a0a5c5950296142210fc1af1409086600f802108ed085632b844c82f705ec019420f848a2da430b420d841a13142608c68841b2c2c26186508403080441f4143886a050a100c4a1133107f6357884a83af227445a828b109107562428667114d074e00b8d708307060c0e989d3074227520e9c3a3074a2b3a0c1cac713a20eb45644181830606020dcc26f08021584632413b827611220c2c4d917e9031e26c80c7010105be0b789570e7a07c20bbc00519ce186a0b7c4eb011504ee21c858d089e0dcc02d411f830a276c1d683a113b10466009813a822f045c08c89d6823b067400681d68147028c26c8607045630340fd82ef05e62fcc5618b391a7d0366219863d01b2003407a8bf881b32fe4219863d139a047447b800d116e20cc61e86270cc603640ac844716c200841ab899508a21e0462c899d037207545a28d40823b) (ReplayFast.packedGroup 6 0x2e495828b041a256a004c0070012003c005887b1316245c4a081b5053a0a2c07e820f140a23b44c68201031a0122007c0070012002c007801d858a24ec145893b041a25fa007c87510be003c0168091139a012443b400f90f213344e6804510d216c42cb862080170da40d7800b10f6245c4a0828b041e114c4c6400b835e003c005885e801f003c482828b041a03da007c1af00172e9431486a508a616c43b18044801321944958909000e0a2c1368804800f00343dd4001801602c4003869b001216b42ca86cf0002012405880070d3600242d685950d9e0004007818d0115003e05880070d36099a005c0b1000e1a6c00485ad0b2a1b3c0ab80008013001c34d80b11916002400080c50e1e031c37087090016034c02f817f0d75002e38a800b0161002605880090e02002e003869b19150026003869b0162322c003869b000202c40338069001a1bc40d381af0b621c24016847f0e1e1bd43814007801a00240d7800b000e006c00040078c62034c033800f000e01cc3794007801e001c31880b11756322c380400f8016001c31880b10b5a165c0078bab00321c7a007c0230ded0026004800f0016188c00080b100c6028c01680e2801f002c0e880008013001c05880090b59002e006800f000e18c430a80010162002c00e86dd175632a437185ad0d9e16642cb84df0dc2331c373401d81a601940348be90dfe06d43c5400b8c2a002a007c615000213645fa81af001a002e06c80070c4602c436e8c5505810026318862300ce01a42be830b05821bca003c007001a00ca003c6310c2a00040328069057a2eac00380090dc61a0407084d901be2fd2004c007057a18c40008009035e002c0c280e08017001c00080b10cd6018c01681bd00160d5c1b98361042e069462086ce801700043188bab071e0302004c63101620af431182c7058203a42c0857d02162cfc0704007800e0af4000806500d20024005837306e204ac08e83df14960814522400b8c4600240d78673058d0026000800700120dcc040800f07aa185403280690015003e1b9861500ca01a41f4803b17fe002e00586810dd2127c35a400b8ec2127c3654009825a018c31180d30012001c3188bab0cbe185433580010a66019c035806500d200742c08583053600941178217001e149400183570166002c02782bf09e228fc51686ed0ec2150c1878be9091e290c0dc8a3c8017018c0008025045e000c10b806700d6002c1ef8a5b057e2a62007c06300020024012822f004e0a6c033806b01ae035401b8b970b8e00f454b86ab001d00f6000854517ea35042d1803c806f018c000822f004e035c0338065066228cc2a1854502ca28e41938d41198e1b3c1768d6b015628ba012c29b0b020004031803700aa00fc12e80d7013e009c5fa802500790156000806300ce01ac0348aa50a9a035c04f403f8002018c1e783df010200f4012802701ae01f40498319012a025a01ec03f016100de14d85810162018c2928037007a0f7c0018025007f00b4387403d80d601a456c82bf14c500de032806914760afc027402581620004031802101f6139c079805b03b21b3c2a8814a803b001c31186150002018c16180e90a4a007410b810d01a602c40328069005a1bb45f4878a803b188c5b982c28017018c000822f004e0f7c00580d300d602fc18780dd007e059400e858705fa07fc57f861d162d007600080370b25002e069806700d62aac05f830f007e02b2004c59105320b0c0748d2904f20bca003c0d30d4a1904311800100c608ac0fd81790002034c11581af058e0b04074829917e62f84561831b066e0a1412a8657089a0f7c02b4001800202c405e8bdd0cfa1a7433485b118b2365c0224001800e1b3c000869b0cf602c403480090c3602f2004c06b00d21e64269853c800f000434d867b0cbe18c405880050b460034033806b00d200243c380e105620ca429d85510a7a001c2e2857f01e21d82004c0b1000a002467480b101a60014158828f19ca10ac031865f0c2a019c035806500d2002c2528491091e1d9c5f486e9044e07da005c0b1000a19ec64385510a7602f2004c0b1000a01ac0348009051e33b4603852b039e07041ca8af506a21782004c0090a561192004c0b1000a0ad4031806b00d200241728c070a56136c58c834b15e90026034852b15e5001e000869b0cf602c400285a300d601a421a8649051e132429e8786800302c400285ad0b62165402286cf000e000415880b100121d8c07c4009803a3252003cbdf02d63252000c0b1000a16b42ca86cf000207b405880050b6201142d685950b2e0b6c0358069001204f402a8b5b14fa001c57240098162001416d8009010a019c035806500d228c45528a9b07be2d6c1ee81e715422a8c55380890c19000605880050b46068c000800b014a0cbc099400b827a068c11c848b004226c417e40018346009405880050b5a165436785b1008a0b6c0058235077200045ad89f31935000611d800900020214033806b15322a740dd81e6801702c400285ad0b2a1b3c2d880450b2e0b6c03f808701060214033806b01520cbc2b78bd7007a2a740038a6f0016118c5564025816200142d685950d9e16c402285a3004a06740d18a5f172a0e546ac824f014a02a40998331007b2d6c6448c9a804b02c400285ad0b2a1b3c2d8804500c6)) (q (ReplayFast.packedGroup 6 0xdc34d80070cd631641ab80090c461cfc5d44013805a00dc34d8623000e004c5d480e90cd600d40044013802201da004c007005a00dc6c5800900221a6424e849f0026010401680231025004e2668cdc8023001c092801f0036001c15e802d0046000c2758011011e026404d809d16920464009818718ba14c40884011800e0af41fc802d0046000c03280370d42174c34d866b05b6004400a80cf087206940138203001202ec34882e1093e06dc0d987e10fba1afc3f4840f06f600fc29f4027805a004421c82b5005a00dc34d8623000e2ea4074844d06ae19ac27684c90b46164a008c007057a0fe4016801f037a00dc34d86230286009c1b985f71b15003e6a982f5079a08c2003c007005a00dc34d866b001a003c11687c2801f0034008806f00e21ae41c8800e806b168c01e4011805a00dc0068101025a007c0de86a10ba6004401a802700f609641428579082e334201ac01f031e071a008c00d005a00d415a80370d3619ac2d184390b260044264849d09da0a34004403583a2007e01a801e8083165c09b401f803e010407b849d0012080c00f80f7005a00dc24e8009086a1a6c335822910c5010601685a3006e1a6c335800d0082011c00484350096000c032847f007a03a45298042807b10d45e28bff1a5209e41ab837f007a13b2025c01f0405011e24e8041806a1e9c007801f005a00c601b869b0c46003465c8030803f13ac01a8041008e013c00f81c4808f12740048bc5003f003400f4041806a087401a81c5005a00dc34d866b045900f62648648807732e45d44039829e05344da4003801a00e4001815d005a00f201cc367088e30142f6858d18c500be2da8592800700341b38003002a17b2001c00d180a0d9c00180f50076066c65083e88007057401b869b0c460d9c6a5800d005e109c2128225008200240de80c9093a00341b3803100b603a40d78003007201ec023404182ba114c1b3800d044a0102017c04b06ce352c0cd83e316be00241e7815d006e1a6c311800d00ae06f403c80c9000603a4017405786ce2d7c229804102b9012e1b3819b08a6057403d8b5f0083002424e84070082071201ecb7f080d00be24e80308017040c016800b0d8d007623f8ce2801f127c004c02f199200343dd800f007a12843f1829d00121074414847f0b62294c636869b0d421a6407481af0ba62ccc29287a51042006401680911022208c2cb8049003a209201ec00f12720034008881f01ee05b447280ef006218a43528037130d003e01e800f042100f6006803d001e012c475898f00ae0402025c00d0096226c4a088c900af01d4005404b824e0024003829b0096002c4c5898702fe10743288285051621ec02e89c5043e0802025c00900ea261c025841d018e18fc43d85d31665012e4c3817f018e1abc43d403d801e1fd43e8881f104e20a4002800b0b32064434580c70f4a33c4004400f99aa003c67481d1004600bc01e800f03a200bc19485a3016a260c0bb81ed130100f619482b1196212840bb80571045003e1818009006e1a9432086a10ba60b6c664802f038a2ccc68586af19de33c41fa842104de0544191875d0079002e006800b05b600b43fc800f1266056c44f400f85b600b4005800f001a227a005c2db005a166400685ad0d4a1904005801900c6003e6bb845a8017012c281800b0a62003c397845a801f012c281800b0a620b6c016800d11520d9c16d816501da0ff2005c2db005a012c006800f0f7e019c1cc800d02022dfc24f800a80cf00b4454850300ca07cc033400f8b320b6c01680050b5a1a6c31885330862116c0d780e900d225e440a875101d6243c00d80c310da127c00740698096116c0748d290a063014032839300cf0dec23c8b2680970b6c01680050b3216b434d86310096116c07480670f0a20d40758923018617ca033c2db000a116c0748599005a16b434d86311afe128c10d8b310282159c5a4813a80970b6c006802d0095007e21a80c307f2007c11240658206022a031c101097a07f444f405f892e039202dc1c30021015e0f68d5d1b0100de2d685b100ae16542cb8037090625b201bc0370b62015c21785b100ae01141208cf4806f00dc2d6859700ae16c4022800d0b2a012445540378b62015c0228049058a16c402b80450b5a16542cb857d0af6055443781bd006e0b0c313866309da0d5c5f78967093e205a01bc0e9089e00dc224405782b216c44e681e080ab05441fa80b9064600f6319803c809f1bac01a876e807f00fc0ef4001800202da01fc0010b9100f600085ea806f0dcc10b4033811a029c08440258c9e2ffa004c009104e12844c2400980120e24005c00919aa101c016800b004a00646c581d1008a00cc2d8869b0cd631646584033800e1a440db8019005a009402285b10d3619ec6c58ce5043604fc6584025800e098c07b85ad03a2339434d86911306086c33d81b7027e30ba005c02d000e002c13185ad0d361a6400c8091130201244c1801d899a35ea005c0070116002c3978a52801711d42508019102100260048cd3130d00260048007037e002c01285a319660ac41948ce9003a0da414080dd18cd009616280050a66066449d88e7001f00042cc828b058a1d7c18184310ba2116c2d683f3015e06c413783210d361a941fa86150c821abc05c85eb0c26088c5f481451041) (q (ReplayFast.packedGroup 5 0x6c20e818908522c8a002c003002a0074032800b0942002400f82030009007e01585530291005e011843500da007c00b8021056e089c17a81d5005e0684066400f804a005400680130016003c0da8027182500963178001004a003c00584a3000a003400984cd036a13bc013c6710c5232e416340258016128c002800d00260094008862f000213345f7835709da19c4314803a804b008c2cf8435003e0adc66b402380060f446c383610ee601e42378d52803f2fbc1b9805f0b760c12000c00103b90076000805880370004110401580020802009c0010f8d00460008534801f0004073400b80023352004c00112e5001e0008832800b00044ce88430003040c0058007000a0c0c000800f0ff21b243d480091071003e00380110daa001c00784a1132500460008007094221f2007c00b000601940028303000e00743b48008800b040c00384070006019400782030009003e000800709421fe43d4801d107100060018001039201940038485059a062c55f820515a90006005801103da169c6ca800f06e60d841bf81890006008c032800d0026121400a801b088a03d45ac8bc901ae360417d801f04b20f84000401f8416036a000c1ed1b02140c128821304f6145c192811f030206540c183ed0072000200dc00b0006008c6ca800f06e60d841bf801103da005400981890712112408d8439041609641f0801b1b020bec089401b80ca001c019810902be0b340c1401583de06ac2244013801e0dcc0c4800300c10046007837303120e24001806100060dcc03284850a6200340c5802916b2036a007c3890312003c005800300460194223844f0b1216446b3853102e9003e005800f00460122007c00d17de014a002c0310009002616d80370d421a942e986411a162ccc3578cef04de0152003c02d0012007c6598011000e00dc34d866b0d2206bc007801304b2094403d8227042e111c12c807b04a20d5c1b084ed18821324065883d0942265a009c00f000e00b400f8009002200dc35286410d36188c335828500260d5c1b0837309da3104264858105860054065883d028e0cec4a94015856232cc18b831115860c6c32b833707ee254a009c013049a3392009c3e919420faa007c02d006e1a6c33d801f000e1a440d7866b18b20d5c00482b119660044007801307d201ec6728227077d004e1e183dd195e2f62007c01f07c60fac1e1807b00f22f64007821b01a20c5c5618214801300440018065000e00b401b86990cba1a6c33d86230cd6007c11d800905c21a440db801318b20d5c00a802317fe00945ba804501d20f0c161857d054203fc026805108be1c6a00ac013005a) (ReplayFast.packedGroup 1 0x5843500062f9c0004003804a005400e800d0026002c21a806d000601942758531001e00640f980170022054c0d78005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18681 : (runProg 6 (evenMask 217) (s18681,get4 s18681 0) p18681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h64 h78 h84 h102 h106 h108 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s18681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4989 u78 78) u96 96) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1007 84),(R Z6878 u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1997 7),Z3491⟩,⟨⟨(R u7 Z304 7),(R (R Z5295 u112 112) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z7253 u28 28) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u12 Z2260 12),Z3809⟩,⟨⟨(R u12 Z503 12),(R Z5500 u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z7723 u108 108),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R (R Z2612 u118 118) u122 122),Z4315⟩,⟨⟨(R u12 Z775 12),(R Z5818 u112 112),(R u12 Z775 12),(R u12 Z775 12)⟩,Z1788,(R u57 Z2946 57),(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5030 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z6896,Z1046,Z1046⟩,Z2049,Z3563⟩,⟨⟨(R u71 Z328 71),(R Z5347 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z7335,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 (R u46 Z2364 46) 62),Z3862⟩,⟨⟨(R u12 Z564 12),(R (R Z5570 u112 112) u124 124),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1559,(R Z7823 u108 108),Z1559,Z1559⟩,Z2662,Z4391⟩,⟨⟨(R u65 Z847 65),Z5853,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1823,(R u127 (R u121 Z3056 121) 127),(R (R Z4924 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5051 u78 78) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z6955 u108 108),Z1082,Z1082⟩,(R u121 Z2126 121),Z3619⟩,⟨⟨(R u71 Z363 71),Z5427,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7451 u28 28) u52 52),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u46 Z2465 46),(R Z4067 u78 78)⟩,⟨⟨(R u46 Z656 46),(R (R Z5630 u96 96) u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,(R u1 Z1672 1),Z2758,(R Z4488 u112 112)⟩,⟨⟨(R u84 Z894 84),Z6756,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1870 u108 108),(R u127 Z3256 127),(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5228 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R Z7080 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2226,Z3742⟩,⟨⟨(R u65 Z428 65),Z5477,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z7548 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2547 121),Z4195⟩,⟨⟨(R u71 Z739 71),(R (R Z5690 u112 112) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u106 (R u102 Z1743 102) 106),(R Z2849 u63 63),Z4627⟩,⟨⟨(R Z940 u20 20),Z6813,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u102 Z1963 102),Z3375,(R Z4970 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4996 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1013 84),Z6884,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2013 71),Z3503⟩,⟨⟨(R u7 Z312 7),Z5303,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1196,(R Z7274 u108 108),Z1196,Z1196⟩,(R u46 Z2302 46),Z3827⟩,⟨⟨(R Z541 u76 76),Z5524,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7749 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2635 u52 52),(R Z4343 u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5823,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,Z1799,(R u121 Z2956 121),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5034 u78 78) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,Z6900,Z1056,Z1056⟩,(R (R Z2081 u112 112) u120 120),Z3570⟩,⟨⟨(R u71 Z332 71),Z5384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z7341 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2426 u63 63),Z3868⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5577,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u127 Z1592 127),(R (R Z7844 u52 52) u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2695,Z4402⟩,⟨⟨(R u65 Z854 65),Z6731,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1831,(R u121 Z3060 121),(R Z4931 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5201 u112 112),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6978 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z3645⟩,⟨⟨(R u71 Z368 71),(R Z5435 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1316,(R Z7470 u108 108),Z1316,Z1316⟩,Z2507,(R Z4097 u78 78)⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5635 u96 96) u112 112) u120 120),(R u46 Z670 46),(R u46 Z670 46)⟩,(R u65 Z1695 65),(R (R Z2767 u118 118) u125 125),(R Z4502 u120 120)⟩,⟨⟨(R u84 Z903 84),(R Z6762 u52 52),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1895 u38 38),Z3319,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5277,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z7168 u52 52) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2237 u108 108),Z3763⟩,⟨⟨Z440,Z5484,Z440,Z440⟩,⟨Z1373,(R Z7614 u108 108),Z1373,Z1373⟩,Z2556,Z4223⟩,⟨⟨(R u71 Z746 71),Z5792,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1750 102),(R u127 Z2865 127),(R Z4649 u112 112)⟩,⟨⟨(R u84 Z945 84),(R Z6843 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3386,(R Z4974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5021 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),Z6888,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u71 Z2021 71),Z3521⟩,⟨⟨(R u71 Z319 71),(R Z5324 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R (R Z7288 u52 52) u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2334,Z3832⟩,⟨⟨(R u12 Z548 12),(R Z5559 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7761 u28 28) u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2643,Z4350⟩,⟨⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R Z5838 u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112)⟩,Z1814,(R u121 Z2963 121),Z4696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5039 u78 78) u112 112) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,Z6920,Z1070,Z1070⟩,(R Z2105 u42 42),Z3591⟩,⟨⟨(R u7 Z339 7),(R Z5398 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z7419 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2440,(R Z3963 u120 120)⟩,⟨⟨Z638,(R (R Z5618 u96 96) u112 112),Z638,Z638⟩,(R u127 Z1598 127),(R (R Z2713 u120 120) u124 124),(R Z4438 u96 96)⟩,⟨⟨Z869,(R Z6744 u108 108),Z869,Z869⟩,Z1848,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4935 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5209 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7038,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2189,Z3663⟩,⟨⟨(R u1 Z398 1),(R Z5439 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7481 u52 52),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u57 Z2516 57),(R Z4104 u78 78)⟩,⟨⟨(R u7 Z713 7),(R (R Z5640 u96 96) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1703 65),Z2825,Z4600⟩,⟨⟨Z907,Z6786,Z907,Z907⟩,(R u102 Z1902 102),Z3333,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5281,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z7184 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2241,Z3783⟩,⟨⟨(R u106 Z476 106),(R Z5489 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1387,(R Z7639 u108 108),Z1387,Z1387⟩,(R (R Z2584 u52 52) u58 58),Z4255⟩,⟨⟨Z754,(R (R Z5799 u112 112) u120 120),Z754,Z754⟩,(R u106 (R u102 Z1755 102) 106),(R Z2874 u120 120),(R Z4654 u112 112)⟩,⟨⟨Z969,(R Z6859 u108 108),Z969,Z969⟩,(R u7 Z1984 7),Z3437,(R (R Z4979 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5025 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1022 84),Z6892,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2035,Z3534⟩,⟨⟨(R u71 Z324 71),(R Z5343 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z7314,Z1235,Z1235⟩,(R (R Z2345 u110 110) u125 125),Z3858⟩,⟨⟨(R u12 Z555 12),(R Z5566 u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1499 u125 125),(R Z7801 u52 52),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2651,(R Z4362 u124 124)⟩,⟨⟨(R u1 Z819 1),(R (R Z5845 u112 112) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1818,(R u57 Z3022 57),(R Z4711 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5044 u78 78) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,Z6931,Z1075,Z1075⟩,(R u121 (R u106 Z2119 106) 121),Z3614⟩,⟨⟨(R u7 Z343 7),(R Z5409 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z7446 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 Z2446 127),(R Z4060 u78 78)⟩,⟨⟨(R Z649 u78 78),(R (R Z5625 u96 96) u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2741 u54 54) u61 61),(R (R Z4460 u96 96) u120 120)⟩,⟨⟨(R Z885 u20 20),Z6750,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1863,(R u128 (R u127 Z3246 127) 128),(R Z4943 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5217,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7051 u52 52),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2207,Z3691⟩,⟨⟨(R u65 Z421 65),Z5450,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7506,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u121 Z2538 121),(R (R Z4114 u78 78) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5678 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1715,Z2832,(R Z4610 u120 120)⟩,⟨⟨Z917,Z6799,Z917,Z917⟩,Z1923,Z3351,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5288,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),(R Z7211 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2250,Z3789⟩,⟨⟨(R u12 Z496 12),Z5494,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1391,(R (R Z7693 u28 28) u108 108),Z1391,Z1391⟩,(R (R Z2607 u118 118) u122 122),(R Z4286 u112 112)⟩,⟨⟨(R u12 Z769 12),(R Z5804 u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,Z1768,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4662 u112 112) u120 120)⟩,⟨⟨(R u84 Z1001 84),(R Z6865 u108 108),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1992 7),Z3446,(R (R Z4985 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4993 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),(R (R Z6879 u52 52) u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2007 71),Z3498⟩,⟨⟨(R u7 Z308 7),(R (R Z5296 u112 112) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z7255 u28 28) u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u12 Z2261 12),Z3823⟩,⟨⟨Z519,(R Z5503 u120 120),Z519,Z519⟩,⟨Z1447,(R (R Z7728 u52 52) u108 108),Z1447,Z1447⟩,Z2613,Z4323⟩,⟨⟨(R u12 Z776 12),(R Z5819 u112 112),(R u12 Z776 12),(R u12 Z776 12)⟩,Z1791,(R u57 Z2947 57),Z4674⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5031 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R Z6897 u108 108),Z1049,Z1049⟩,(R Z2052 u38 38),Z3564⟩,⟨⟨(R u71 Z329 71),(R (R Z5349 u96 96) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z7336,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3863⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5572,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1579 u63 63),(R Z7825 u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2663,(R Z4394 u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z5857 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1825,(R u127 (R u121 Z3057 121) 127),(R Z4928 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5052 u78 78) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z6958,Z1088,Z1088⟩,(R u121 Z2128 121),Z3620⟩,⟨⟨(R u71 Z364 71),(R Z5428 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7459 u52 52),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u46 Z2467 46),(R (R Z4071 u78 78) u96 96)⟩,⟨⟨(R u46 Z659 46),(R (R Z5632 u96 96) u112 112),(R u46 Z659 46),(R u46 Z659 46)⟩,(R u65 Z1689 65),Z2761,Z4490⟩,⟨⟨Z897,Z6757,Z897,Z897⟩,Z1871,(R u127 Z3257 127),(R Z4948 u78 78)⟩⟩,⟨⟨⟨Z194,Z5231,Z194,Z194⟩,⟨(R u7 Z1139 7),Z7112,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2233,Z3754⟩,⟨⟨(R u65 Z430 65),(R Z5478 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z7557 u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2548 121),Z4199⟩,⟨⟨(R u71 Z740 71),(R (R Z5691 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u102 Z1744 102),(R Z2850 u63 63),Z4628⟩,⟨⟨(R Z941 u20 20),(R Z6814 u108 108),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3382,(R Z4971 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4998 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1014 84),Z6885,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u71 Z2016 71),Z3505⟩,⟨⟨(R u7 Z316 7),(R Z5314 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R Z7279 u108 108),Z1197,Z1197⟩,(R u46 Z2304 46),Z3828⟩,⟨⟨(R Z543 u76 76),(R Z5525 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7750 u28 28) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2637 u52 52),(R Z4344 u112 112)⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R Z5826 u124 124),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112)⟩,Z1805,(R u121 Z2957 121),(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5036 u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R Z6913 u108 108),Z1058,Z1058⟩,Z2083,Z3572⟩,⟨⟨(R u71 Z333 71),Z5385,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),(R Z7356 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2427 u63 63),Z3875⟩,⟨⟨Z599,(R Z5590 u96 96),Z599,Z599⟩,⟨(R u127 Z1594 127),(R (R Z7849 u52 52) u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u84 Z2696 84),(R Z4410 u120 120)⟩,⟨⟨(R u65 Z856 65),Z6733,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1833,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5202,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z6980 u52 52),Z1103,Z1103⟩,(R (R (R u106 Z2186 106) u108 108) u122 122),Z3647⟩,⟨⟨(R u71 Z369 71),(R (R Z5436 u96 96) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1317,(R Z7475 u108 108),Z1317,Z1317⟩,(R u57 Z2509 57),(R Z4099 u78 78)⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u65 Z1698 65),(R (R Z2769 u118 118) u125 125),(R Z4506 u124 124)⟩,⟨⟨(R u84 Z904 84),Z6767,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1897,Z3321,(R (R Z4953 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5278 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z7176,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2238 u108 108),Z3776⟩,⟨⟨(R u12 Z441 12),(R Z5485 u120 120),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1375,(R Z7623 u108 108),Z1375,Z1375⟩,Z2560,(R Z4228 u112 112)⟩,⟨⟨(R u71 Z748 71),(R Z5796 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u106 Z1752 106),(R u127 Z2866 127),(R Z4650 u112 112)⟩,⟨⟨(R u84 Z947 84),(R (R Z6844 u28 28) u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),Z3388,(R Z4975 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5022 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),Z6889,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u71 Z2022 71),Z3524⟩,⟨⟨(R u71 Z320 71),Z5332,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R Z7290 u52 52),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2339,Z3833⟩,⟨⟨(R u12 Z550 12),Z5560,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2645,(R Z4358 u120 120)⟩,⟨⟨Z811,(R (R Z5840 u112 112) u120 120),Z811,Z811⟩,Z1815,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5040 u78 78) u112 112) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z6922 u28 28),Z1072,Z1072⟩,(R u121 (R u106 Z2112 106) 121),Z3611⟩,⟨⟨(R u7 Z340 7),(R Z5399 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z7421 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 Z2441 127),(R Z3967 u124 124)⟩,⟨⟨Z644,(R Z5619 u96 96),Z644,Z644⟩,(R Z1600 u96 96),Z2719,(R (R Z4442 u96 96) u112 112)⟩,⟨⟨Z873,(R Z6746 u52 52),Z873,Z873⟩,Z1850,(R u128 (R u127 Z3242 127) 128),(R Z4937 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5213,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R Z7043 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2194,Z3665⟩,⟨⟨(R u1 Z405 1),(R (R Z5440 u96 96) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7483 u108 108),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u57 Z2518 57),(R Z4107 u78 78)⟩,⟨⟨(R u7 Z716 7),(R Z5643 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1704 65),Z2826,Z4602⟩,⟨⟨Z908,Z6788,Z908,Z908⟩,(R u102 Z1903 102),Z3335,(R (R Z4959 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5285 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z7192 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2247,Z3784⟩,⟨⟨(R u106 Z486 106),(R Z5490 u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1388,(R (R Z7650 u28 28) u52 52),Z1388,Z1388⟩,(R (R Z2585 u54 54) u58 58),Z4259⟩,⟨⟨(R u12 Z759 12),(R (R Z5800 u112 112) u124 124),(R u12 Z759 12),(R u12 Z759 12)⟩,(R u106 (R u102 Z1756 102) 106),Z2888,(R Z4655 u112 112)⟩,⟨⟨(R u84 Z998 84),Z6860,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1986 7),Z3441,(R (R Z4982 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5026 u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z6893,Z1023,Z1023⟩,Z2036,Z3545⟩,⟨⟨(R u71 Z325 71),(R Z5344 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z7320,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2346 u110 110) u125 125),Z3859⟩,⟨⟨(R u12 Z557 12),(R Z5567 u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,(R Z7808 u108 108),Z1553,Z1553⟩,Z2656,Z4385⟩,⟨⟨(R u1 Z823 1),(R (R Z5847 u112 112) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1819,(R u57 Z3032 57),(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5045 u78 78) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z6947,Z1076,Z1076⟩,(R u121 Z2121 121),Z3615⟩,⟨⟨(R u7 Z344 7),(R (R Z5415 u120 120) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R Z7447 u28 28),Z1282,Z1282⟩,(R Z2449 u112 112),(R Z4063 u78 78)⟩,⟨⟨(R Z650 u78 78),(R Z5626 u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2743 u54 54) u61 61),Z4478⟩,⟨⟨(R Z887 u20 20),Z6751,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1866 u108 108),(R u128 (R u127 Z3247 127) 128),(R Z4944 u78 78)⟩⟩,⟨⟨⟨Z141,Z5218,Z141,Z141⟩,⟨Z1129,Z7062,Z1129,Z1129⟩,Z2209,Z3706⟩,⟨⟨(R u65 Z422 65),(R Z5474 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z7508 u108 108),Z1341,Z1341⟩,(R u121 Z2541 121),(R (R Z4115 u78 78) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5680 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1734 u38 38) u42 42),Z2837,(R Z4614 u124 124)⟩,⟨⟨Z932,Z6801,Z932,Z932⟩,(R u102 Z1951 102),Z3352,(R (R Z4963 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5290 u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1169 71),(R Z7223 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u12 Z2251 12),Z3803⟩,⟨⟨(R u12 Z497 12),Z5495,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1392,Z7713,Z1392,Z1392⟩,(R (R Z2608 u118 118) u122 122),(R Z4288 u112 112)⟩,⟨⟨(R u12 Z770 12),Z5807,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1773,(R u57 Z2939 57),(R (R Z4664 u112 112) u120 120)⟩,⟨⟨(R u84 Z1003 84),(R Z6867 u52 52),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1993 7),Z3449,(R (R Z4986 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4994 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1011 84),(R Z6880 u108 108),(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u71 Z2010 71),Z3500⟩,⟨⟨(R u7 Z309 7),Z5299,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z7261 u108 108),Z1182,Z1182⟩,(R u12 Z2262 12),Z3824⟩,⟨⟨Z535,(R Z5513 u96 96),Z535,Z535⟩,⟨Z1461,(R Z7735 u28 28),Z1461,Z1461⟩,Z2632,Z4334⟩,⟨⟨(R u12 Z777 12),(R (R Z5820 u112 112) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,Z1794,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4676⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5032 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,Z6898,Z1051,Z1051⟩,(R u102 Z2057 102),Z3566⟩,⟨⟨(R u71 Z330 71),(R Z5356 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z7337,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2401,Z3864⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5573,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1590,(R Z7827 u108 108),Z1590,Z1590⟩,Z2664,(R Z4396 u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5863 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1827,(R u121 Z3058 121),(R Z4929 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5054 u78 78) u120 120) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6972 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u106 Z2171 106),Z3635⟩,⟨⟨(R u71 Z366 71),(R Z5431 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7464 u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u46 Z2469 46),(R Z4086 u78 78)⟩,⟨⟨Z663,(R (R Z5633 u96 96) u112 112),Z663,Z663⟩,(R u65 Z1692 65),Z2764,Z4494⟩,⟨⟨(R u84 Z901 84),Z6759,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1893 u38 38),(R u127 (R Z3263 u125 125) 127),(R (R Z4949 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5250,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7154 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2235,Z3756⟩,⟨⟨(R u65 Z431 65),(R Z5481 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z7572,Z1369,Z1369⟩,(R u121 Z2550 121),Z4206⟩,⟨⟨(R u71 Z742 71),(R Z5789 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u106 Z1746 106),(R Z2851 u63 63),Z4632⟩,⟨⟨(R Z942 u20 20),(R Z6835 u108 108),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R u102 Z1972 102) u110 110),Z3384,(R (R Z4972 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4999 u78 78) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1016 84),Z6886,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u71 Z2018 71),Z3506⟩,⟨⟨(R u7 Z317 7),(R Z5320 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,(R Z7283 u108 108),Z1202,Z1202⟩,Z2310,Z3829⟩,⟨⟨(R Z544 u76 76),(R Z5552 u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1484,(R (R Z7752 u28 28) u52 52),Z1484,Z1484⟩,Z2640,Z4346⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5833 u124 124),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z1808,(R u121 Z2961 121),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5037 u78 78) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z6918,Z1064,Z1064⟩,(R u57 Z2095 57),Z3579⟩,⟨⟨Z334,(R Z5390 u112 112),Z334,Z334⟩,⟨(R u121 Z1270 121),Z7377,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2438,Z3881⟩,⟨⟨Z621,(R (R Z5591 u96 96) u112 112),Z621,Z621⟩,⟨(R u127 Z1595 127),(R (R Z7851 u52 52) u108 108),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u84 Z2702 84),(R Z4412 u120 120)⟩,⟨⟨Z859,(R Z6738 u28 28),Z859,Z859⟩,Z1836,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4933 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5203,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z6988 u108 108),Z1105,Z1105⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3649⟩,⟨⟨(R u71 Z370 71),(R Z5437 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,(R Z7477 u52 52),Z1322,Z1322⟩,(R u57 Z2512 57),(R Z4100 u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z5638 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1700 65),(R (R Z2770 u118 118) u125 125),(R Z4594 u112 112)⟩,⟨⟨(R u84 Z905 84),Z6773,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u102 Z1899 102),Z3326,(R Z4954 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5279,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z7181,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2239 u108 108),Z3778⟩,⟨⟨(R u12 Z443 12),(R Z5486 u124 124),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1376,(R Z7627 u108 108),Z1376,Z1376⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4231⟩,⟨⟨(R u71 Z749 71),(R Z5797 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u106 Z1753 106),(R u127 Z2868 127),(R Z4651 u112 112)⟩,⟨⟨(R u84 Z952 84),(R (R Z6846 u28 28) u52 52),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1977,Z3390,(R (R Z4976 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5023 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1020 84),Z6890,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u71 Z2023 71),Z3528⟩,⟨⟨(R u71 Z321 71),(R Z5333 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z7295,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2342 u110 110) u125 125),Z3835⟩,⟨⟨(R u12 Z551 12),Z5562,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7765 u28 28) u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2646,(R Z4359 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z5841 u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1816,(R u57 Z3020 57),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5042 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,Z6925,Z1073,Z1073⟩,(R u121 (R u106 Z2115 106) 121),Z3612⟩,⟨⟨(R u7 Z341 7),(R (R Z5400 u112 112) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z7440 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u127 Z2443 127),(R Z4055 u78 78)⟩,⟨⟨(R Z646 u78 78),(R Z5620 u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1614,Z2735,(R (R Z4443 u96 96) u112 112)⟩,⟨⟨Z882,Z6748,Z882,Z882⟩,Z1854,(R u128 (R u127 Z3244 127) 128),(R Z4938 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5214,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7046,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2196,Z3670⟩,⟨⟨(R u65 Z415 65),Z5445,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u122 122),(R (R Z7484 u52 52) u108 108),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u57 Z2524 57),(R (R Z4110 u78 78) u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z5673 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1706,Z2828,Z4604⟩,⟨⟨Z909,(R Z6789 u108 108),Z909,Z909⟩,(R u102 Z1905 102),Z3337,(R Z4960 u78 78)⟩⟩,⟨⟨⟨Z247,Z5286,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z7198 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2248,Z3786⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5491 u112 112) u120 120),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1389,(R Z7676 u52 52),Z1389,Z1389⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4278⟩,⟨⟨(R u12 Z764 12),Z5802,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u102 Z1757 102),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4658 u112 112)⟩,⟨⟨(R u84 Z999 84),(R Z6861 u52 52),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1987 7),Z3443,(R (R Z4983 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5027 u78 78) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z6894,Z1032,Z1032⟩,Z2047,Z3546⟩,⟨⟨(R u71 Z326 71),(R (R Z5345 u96 96) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z7326,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2351 46) 62),Z3860⟩,⟨⟨(R u12 Z559 12),(R Z5568 u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1554,(R Z7810 u52 52),Z1554,Z1554⟩,Z2660,Z4386⟩,⟨⟨(R u65 Z843 65),(R (R Z5848 u112 112) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1820,(R u57 Z3034 57),(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z6950,Z1077,Z1077⟩,(R u121 Z2123 121),Z3616⟩,⟨⟨(R u71 Z361 71),(R Z5424 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z7448 u28 28),Z1288,Z1288⟩,Z2459,(R Z4064 u78 78)⟩,⟨⟨Z651,(R Z5627 u96 96),Z651,Z651⟩,(R u1 Z1663 1),(R (R Z2744 u54 54) u61 61),Z4480⟩,⟨⟨(R u84 Z891 84),Z6753,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1868 u108 108),(R u127 Z3254 127),(R (R Z4945 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5219 u120 120),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1132 7),(R Z7072 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2212,Z3716⟩,⟨⟨(R u65 Z424 65),Z5475,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z7518 u108 108),Z1358,Z1358⟩,(R u121 Z2542 121),Z4191⟩,⟨⟨(R u71 Z733 71),(R Z5687 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u102 Z1739 102),Z2838,(R Z4621 u112 112)⟩,⟨⟨Z935,(R Z6802 u108 108),Z935,Z935⟩,(R u102 Z1954 102),Z3353,(R (R Z4966 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5292 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),Z7232,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u12 Z2252 12),Z3805⟩,⟨⟨(R u12 Z499 12),(R Z5496 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1393,(R Z7714 u108 108),Z1393,Z1393⟩,(R Z2610 u122 122),Z4291⟩,⟨⟨(R u12 Z771 12),(R Z5811 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1782,(R u57 Z2941 57),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u84 Z1004 84),(R Z6874 u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1995 7),Z3452,(R (R Z4987 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4995 u78 78) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1012 84),(R Z6881 u52 52),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u71 Z2012 71),Z3501⟩,⟨⟨(R u7 Z310 7),(R Z5300 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1191,Z7273,Z1191,Z1191⟩,Z2295,Z3825⟩,⟨⟨(R Z540 u76 76),(R (R Z5514 u96 96) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7741 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2634 u52 52),(R Z4342 u112 112)⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z5821 u112 112) u124 124),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,Z1797,(R u121 Z2955 121),Z4679⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5033 u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,(R Z6899 u52 52),Z1054,Z1054⟩,(R u102 Z2069 102),Z3568⟩,⟨⟨(R u71 Z331 71),(R Z5383 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),Z7338,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2402,Z3866⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5574 u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1591,(R (R Z7828 u52 52) u108 108),Z1591,Z1591⟩,Z2665,Z4399⟩,⟨⟨(R u65 Z853 65),Z6713,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1829,(R u121 Z3059 121),(R (R Z4930 u78 78) u112 112)⟩⟩,⟨⟨⟨Z87,Z5193,Z87,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),Z6976,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3642⟩,⟨⟨(R u71 Z367 71),(R Z5434 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7469,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2479 u64 64),(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R u46 Z665 46),(R (R Z5634 u96 96) u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,(R u65 Z1694 65),(R (R Z2766 u118 118) u125 125),Z4498⟩,⟨⟨(R u84 Z902 84),(R Z6760 u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1894 u38 38),Z3318,(R (R Z4950 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5251 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z7163 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2236 u108 108),Z3762⟩,⟨⟨Z436,Z5482,Z436,Z436⟩,⟨Z1372,Z7613,Z1372,Z1372⟩,(R u121 Z2551 121),Z4219⟩,⟨⟨(R u71 Z745 71),Z5791,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u106 (R u102 Z1749 102) 106),(R u127 Z2862 127),(R Z4639 u120 120)⟩,⟨⟨Z943,(R Z6841 u28 28),Z943,Z943⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),Z3385,(R Z4973 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5000 u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),Z6887,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2019 71),Z3519⟩,⟨⟨(R u71 Z318 71),Z5321,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R Z7287 u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2321 u61 61),Z3830⟩,⟨⟨(R u12 Z547 12),Z5553,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1487,(R (R Z7759 u28 28) u108 108),Z1487,Z1487⟩,Z2642,Z4347⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5835 u120 120) u124 124),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,Z1813,(R u121 Z2962 121),Z4694⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5038 u78 78) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,Z6919,Z1067,Z1067⟩,(R u57 Z2097 57),Z3589⟩,⟨⟨(R u7 Z337 7),(R Z5397 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z7407 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u127 Z2439 127),Z3939⟩,⟨⟨Z625,(R Z5617 u96 96),Z625,Z625⟩,(R u127 Z1597 127),(R u84 Z2708 84),(R Z4422 u96 96)⟩,⟨⟨Z864,Z6741,Z864,Z864⟩,Z1847,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4934 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5208,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z6997 u28 28) u108 108),Z1108,Z1108⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3651⟩,⟨⟨Z387,(R Z5438 u96 96),Z387,Z387⟩,⟨Z1328,(R Z7479 u108 108),Z1328,Z1328⟩,(R u57 Z2515 57),(R Z4103 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z5639 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1701 65),(R Z2771 u125 125),Z4598⟩,⟨⟨(R u84 Z906 84),(R Z6783 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u102 Z1900 102),Z3327,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5280,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z7182,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2240 u108 108),Z3780⟩,⟨⟨(R u12 Z452 12),(R Z5488 u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1384,(R (R Z7628 u52 52) u108 108),Z1384,Z1384⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4234⟩,⟨⟨(R u71 Z751 71),(R Z5798 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1754,(R u127 Z2869 127),(R Z4652 u112 112)⟩,⟨⟨Z958,(R Z6852 u108 108),Z958,Z958⟩,(R u7 Z1981 7),Z3427,(R (R Z4977 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5024 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1021 84),(R Z6891 u28 28),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2030,Z3530⟩,⟨⟨(R u71 Z322 71),(R Z5340 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7301,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R Z2344 u110 110) u125 125),Z3854⟩,⟨⟨(R u12 Z553 12),(R Z5564 u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7785 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2647,(R Z4360 u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z5843 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1817,(R u57 Z3021 57),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5043 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,Z6926,Z1074,Z1074⟩,(R u121 (R u106 Z2117 106) 121),Z3613⟩,⟨⟨(R u7 Z342 7),(R (R Z5401 u112 112) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z7442 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 Z2444 127),(R Z4059 u78 78)⟩,⟨⟨(R Z647 u78 78),(R Z5621 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2740 u54 54) u61 61),(R Z4449 u96 96)⟩,⟨⟨Z884,Z6749,Z884,Z884⟩,Z1857,(R u128 (R u127 Z3245 127) 128),(R (R Z4939 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5215 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7049 u108 108),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2204,Z3689⟩,⟨⟨(R u65 Z418 65),(R Z5447 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7488 u52 52),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2535 121),(R (R Z4112 u78 78) u120 120)⟩,⟨⟨(R u7 Z720 7),Z5674,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,Z2831,Z4606⟩,⟨⟨Z915,(R Z6791 u52 52),Z915,Z915⟩,Z1914,Z3339,(R Z4961 u78 78)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5287,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1165 71),(R Z7200 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u12 Z2249 12),Z3787⟩,⟨⟨Z493,(R (R Z5492 u112 112) u124 124),Z493,Z493⟩,⟨Z1390,(R Z7691 u28 28),Z1390,Z1390⟩,Z2589,Z4279⟩,⟨⟨(R u12 Z765 12),Z5803,(R u12 Z765 12),(R u12 Z765 12)⟩,(R u106 Z1758 106),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4659 u112 112)⟩,⟨⟨(R u84 Z1000 84),Z6864,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1990 7),Z3445,(R (R (R Z4984 u78 78) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5029 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z6895,Z1044,Z1044⟩,Z2048,Z3547⟩,⟨⟨(R u71 Z327 71),(R Z5346 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R Z7333 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u62 (R u46 Z2358 46) 62),Z3861⟩,⟨⟨(R u12 Z561 12),(R (R Z5569 u112 112) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1558,(R (R Z7813 u52 52) u108 108),Z1558,Z1558⟩,Z2661,Z4387⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1822,(R u127 (R u121 Z3055 121) 127),(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5049 u78 78) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z6953,Z1079,Z1079⟩,(R u121 Z2125 121),Z3617⟩,⟨⟨(R u71 Z362 71),Z5425,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1296,(R (R Z7449 u28 28) u108 108),Z1296,Z1296⟩,Z2463,(R Z4065 u78 78)⟩,⟨⟨Z653,(R Z5628 u96 96),Z653,Z653⟩,(R u1 Z1666 1),Z2757,(R Z4486 u112 112)⟩,⟨⟨(R u84 Z892 84),(R Z6754 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1869 u108 108),(R u127 Z3255 127),(R Z4946 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5227,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R Z7078 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2213,Z3735⟩,⟨⟨(R u65 Z427 65),Z5476,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z7547,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2544 121),Z4193⟩,⟨⟨(R u71 Z736 71),(R Z5689 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1741,Z2848,Z4625⟩,⟨⟨(R Z938 u20 20),Z6811,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u102 Z1957 102),Z3359,(R Z4967 u78 78)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5294 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z7244 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2259,Z3806⟩,⟨⟨(R u12 Z500 12),Z5499,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u84 Z1422 84),(R Z7721 u52 52),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2611 u118 118) u122 122),(R Z4303 u120 120)⟩,⟨⟨Z774,(R Z5817 u112 112),Z774,Z774⟩,Z1787,(R u57 Z2945 57),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u84 Z1005 84),(R Z6876 u52 52),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u7 Z1996 7),Z3489,(R (R (R Z4988 u78 78) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18681 ok18681)
