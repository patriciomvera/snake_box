import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s17212 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 114359544709146) (lf 286739) (lf 286739)) (node (lf 132503030849709) (lf 7231979457584931782704) (lf 132503030849709) (lf 132503030849709)) (lf 136905372803301) (lf 8486258962213521129496)) (node (node (lf 99516339658901) (lf 7674638242969750470664) (lf 99516339658901) (lf 99516339658901)) (lf 15436726471) (lf 16577781975) (lf 819754099502661672)) (node (node (lf 86322065875085) (lf 7969885229540465754124) (lf 86322065875085) (lf 86322065875085)) (lf 123709085556881) (lf 3359067) (lf 1053942380443287606)) (node (node (lf 2751782921) (lf 7969849208440028119066) (lf 2751782921) (lf 2751782921)) (lf 6510338139) (lf 918828887084204043) (lf 1117010367546572854))) (node (node (node (lf 9740061028098951421958) (lf 118761215164496) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12148048020) (lf 7305793463174249873470) (lf 12148048020) (lf 12148048020)) (lf 130857656139978) (lf 136351522684952)) (node (node (lf 117658348617879) (lf 7969930263337716285448) (lf 117658348617879) (lf 117658348617879)) (lf 5436383241) (lf 3252619) (lf 1026920781873332264)) (node (node (lf 14966579355) (lf 7010438369321756573716) (lf 14966579355) (lf 14966579355)) (lf 117112082825364) (lf 3457387) (lf 15302557876)) (node (node (lf 792726454291169416) (lf 8781442900588476366880) (lf 792726454291169416) (lf 792726454291169416)) (lf 1585320401457250336) (lf 981884780365135883) (lf 1117024662674341964))) (node (node (node (lf 13758603405) (lf 7969624018563054534664) (lf 13758603405) (lf 13758603405)) (node (lf 172627285327898) (lf 8560181070686570725444) (lf 172627285327898) (lf 172627285327898)) (lf 1080995317913796814) (lf 1008922874964869144)) (node (node (lf 88520954929301) (lf 7010456379322219577356) (lf 88520954929301) (lf 88520954929301)) (lf 128657491853515) (lf 3195163) (lf 1117015864165269544)) (node (node (lf 1008894837821505680) (lf 7969741119849947774998) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9076798002144061472918) (lf 3359103) (lf 1080983769416859738)) (node (node (lf 26941055131661) (lf 8781623044573571514400) (lf 26941055131661) (lf 26941055131661)) (lf 125909249589412) (lf 1080976068271767563) (lf 1026940576169934934))) (node (node (node (lf 3288473609) (lf 7305631303900850290696) (lf 3288473609) (lf 3288473609)) (node (lf 105015844126878) (lf 8560262142076933308496) (lf 105015844126878) (lf 105015844126878)) (lf 132507192074417) (lf 810740302372732956)) (node (node (lf 120407194837147) (lf 7010528436916257636364) (lf 120407194837147) (lf 120407194837147)) (lf 14027448519) (lf 3359035) (lf 963886880033259564)) (node (node (lf 15369412773) (lf 6125039693076896153626) (lf 15369412773) (lf 15369412773)) (lf 1117012018962530456) (lf 837755296490422283) (lf 136355549446256)) (node (node (lf 11879702699) (lf 8781505954281794551846) (lf 11879702699) (lf 11879702699)) (lf 9076870068535266394278) (lf 131956697071627) (lf 1117024664016519264)))) (node (node (node (node (lf 1613961) (lf 118757993938976) (lf 1613961) (lf 1613961)) (node (lf 1080961229026328744) (lf 8191210149419573297200) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1080992019110461608) (lf 954857689203441688)) (node (node (lf 117110136316053) (lf 7305766411889671651336) (lf 117110136316053) (lf 117110136316053)) (lf 5436399685) (lf 16712016089) (lf 981883686088294440)) (node (node (lf 86321998758028) (lf 7674755338759085572108) (lf 86321998758028) (lf 86321998758028)) (lf 1080978823360118928) (lf 3318163) (lf 125356809289786)) (node (node (lf 2751766537) (lf 8560226083593100328986) (lf 2751766537) (lf 2751766537)) (lf 122610245099679) (lf 1035922479140667403) (lf 1080989267109216310))) (node (node (node (lf 221195) (lf 122060286967896) (lf 221195) (lf 221195)) (node (lf 3691307031) (lf 7969885257028256448574) (lf 3691307031) (lf 3691307031)) (lf 1957999) (lf 7896026202248525037592)) (node (node (lf 18143619768341) (lf 8560262102494514708488) (lf 18143619768341) (lf 18143619768341)) (lf 7047159889) (lf 3211529) (lf 1116994973444030504)) (node (node (lf 1318945) (lf 6125039689778361270292) (lf 1318945) (lf 1318945)) (lf 52232775720983) (lf 3375473) (lf 16644735156)) (node (node (lf 1044931881915941000) (lf 7674701306558673305632) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 123710025113761) (lf 918836583665713163) (lf 1080981572541087830))) (node (node (node (lf 385041) (lf 7010429355525432049672) (lf 385041) (lf 385041)) (node (lf 104466155454618) (lf 7969930297422576746566) (lf 104466155454618) (lf 104466155454618)) (lf 1076488969238724782) (lf 8043744270026546003992)) (node (node (lf 119307280507017) (lf 8781343810401557757964) (lf 119307280507017) (lf 119307280507017)) (lf 1495239061920104460) (lf 3490077) (lf 1117021361723490344)) (node (node (lf 2885984291) (lf 7969849206241004863510) (lf 2885984291) (lf 2885984291)) (lf 5973401625) (lf 3473791) (lf 1053965470187470944)) (node (node (lf 1351106279510458380) (lf 7969786163542802956324) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 61029942616103) (lf 1035945568885194763) (lf 8855446079352376918102))) (node (node (node (lf 11879456909) (lf 6493992579054663139336) (lf 11879456909) (lf 11879456909)) (lf 516129) (lf 132506789224625) (lf 1116985077033926684)) (node (node (lf 119857371906203) (lf 7969759128750899150860) (lf 119857371906203) (lf 119857371906203)) (lf 14966972619) (lf 3522875) (lf 136353670332460)) (node (node (lf 88858040197222780681601030) (lf 6494019610548032061466) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 190221820584010) (lf 1053928081825431563) (lf 1026922981836144694)) (node (node (lf 11745452199) (lf 7969930279830390702118) (lf 11745452199) (lf 11745452199)) (lf 9076870067985174806694) (lf 1080992560946429963) (lf 1117021365884239974)))) (node (node (node (node (lf 1351829) (lf 104464745218086) (lf 1351829) (lf 1351829)) (node (lf 12282405043) (lf 7674737344151785357360) (lf 12282405043) (lf 12282405043)) (lf 199018987479082) (lf 116560313384984)) (node (node (lf 14295670933) (lf 8560145008904202862600) (lf 14295670933) (lf 14295670933)) (lf 5973352519) (lf 25636487230) (lf 1053941280126353448)) (node (node (lf 6375596059) (lf 8781559983183671934988) (lf 6375596059) (lf 6375596059)) (lf 14430150867) (lf 3490145) (lf 1008918478797406284)) (node (node (lf 7046766601) (lf 7969741125347505913888) (lf 7046766601) (lf 7046766601)) (lf 1008928926440472734) (lf 102266661453835) (lf 7896125300132025040954))) (node (node (node (lf 42334217805837) (lf 130857453863016) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 7969930293024530235454) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7584211023) (lf 8486322012608304431128)) (node (node (lf 5972893719) (lf 6124985642184786214924) (lf 5972893719) (lf 5972893719)) (lf 12101532535098593296452) (lf 3244301) (lf 1035944473802883112)) (node (node (lf 6509830169) (lf 7969849205141493235732) (lf 6509830169) (lf 6509830169)) (lf 1540282755513507862) (lf 3482023) (lf 1035945574119817302)) (node (node (lf 129205167038635) (lf 7305793446681575456800) (lf 129205167038635) (lf 129205167038635)) (lf 15504023779) (lf 1035930175722176523) (lf 136354475966560))) (node (node (node (lf 1695889) (lf 7305586267904576503816) (lf 1695889) (lf 1695889)) (node (lf 4228341815) (lf 8191327255104513048646) (lf 4228341815) (lf 4228341815)) (lf 62129856716849) (lf 8265123213309972791320)) (node (node (lf 972865490711134356) (lf 7453205258689818394636) (lf 972865490711134356) (lf 972865490711134356)) (lf 114362968260804) (lf 3195173) (lf 963869287847215148)) (node (node (lf 11611218085) (lf 7674737329858134196246) (lf 11611218085) (lf 11611218085)) (lf 119311441764505) (lf 819738698689216523) (lf 128658162745450)) (node (node (lf 792728653582860428) (lf 8560262117887677497380) (lf 792728653582860428) (lf 792728653582860428)) (lf 1612349146718330918) (lf 1035947767908483083) (lf 1026943874973302874))) (node (node (node (lf 14026940553) (lf 7305658325498614562824) (lf 14026940553) (lf 14026940553)) (lf 1613893) (lf 2023603) (lf 1116992773615435804)) (node (node (lf 15944730714125) (lf 7969786150348663422988) (lf 15944730714125) (lf 15944730714125)) (lf 16040845519) (lf 3547567) (lf 1117024660526858284)) (node (node (lf 100067236446375) (lf 7969759136447480545306) (lf 100067236446375) (lf 100067236446375)) (lf 122610245001371) (lf 819747494782369803) (lf 963886880704348214)) (node (node (lf 16040452263) (lf 8781623047872106397734) (lf 16040452263) (lf 16040452263)) (lf 7047274537) (lf 1026906487148216344) (lf 87970325725196)))) (node (node (node (node (lf 73735) (lf 118760007204926) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 8781587024572645507120) (lf 99517816152213) (lf 99517816152213)) (lf 131407411962059) (lf 125356406407192)) (node (node (lf 84023517438318590189256710) (lf 8560172030501967134728) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 5973270537) (lf 1974497) (lf 7527091329569755938856)) (node (node (lf 12819112095) (lf 8191327223218675843084) (lf 12819112095) (lf 12819112095)) (lf 119311307415701) (lf 3424615) (lf 136353133527116)) (node (node (lf 128104984289447) (lf 7674638256163890004000) (lf 128104984289447) (lf 128104984289447)) (lf 53332689952801) (lf 131953475846155) (lf 8486466156383682871372))) (node (node (node (lf 95118293082253) (lf 6051162634893771505672) (lf 95118293082253) (lf 95118293082253)) (node (lf 335897) (lf 8781623061066245931070) (lf 335897) (lf 335897)) (lf 132507192090831) (lf 8265060162915189489688)) (node (node (lf 48929945329673) (lf 6051225687487578062860) (lf 48929945329673) (lf 48929945329673)) (lf 129207314784459) (lf 3260687) (lf 8486466136592473571368)) (node (node (lf 88521223381137) (lf 7010483406417541988374) (lf 88521223381137) (lf 88521223381137)) (lf 9076798002144061571270) (lf 3449251) (lf 1008926175378800730)) (node (node (lf 128655344107691) (lf 7969930276531855818784) (lf 128655344107691) (lf 128655344107691)) (lf 128108474179749) (lf 1008918473160097803) (lf 16644866260))) (node (node (node (lf 113261375897744) (lf 5903651732698609958920) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015911309487) (lf 8781650087062056714310) (lf 105015911309487) (lf 105015911309487)) (lf 1657386792661942320) (lf 8855446045267516456984)) (node (node (lf 1269787) (lf 7305658327697637818380) (lf 1269787) (lf 1269787)) (lf 114362968211596) (lf 3391789) (lf 6863008545114027376684)) (node (node (lf 15369314469) (lf 7969930271034297679894) (lf 15369314469) (lf 15369314469)) (lf 123709622493337) (lf 1080947480969019403) (lf 1080990366486626406)) (node (node (lf 96768634421388) (lf 7305766428382346068006) (lf 96768634421388) (lf 96768634421388)) (lf 131407277777063) (lf 1035951066443415563) (lf 1080989269525135450))) (node (node (node (lf 1543675923) (lf 8560036922513145774088) (lf 1543675923) (lf 1543675923)) (lf 15369674949) (lf 135255098540210) (lf 954857690277183528)) (node (node (lf 1279039888305635340) (lf 7969849200743446724620) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 62128917192781) (lf 3457357) (lf 981884786405228598)) (node (node (lf 126456052433063) (lf 7674638252865355120666) (lf 126456052433063) (lf 126456052433063)) (lf 122060489179290) (lf 136350716461067) (lf 1035944474742407222)) (node (node (lf 62125695672361) (lf 7453340383171314171946) (lf 62125695672361) (lf 62125695672361)) (lf 128108608659625) (lf 954855490180153368) (lf 122055186694156))))) (node (node (node (node (node (lf 1155209) (lf 130852219371546) (lf 1155209) (lf 1155209)) (node (lf 97318390276241) (lf 7305766433879904206896) (lf 97318390276241) (lf 97318390276241)) (lf 132506789388457) (lf 8633832914803465977880)) (node (node (lf 117108525703317) (lf 7969786148149640167432) (lf 117108525703317) (lf 117108525703317)) (lf 15436792007) (lf 16577781943) (lf 918833291304992808)) (node (node (lf 88521223348365) (lf 8191246158425383026700) (lf 88521223348365) (lf 88521223348365)) (lf 132505178579089) (lf 3391835) (lf 1080963978207559734)) (node (node (lf 7046766631) (lf 8781559990880253329434) (lf 7046766631) (lf 7046766631)) (lf 6510338135) (lf 963864884028997643) (lf 1026943872557383734))) (node (node (node (lf 11342651529) (lf 122059750096976) (lf 11342651529) (lf 11342651529)) (node (lf 1499191) (lf 7674728344649111994430) (lf 1499191) (lf 1499191)) (lf 130857656139946) (lf 6863008534118911098904)) (node (node (lf 117659959230615) (lf 8191291192222633558024) (lf 117659959230615) (lf 117659959230615)) (lf 7047159877) (lf 3482023) (lf 8855256902879259574312)) (node (node (lf 12819095703) (lf 6051225691885624573972) (lf 12819095703) (lf 12819095703)) (lf 118761551593620) (lf 3506539) (lf 126458065748070)) (node (node (lf 1044931881915957412) (lf 7231979448788838760480) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12986944728738332016672) (lf 1008906378532012043) (lf 1008923978503028822))) (node (node (node (lf 13758734477) (lf 8190984947447971807240) (lf 13758734477) (lf 13758734477)) (node (lf 105015911211163) (lf 7969930296323065118788) (lf 105015911211163) (lf 105015911211163)) (lf 1080995317913796782) (lf 125358553890840)) (node (node (lf 84122774184073) (lf 7453178237092054122508) (lf 84122774184073) (lf 84122774184073)) (lf 128657491869899) (lf 3375389) (lf 1035953269895905320)) (node (node (lf 1008894837821472912) (lf 7010555464011580047382) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 9076798001593970114710) (lf 3383707) (lf 136354073051226)) (node (node (lf 24741897609229) (lf 8781695102167609573408) (lf 24741897609229) (lf 24741897609229)) (lf 127558718357668) (lf 15302557707) (lf 8855419057754612645974))) (node (node (node (lf 5435957257) (lf 7674566185375712411656) (lf 5435957257) (lf 5435957257)) (node (lf 105015575691422) (lf 8781623070961850581072) (lf 105015575691422) (lf 105015575691422)) (lf 132507191877809) (lf 6715371533333206204444)) (node (node (lf 120409073885339) (lf 7231889365801174908940) (lf 120409073885339) (lf 120409073885339)) (lf 14966989007) (lf 3391803) (lf 125358554054700)) (node (node (lf 1026919682631073957) (lf 6272613645666841002010) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1117015867454570648) (lf 918820090991050763) (lf 954865387798216758)) (node (node (lf 11879702695) (lf 7674737338654227218470) (lf 11879702695) (lf 11879702695)) (lf 8781695141208057757862) (lf 1053968763756265483) (lf 1080990369707851878)))) (node (node (node (node (lf 1220749) (lf 122056528871456) (lf 1220749) (lf 1220749)) (node (lf 1080961229026328720) (lf 7305793455477668479024) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1117024664621465768) (lf 1026915283241369624)) (node (node (lf 12147990677) (lf 7674701293364533772296) (lf 12147990677) (lf 12147990677)) (lf 5973270597) (lf 136905708339416) (lf 1008905283852566568)) (node (node (lf 87971467526284) (lf 7969903243938975268876) (lf 87971467526284) (lf 87971467526284)) (lf 8855446076609906966672) (lf 3375457) (lf 1053944579466543162)) (node (node (lf 7046766629) (lf 8781587012478017601562) (lf 7046766629) (lf 7046766629)) (lf 1008928926708973774) (lf 1053936877918584843) (lf 136354744156214))) (node (node (node (lf 352267) (lf 130856380121176) (lf 352267) (lf 352267)) (node (lf 855784546461073558) (lf 8191246185913173721150) (lf 855784546461073558) (lf 855784546461073558)) (lf 62129856929895) (lf 8043600154838469885976)) (node (node (lf 1677910037) (lf 8781623031379431981064) (lf 1677910037) (lf 1677910037)) (lf 5973352457) (lf 3227913) (lf 981901278274338856)) (node (node (lf 2214830105) (lf 7674566191972782178324) (lf 2214830105) (lf 2214830105)) (lf 48934106488855) (lf 3408241) (lf 981902378591273046)) (node (node (lf 1400875) (lf 7969849211738563002400) (lf 1400875) (lf 1400875)) (lf 15101272273) (lf 963872580610506763) (lf 136353804877910))) (node (node (node (lf 81605370723245044590002182) (lf 5903633718300100444168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104466155389082) (lf 8191291226307494019142) (lf 104466155389082) (lf 104466155389082)) (lf 1974385) (lf 8265105198911463276568)) (node (node (lf 88520954912905) (lf 6051252709085342334988) (lf 88520954912905) (lf 88520954912905)) (lf 114912724082885) (lf 3522845) (lf 1117024660258422824)) (node (node (lf 1351717) (lf 8191210135125922136086) (lf 1351717) (lf 1351717)) (lf 6510288921) (lf 3506559) (lf 1080987067951743072)) (node (node (lf 1351104630041640972) (lf 7969849213937586257956) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 57731273252903) (lf 1053959967663112203) (lf 1117015867252277334))) (node (node (node (lf 14026940557) (lf 7969732104954111623176) (lf 14026940557) (lf 14026940557)) (lf 4228259873) (lf 16174948529) (lf 116560313417756)) (node (node (lf 119859250970779) (lf 8191120057635816423436) (lf 119859250970779) (lf 119859250970779)) (lf 16040714443) (lf 3375425) (lf 8855401020266358947884)) (node (node (lf 100617059377319) (lf 7010528444612839030810) (lf 100617059377319) (lf 100617059377319)) (lf 190221820583962) (lf 1080949679992307723) (lf 8486340043499488362550)) (node (node (lf 12819226795) (lf 8560226090190170095654) (lf 12819226795) (lf 12819226795)) (lf 1908841) (lf 6198808653873847435288) (lf 1117024664419172454)))) (node (node (node (node (lf 1613973) (lf 114361021104176) (lf 1613973) (lf 1613973)) (node (lf 12550840499) (lf 7969885249331675054128) (lf 12550840499) (lf 12550840499)) (lf 1630363545428901930) (lf 963869286505037848)) (node (node (lf 1237015) (lf 7305793433487435923464) (lf 1237015) (lf 1237015)) (lf 7047094343) (lf 25636356158) (lf 1080962877890625576)) (node (node (lf 6375858207) (lf 7969930265536739541004) (lf 6375858207) (lf 6375858207)) (lf 14698586323) (lf 3514795) (lf 125358017249356)) (node (node (lf 97318121824421) (lf 7010528447911373914144) (lf 97318121824421) (lf 97318121824421)) (lf 1843297) (lf 112162266251275) (lf 1026943872825819194))) (node (node (node (lf 9887652997286160605194) (lf 5460866824533992112136) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1107989974220062870) (lf 8191291221909447508030) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7584210991) (lf 8633895965198249279512)) (node (node (lf 18143619751945) (lf 6272568601973985820684) (lf 18143619751945) (lf 18143619751945)) (lf 1663051) (lf 3162383) (lf 1080980470076669992)) (node (node (lf 87046200935750735069642768) (lf 7969885233938512265236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 122610110881991) (lf 3506545) (lf 1053959972629332054)) (node (node (lf 129205167055019) (lf 7674728328156437577760) (lf 129205167055019) (lf 129205167055019)) (lf 15772459235) (lf 1053944574500093963) (lf 126459139752038))) (node (node (node (lf 1433759) (lf 7674521149379438624776) (lf 1433759) (lf 1433759)) (node (lf 516155) (lf 8560262136579375169606) (lf 516155) (lf 516155)) (lf 62129454063665) (lf 1026940572009185304)) (node (node (lf 972861642219094152) (lf 8781370831999322030092) (lf 972861642219094152) (lf 972861642219094152)) (lf 936861435992506508) (lf 3162407) (lf 1008905284121002028)) (node (node (lf 125905692598437) (lf 7969885235038023893014) (lf 125905692598437) (lf 125905692598437)) (lf 123709622509721) (lf 1008889885857349643) (lf 131956697628784)) (node (node (lf 96768634470564) (lf 8781623046772594769956) (lf 96768634470564) (lf 96768634470564)) (lf 13208364209916567142438) (lf 1053962166686400523) (lf 8855446081551400173658))) (node (node (node (lf 11879587985) (lf 7674593206973476683784) (lf 11879587985) (lf 11879587985)) (lf 125908377247941) (lf 1859795) (lf 1026943870812553244)) (node (node (lf 18143888187405) (lf 8560081960708442816524) (lf 18143888187405) (lf 18143888187405)) (lf 1712209) (lf 3424585) (lf 918834391621926966)) (node (node (lf 126455515512999) (lf 8191120065332397817882) (lf 126455515512999) (lf 126455515512999)) (lf 120410684874907) (lf 837761893560287243) (lf 981901279213862966)) (node (node (lf 16040583343) (lf 8560289140584953397286) (lf 16040583343) (lf 16040583343)) (lf 7584161833) (lf 6346436649659320827928) (lf 96766418878476)))) (node (node (node (node (lf 188423) (lf 122059079008326) (lf 188423) (lf 188423)) (node (lf 12148162724) (lf 8191327243009885143088) (lf 12148162724) (lf 12148162724)) (lf 131407411962027) (lf 1035926880543096856)) (node (node (lf 100615985504407) (lf 7674737322161552801800) (lf 100615985504407) (lf 100615985504407)) (lf 7047012361) (lf 16644964576) (lf 954863187835404328)) (node (node (lf 14966595743) (lf 8781623033578455236620) (lf 14966595743) (lf 14966595743)) (lf 118761551708356) (lf 3457383) (lf 117661972725846)) (node (node (lf 128104447402121) (lf 7969786161343779700768) (lf 128104447402121) (lf 128104447402121)) (lf 53332287299617) (lf 16644472843) (lf 1026943874033778764))) (node (node (node (lf 112710479126669) (lf 6272523563778688778248) (lf 112710479126669) (lf 112710479126669)) (node (lf 171527438139416) (lf 8781695118660283990078) (lf 171527438139416) (lf 171527438139416)) (lf 132507192090799) (lf 1026932875427676184)) (node (node (lf 2214797321) (lf 6125012663782550487052) (lf 2214797321) (lf 2214797321)) (lf 129207314800843) (lf 3162391) (lf 8855401018067335692328)) (node (node (lf 123705863938201) (lf 7969714098252183502870) (lf 123705863938201) (lf 123705863938201)) (lf 8191327264458147414166) (lf 3187075) (lf 125358956773466)) (node (node (lf 128655344124075) (lf 8560226086891635212320) (lf 128655344124075) (lf 128655344124075)) (lf 127558718603460) (lf 125358016397323) (lf 1053968770869837926))) (node (node (node (lf 1140957193) (lf 7969687068957837836296) (lf 1140957193) (lf 1140957193)) (node (lf 105015911309471) (lf 8781695123058330501190) (lf 105015911309471) (lf 105015911309471)) (lf 13577312605488242360368) (lf 1117015863091527704)) (node (node (lf 50031738724379) (lf 7453232280287582666764) (lf 50031738724379) (lf 50031738724379)) (lf 1695823) (lf 3457325) (lf 954863188103839788)) (node (node (lf 12148121765) (lf 8560262110191096102934) (lf 12148121765) (lf 12148121765)) (lf 136903762026649) (lf 756690501989793803) (lf 136354878357606)) (node (node (lf 3288719399) (lf 7969849215037097885734) (lf 3288719399) (lf 3288719399)) (lf 128108608413863) (lf 1053965465221333003) (lf 1035953273654001760))) (node (node (node (lf 1812127763) (lf 6494019600652427411464) (lf 1812127763) (lf 1812127763)) (lf 125358554316997) (lf 16712130791) (lf 7895981175048344272936)) (node (node (lf 1279039888305586188) (lf 8191210129628363997196) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 7584096337) (lf 3490125) (lf 1008906384169500726)) (node (node (lf 1384489) (lf 7969786158045244817434) (lf 1384489) (lf 1384489)) (lf 120410617757850) (lf 98967589584907) (lf 1080980471016194102)) (node (node (lf 7583703085) (lf 7674701312056231444522) (lf 7583703085) (lf 7583703085)) (lf 136905372803303) (lf 7895963151853741735960) (lf 130851279847436))))) (node (node (node (node (node (lf 1220745) (lf 108862389141536) (lf 1220745) (lf 1220745)) (node (lf 132503030833321) (lf 7453340386469849055280) (lf 132503030833321) (lf 132503030833321)) (lf 136904835899561) (lf 8855193843688383250456)) (node (node (lf 12147957909) (lf 8560081958509419560968) (lf 12147957909) (lf 12147957909)) (lf 126458200178887) (lf 16577650871) (lf 116560313516072)) (node (node (lf 87971467575444) (lf 8560181039900245147660) (lf 87971467575444) (lf 87971467575444)) (lf 1080987069898670284) (lf 3473755) (lf 136351657132086)) (node (node (lf 3288670245) (lf 7969930273233320935450) (lf 3288670245) (lf 3288670245)) (lf 6376087639) (lf 981879282806915083) (lf 8486511180285328752694))) (node (node (node (lf 92369178460297) (lf 127557308317776) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228309031) (lf 7969876249829001691198) (lf 4228309031) (lf 4228309031)) (lf 130857655943338) (lf 7527091320773662916632)) (node (node (lf 117659959279767) (lf 8560226073697495678984) (lf 117659959279767) (lf 117659959279767)) (lf 5973254153) (lf 3383707) (lf 1116992774420742184)) (node (node (lf 14966579351) (lf 6125012668180596998164) (lf 14966579351) (lf 14966579351)) (lf 1761367) (lf 3539307) (lf 128657089003626)) (node (node (lf 1044928033423917192) (lf 7305766425083811184672) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1585320401054597152) (lf 1053942375476805643) (lf 125358688600150))) (node (node (node (lf 112711552966797) (lf 5682263782215928414216) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816351084699) (lf 8560226106682844512324) (lf 102816351084699) (lf 102816351084699)) (lf 1080995317913600174) (lf 1080980469002928152)) (node (node (lf 119307280507029) (lf 7674539165976971395084) (lf 119307280507029) (lf 119307280507029)) (lf 1495239061920104516) (lf 3391773) (lf 136354744041512)) (node (node (lf 1008894837687255184) (lf 7969786155846221561878) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1777753) (lf 3408255) (lf 125359359426656)) (node (node (lf 26941055082509) (lf 8191102056431446442020) (lf 26941055082509) (lf 26941055082509)) (lf 1892455) (lf 126458065109003) (lf 1117012568717344854))) (node (node (node (lf 5436219409) (lf 7969714090555602108424) (lf 5436219409) (lf 5436219409)) (node (lf 860289795624386718) (lf 8781695128555888640080) (lf 860289795624386718) (lf 860289795624386718)) (lf 16175145169) (lf 954855490448588828)) (node (node (lf 120409073901723) (lf 7305676342096147333132) (lf 120409073901723) (lf 120409073901723)) (lf 16040730831) (lf 3473723) (lf 1035944474071318572)) (node (node (lf 1368103) (lf 7674566195271317061658) (lf 1368103) (lf 1368103)) (lf 1117015867454554264) (lf 981870486713761803) (lf 7896044233139708969014)) (node (node (lf 12819243183) (lf 7969885243834116915238) (lf 12819243183) (lf 12819243183)) (lf 9076843046387410583718) (lf 1080990361923141643) (lf 136354878750822)))) (node (node (node (node (lf 1351821) (lf 127554087092256) (lf 1351821) (lf 1351821)) (node (lf 1080961229026295952) (lf 7674728336952530599984) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1117024664621449384) (lf 819754098428919832)) (node (node (lf 14295474325) (lf 7969849198544423469064) (lf 14295474325) (lf 14295474325)) (lf 7047012421) (lf 7449862207) (lf 125356406538280)) (node (node (lf 2080595991) (lf 8191264172823892541452) (lf 2080595991) (lf 2080595991)) (lf 1080987069898670224) (lf 3408225) (lf 136351925567546)) (node (node (lf 3288670217) (lf 8781650062872800903194) (lf 3288670217) (lf 3288670217)) (lf 1008928926708973726) (lf 1080958476085461003) (lf 8855473083357955145782))) (node (node (node (lf 614411) (lf 127558247841886) (lf 614411) (lf 614411)) (node (lf 1107989974220161190) (lf 8560181067388035842110) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7584211051) (lf 8264961083723387158552)) (node (node (lf 2214797335) (lf 8781695088973470040072) (lf 2214797335) (lf 2214797335)) (lf 7047094281) (lf 3260681) (lf 1008922876038610984)) (node (node (lf 53328528777241) (lf 7969714097152671875092) (lf 53328528777241) (lf 53328528777241)) (lf 52232641372183) (lf 3441009) (lf 1008923976355545174)) (node (node (lf 102816082665643) (lf 8191210140623480274976) (lf 102816082665643) (lf 102816082665643)) (lf 15101272225) (lf 981886979388424203) (lf 125358957035610))) (node (node (node (lf 1302673) (lf 7010438362724686807048) (lf 1302673) (lf 1302673)) (node (lf 102816283967642) (lf 8560226107782356140102) (lf 102816283967642) (lf 102816283967642)) (lf 62129856913489) (lf 1026938372985896984)) (node (node (lf 119307817394313) (lf 6125039685380314759180) (lf 119307817394313) (lf 119307817394313)) (lf 114912724082829) (lf 3178785) (lf 819754099771097132)) (node (node (lf 1315075283132653602) (lf 7305793441184017317910) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 123709622509781) (lf 3539327) (lf 136354475704416)) (node (node (lf 1351106279510409228) (lf 7969876235535350530084) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 61029808136231) (lf 1080981565829988363) (lf 1080989269256699990))) (node (node (node (lf 10805715081) (lf 8191093033839028895752) (lf 10805715081) (lf 10805715081)) (lf 401441) (lf 2023651) (lf 1008905283047260188)) (node (node (lf 18143888236565) (lf 8560054939110678544396) (lf 18143888236565) (lf 18143888236565)) (lf 14966972615) (lf 3408193) (lf 1026940573351362604)) (node (node (lf 127005338443943) (lf 7453250302382673575962) (lf 127005338443943) (lf 127005338443943)) (lf 1558297154224209946) (lf 774711497837576203) (lf 1116994974383554614)) (node (node (lf 16040452267) (lf 8781587019075087368230) (lf 16040452267) (lf 16040452267)) (lf 7584161895) (lf 810733705034432536) (lf 1117024664687607914)))) (node (node (node (node (lf 1613989) (lf 122057602613296) (lf 1613989) (lf 1613989)) (node (lf 12550856883) (lf 7969930285327948841008) (lf 12550856883) (lf 12550856883)) (lf 199018785882154) (lf 981883685014552600)) (node (node (lf 47832447000599) (lf 7674728314962298044424) (lf 47832447000599) (lf 47832447000599)) (lf 5436399625) (lf 2040049) (lf 136351522816040)) (node (node (lf 10805829787) (lf 8191291194421656813580) (lf 10805829787) (lf 10805829787)) (lf 14698602707) (lf 3539297) (lf 1053954475071193164)) (node (node (lf 128104447402149) (lf 7010555469509138186272) (lf 128104447402149) (lf 128104447402149)) (lf 53332690018385) (lf 119858847760395) (lf 136354744188986))) (node (node (node (lf 11611021453) (lf 5682227753418909384712) (lf 11611021453) (lf 11611021453)) (node (lf 450601) (lf 8560226103384309628990) (lf 450601) (lf 450601)) (lf 7449960551) (lf 8855256894083166552088)) (node (node (lf 2214797333) (lf 7453160222693544607756) (lf 2214797333) (lf 2214797333)) (lf 58829979623499) (lf 3211535) (lf 136353670299688)) (node (node (lf 88521357631641) (lf 7969930269934786052116) (lf 88521357631641) (lf 88521357631641)) (lf 119311441649815) (lf 3539313) (lf 1080981570393604182)) (node (node (lf 102266259734699) (lf 7674737335355692335136) (lf 102266259734699) (lf 102266259734699)) (lf 15772475619) (lf 1080966172666970123) (lf 128658163007594))) (node (node (node (lf 1695903) (lf 7969669054559328321544) (lf 1695903) (lf 1695903)) (node (lf 516151) (lf 8781623065464292442182) (lf 516151) (lf 516151)) (lf 1657386792662138960) (lf 1117012564556595224)) (node (node (lf 972865490711134344) (lf 7969732107153134878732) (lf 972865490711134344) (lf 972865490711134344)) (lf 114362968260748) (lf 3309863) (lf 1080962878159061036)) (node (node (lf 12148088997) (lf 8560181045397803286550) (lf 12148088997) (lf 12148088997)) (lf 136903762043033) (lf 1035911484024225803) (lf 16644866228)) (node (node (lf 96768634470540) (lf 7969786164642314584102) (lf 96768634470540) (lf 96768634470540)) (lf 128108608643239) (lf 1080983764853276683) (lf 1117015867520712794))) (node (node (node (lf 14027071633) (lf 7969741112153366380552) (lf 14027071633) (lf 14027071633)) (lf 14295867589) (lf 1859763) (lf 810742502201327656)) (node (node (lf 10477894764999764770828) (lf 7453340366678639755276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 6510223437) (lf 3375437) (lf 116560447832118)) (node (node (lf 126456052383911) (lf 8560054946807259938842) (lf 126456052383911) (lf 126456052383911)) (lf 122060489244874) (lf 1008898681950502923) (lf 1008922876978135094)) (node (node (lf 1450033) (lf 8781650069469870669862) (lf 1450033) (lf 1450033)) (lf 132506789404901) (lf 810740302104297496) (lf 104463000387596)))) (node (node (node (node (lf 319495) (lf 122059347443786) (lf 319495) (lf 319495)) (node (lf 12148162708) (lf 8560262124484747264048) (lf 12148162708) (lf 12148162708)) (lf 131407411765419) (lf 1053941279052611608)) (node (node (lf 118209782161559) (lf 7969885227341442498568) (lf 118209782161559) (lf 118209782161559)) (lf 5973352517) (lf 3187075) (lf 8043600163634562908200)) (node (node (lf 10671579287) (lf 8560289126291302236172) (lf 10671579287) (lf 10671579287)) (lf 118761551708308) (lf 3359083) (lf 119860995981402)) (node (node (lf 97318121808009) (lf 8191147090228696973344) (lf 97318121808009) (lf 97318121808009)) (lf 1585320401457315920) (lf 837769590141796363) (lf 1117015866581188684))) (node (node (node (lf 112711552868493) (lf 6493884492663606050824) (lf 112711552868493) (lf 112711552868493)) (node (lf 172627486793770) (lf 7674737355146901635140) (lf 172627486793770) (lf 172627486793770)) (lf 131407411994831) (lf 8855355973274968883224)) (node (node (lf 5972959257) (lf 6272586616372495335436) (lf 5972959257) (lf 5972959257)) (lf 119860593524939) (lf 3227927) (lf 1117010366607048744)) (node (node (lf 725166411895472272) (lf 8191075027137100775446) (lf 725166411895472272) (lf 725166411895472272)) (lf 9076798002144061571222) (lf 3219847) (lf 1035947773143072858)) (node (node (lf 1417261) (lf 8781587015776552484896) (lf 1417261) (lf 1417261)) (lf 127558718603428) (lf 1035940071326973963) (lf 1080990368634110054))) (node (node (node (lf 2214731789) (lf 7010483398720960593928) (lf 2214731789) (lf 2214731789)) (node (lf 105015844192430) (lf 8191327257303536304202) (lf 105015844192430) (lf 105015844192430)) (lf 1657386792259289136) (lf 136354743910424)) (node (node (lf 85232590831888008332066826) (lf 8560036924712169029644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449747535) (lf 3506477) (lf 8855256905078282829868)) (node (node (lf 125906229502117) (lf 8781623039076013375510) (lf 125906229502117) (lf 125906229502117)) (lf 1117015867454570708) (lf 98966515712011) (lf 1080992565509881962)) (node (node (lf 4228243495) (lf 8191210143922015158310) (lf 4228243495) (lf 4228243495)) (lf 131407143297191) (lf 1080987063388209163) (lf 1080989269927788640))) (node (node (node (lf 1220629) (lf 7231916385199915925512) (lf 1220629) (lf 1220629)) (lf 6912925767) (lf 16712130775) (lf 8486276985408123666472)) (node (node (lf 88521223397525) (lf 7453367388276404027404) (lf 88521223397525) (lf 88521223397525)) (lf 123709085573325) (lf 3424599) (lf 125356540854326)) (node (node (lf 2751782949) (lf 8191147086930162090010) (lf 2751782949) (lf 2751782949)) (lf 1826911) (lf 819749693805658123) (lf 136353670414390)) (node (node (lf 7583703081) (lf 7969849217236121141290) (lf 7583703081) (lf 7583703081)) (lf 132506789404841) (lf 8264898033328603856920) (lf 104463671476246))))) (node (node (node (node (node (lf 1351817) (lf 114359947362336) (lf 1351817) (lf 1351817)) (node (lf 132503030800529) (lf 7969849220534656024624) (lf 132503030800529) (lf 132503030800529)) (lf 1117024664621465828) (lf 1116985076765491224)) (node (node (lf 14295441557) (lf 7231979435594699227144) (lf 14295441557) (lf 14295441557)) (lf 126458200178887) (lf 16712130777) (lf 963869287578779688)) (node (node (lf 87971467575436) (lf 8781541968785162420236) (lf 87971467575436) (lf 87971467575436)) (lf 1008921229322190992) (lf 3490139) (lf 1008908583192756282)) (node (node (lf 26940786647049) (lf 8191291202118238208026) (lf 26940786647049) (lf 26940786647049)) (lf 122610245099727) (lf 1008900880973791243) (lf 1053967669344944182))) (node (node (node (lf 106507) (lf 130855843250256) (lf 106507) (lf 106507)) (node (lf 4228309015) (lf 7674737351848366751806) (lf 4228309015) (lf 4228309015)) (lf 129207784521898) (lf 954863186761662488)) (node (node (lf 1253401) (lf 8191327221019652587528) (lf 1253401) (lf 1253401)) (lf 7046995977) (lf 3178761) (lf 8264979106917989695528)) (node (node (lf 14966841503) (lf 6051252713483388846100) (lf 14966841503) (lf 14966841503)) (lf 52232775721031) (lf 3285391) (lf 131955623886960)) (node (node (lf 1044931881915957384) (lf 7453340377673756033056) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15101321425) (lf 1080963973643681803) (lf 1035945576267300950))) (node (node (node (lf 918828892453732493) (lf 5903624711100845686792) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104466155454634) (lf 8560262135479863541828) (lf 104466155454634) (lf 104466155454634)) (lf 1080995317645164718) (lf 136353670168600)) (node (node (lf 119307817394327) (lf 8191048000041778364428) (lf 119307817394327) (lf 119307817394327)) (lf 12248998395249496195084) (lf 3473693) (lf 1117019162700202024)) (node (node (lf 2617548835) (lf 7305766419586253045782) (lf 2617548835) (lf 2617548835)) (lf 6510288983) (lf 3441023) (lf 1035951071677956192)) (node (node (lf 1351106279510458404) (lf 7969759141945038684196) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 61029942616135) (lf 128657088397323) (lf 1026943874704867414))) (node (node (node (lf 10805715085) (lf 6272631650169745866760) (lf 10805715085) (lf 10805715085)) (node (lf 516145) (lf 8781695136252470034526) (lf 516145) (lf 516145)) (lf 16175145137) (lf 8264898035527627112476)) (node (node (lf 102265185861787) (lf 7453250294686092181516) (lf 102265185861787) (lf 102265185861787)) (lf 13893198023) (lf 3506491) (lf 1080980470345105452)) (node (node (lf 56628540153895) (lf 7969741122048971030554) (lf 56628540153895) (lf 56628540153895)) (lf 1794139) (lf 1035913683047514123) (lf 8264979114614571089974)) (node (node (lf 16040468655) (lf 8191246172719034187814) (lf 16040468655) (lf 16040468655)) (lf 9076870068535266164902) (lf 136354877718539) (lf 136355549839472)))) (node (node (node (node (lf 1613965) (lf 130852622024736) (lf 1613965) (lf 1613965)) (node (lf 1080961228892078224) (lf 7969876242132420296752) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 199018987479114) (lf 918833290231250968)) (node (node (lf 117110136348821) (lf 8191210127429340741640) (lf 117110136348821) (lf 117110136348821)) (lf 4765294601) (lf 25636487262) (lf 1035926881616838696)) (node (node (lf 4228112411) (lf 8560199054298754662412) (lf 4228112411) (lf 4228112411)) (lf 1080987069898653840) (lf 3440993) (lf 116561924227148)) (node (node (lf 7046832169) (lf 7674593220167616217120) (lf 7046832169) (lf 7046832169)) (lf 1008928926708908190) (lf 100067638165515) (lf 1117019163639726134))) (node (node (node (lf 1155085) (lf 130856782774366) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 8781541996272953114686) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7584211047) (lf 1026920780799590424)) (node (node (lf 1677910025) (lf 6051198665889813790732) (lf 1677910025) (lf 1677910025)) (lf 7047159817) (lf 3293449) (lf 125358554021928)) (node (node (lf 6509830173) (lf 7010528441314304147476) (lf 6509830173) (lf 6509830173)) (lf 1540282755513507910) (lf 3457393) (lf 125358688338006)) (node (node (lf 129204361732267) (lf 8781505950983259668512) (lf 129204361732267) (lf 129204361732267)) (lf 15101206689) (lf 125356808290315) (lf 125359359688800))) (node (node (node (lf 1433745) (lf 7231799291609604079624) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 8781587036667273412678) (lf 1564735) (lf 1564735)) (lf 62129856913457) (lf 1117010365533306904)) (node (node (lf 720660063086346376) (lf 7010483400919983849484) (lf 720660063086346376) (lf 720660063086346376)) (lf 112713566560397) (lf 3178789) (lf 116560313548844)) (node (node (lf 99517413531813) (lf 7674728322658879438870) (lf 99517413531813) (lf 99517413531813)) (lf 136903762043093) (lf 774702701744422923) (lf 126459139489894)) (node (node (lf 97318390292645) (lf 7969930278730879074340) (lf 97318390292645) (lf 97318390292645)) (lf 1612349146718330950) (lf 1008926169741606923) (lf 136354744418390))) (node (node (node (lf 11879456905) (lf 6494001586253917896712) (lf 11879456905) (lf 11879456905)) (lf 175926021586976) (lf 2023635) (lf 136351522717724)) (node (node (lf 18143888236557) (lf 8781415867995595816972) (lf 18143888236557) (lf 18143888236557)) (lf 16040714439) (lf 3522881) (lf 1026943871886295084)) (node (node (lf 127005875314855) (lf 7674611231267590848538) (lf 127005875314855) (lf 127005875314855)) (lf 190221619118106) (lf 98967321116683) (lf 1117004869988352054)) (node (node (lf 12819226791) (lf 8560262118987189125158) (lf 12819226791) (lf 12819226791)) (lf 62129454243881) (lf 6715317487938654404632) (lf 84671790792716)))) (node (node (node (node (lf 882795696851353736) (lf 114361960628286) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 102266796671155) (lf 8560226095687728234544) (lf 102266796671155) (lf 102266796671155)) (lf 1630363545428901930) (lf 1008905282778824728)) (node (node (lf 84022336846697872777953286) (lf 7969876220142187741192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7047159879) (lf 2040033) (lf 6863008542915004121128)) (node (node (lf 10805829783) (lf 8781587004781436207116) (lf 10805829783) (lf 10805829783)) (lf 119311307530437) (lf 3359079) (lf 1080976072835465292)) (node (node (lf 97318121824393) (lf 7305703374689027883040) (lf 97318121824393) (lf 97318121824393)) (lf 53332690018337) (lf 126455917625355) (lf 125358554316876))) (node (node (node (lf 13758505101) (lf 5903588682303826657288) (lf 13758505101) (lf 13758505101)) (node (lf 450585) (lf 8191327250706466537534) (lf 450585) (lf 450585)) (lf 132507192090855) (lf 1116992773347000344)) (node (node (lf 1677893641) (lf 5903651734897633214476) (lf 1677893641) (lf 1677893641)) (lf 120410416455883) (lf 3244303) (lf 8265105207707556298792)) (node (node (lf 123705863954585) (lf 8191327227616722354196) (lf 123705863954585) (lf 123705863954585)) (lf 122609976533143) (lf 3252619) (lf 136353804615766)) (node (node (lf 128654538801323) (lf 7969885240535582031904) (lf 128654538801323) (lf 128654538801323)) (lf 128108474425541) (lf 981896874993221643) (lf 131956697890928))) (node (node (node (lf 1695919) (lf 8191029983444245594120) (lf 1695919) (lf 1695919)) (node (lf 4228341815) (lf 8560289158177139441734) (lf 4228341815) (lf 4228341815)) (lf 1657386792662138928) (lf 1026943870544117784)) (node (node (lf 972865490711117960) (lf 6272640659568023879692) (lf 972865490711117960) (lf 972865490711117960)) (lf 112713499443340) (lf 3375405) (lf 136351522848812)) (node (node (lf 125906229469349) (lf 8781541974282720559126) (lf 125906229469349) (lf 125906229469349)) (lf 136904298930389) (lf 1053925882802143243) (lf 1053968768722354278)) (node (node (lf 95119165653132) (lf 8560081975002093977638) (lf 95119165653132) (lf 95119165653132)) (lf 131407277777095) (lf 125359358738443) (lf 1053967671760863322))) (node (node (node (lf 14027202705) (lf 8191102041038283653128) (lf 14027202705) (lf 14027202705)) (lf 15369609413) (lf 1728691) (lf 6715389554328785485864)) (node (node (lf 1279039888305635348) (lf 7674701295563557027852) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 7583965261) (lf 3391821) (lf 963870387895713846)) (node (node (lf 1035927981531660455) (lf 8781415875692177211418) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 122060489244826) (lf 1035920280117379083) (lf 125358554136630)) (node (node (lf 3288703017) (lf 7969786166841337839658) (lf 3288703017) (lf 3288703017)) (lf 136904835916005) (lf 6715371531134182948888) (lf 114358605185036)))) (node (node (node (node (lf 1122313) (lf 130855440597066) (lf 1122313) (lf 1122313)) (node (lf 99517749035156) (lf 8781623053369664536624) (lf 99517749035156) (lf 99517749035156)) (lf 129207851638955) (lf 1080962876816883736)) (node (node (lf 100066162573463) (lf 8560181037701221892104) (lf 100066162573463) (lf 100066162573463)) (lf 7047094341) (lf 3219847) (lf 8264961092519480180776)) (node (node (lf 12819095707) (lf 8781695091172493295628) (lf 12819095707) (lf 12819095707)) (lf 972894631594852500) (lf 3391851) (lf 123159530864736)) (node (node (lf 128104984289417) (lf 8560081971703559094304) (lf 128104984289417) (lf 128104984289417)) (lf 1585320401457315872) (lf 963870381587218443) (lf 136354744336460))) (node (node (node (lf 11611119757) (lf 7453115184498247565320) (lf 11611119757) (lf 11611119757)) (node (lf 1414164371814563866) (lf 7969885260326791331908) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 131407411994799) (lf 963886878691082264)) (node (node (lf 5972893705) (lf 6493947545257412608012) (lf 5972893705) (lf 5972893705)) (lf 128656686547147) (lf 3277079) (lf 1117012565630337064)) (node (node (lf 1008894837821505688) (lf 7305658333195195957270) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9076770979996205891734) (lf 3416479) (lf 1053962171652587610)) (node (node (lf 26941055131685) (lf 8191327234213792120864) (lf 26941055131685) (lf 26941055131685)) (lf 1044961022799544484) (lf 1053954470104891403) (lf 1080992567657365610))) (node (node (node (lf 5435957261) (lf 7231844327605877866504) (lf 5435957261) (lf 5435957261)) (node (lf 105015844192414) (lf 8191327260602071187536) (lf 105015844192414) (lf 105015844192414)) (lf 16175194345) (lf 6346436651858344083484)) (node (node (lf 102815008792731) (lf 8781397853597086302220) (lf 102815008792731) (lf 102815008792731)) (lf 14027448523) (lf 3277113) (lf 1116992774689177644)) (node (node (lf 15369347237) (lf 6051252716781923729434) (lf 15369347237) (lf 15369347237)) (lf 1008925627905638552) (lf 819740897712504843) (lf 136355146793066)) (node (node (lf 7449600047) (lf 8560145025396877279270) (lf 7449600047) (lf 7449600047)) (lf 9076870068535266394310) (lf 126459138850827) (lf 136354744500320))) (node (node (node (lf 10537345173) (lf 7305703361494888349704) (lf 10537345173) (lf 10537345173)) (lf 14362984647) (lf 16712130743) (lf 1116987276862521384)) (node (node (lf 88521223397517) (lf 7453376395475658784780) (lf 88521223397517) (lf 88521223397517)) (lf 132505178595533) (lf 3490135) (lf 1035927981933772854)) (node (node (lf 3288670247) (lf 7453340374375221149722) (lf 3288670247) (lf 3288670247)) (lf 53332690034775) (lf 837764092583575563) (lf 8265105215404137693238)) (node (node (lf 97318524526761) (lf 8191210146121038413866) (lf 97318524526761) (lf 97318524526761)) (lf 136904835915945) (lf 1026913084218081304) (lf 111061009776666))))))
set_option maxRecDepth 524288 in
private def p17212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83e216840e8413083c02782088acf01140854227844e25022aac383096a0dbe1cf83578a22152a167c25509250b1e18a837684830904163852284830904163c36f0992009c1638567005203e42f382cf0bb204b42aa42cf86ae179a120c4dd09ce00b40158aef0052009c01585df0b8a09042cb83b30b62084c167814b02ba072c2c442cf843e0f0418c82ce858f0b1c1b745c988e60eea163c2c70ba2179c2e485d906af0d5c2e245c9868a179c014802d07022bc425c850d073e04c42aac55506b61712163c5c9058e16c22e4c5e7092e1764014802b04a608fc274854d096a17241b7834f0b890b1e2f384970bb20b1c2f28029004e038c3f747ff83d6098a2dec313063515de1a78b1c858f179c52e802900560b1c2de85890212042c07181290b62094c11f84cd09da09bc0fa81fd03b205442bb45e386ae2c722dec5e7005200b401584970bb20b1c2c480450b7a2b7427a84a10a3a2bfc2f187ff01c62bec2d842c78bce125c2ec8027005607ec0e484d709ba140427d85df058e17122f2c029005a00ac08087ff0bc620042f28aff085a148c27d8add0b7a25b415b8441100525b64b6898303da110a400c4950bcd1ffe2f38495005200b401587ff05720dec1bc896d08e610840f682f1088d1ffe2f28393005200b42de82f910021ffc16f806b06150dbe2e285e7092e176424a85e505f60b3c18d831306220dbc2e885c909720e041a38af4964301140ec42cf80260b3c2e24b1f859a0c1252ec4950bc9246623a83c0859f2c742e8802d004e0c8c18e831106de172425c83850a1a2c7c59085d907160e7452e891905ea0b3c2de4b21892e179a58fc5e7068e125c2ec4b1d86260c7258dc31306412c66109821e962f038c08442c7805a009c1b7832104e209cc2de82f5058d2c56139832096271214117431f86220c7a588c15704412c3e1de801507752c36188831c961700441e04b0981c62c1e15c837a960b09cc1e04b03890a02741174b018362093257fc42d08252bf61d9842095f7094c11f4af985720dd257bc51d09e92bd6286839c95e7038c1bb4af187020db21b7c029005a0c4c1b785d095df10542f14aed83d60982575c08d06412ba6189837495cf07ec0e44ae589b61392571c1b108452b861d983bc95bf084c1234add805a009c56c4adb811e088256cc2f905912b5e0148027025e03e2132c1eb0486099256ac4f9098d142608d80750a112b4e1da842095a324441e688fe959f0e1c566c31506e92b2e08e80e69593084c0734ac7822a03f40734ac580ae0c22561c11902852b060f2820a957f0c4418d4abd8232098255dc211043511a603b84689527049404f4a8987660eea541c263042a093244fc127113d243e1788538913f07cc5444543876a0f9229fc2e3072114f647f83cb121d14e60f984468a630bbc140452783e60982119c1f304c508ae03a8306822308ac23882328133044404c451987d62a4a289c073150505a6155889e80430064010401d803a05a2019c027006513f629c851889ef14e427e44f38a7213ca278c53f09ed136629f84d8898b14fc26244ef89e213ba274c4f109d1132e27884ca8a23144c28845078a26141a27fc51309fd13ee28984fa8993144c26445218a62148228dc5310a3513e629884f88a3b150c28e45178a86145a26fc52709bd134629e84d0826701ec00d8132875301d41d440c1822e030404f44db8a62136a55cc38f07220c541bd410d80ea0c22000c10d0452000234bc3ed0a8114ee03b850985c6016226ac1e100b112be0f18058894f094c34b446988d20832000c019095e142426a81690002129a257c019095e0082258c057061912ae25584b08a6f0dfc1b54503823e138e0f2826089c3045408544d38a8a133629f84e28983047c0f78260897b078c0b844bb8a8a12e629f8502896f13fc289854a894b129427044b58706124a132c11f04c912ce1728058895714dc25544a18a861382025c4b70095127e16f8058812f025c025449d8a6e12f204bc4b9097e025a04cc01b013104ce086809681bb14ec269409980f6012c25984b5096e127424f84a1099a130425e813301ba0dfc04c44a7812e008425d853b094d2ade2a2851f8a7e147a297c1ef02e1128e0f7817284bf128c297425d84be014c12e4ab5813a08c2559c03b05b12ac603a8140865f09f41974aaf84220872275c0570721129625284ea95570c441a78aaa955b02045544aab811e0c72554c21304392a9e1888351154b020c18e4aa38426022410e4aa18a0e144c27345018a86140254fc1b704952a760f581b4953707a40db4541891e1154187c5410a8614a2182c30500a20c3a54cc249049a2a5e0f581b6952b0b9c1614a9395262284149889c9527227c452829711352a460268051071d227e1548291113d12fe29384be951f084c10d4a8d85ce0a02545c2e704fd2a261788058950f11b4239833c874311ec245414587020e8209fc145009a04fa1d4c3a9150b0b8c1864a83841a2a06029814094ff01cc1054a7d83ce111a1a0c2e705790cee1a0846f06750e36171830d009a0e3a1c5c38d00aa0e2a53dc2e1050129e616582df057929de170827e94eb11dc0b0821a94e7022c10e4a718a861502537c1fb08b929b6128823c94d707a40bc42b1868e0bd41584a6983f6071a3cec2f705f61e72158c27d0561) (ReplayFast.packedGroup 6 0xe6451b4a6f85f629ba61dc1050212019c0a14bbd977a0b5a61cc2d7186f01ac1864c2784f2309a61ac31115d51f1615a8b368cab195455387c4882310d42088490985302346144c3387ee122a618c42f0a8130be15a8ab6985b11fc1ad848a98570b941864c2986460c8424485c8984f0c441a7831a984b09e460742ef87ca0f84177827e953f014c0938a9e9847093c54d4c1386b6304a610c355183f0ffc1d04c1d88e60fa260dc4050915306617b82c89537085423f8a9a982f0bec22c4c1585f610bc1f683830a812e9e1888ba69827020c191446788ce076207bc49501ed1f061c087c0981b095425a4ba7869e2e9a54dca9b048d2ea600582d885ff098c54f41b7870a0e043e540f781ee0b045c180f705fe2e0c07b81b717520104605c27505b106de07b81b697c70bd41ce4b6780160c8214bc2a905460a5c51e4b61870a1f1a541c475048d06de161805700aa06dc5414b4f8626302a07bcb8306260ddc06c8b6105661d5407b84990cde1d345a78bd9181a2f8c3ad4b4f8cde1d3409787190dae0afc018805116ce2d3c3f840f78eaa2e0c189837701b22d8415982730642303c03e866f0eb612643a680f717c72f8c2634c1188060f0a607c3b107ea0eea606c0f700fa09e41904c0b8636004c58e4c0984ea0c82603c313002a00441904bdf842a11fc23c4ab797be2adc6014c0584d20e7a601c435091d2f760b78bdc950703a4541824a98030e0c2474bff88fe08b25fec43517152fee13b83c297f311dc54c4bf784ee0f025fac21517e7120c1184bf1892a1d325f7c15917ad2fb6029813c952f038c5b4837708ee2a5c1244beb890a027419e4be9892a1d7a5f3c4350eb52a6e54d8b5e97cb04bc095861697c714845ef4be182962f5a5efc435081d2f762418b5e97b7054c20182050352000c0ec4bd987620fd40af83bc97af0ec41fa83bc97ab0ec41fa8b0e97a712543aa4bd185be0afa5e7ca3114520a245124bcd88ea2e025e5c695046a1c12541c0e915052f2612a8772978f091c08f80e8978b2304464848d118d2f0e16f830c978304bc0958656977f0d5c1ce4bbd85860b7c16c42ff84ea010c16182ff05b12eee02a82628f830e0c3e04bb984ea2baa5dbc1eb176b047c1304bb3892e1d7a5d8c05501d52ebe17d81fd08b12eb61dd83c102a6102a5d5c13500b12ea616f82c2974f11f419c4ba583da06ea5d1c2550e012e8603a830c8f7f1efc3924b9f87ee0ec452c4b9d87da1d2a5cdc40502a60f0a533c3f714cd2e6628f852b08a91ef61c287bc972f10bc24747bf8e3a1c9c59b871e8f771eec3df4b9580ee08320e7c1a7039e069252cc47b07bd1ef613e8a588f7710bc3dd4519885a10d43de41698a3205a25c9c3bb08ca0b625c8c1d903c206ea5c7c0a501a922161bb84770492221400881d8971b014c0a1423d84a608f25c5c27d079d105e21a84168f2b094c3ca43e984fe0fa25c4c01505b12e1e57f842d0a422e162a48490970712543944b8184ee2dfe0af83c096fb0fe41064b7b885e12425bcc11500b12dde13b82d896eb057c0ec40f7825e03da3d2c3470f492dce09885ec926f07a40dd493589a61242496c92d126a0e6449b4b7183da11125a7c115028100060c0800093070d444c1488583ca22125a6c121169d0f760f883dc87ab0f545a64b6f83d206d25b3c00f16cd2db61fe828096d7038c1bc4b6981c60ddc23b824c96cf002c58d82c096cb0bc40f6805896c70be41ce4b6181c62d525afc21504592d760f1817696b711d41f24b5988ee08c20c9c19309792d5e0358046926324c44c0484787da1f9228cc8470a3106760ce89b180de08320b4c847114a05a445448479362211a5aac31306ed14c609080e687af0f5c298403380b600cc0104b5386e603aa5a8c06d00492d3e1748371071d110e09182628883110402b8442969b06640f1817296970eec5a4c4730641218642f886305122182429c28910a5299e1d883ba94af10bc4d9c255092126c614c8295053629824c1c485130521664d882951365211e42382ab055a294a423ca49055e2932422c3b107791036239846d067d0f9e206840b07620f021f1c3e708da0f8a41bc2b9084120d602282d8906720d4423883301de211241ac835106e03c442c483581e603b441a49f58162212a4f9c4950619279e52b89f313ce0f1c4fa4a5794ce295c1e48a5894cf0f2c1e68a6693bb09544ee4b4782ba246648c821a968b0ec41f24b4384721a525a0c27916152cfe1758419057d14162908504967b0c541ba8a8d06852cee08c85de96732adc2474b378b122cc259ac2b905ad2cce242833896630e041b44b2f808a0752596c15d03ad2cae17b845493bb252c11489dc96530ffc0bc4b2794e21242592c47504352c8e1a68b0c915f249c07788ae95eb0ad41b44aef8a421392498c93101e223e254ec981135603bc47c4a5d83d205ca4ebc1e3032605ca4c1c09d06220cf419f896d85da0a020cac19502e5255e042822092ab047c12180e6910b01cc43cc11900b1200e177828490032004442818113ad20060c7817f031a21e23f7c31515e5179e25d836a8bcb25544ab83c9127d0f761ee81788957013c0a14033895600ca2efc1eb00b11766028804f0889174602b81728b8b047405245b185da0a122cbc24315391046208824f0356091a2c4c5050a42)) (q (ReplayFast.packedGroup 6 0x11bc239822f04620eec1e082590329165e0278b8c88cf0454075443b8022042a100c467077a0ecc0eb81d9040206ea21ccc7f184a31fc6338c7f17f210e4139894d04e611cc5c9443989322fe463f8649154e020c0538bcb0e9a1c6421c8c4b0b2e09c419083130e8610ec32a875f056a2ada2cbc75b0e6e1c341c182b104a62e2c24944398106036463c8c7b021610e452e859716be044423780c7063931fe3948c7f1902181a63fcc7f0e51320e0b08a8e9903084462e4c7f82c2267263ec1190ffd31ee0718c7981b20ecc0848b0b80262c2a633c08f04f20c842398161078110de21b8422887710ec21c8c67057931de00983c098eb004c11049f7824e09224e3c8d513ee23c40e189c891ab23540df81c511d1235646a81c1138d1b6612a82530db131ce0f081e7084531c60f081b498c301346304c6f823a0282636c3b3161d30fe61f899a98d7047404f4c698a022bc2633c057036910e61d98423084e10e415e4c1783d606ea5fcc00f17f2305c632c08f0642318e23b821c986b08c411681230141308e23983c0982f2fe4007800d078211cc4a6c321010619223eac3b3129919560db865507061f525fcc00f0e52003448c4a11876600341e04537813a14dc2518b12941b311c1bd443b876610ea000c0af000122064408a0d051e28425d5c059071203841bb4ab78ebe2adc3ad44a784aa129a21dc43b15f92e2e27985469707281c4e581bf13f92df6027804d04c12c9659283bc8877109c21d81b4929b25342114b4383e205ca598c0ff0202035a3d8c64706961ec2269c2530926134c11f4b27870a0cba504c2530e0d26760408220926b11dc116486f84a624d411f476584a609543b24651807e0762325c26704d2266a1c3c3870ca20e1432546a58d4a099c13689ac8d4b2824134899c8c0f1a9411a82370c0d1a9631b82390d491db612a82530ed920064008191031e060c4374ab58d0208dc2fa4aab80a201540a14a9f82360e4254dc139175529a608d8121020d25361d98b0f0766109c175815f03a611844a6494f84a62dea4a6c1d7077a074c01c81e716fa29f2427c1b10846109c17582bc903b08d438147d78ec207f434a47bf87662e023dac2bf16d51ebe2168540890312041f047ab8f560d2432347ad929e213c14a894c8f2f0cfc54983388f0f038c1bd46ed811a194e13a83228c932d0c31045e7809e013413144b783ca098a22fc42b1715036606c845f0eaa084c2f34095812a0b3c198c4b70661179e61a845f01b21ee229bc4851569036606c845f0a6e1e0c2f387ae8c872c9c29445e781b2117c10a8c350e8914de06c845f0e8a2ab411b865689730e142f3849286df084c17fc36b043505161a78b0c81ef0dbc24940d988be0bfc06c80f70a6e051438987510f8a12543a941458a6e2ab455587970f6a190c15a8131166212e417a850d028914de39d8aab0f5903de17f845f01b20e2c29b86490f821c4c3a882b50f8a207407b87528c93117c17f80d9071614dc10987c10c92194c61a87b48ca70ad4160881c8c93084c61a87968a6f1cec1098c350f5913be1aa848a86d7004410e40d988be125406c836b0ea62aac3db436b86d6036422f84ef0e410dae22f80d9155a2aac37186430f6a07ec098842d06d6305a29ac155043513be1a7808d16190dae2958a690a69036632480d9092a0bfc22f87c106d61f643e685370a0e152c167849318461e221b5c45f05fe192406c836b155a13bc22f87c10e5e14dc283854b091e10b43a844ef88be1cea1b5c7c109de0dac283854b059e123c249842d049e2a6c3c344ef8f821bb432987d7026210b424785450a9a136427787bf0e7529a626c84ef0f7d1f0e1c083830f851efe0fd826f0f7e2e0c534464998ce192254cc0830fdf0d6c18e464988be2a6410a821318c512ae0d08b2903510e1e1c083830c910bfe07182ff09561fbc18a8387057e0dea255c0e317f22a7a17fc0e318ca1fbc1c48a99042a010417f8c670956041a632c0e317f2319254fc0e315e60dec54f8c4698cf01fc020810898cb038c1bd8af3056e2a7c1c84c638dfa08dc30c4c5180da042a1e8c42b02ce0f42282c505081d2e0e0a58a8e952f0cf419f82ed071d1c3e028839088bf117c071870f1706125454b8c5108bd1c3e22f80e30e1d318602a830698b331641ce4c5f80ea050c02a830a8f7f093c0d58ade8823115c29584110a51117e22f8c5f1705104628f8a7108211c3e1098a9888bf2ef422f87bf18be1c3a31fc347069618fa3dfc45f0f7e317e1098c5d8116058410f4a1787e6285a3dfc71d0e4a0ad424a87be98b70e0c5cb4c598a2214ca5bbc42d13652a5e54b804116ee0ea408347ff849a1ffc1244c5783f6115a62ac5170a51314e13b8a6698a3038c54b8a9908ee0dec627c2e9057d0efe1d883be989b100c0ac83c296ef01045bb4bbd808209dc5de4b839706126a625c75b07e21a525c1c45f1705312614a8a12988f0ba41c8445f84f2117a622c621046e1c1222fc45f18870c4c5754c4187da1d6a61ac08f043930a61a583470c25117e614845e97cf0e0c1c0872a88bf30d422f47bd9876092408c810488bf126c22f8363011a0c8a22fc38b181e020c190847307760a0c22f8aa30ebe1d0c39b8be70f7a1d6a1cdcc4114660e6c4d64c41872e0e544d44c3f8732285261ec9ab1462) (ReplayFast.packedGroup 6 0x12542bb8273069e0fc2199c4950eba2ecc3a4838306661d4438a8a6705f61c94139830510451c565d9874907060ccc3ae8757088210bc417461d870631ea1f8cbb30e921c543ae82f9060a20820b3c3f102cd15de24a875d17661d242bb873f168a1ccc23e834509160e0449387508aef2d143998bb30e920d2c30e8725010e15da385c31317711c061a787248d230e0463d4641885e1902199c33317d21d7c5a2875d17661d2417d86910c3a1c941ad8c7b0ea22e8c49388388d230c945d98749026208dc11c83a30e021a442858a71096a316c385824f0fd12d165d983470e912cd65ab87f086672fa4399875106661d7a493cbb30e920fac20283f70d221d5c0fe82fb172e10bc187845a86671d745d9874906661d5c5cb842f0a92097c4938405175e1a42493c757172e152c2888927164711f4245492797661d241a282fb07390cce23e83f7124e0ccc1d0492787620fdc5a28a5903e2249a0b3c27d02cd2c4e00480d6954b0d6455242d195160b423f6c00f02151fae0ac8c928fd32f743ab43e589060f923d1cc47149110d63d187eb086a1fb23d1c42d085e1fa2231c2e508c51ba60ca82bb17551b9e23e8ca308f11b96009800b16691b8e213842103da111a320c64308a918fe31f864106921e8a370c31316451b6e1888b228cf301cc0a144ef88fa13ba1e8c3ef07a1182611784a3046107be0f7817889230274663448f88961ba424786e7080a1b8a247c6e9068e1b841a5860905f60d141f5848f0dca308433c82350db61b3c0428aae891f10bc22d852914e2124424789b3049e0df458986da967310b459c470b8e661c2c28bc25309690f66134885e82ef0f640bb43cf8a2e0f3a5f6c04f17d9011e033804680db01b459d4a6d802200340844847822a03a2252ccad0e5909461288a6d094a09ba361c3ed0d851f9e42387e6866f0cdc5664cc38362075a55dc08b198508461088aba998f0044662c00701a5330e0ad8b188fa71f0c3e943d384fa0f4a623c8cd054222721b6c2b50b120db2465c077150902f605e88ca961b0c445b54af386a22c323c3c21515e61e1c0908c469983049c1c84cbf8362109a65ec2b9084d32ee0ad8091043d32e623a846d045932de0a98c9290f307cc43c462384aa188a5e8c2cd17a132d6220844705d6109a659c1e90326075a230c46103ce0832658ca8d0841302e1d983c089670f64223441980ee12ca0efc41906ee0b0a025c2dd03be012a259c1e70965118e231830c96b70ed420e83e093eb0154026830c830f01840c3495f80a605ca2e8c19b0ba124ee268814c8ba30f6c2e88280924f0bc4222444983da0bac20e8448924700e408548cd919a225c14a8a42919b0a2414788a08ed3095412987688ed70954129876a9197232c43280af1275232e05f89f4915f0014068407980f2006a43dc09d06b921a652e89d703ad17ae126811f048d04ae09585ea8ccf094c12a8766825704c409586668bd717f409785ea8a0b0a7c5244369856a14141b4483d892a082a41cc47f09150716457892281e3232c4af80f1124d070e07888cc837f07140e18839037e20f20e1c1c1038621a2433c47116b50f960b783e508ea08b20e2c83b10ce071443d4b4984e62d24582403d807a076403b8c0a995f09e45bf4cad85f61cd2655c179034132a603981d8994f01a4085453186260dec2988374994b054c1de4b6b84e60c6a4fbc2b916d5048609089f699470c5415e445f87da117a373c67903fa1b9a198c33109252c8e591834d170b004c18d4975813a034a21bc3b5086d22ee07980ed117524d62378934925300ac0148974881f2e14290840e924b0b8414248b1924a22c22a1c4450a86111a492c92501de24a2650c1f3088902f605680bb017a215229dc3b318e614ea0c3c18700410c2602680550611327e0158029117930f630b83830c2530ee038830d00060c1416f82d687370e6c61e436b87620fdc1de41e983d205c2037c06f03c60832082cc3b022e0412173c06d02850a1e1738286842308441b543d587aa275c1e04c938762324a64ec003034105de0f88176993702241104c9988ea0ef264bc47708e20cf264ac51b0a91324e1fc83bc97332e642074c91836606b406c4c8f822a01d424f4c8d822a039a4f9c49713e5322e20e8b7099130ecc211416782ce0f4a643c3b515c5321610a82309903107415f4c7f95c606c45414ba5808a0b5a04bc41d1749006e00d8096813300a404c4c7b873a0d5c2494c79840a053c0d44c67829e086a626c08918970d6418e4c25825e0e7a5fcc38109252fbe029805508892e4e0ab8b24962702745f584771625080613983ba826b04d4201820102a608141e1864b801e0762100c135171a0802270c48302de0bba100c13517de0802103c64b140e09b44d54201893204d42018159189a00240d481a503c605e410383bd076611d4009800f01b20804270846b050611d406c816906ca13841ae4b8d84f231325c5c1150285188e1298622929b049c13044e1813a2c4c55e80ce8403080421ccaab0215080602c84e1021106561ba837b159e048402c413597f210e409a815d151e057410041358e5230943948bf9032a1924041894d0212042c1908135062603aa55bcaed0232047c083494d84f21ca232ac173022106563948bf91796192410a8083021609e41918321018e))) (q (q (ReplayFast.packedGroup 6 0x289214fc899053e0abc15182a91129217e505885f051e0a845134a0b9446221c14a8a20914b0a8414a8a0a91330a7c44c82a5053a229244cc89905562912480c055013d21ce4418c4914290a7e4398901053e0a84454490191420a9c530485f91120a24445463d85560a5448046398c7a196417b863890a72a2c4018afc90a3218442f80ad10a6214231ec2f505f618f20cbc9f5032e127c569487782fa21da4f1ccb5084521ce5238a43055a225a438c9e310e60a4443849e385320aac4f149d593aa05fc0c0888293ab21d40c689d4844f089c11482251291089e11389da92a321d44f2829513d121fe0ab887f162124661708a3c90ff004c48c487d90fa0a2443f47ad815e25443d6485f90be1eb24a8c2a1051e25423e5c2fb18b1196e14a8a648c9f0244110434986920d2c1a3864e8693196c1a487ca99b3001400382208fa709cc18247c9860a15da3e1c7c30f911e8617a87a08f931f241c287d298b3316422e430b80ea0c2a66bcb4702ba31d2621c279188533560018b3099a7021c5a44cd1810a2f360ae8bcd043d333e09a849a97ef11d45fb4bc182c22f02666c16117f52dce0ae827916e5332e17d862c9993177456b856a8dd707dc37543e787ce0f0a65ec3650f2d31465908a8706051c5e17a871697232e440eb4025804a000c0028c509977045c04f4c65811a2d2256dcadb002a3192656c2fb08a9328e17d879a993b081464e4be583c605e2336cbe50cd932760e981d914d632725e0c09116912dce1e08475197510361d8840c90932e6c42441df88e6077a25cc02909711ba618a86e88ce7058464745f1978217c409886728cdb2dcc33643bf87f20efa60ec46f18391d5e00580050eae06825d7c14f008614c60ec81ff83ae07fc0dd42bf8a620afc02a80e7175d25860488b4492af0c4419848bb812222c60aa822082db05b41054123971e048c06a47d182aa255a3e0c2e508890dee3e087d08243056c01a81d881cb03941bd837908ee04821bdc0e506f5070e45888bb0386258264fc155191d324e23b8796991f022c1104c8b824e048c19d4c5d877a11d462e4c818ea2054c3254c7b87620802625c051041530ae52e8c2a8877003421d4a9b9536042a177c3b105dd182623a8608988f0ec42704ae187d605645704abd877611b423a86090142014c0918abc985705cc0f181d28bb317646154c3b810e312a5a1ca5d1686108a55ec1731971149e55e8110823f047c2934ab198c22ac25dcc4751771306e00480d297d30fac5f3c27907852dae00483c28b9309cc2e48b6a977311b43044bb39436099c51b4b61810e0f4231dc05100aa0502305c5f10c7600c430547d196c21f425d7cb5505d214c2387c04d0e1d2e1606382308ca7021c3294b6788e6021c18e4af9842a2be41244abf83a600340ea4137826e0352198cb850639024e1c2822d0462093c04983308a6b084c29a434d869a2afa583c045020d10fe21e843f00b12b160278ac49503013c540413d80a2015409e406980d20832082cc6b02092be6637822e913f039c1bc4567808a159c41a8ba5191e0422181c04503ad00de5838af90572090c212889f060600dc16a4a8383622a0c65f4b4184f22d041904b59801e2d9a508c00f14212d2e6398b3d80d2082a487c90f04862c1a55cc2f11571243e15c8cbd084a0ed44874b2595f227dc2398b2494db022c5364b25857232f44aa837895c72a341ba4a6d9632038c53645eb858e31ac59e441996b206c465f842508ea17ac20c4a8780e607841064a3b82ba2c92517c15d03b127160c48181138926d614789b493c328ec4f083cb145d252e5d7894a90bf02b442f4455885611524aec83708e62be245cc42301b111e6196895c84972ebc4a4423383622c041258475042a049c1198ae2848b11e412281b483db108421381ed03690f461398b4a838b2a2c57e40f387a2315422b40f186aa11f460d40cd819a002419140ed838a03c407980ed11711ce65f38a870e7114162468a30851b0a3428248c3948e294c1448a608973009c01688c281b7036c25c440f885a103a378c1f703fa1bc25d7cbaf065a0ca45144baf94560cac51b47818f0208d435e494384d209b44a146c58f1608d43624bad8cd208d43384bab823205025d1c6cb03f619fa5c9cb9500ae28f2490c15f1986003c605484982a6324c1d98bac815702bc0558848816f248405b884c96b306c40ea4b45829e0882557c2eb19012a1e1c2872c881b10345434aa195522abc12e4a3d80ee0c32472c02b004e23924d0c1b11911251e1938329128d25d6238847507c1249e5b5847316092336308834b0e3d226e1a78b0c91272a845784847810e2bca417c009187520ae0b98a5d03c60742206c96d0819016e02d80208fd31fa44cc844f13791fa6229844d13411e8e34982390c3d1d761d9840519491d5e0cc893703a11d460a98c108d1b1a3411c861884af095c249446386aa25d20cbc07708c501be0cb806e8e930bac64540fd81fa211a39fc027193d047608e80ea8e6710145c94195862a06521f4c47b07d11c965458a7705a91c5608f85de8e0311bc5ac45778aee233414c8291051622522bbc5770e020a9414e889a8e0328f415588928aef1e8c51f43f181122bca199c75f0ea20ccc39984950eba15dc1f88757088210bc380882a87e30ccc3998a670e4a) (ReplayFast.packedGroup 6 0x306a428c16f02a2008c0d2484982a2008c424484d86b2194a424c043010e09d400b442780822e2201dc2d50842109c01d8b64875b0eb42104803961211cc401481985be2e8240bc00305ad200e15c883713ee038c0728ab88fdb23741e689048fa328b41e689de8f7710a46434037857232fc5418473006d1ee60058b9086d30e141b4423d835608f23d8c47306ed1eb621f84228f57057462e47518ea221220efc2eb03bd1d5e1398abc8c1700443ab4037806e243c59240cd800a03321ebc1b10c160f5c58d884f08ea2f1c5804799885e2caa1a6c279069916f613c85bc8277020c09d835906461e4603f87ec8f1f308c18d47638f32253c3c8473388e62baa378c3c1185632e21eec31307b91b9606b887b019d1b8e5b581a88db3027460d43bd97720ef232ec937182e08b2327c09d01a1191e0928b548c7b1c9c38d8c5b0e3d0ac613882b08c5700240d042f1857220dc65f86e305e2015444f460b801e330a29ac0d706ca034a10dc21b08ea31dc11045198de22e8a212c28710061092259c2350f1d12ae11a862a87131194136838888cb2204452887c886f07cc1df443585ee328a203c377024a24021fec2bd08490f5e0058cc2877f2ed44a68376861f10bc18740b1842202c21d6c2f10dc50e264308859054226d2187c30f18ad0aa61548840870f24ec2544365822e0292147c38706ca0a3a1c3ca21110e0a645124365854a0a2c4444361934a09b450143098c762e8217fc2d9016f2f0c16b40ab815602da169c2850aed0a9e02b8bba8163327c05842a38a321eea14fc3c9078e276214bc04f00a2111a146c1e70415086620e81b881631f4405841ff892a27d20b6c1ff052e05b45228291148107fe461828d14860a4c51f416d853a0a2c526415780ee082a0aac891146a0a54516414f911e28ac14a8a32827b094c12a8762817f06a45f281a48163336429a814f117602c466b84970f7102c645880b11176097405f873302ae086c63a8c1108ee11c41df8c0b06ca0f5c22087970eda10d43d58a38817f053c0098497029e04f41d780be827b02c414f8577017e04f465d8b6d00162fb453f8154817f02c40a7849906ca02f432e40b1829e0eb445880b1092e053a058c87f002602c40a783ab175102c645d80b1017d05560aa816c817f09743b480ad0c8d02c61b0825d05fe0cd404f82190eda217c1538308815f02c44a480af111902c605880bf109906fe518888d052a28a20b6c25d035206842038b6f07b6217c31186d90f5a06fa0a7c16d05a6319c0a78b4508e2084c66c83fd070e2ebc63a830500160e24151848b03fe1d5a151c25d0f6210dc31182a287130b4c0a7838718ce084c66c83fd02da2ebc1828cd718ea097409f83890c7a188c31c881687130d7c19a830509550e1e4b082d38a6a22ec16988b119b209741c384950f6210dc3118388886f097409f876d111a02ec4d5438784ba04fc1b280bd0c460e2460f8155043631d423b847107ae1e5c2bb863f070e27d41eec0e712010e263d8881886cb0bfc051809f08e20864649804d07110b4e4588cd9117605541ee83650e660b4c1af847d043631d423b800b086e0b64232834314f6246444a446591962a140d481a1009e2ca221bc3dd04ba04fc182863d0c4618e430588f68713014c0f6889514150b4e17f809f0432014c02681ed03520ffc50542a788ca11ac0d4419780ae312a0b6c16d18ce053c5a2847708e211d41098cd907fa10dc63a8cd70016075c0ec81af04060a9c169813f017a188c12e847108ee065c1eb8797071218fc1c386e506090f5e141896d192d065e60f81970f620a8a169c25d0146027c3cb805513ea0a0460f87b10eda0a8e151888c854f04fc1af84b3054e0f5c1698a8514f60d0a169c2d3151a0e221ebc19705b10a9e1b2830507120a9c1ff83d719610a9e182825d0c7a188c31c8a23146a0a9c445463d84ba1da4056c63d017602b4426463d927202bc42e44b3813e27d41af8335095709743b4885e87fb053c64e83fd18f110de4b0816c87bb12541b2438984ba217c428862282db05540b641ed80a60134105416d827e088410d8a8f08ee11c423a825d0c9e31d4002816d03da12541b287b10712028c54580bd0c462894147c88d051e28a21c4c495000a32f431e889518e210da0b6c64f18ea302c1108005151e097409f816d01460d7c31f80bd0c4617c44d5438787160e1c51b416d8c9e31d41108005151e097410d847508e211dc09f816d009e013402881b5013e0e24372830507ba0a044d4830510a10f761828a8f04ba04fc255862314c20ffc0d2842307ba217a255c0bd06ca0ffc0d2842307ba21421c4ca97071e108c1b28343088e0f741ff81a482db097409f84ab0dca0c142598389141a188c530816d1416015c140885e94c30c141b287b10c7228c2506c305017a0d940b68a0b00ae0a044284a0b841632aa0b6c43f07fe12040b681a88713014c02a83890416282c1a144b398d62a4c16344ab8966027c54b8365141a015c10584aa941b0e3c02c834318e6282e44a82808967014c02a81b50416108c0d484b3034126a6311885e922726544d78451135124065068376915b0aec567489982b6323a428c7ad10a122560d483db0341196e52d865b115918f61b2896d0502240419e42af906606040e142a98c7a244a151ca310542)) (q (ReplayFast.packedGroup 6 0xbc0a98cb70eb60f5c38682530c81052e0498137092e1ca404984970ec200bc65b875b02a609cc5a48b050ea20f0c23a846d0296093c0b5414b95f2052a0b5cb7b0a8e1cdc21b8332829708b40cc860a826f18f4049c49b005e024c0a5847f080a3294245878706bd03de3cf87cf0fca0be41c18c3081271d5404987450ea61c4c17c87450e5e0d1c3a983830c3a0d5c12781370e9d024e017814b0e8a1cbc1a380450e4a024c07b872081271d14397834708fe05bc1ff840710ce024c39d40f782961bb43a7872f0e8a0e0c3a9802f0296011407b835702520bcc08583191069052e0b5814b005e0c140e6836306921e7441041cd88fe10145cd848b038f09e41af416b805e052c0b58363045e1ca20b5c47f080a2e6c245827306bd052e3a2872f0be20d1c07bc72f0e8a0e0c3a980f7073e093c2858a7118b61d3c5ee8795026f138419a402f805e05ac09b849702761ca209bc34d07ba05aa023c8610d0d00be368834d02d60f7424b86d70cde011c017835309222f5c10485190ec204dc5eb827707cd00be02386d117aa0d340b584970cde1b5c10485190ec200bc09bc71900620bdc4098b570fe500be1a6816b0da20f7424b86d70ec21464104804707620eac1f383bb0296001c1f582d105e60bf4180845d0a5613640e681c70e5200bc0d583590b7a0b5c09b83be85a30b4423243ab84e61ca2023c34d02d61b441ee84970cde1b5c24c82090a321c241d586d5008e1c6401887f28e13146410487090dab102c36a47098e321d84205869505ee285a36acb610e510f7624b8648879f0f7434743bf8f5a0b0a1a6c16b0da2125c1df834d0e510efe0b584990da20efc0b584970e6e1d6c3b08c410dae09f42178c57079e14a2368c16b0c7b125c3aa40478006011c43d439d849e2f743ca432f8766278a0b5c32f02d61d32197c16b0c7a0e743b0832f02f6192427bc8470e510cbe3aa81350cde1cdc1a3838317aa1d6c612850f09ee0cba34bcc03192a2ff231ec39d02d61d5434a8761171a1ca227fc28514a1115e59384ff08ad10360ac8cd287f30fb43d043bf87f2311a1cec16b0896126a117c159124d05ae117816b092a1d2a0b5c22f02d61254393416b845e0e740b5835b092a08243a98655169e260c3e1838b0d261cd41a386d5143508be117871f073a1d14225820902d611fc1ad848b07ee2d3c4c1838b0d2e1b4a117c3bf02d608bc1aa809d0922103442c83c0845f08bc1df839d0caa18f433ec3470e3518f633e863d07e61a1231ec2fb089629bc294853314e214441d282690c7a1e9a33ec2fb0da219f41f986ef83fa0e0c62c422f877e0e740b5847f06b6122c1fb8983169e08ba33ec67d0d9f0e0c1ab422f8716112c104822f068e1b4434bc1fb0e7220521dfc16b077e211c39043bf8e5e0d1c390816b06b62144117439d82d60efc2028c2d0e3e05ac1df8405185a125434b872686af0e741ab8b968d2f11fc1df840509160d140b58c2d0c8e03c438d86cf0e460e0c0fd83ed0f950efe0b583bf1842260c39043bf877e1c8225ac42f0d2d115e2a584f70a1e12d21dfc49502d611fc1058c2d07d60efc3ee87db0dde1f1c0fd842f08ae190c296824f04a613f43c983d302ca2d7a1dfc16b06b62d3c1df83470e5d0efe0b5835b045f0e2c39c882882d705ac346822f184e0f92117c16b07ca05ac346822f04f2299a117c49502d60efc346878708fe08bc23b8b40876f0edc399416b892a0efc384840502b20f0c009800902d51e1e13c87328e131c2460f888f183e0d141ff8745092a1384203833506f6093c3c380f68e131c8442f87090e411e1e09886188e1312541df82830e8a201418987870e1120161c5837b1102206a1dfc805077e19561fb8845002a299a323c3f702b221121dfc805077e17b43a384050e9610bc1f68887088220c21dfc80d077e217c1f2c6550d090efe40683e5025e20341df813f0c7e0d7c40443bf88fe22443238313077e18245ef489187ca04fc0978890877f191c18983be912319841c58381101520364028405112220e41a7813f0cda2032448c805080a20e41af8805080a05645f3480d901a2b84407c4410546203a443c40518d92016402868d183e221c447c34f0e41221e34683ff0be204fc203838b06f6202a402c87d0be204fc141880511031d3c43fc27d0e5d21f642f87208e131d4c3a7870905f6094c43bc3ed0c810f861f089c510ed21ee00580d68cc3198434446838d0608e43074661847218521f2c3e50cc121b6043835b092a0c8c00a800f001207640eb8a8701ad195611c861087bb08e430d43bf87ba014c1df865490c308e430946d583fa07dc36a46538ca60c12428c35b010e2c722f6c68b0472185a1f2c2390bd908be11784a3186908be117822d12be028205bc0b706090f864e2886c866b11fc0b78c1f07fe044465c83e507c20cd45f780a08e0303fc0ea443789fa117a203c16f086e31bc203847f10a1191e6378647034910de0b78bf517e60444380843712e9217e1a7895689c30ffc1da84e090a311dc61a46438c86315a3d3c7a705f618723f0c50d0a8a12d23d0c7a1195912d61c18c050969115622a87a198aa117a14bc3ff10a10a3614b828c826f026c09b479d8f3a1e843f0420b86b6307a0d2c313120105ae0d281a902d6082c53f8ca690bb001419148598026) (ReplayFast.packedGroup 6 0x8b61d68374842f022463187ee842311ec619420586aa193a0e6cae30671071e00b825c838b07145cf41c3864e0cb44ad41738c1a08d42fa416f82ba05ae00b8bca829b2794194893e828f094c3544139802e181a09bc33f06760c545484111802e085a084c4950269039600b8c448077200c15c8b0913ee039423983a7007503de0ec846b1479037602980dc81db251c4a540dd809a0832064c1af03ad031e4448291111500be017867b03f61aea04ec2ad05262222049c10b026e042201ac67900a600d2024cc7d049100d6039820c805f07f4375402195da138c0ea40178422005a00ec7e91376270c228899e802f005c24b8729002e125c0498755005e12640b7401781ee005c66780f7003a00841d88b0e8043024c00e8021090a122c1aa85ed092a1e8c17d83cf00920fb41828824803b008407b802f002e024c1fb803500fe0072024c0930bda008407b8c27119a125414b87a2808f0ba41c7403581ee0084613809307c9008607b8021005e012401a80f700420fd424d403581ee0084151802e804300bc07b8017006a073466780210126125400b8047013a0322023c047005e03dc01a847f045a057c64c4047805e024c00a8c2a806b03dc00b8093008e00d4010802f01ee005c04984950912031c06481e5041a2e544d8805105a5032601780f7002e057c32840c78772194404ec1e5041a04e43c8409b83ae2a1c0ec403581ee005c0498035008f04d42054035805e03dc049803502be1bc201ac0f7092a0084017801701260ee46158009126a044401a848900fe035a01ac09b1532031c01a867d0e3d00d609c8a9918561a144ea820d150e015c0eb839101fe0ddc39c83e0804303dc049864908fe008453381c71865008604985ed0c9212543d1847f008e03dc1e7802109160d141c18c5b0a9614445b186830eae0d7a010c093079e192424a87a3005e03dc00b822f076e32ba00bc02f01ee005c5ec809301ee005c24a8649004202742428609005e2dfc0498017092a00843248847013a14dc10a885900260b5c00486e48043005c24a872901ee005c0178bd9005e03dc0498017092a00d4324874d00422d840af875b17d20322010c0f7002e1254049802f0eb600d43a683eb0042057c064c7190e6e0e0c5f186970a1e1d7c27982b118150086324815f19a5005e07b80170906081401080c9186613da064c021040a0d541a887288093057c422402181ee005c2418049186600843944049804203dc00b802f05460d7201ac74d068e1cda010c02f01ee05ac1024017840a00bc07b8093002e121404e860916160074205815f0779007629b8215013a118c1aa80030db233140624017893611fc017809301ee007400b848b004200d45af82590092000c4d88b7480930b4400e801705061f2201ac02f01ee08141688017003a012418280350006001c062cc0b172100d601a80d680932c2c00883b30f7100d631d82d2804329741ea8abe802f11fc0498049042a0374118804908fe024c10a802f01ba2d7c12c80f705060814010801d05a20c1406480c502be005c01a820d0711037652e84a3048d0126049847f003a00bc07b80490c122dfa024c049001a00bc04980f7040a007406e809b08fe0f046058475197219742718abe81bb29740b981e3157d012610280c50192007401780f702be005a010ca81018e0b5c0b98c84803b11fc017809301ee0814009801d09160ee400480d70a26192a00ec02f012603dc102816b08fe008410a80151856003c0048b5f170a075c4aa801c8043024c102801305ae008400480ce8043024c10282d7005e03dc0b580c9001e2b2c01780f701260bf400ec013014e06f4111815f0cd60abc41981c301da051c0a684cf09a20374254801d0092008217ec01510550b5e54080c702e6149a168c02f012603dc13b815f00861bc40ec82d903ca2e520b5c16b0936021c3f74205840a024c324802f01ee0a8e0af836a840b024c10283e4852f00bc04982fb079e19241ab837d0702198418a8375151a2ccc2448198845f17b446682fb0d9e011a102c093079e1e8c2f682fb0c92217c0238c290d9d07360af83c28333057c5fd416f82be09e41f3416b88e632ba07bc7550e42024c346886d005d024e0178093040a320407b4093812605ac24b86db0e5105ae04980f702d603c424d416b805e024c07b849b196e054c242840517361d7464c848b069e004c371800f040614c40b5810b17161ef20b5c13f0cda203a07bc0f70ea904de08a867881ef21f4049c02f012608146408bd3012704dc24b8729012600bc09b80f702a60d6413c878e82970ecc6574137893600bc07b8cb702a6024c202875d185a0a0c5fd80230e4e0c1422082a30cb60fb439140f78c7a1c8409b816b0ea61f3c3ef814b0fce03da0b5c1370126082c616835b07d62d3c397830502d61f743f187d9068e115a0b5c16b03320dec0b74199868e1f6a0b7c42f172e152412f834716561e6a0b5c38b06f610d452f41378c7a04da0a5c2fb068e0e7430e41378936024c0178137052e1edc38f872f07060bec3d283570f6504de01788490127024c0178137196e125c0a5816b0eb61d8438c8737085e0bdc1f68541070a1d0c621872882d700bc09b814b0126125c65b875b0ec21c6439b82f707da05bc0b5872882df1d8438c83ed05ee1154199416b8ec2)))) (q (q (q (ReplayFast.packedGroup 6 0x17c02580b100c208d42fe4061846e017e025801700be018437d823901621a7a030c05f00da01840588239056101ee00b82390d3501b600b806d00be01ec339823903762ad203dc05f012201b401a804b002e04c433986f500c601ec1c182f501322aac1158a9f1045024600b82390de602c434c407b802e018c33986f680db00d402f804b002e04fc036807b00c604c404886f30dee0e0c17a8098813b12543814099900e202c630853e8123017c11c813100da012c09f8017016228ec33186990cee00c417a8b35100d01ee02f8017047201bc058869a80df005c37a406d802e01b466686f480db00d400b806307a231ec10083b30122125437b86ff06660fe43814061802e1bf202fc035002e18bc00b805f009618b4031862900c218941e88c7b040218c41d980910c6612541fc861e80c3005c02f806d068a012c31680630c520e0c17a8be30556143421484f100c218cc5448afd04e20acc1624061802e10b4030406d802e017c0318629009618b41c18495074218d4318862f0b920a8c25a4063869e2c8a030c4950c69017e00b862680bb0abc058861280b7005c0b9404b892e00d612580e48067055404e8a270536222a00dc49501c9006624a861e8017005c3bb400186de017400f8019094e276c002888d0036030400080af140e00d4005401b86de0064253805d000a223400f89ab0176002c04081390bee081c00d8226801701741b78019094e002c002888c8017017400f836f0032129c4ed800b140e0004103400b86de0064253807d00ba007c0fa800b02520304563822712922604331813304de12fc27684ad098a016c07d400b80ba0dbc00c84a70016012c47c80dd0412039c0de8a9d0065012e00c836f094e017400f800b11f2016c25684df0096089c11d404b95961254037400180c2076c0608ac7129200044c04035810204e424a84970069006e04f849501b9006600f806d000a08e41b7805d003e0264134862301de0304040826901de323400c804b10ea064400d89ee8097060c0c088a9003711a41d78a80803309a40778073003205f40c1818110d6216c454800d08c2006c420401984d203bc0398235047227a443a89671282018c00c81910052043c09989ef093a118402589f08037043c0148235047207740c088ab10aa228416e807b00be006a077c9910302219204cc9db03022232037c05d175a1db454e406d800a2752034c00713a9017612e836f02d61254036806902d60a9c0a482110a72017455a88af000a110c0b181eb19110176153816b0292084429c806d00d209742f3801f103a056c2178431086610b41e78333014e26846448ac100de000c0d985df04ca07e44788443024e25ec50d899b128a01740778098829301a4002806d00d2052411a86fc82c701a4153801f1942058c0ad8333085a20720adc9f102fa056a0b1c06d00d2052655a80d1088607ac0a4415b93a6056c0f2819c80db01a4153806d0232098c0a4c1e50291056e4f8817f143d0526001800703a2271c037c33f0ce901a60b5825d003e01a40f581f303ca275455a806f092e2a040a4867501b23224211816308ea271c598824c829300fc0ea406f80d2007c0f289d5156a07ac06b801100160612034c2630886046406a834c803f14bc0378069003e07a40ad817715be129c4e58b8303a619dc11b85f302922674446865f000600140b8821f1262014c564417782b601bc034801f03d205dc5c181d30ce905de0ad806f00d2007c0f48177000606160e989c70ce905de037806902e205d40278057092a0e841ed8497061a099c439415b80de05c40ba8007009e015c24a83a107b6125c18680150aed01be5e5806f02b6007c0f48bcb0a5e2b7c253806f0326281c4fe867f0382003447c414993fa05245038b83070e061a037cbcb003e07a42978adf094e12f45c181d30cfd007e25e801f00de05dc5e5821b0d8905de0f4801f179614bc56f80070eda2232037c1e9003e2f2c2978adf031a1db4503401f80d201bc00f818d032228740b88175009e015c24a83db092e0c34439406983c612540348cb3041101be0c481770316061450e85d1142605d41fd8497105e2854144800900dd05de00381e91392063c4e8817713a605d44e4818f13a20fec001849703b2235441789cf08a208d436e4189910614bc133888c80df01bc44b818d0312283c0c989cc80df001c4e6818b030a291c5078b5d07f601ba1a6c0bd02e50d2600b8775046a1c7c05886ac81e710ac0fe80f2867f005c11a86cc866b27ac53283cd149908764f683cb149d0216042821c8603090c60b423381c606c411941bb82b22fea0ccc19902be0c0a0ccc15f0f7e2ef459081e103322c1c3df80e303750666180819901022f320ccc19902be3194394430182120c04058815d18a10c06180849701c90c06084849b033304240cc815f080a314209ac40102690bf66398abe846708cc5b442e9856a103a01cc0391952248a169c75b05a602c436342d787021eba169c01709650b4600b86c4856317fc00b82370d410abe00b8629046a17ea156c2cb14f20c1413d80130bc5096622081f114d6278a0dfc1bf018f0964063424b816204e2076c0ed04950aae1c18bbf18010a8e316862505f218d214bc2b5103d0a4e1f68726825b04b41d2425985560a64513423190e22542117c3670715) (ReplayFast.packedGroup 6 0x213a03fc03f00b210e401f8027005a12e401588e7048623d406f81b100421254046405980b201fa046c027005a00ac4738b71071e2444045c48d121901fe01f84b9005a009c01080fd11a200ac473824304d223d202cc021007e0b040088cc2804300fc01080e3162e08cc083807f1556038c25c80290056009c45e81ad00b21ed40838a9f01c6313c163405981c6041c58b82b70116046c284805900262aca045c0e3020e221458b402180421c2c44c802103321c82010c08d092a00fc014802700560d240108107117a2adc4608039043612e40148027038a0be415d830b1189008624a808d069200fc01680270056038405088e715da23d401081bd038a00e612985b4804300b40468349014200fc01380e10056239c57688f504d2234456380210072022a050c495169a022c0e8403986e2009c016802b007e239c0d78195115a038424a892300722a6c62f82e7121220fc150801511f9022e010803f01161ba406481af000e005405083550375022e0108acd115a00fc027820d0142107c373808b01260484088408b915a2b34373808b0221008601f8143009e0144387802108e60dd4106841f014100860a1870f00a2013c24a803f00420dd410680a1155e076c56380110026062c062820303ae0a1c43480ba83b700fc0508aaf00a2013c24a803902be05440eb8287168602ee20480ba83af0fa400b81708143075c0ea80110125008601f80e1004200b4013837311ea24340d281db0142083603f8a9a83b700b401388b503b30cb413f88fe834b094c2d54143807e0384010808d028611cc23b8373084210fc013802d0056239c0ed8027005a23d45ff813c828700fc24a80e1028601fc0d281d9084610840d782bb15350766013802b076a09040ec81d703aa109447288ef13ae0f3446b41d9876a09040168027035e107c54d837505da2b440ed88da834b00b4013802b087e0694473841b0459069615d874914fa07520a1c0e1011a125401f8143021600440ec80c9041a02c43ae8720811b00fc0a28313153206940708225062602341908015007108960a1808d021506960838b55023606920f9c02d03e616dc59b85be843f0dac120421b84a616a2100c029005a00ac2da85d511262bea0fcc029005612840fc8afb0b5907e62808029005a2bc20f9c029005a009c56c819109ea31a42e941eb805216e42ed85dd06da173a0e8c0e303a1079608e834108fa0d0c15e805516a5076e00b8a6a83a306f417a8029005a009c01581c50b6a2bec16484fb09cd0716014802d004e00ac56c84f5094206440e0cafb0b6506f6014802d005617042df8aff166e14942db84e901c62bec2d441bb804e00ac41d88e9054a238a0d9c06d003506762ce82350ae5064e5778afe81770904013802b0176067446b88d908920f1c46f40bb8482064c013802b11da112405d419d804e0f241e58907083a23920c9c02d004e14f446d4191805a009c0158ad915ee2bfa0c7c0170abd063639180b10d61062e21d865080db08dc0364189892e0182036c06d002e1a04053805f006a101437e406d82f6005c053806c830f2b5c2ae4185830a021e0438034830b2bcc01a4045808a02dc41a4145811a05120c1c077016d05160a28aa700690606334812f0d8105fe02784b0825b0d2c17d812c81d30c540744169850605a2063c225018d05f642a88a7065a22720bbc15b047208d431a417390c606044c7416786221e5a002c009000a0c7a0b2c3b305fa0cba0b1c49701c904d6058806281e70fbc079412b826a1eaa073c34b0691018e2ff8035092e17e401a8063184e17ea031c03502c20c9409580350bfa0bec60a80630556180407386028257006c01a85fd068e17ec44d84950c720c14339812b027e201a0b0c49502b5026e04d810a82b71a4c00b86a302b61b2c10b86b282b708dc3024155802e2ad20a4c0170f0104e6266823c826709543c241278b122bd2030c12700c21d1a098cb7713661eec1994127824e1d3424a8b9c824f1d341a484950e96005c37d8a570a92097c2a384fd085e049c3cc87450e22226c139872d1736059c345412797e21d2c03087470e9a1b4c1f68131085e190c0938c57049e282437d852d042a2ffc27e8b0302ca0f4c39641318036005c11b86fa80c31d1403083b50e9a0fdc5874061821e01843a2412784aa190a030c74d0c8e2fc43a583330e9a101403080f108821cb43a3842b07da09f434b8a5b06fa1ce45468ae90691043e34580fb802e08d437d40ef8ec202c404c86ca81cb005c07780e50d4d03be058870681cf10a40e240e5846a1d9a05dc7ed123d018e21682aa8037018c02d40198176006423e8611069e0c4400d861f01ca183c17c86190422186c25a837d07022e9c19e8615151a0cda072c61100320d3c58686188033006400d861f05f602ea00cc01b0c3e186424b8019187a12d430d406380c6186c3f5861880c7188430880e50c32101403140e58036187c072861705f630f425a4019892e0064073860f0c2e0bd46148613055610a421681c50665039e1d883f704021842072c4970c4102ee24b8616813308d4006409181621ca2036c2391569003600b806d0c6e1c143c58c83010a005c3b6825d001a05845fb400d802e335c36f876f0efa2b6c64d8671001a00c43fa406d814e00d2030c04b00c2017c11b861680c3)) (q (ReplayFast.packedGroup 6 0x148401084950b190086016802b15ba2bfc2c082b90b15006601680270056006407283810b5a12542da8ae709ae137428e84fb041e2b742d982b90b51006601f8019048200440148027005608fc27284db0042011c0e58be10bad008600e803f0042009c0158017092a097447080ff163e264c1cc89fa803300fc01080450072040400e80ff002200ac00b825d132624bc12e802b016a00641aa89fd092a0e5c02340198aa208d409a8018808b0074013802b007e071c470403f84aa005c129859c8073004401c803f005200ac1c1886f0b5500e61e28287003a008401c80ff038e12340158993008a27ec1cc80668073009c01588e5079a235c24684c111c1007600881b90042004400e8039083e12545a580ff176e1a9201cc011003a01fc24a804700422edc01388fb122a0bec01c401d8022008400e849513ea107c10c8305106e03aa00ec495003a0164008802118e200440238bb7004e01ac0458399009a1144226848911e501360238027009a00e41aa88cf0b2e06d2045c02700d60e5447888f908a200e2035c027091a23da00ec059083e004410c8021020203fc0228495008e2d2c046806b19aa0d54244801c80d703fc0808b6f0116024c244806b003b0074026408b872a24ac4cc808b0172000c4314093937230fc22882010072038457689aa811b107c10c849516962dbc1cc8397011a01340498c6f012e30fc49689590152022a04bc489090e2d6c21782408127024c244848716b62a2c12083ed0669024e06880170b8902361cb8399011a0d54102825d0a0902361cb839900d630fc496808b0166000c450408b8a9e07ec2ac406b8912000c2408801034e0904217815a80b3107c0088219004200fc03580ff008a12545a58059073209b450c405980b2080401c80e115da26ba035c02100d611f4008803f083e0864013807f122e0e541cc891b11a60d5408a859716a6091203fc01105be1254186804f036901ae013801104321fec008803f083e08645b780ff008a12545a5804d00b20e641cb8a630912121c5328b5b04820a1c10e4059937a00741ca8489138101361c185cc804300440108219002200840dc8021002200a4013802b083e0134463898d008a261c24a8b4b12fa114426985b4809b0084008804d00b2078403b883c80b300a40138059008a22fc13688b6808b0b7c0224059892a2062026c021083e00440148027009a23144c58067092a01645a58979089e262413689650206003c2448323130a07ec2474067802200fa026c021083e00445b78495008e013402cc20107060b1c2e6404d872a0be40268581106e0e042c2404d804e00ac57384d709b229c40fc895d05760b1c1f487e10ec5011e01480270056019a010c0110052009c015873f12e600844bb804d00b225bc24a804712e20e54033c0e50b0e177457d8ae515cd016616682df07fa1ec4211404d805600a44bb804d0bb610b424a85dc809b00a4015873f17a225bc1ca8971008f00a40158495091224a42268017007209744b54021805200ac4b9873f002210a417581df092a2c7c4b7804700423284222839512d6079c4b8803912d212242298928808f125439f8029005600fc5a58399072a25a44b1897100ce122443c892912d6114c01c4045859a01ac183403f8052009c01580e50b0e2bec27284db092a2b9c2ee4021805200b401580e50bb62bec57784128023013401f80450972009c016802b11ce004401088f516fa1c52010c02d008a009c01f802100b22442010c07f0042004401f80450972011c0168027121a022c0a280eb08ce3184468890907320d22045c03f004e00b402280110972047c47a804d0042047445a8047121a07640d2407f809a011401f82d5174a005407b4059808e022a026c021002200fc0228bb1097101160088021008a015c02a82eb04c20132022c0470022008401f804500b21cfc013802b023e23840468303165e01fc075408d8056009c39f811d116623ac1a081e511ca0cb40d2407f892a054406e4059807e1cfc00880590a06075202cc03f008e02ea022c0110042025c0228aed009b03ac023803f0052009c5e24045808e004404b803f0052009c02c8ab7178a1254026803f022a042c009804480b3008415e4047807e29a40108011007e011c07584b88023008401f8059092a01fc04680470021023624a807f0052009c015805501be22f40d882c2802300fc0108059092a01fc01480270056004445e88c7035a1d24464801704c61234460401180b200441218b2f002e12da008c059092a00440278c91060600540224011807e008402c849500fe004441a84271576004c004809b06062c846618093152a005c0468355184229ac01382a90462031c2c7408d804e14d42448739123a240c14d88428023125403f82cb0ace060c0088b2080ff00b4013802b05aa239c25c8419035a0c043e088f512220e340454059802e00fc013802d00fe00ac47381b109720c0447a80df004201641be8495071e07ac17181bd12120be412a85a680b301fc0168027007e243401588e7036212e418088f501be01645568021092a023405083551216123448882e5088224246108395021d028601087c303e609542d1407f8042005c05082a70579016603f805900420af401f84388143028416040bb804e00ac47788eb091a2382050cc7f167e) (ReplayFast.packedGroup 6 0x17c39d81b301e2016a02fc74300bb02c402e805f042e005c05880010d3a08dc031405f81620004355405d80021afa02dc0010d110166039814080170c14413800b00c100360068a3b00790136172810c808f00040aa4045864e11e201bc0ed007200dc4f04043823212da01fc36104ce09a44cb403d97b605aa006c401080605bc006403b950218ec5bc81410092096c124400d8076100c2008499000205ac006812b145e2cb4547818103ea06ac12886a88077003c2008403168e05aa01cc03901621cc201cc0010d7100de14f87d08023004403c402b88ea0212005c2fb0e2d00161538cc0800308d400084970019000600680050016085c0008017092a1dea005c00d02f6000400b849502ed00160068001002e0272000c00d0016005c000800506b6085c10880fb0dfe305437b831104f20c6a002c239006e0bec005805f07ee0004225817b002e016c3188673027e17bc60a812f00ba0d3c44d8005060a05d40b940018016005c000805f006e0fdc17d8039047218c41ab8c1506fa0e0402e802b08fa17aa01cc0e70c4d00060058001068a084403783f3002e0d243bc82fb068e07f4217877108b611f42948a7114ea2e5c5bd837d070207345e4400188960fcc00b8001060a0d2417d81fd0f960e0c3b883551041002e0bd82d1001600ec11c80170c5d00de00b82390c59000600b803700720d5401d8783089605ec00b82fb00de00045548aa10ed207f45188b93140d00ee00b82170df900e601b80170016085c03086f705f61bba01bc017006e2f041ad889b00c21bdc1088c150dfd00de225817b002e00dc1aa801f0dea3344000820900d2088201bc655002e1dc400b8349182a1de2018c497021d00b61c083850efd00ae00b82350df2026411c802b042e1dca015c017095500a603984d4804f0fbc20840218e3219bc00ec0310dad00660d881648023004400c801d002e15f200ec019002215ec05882350ad9006601e802700560074058803b004200740588019092a1662010cae709ba132456b8060803b00f400e8021025e00ec2ba40218032007401081fb02c1008600b801d0ae200f40148027005615bc12a825104de15cc2768aa9098a01f407a401d804e00ac0fb801d0042072200ec017007a0064097801c804300f426e84c90052009c07c401d846a125c2d140118022006401d8349002e168c0308237042e154a008c021002200b42b2801d031d00b60108037005200b456b84c30a022bc42ca403780422b5c261836f03f1008601c8021003200a4015803d15ae130c2508afb006e12542da89210bc100de014802b007200f456b84c309422bec26384f900420064008802d004e112c56c803f006e16bc1d98c5305e100fe2d489210b7500f6008855d0162156c00b82350abd00e601080190072248424b85d6807300640b18039007900ee24b8018807300a40158afb09d215344a782410032125c00c8061007e175a010c0190072010c0108039003200ec24a802900562bec2da403b807200ec016802b09ca139c29084c9082e09040228019007e178456b84990bad01160088599030e1264030403b8032004424a856a80730084008802d005600e401d85690326011201dc029005a00ac56b84c7098614842508aff038100e6010803b00710116008802900562bec2b0403b805a00ac57f852509d200640148afb02c500e60238018804300640088021007600e40228047892e176a022c02d00562bfc29184fb008a00b40138c18808b006424b85b8807301140c880390ac501162b485bf15ae2b5456e403b803200ec021c4950bd100ee01d803d807a006201fc15d06d500f624a84970bb900ee00c8011092a15ac01cc02d00562b5c263852108290086010847306262e042e1402180420df400c8497092a004401d802d005600f459c8afe804300640088497092a00ec01c8021007b15a42ed8ad7098629c4167803c8073006424a8497007200ea01ec0170b4900ee00c8011005a00ac2f48cc9098e14842f0841702be087a01cc3750032004424b80210ad2176c0978ad70706130c26585cb14e2145423e82fb025a0e942ab834517d60ce42e385a5151a0fc409840218032125c24a802d00562bfc5c3842d0a3e14ac01080190022125c0218495004e00e416c8277002a004c58c872080730bcc18485d908b209ac46940218086301c13a803d05fd004600880198b3602c404c85788023125c00c80110b2a005c00c80610b1e007612a8029005a2bc425d8bf8803300641098a728023006453680190022036401d80610af600b4013802b092a166457384dd09f62b642c94019802e0064008802d004e00ac12e801d0afe167412a89f911ea12542da81fb140a078459e401d8022006412e8029005a009c0158afb04a61394274897f11ea136c2a680ff134e00e412b8021003900e6014802b15f613a42a684e70a0e00b41be80390b462bc428b85a1159a167a01cc37d005200ac57d84e90a9a139c28384e509b600b401c858715e230342c28acd0b0500e6013802b04da072200cc01700320df4014802b007202c4269819c807300641be80290056134c2c84021892a2b9c2d3401d805200ac269857e803300ac00e80190042005c12e859d04aa27fa010c0190056007412981c713fd00660088029005600642c3857f07022bec2c284e509f2))) (q (q (ReplayFast.packedGroup 6 0x5c105835b0126012c30e8a310e6a0a9c29c842f14c5012e0498347009500c600b80070dea002c24b800b009e0d6c00b80030152082c0268093045e00b4001804f14be292c14c80231145000e00580070062002c003805b0126006400b804f00060d6c1c983470706187452f826704d228544dc811b00b1006600086868007002c1ad80930106304c29a80190006306a02ec0390f0a01741a383a280bf002c02780070c821c9c049835b009a1cd413e8a49068e062202dc0010d090156000818c80a7002c0038030809f001c0d9402b80aa014402b82e300550136049828280971bdc39a803904aa21da022c00b092a002c3db87a902b603c4322403580da18e2019c007008d00be17d86ce8057127c022401f98720c12003c017001e001c0498349001600040588007003e018c24a815b09de0fac049803505f600ac1fb86410d6100ae00080b1000e024c357401f8162001c049823700f5001e026800b001e00bc0ff800b003e336401a802f00aa0a14019800709120a3a003c007014a002c24a802a807b1254005402b8016001c08b805500a6007c1418cd90056085c0008035001e02c40ad89f501ba111c019891308120ee44ce807e803f002c00f802b042e001c2e28001006a003c058849519b200bc02a8125022e27d406e804f00b6017c13f827b007a012c0a7403d80aa00f202fc03500d5016e005847b07ee0bba027c00b0056085c1388a6701620004357403d807a016c5f78c1c805f0294003402b8146001a00fc0b1000e05c402980a4800f002c00080b100de018c03e8007003e05c40ba805703e200ac13f848914b1001e00580b1000201bc031807d03d2021401a800f068a017c02780530132078c0408141135a265449c80d5092a0ca400381d3005d02060408cc51339021600581290002003c10b8cd9019e020403fc07f069101f601a87fd001602c4000806f00c6085c01a807d0452204203fc0b1025e199203ec0010d3501be66c8035001e029c05780ab015a04fc047835e80bf02c40b8405d80720e0c3c2404d86de0972025c0b1070a0e0435b403586de005c058805c804f03a43ff40218912002a00ec03f0516081a007c49700170214037800f16e6002c007c08900421264007801d05ee03ba00ec0270e31003e0138719006a0074007403580be19ba007c6d70042126400781fb01dd003e013802109320214007807d16b21fdc3f98ac502ad0086007802700be021403e8b590e32018401082f5012a2ac43fb402780de0214007807d010e2c52007c06f006a009c0848085012601bc24c81b7045e1cdc38c802101161fe40078c0e804f01341f5803500de021404987370e321d84013807f00be2844544802100960232026c6d7009a0b4c04e808501261cdc3b08385061e2e5a04ec08501261cdc01a804d0e32022e0428093093206dc11782d3011630bc03f408b80de0b4c042809310a609f440d404d806a1b5c037808501261cdc38c8385013a1d840fd802700fe017c026802114221fcc3fc808b03da14ea04ec08501261cdc1c2806f09320fd4117882c806b021403780010d2a103401a4089813a0222054c07d0661027656d8084811302140498035000202c4551808902921aa40a3809d00fa025c626834503021554360409d810a024c35e80db0cd1026e1a3861c8133014c275406780ce0c12049c85f030902461348a2880bf0214037810900be126a042c091010902363fb804d8ec20bdc38c404b811a024c04c82750012004c36d8a7700960fac61d835916ce11bc06b804d07bd026601a809301360264329409b81260c64329409981260c5c6048304812701bc5ea808d8126023204ac66f004204bc3f84093892a024c4fa87d3013a088c04c8a7b07d602a40508095013614fc05280ed0f99025604e809901261f4c15689f505e60d1418b834f06b614fc3e68079070a1a4404a86588153095404e40a18bce0a9c186409d8132024c24a80170fa61e2204dc4ef08fa059a04cc44b01260c1413983ed07e61b0c058874e812f01f418e4093892e023613c806e808b01f403c403d807a011202dc37700b501161bc805a807b0ae402d401f802e007a00cc0cd16a10036036861e80171d5400687610032002a013c2b5070a049a00cccb702d5002e169803d008a112c00c807f0882002c34a842f08961f5c0798027042a1c12005c2d300fe10bc38c800b0e6e0da402d808d0a922e5c1be872902a62ba45f482b305ee2e62046c51b08bd002e03f82d3085e112c38c808d0e521b84005408d80b60b0414b403d8e52024c01e8313011a2a9401a408d807a01140a582be807b1c3402d8729007a1d840468061008a1c6436d82530e6e0ba41c280db00fe124c337854502721f52022c093008a1ca2049c03d09350236046807f076632bc394408d8e521f1438c82fb05ae0fac6208c7b00dd022e01087f6808b213401a4025808a022c01285e481170f1c0e14045808a17941948a54804b053419483c914a5000e00180250186042a042c0010d6901fe00086c901620cca03ec31300b501e61ba805a80df0b44058875480d7280413689a280d3097401b87650cce1dac1bf89e680cf1c941708c3680bf04ec01a405d8002129a02dc05d00be12543a0805b0e56019c39e8497182a0182033c06700be084439d40678366017c1ad871c80b7) (ReplayFast.packedGroup 5 0xcac0be402d802e00341538007002201bc0268093010e00f4179887f037e1e3417d800f026500460498087000e0044021872e8057099c00b800d000600ac049802507d604a4037845d001e14cc288852914e200b45cb805c802301bc026800d007a005c1538a290022000c1d482e514a2123452a4011804a01bc0268017001a01141538a29000e01b404982db006a003c555808301a6025c0cf819b045e004201ac00f0c750036007806f006a0134049800d010e00f40038ba1153e000c02b8a5101520e1425240578126012643f8028808b024c1b24035807a001c0078ba10006018417d87268053018417d8758801b003404380070052000c01a8043801e00ee1a38060806b029c0bd872f0126003c03082fb0089003600b803d006a003c5d080030b2e04fc0378093010e00ec0bc800d0182041201dc0e70cae0bec322400d8076001c113806d1996003201ac06f007a001c1428029006a003c2cb863f0086046408b801702f2089c03686290c6218d4017862c8087165c037867905ce15dc00b8179002a068201cc00910b900d6014803d0072003c01a403b8bce2b0a01ac003000e1bb401a4039801e04fa014c03d001e2e82012c03d001e00945558ba1001e0094555807d00de05a4142800902d90096012803908de01ec03e800f00de00f401d8169124a27d429f8075174200a402b82e502f201a201dc03908de021c0038064805327d429f830d05be01e2012c00f00f600e42388025005201bc1248247022a29ac0e7802305cd00a612e85e7054e2cec02180490e0200ea012c03908da01ec0078073004a09742f382a7167622e45d5402580e6013c01c847100f601f4037803d004a091c1248a6b0b8a045466381a3032e00a2039c04f007211b403d806f007a0a3412c8023034d009603d807d001e01bc01e808903da065c03984af153e02941428024811301ec03e808906ca331c0274089800e013c01c846f010e06a4032c0cb063a1c82008c22714a227944a98a131266044c0ee80650021021e025803908da2c3a012c25d004902160008084806f2f3c01b8a270516288a01bc29d05222882012c0370ed61d9401289e680d30294034408582b60bec0874081801e0c1203fc01d00d5002e1b5800a80fb2c8c005407b9072002a037cc1f0015018e4f9800a80bf0d54005405988fa002a02ac47b0015012e202800a8073122c005403186b6002a001c039009e000c018825500960154003803d0526017a025c00b000e307c6108497068a1c6c30e83488073002c0188003009e001c049820b04aa012c01c849701360182025c00b000e0624005803104aa001c0278003092a)) (q (ReplayFast.packedGroup 4 0x250c49e4023800e1cba00dc03d000a000c00789f5014900560028003001a00f400a8b8f001e27d200ac009014600341038005000601bc492803f0532021c05e864d0656250c4254009800a000c01e8081000a000c03b801500c60b7c0048816802b0014001800d007a001c00789f5171e029405e801a800b0014049800f06920bec01e8017002a021c12a8788802b005403780250502008a012c00f05e60034003802305da0e6c030402385e606fc0048036802b001400381b3002e0bcc03782a703de0a0464584b7002a008c2bb4015802a18aa002c017001a01bc01e8007004a003c030802905e60bec39a827d068e0e0c016800504d200aa002c2a7000a13fa016c9b70b6226fa015c0370b620e6a012c08700de00f4003800f0092001c043800d001e01bc0128283136e024400b800d000e06cc0048122804b00ec397400d801a021c008c0070e4100360078017008a0034153802b0022024c0128087000e2aac016809701a608bc0cd872f044e0c9c4ee402d9556020c31d402b805600e4016402b802e011400682a7002201bc0268093010e00f4003829500061cbc1d4827d01da00ac3c6402d802e01140088093010e00f4003802d10aa0a44001872f07520c9c42b402d802e0114008806f009a024c043803d000e00b400183a90e5e) (q (ReplayFast.packedGroup 3 0x1a3a002c005000e00f40078009001e00f40068005000e0064029808507060d1c00189f5014214fc5d9400d81260014003805a80132e4c0428002800b005c01e8009000a000c00780a080130014001806f007a002400789f5003629ec00a809f001a004c589401b801200f40028003001e0c144fa807d00b2024c006806f0036007402882e3016e0ce400f813d051e067c03f401f88ee0104013401d800a000c006803d147a0c34103801d007e01c4035829907b1006e1708a8d003d005602c8137150a0cea004c00500060054038803d0012003c5424009800a000c006806f124a002401f8207010e006c011832b064e) (ReplayFast.packedGroup 2 0x5c000800302b2000c005800100962dac05f400380220014018804e8003003c003810f0002002401e8055001e00140ad82fb000605fc019805f001a019c0b883e30a8610f43e0400d80420012004c00f000a0d140038001008e043c004805f003200f4017815a800b005c00240098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17212 : (runProg 6 (evenMask 217) (s17212,get4 s17212 0) p17212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h58 h63 h64 h66 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u61 := (R u58 (R u57 Z2934 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s17212 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u58 Z6273 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1212,Z7697,Z1212,Z1212⟩,Z2703,Z4763⟩,⟨⟨Z478,Z6834,Z478,Z478⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R u121 Z3058 121),(R Z5073 u26 26)⟩,⟨⟨Z683,Z7018,Z683,Z683⟩,Z2071,Z3733,(R Z5323 u26 26)⟩,⟨⟨(R u28 Z978 28),Z7366,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u63 Z2404 63),Z4211,(R Z5479 u60 60)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R u58 Z6673 58),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7769,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4797 u26 26) u60 60)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z6874,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u36 Z1831 36),Z3322,(R Z5096 u50 50)⟩,⟨⟨(R u71 Z746 71),Z7044,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2187 u110 110) u122 122),Z3806,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨(R Z1017 u92 92),Z7443,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R Z2478 u46 46) u64 64),Z4339,(R Z5750 u60 60)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z6727,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z7801,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R Z2872 u127 127),(R Z4861 u42 42)⟩,⟨⟨Z573,Z6923,Z573,Z573⟩,(R (R Z1922 u69 69) u97 97),Z3443,(R Z5176 u60 60)⟩,⟨⟨(R Z808 u96 96),Z7223,(R Z808 u96 96),(R Z808 u96 96)⟩,Z2240,Z3880,(R Z5394 u26 26)⟩,⟨⟨Z1079,Z7485,Z1079,Z1079⟩,(R (R Z2611 u118 118) u122 122),Z4543,(R Z5790 u50 50)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6786,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7844,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2911,(R Z4905 u26 26)⟩,⟨⟨Z629,Z6973,Z629,Z629⟩,(R u71 Z2010 71),Z3589,(R Z5268 u42 42)⟩,⟨⟨(R u66 Z910 66),Z7294,(R u66 Z910 66),(R u66 Z910 66)⟩,(R Z2292 u100 100),Z4067,(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R u71 Z1158 71),Z7604,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2661,(R Z4683 u50 50),(R Z5850 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u58 Z6333 58),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z1230 u96 96),Z7702,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2715 u100 100),(R Z4774 u42 42)⟩,⟨⟨Z482,Z6849,Z482,Z482⟩,(R u36 Z1819 36),(R u128 Z3114 128),(R Z5080 u26 26)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7022,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z2079 u100 100),Z3756,(R (R Z5334 u26 26) u50 50)⟩,⟨⟨(R u28 Z984 28),Z7390,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2440,Z4235,(R Z5496 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u58 Z6689 58),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1349 28),Z7778,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2825,Z4804⟩,⟨⟨Z547,Z6879,Z547,Z547⟩,(R u36 Z1835 36),Z3352,(R Z5113 u60 60)⟩,⟨⟨Z758,Z7069,Z758,Z758⟩,Z2196,Z3826,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R Z1022 u92 92),Z7456,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2489,Z4379,(R Z5758 u42 42)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6739,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7823,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2877 u127 127),Z4868⟩,⟨⟨Z581,Z6931,Z581,Z581⟩,(R (R Z1948 u46 46) u54 54),Z3456,(R Z5188 u60 60)⟩,⟨⟨(R u1 Z817 1),Z7261,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z2251 36),Z3884,(R Z5399 u26 26)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7518,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2620,Z4603,Z5799⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6795,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 (R u28 Z1612 28) 32),Z2923,(R Z4919 u60 60)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z6978,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u71 Z2018 71),Z3596,(R (R Z5275 u42 42) u60 60)⟩,⟨⟨Z938,Z7332,Z938,Z938⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z4107,(R Z5425 u50 50)⟩,⟨⟨(R u71 Z1167 71),Z7623,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2665,Z4711,(R Z5864 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u58 Z6413 58),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u121 Z1265 121),Z7713,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z4789 u26 26) u42 42)⟩,⟨⟨(R u66 Z486 66),Z6854,(R u66 Z486 66),(R u66 Z486 66)⟩,(R u36 Z1823 36),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z5084 u26 26)⟩,⟨⟨(R u7 Z720 7),Z7026,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2112 121),Z3762,(R Z5366 u26 26)⟩,⟨⟨(R u28 Z990 28),Z7419,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2452 u127 127),(R Z4259 u26 26),Z5533⟩⟩,⟨⟨⟨Z267,(R u58 Z6709 58),Z267,Z267⟩,⟨(R Z1391 u92 92),Z7787,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u63 Z2833 63),Z4808⟩,⟨⟨(R u28 Z556 28),Z6888,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u36 Z1839 36),Z3375,(R Z5152 u42 42)⟩,⟨⟨(R u32 Z777 32),Z7141,(R u32 Z777 32),(R u32 Z777 32)⟩,(R (R Z2212 u41 41) u59 59),Z3830,(R Z5385 u26 26)⟩,⟨⟨Z1058,Z7461,Z1058,Z1058⟩,(R u121 Z2535 121),Z4403,(R (R Z5772 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6757,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1554 32),Z7827,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2888,Z4876⟩,⟨⟨(R Z595 u92 92),Z6940,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1971 u110 110) u118 118),Z3489,(R Z5199 u26 26)⟩,⟨⟨(R u66 Z902 66),Z7273,(R u66 Z902 66),(R u66 Z902 66)⟩,Z2272,Z3991,(R (R Z5404 u26 26) u50 50)⟩,⟨⟨(R Z1123 u94 94),Z7562,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2635 u49 49) u59 59),Z4631,(R Z5817 u50 50)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z6811,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1712,(R u121 Z2957 121),(R Z4964 u60 60)⟩,⟨⟨Z657,Z6988,Z657,Z657⟩,(R u71 Z2023 71),Z3620,(R Z5310 u60 60)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z7339,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z2336,Z4131,(R Z5464 u42 42)⟩,⟨⟨(R u71 Z1174 71),Z7629,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u36 Z2676 36),(R Z4745 u50 50),(R u58 Z6041 58)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 Z6585 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,Z7726,Z1322,Z1322⟩,Z2757,(R (R Z4793 u26 26) u50 50)⟩,⟨⟨Z515,Z6861,Z515,Z515⟩,(R u36 Z1827 36),(R u128 (R u126 Z3304 126) 128),Z5091⟩,⟨⟨(R u71 Z739 71),Z7031,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2177,Z3787,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨Z1003,Z7439,Z1003,Z1003⟩,Z2463,(R Z4303 u26 26),Z5720⟩⟩,⟨⟨⟨Z287,Z6717,Z287,Z287⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7793,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2854,Z4852⟩,⟨⟨Z561,Z6918,Z561,Z561⟩,Z1905,Z3386,Z5160⟩,⟨⟨Z795,Z7193,Z795,Z795⟩,Z2236,Z3861,(R Z5390 u26 26)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z7479,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2602,Z4527,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6764,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1590,Z7831,Z1590,Z1590⟩,(R (R Z2902 u54 54) u64 64),Z4886⟩,⟨⟨Z599,Z6964,Z599,Z599⟩,(R (R Z1976 u110 110) u118 118),Z3528,Z5208⟩,⟨⟨(R u66 Z906 66),Z7283,(R u66 Z906 66),(R u66 Z906 66)⟩,Z2281,Z4039,(R Z5409 u26 26)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7598,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2646,Z4655,(R Z5825 u50 50)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6816,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u66 Z1758 66),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5063 u42 42)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7005,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z2044,Z3675,(R Z5319 u26 26)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z7348,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R (R Z2345 u110 110) u125 125),(R Z4183 u60 60),(R Z5468 u42 42)⟩,⟨⟨Z1195,Z7654,Z1195,Z1195⟩,Z2696,(R Z4758 u42 42),(R u58 Z6089 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u58 Z6289 58),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1220,Z7698,Z1220,Z1220⟩,Z2705,Z4764⟩,⟨⟨Z479,Z6835,Z479,Z479⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),(R u121 Z3059 121),(R Z5077 u26 26)⟩,⟨⟨Z689,Z7019,Z689,Z689⟩,Z2072,Z3735,(R Z5324 u26 26)⟩,⟨⟨(R u28 Z979 28),Z7387,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u63 Z2407 63),Z4219,(R Z5488 u50 50)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R u58 Z6677 58),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1341,Z7771,Z1341,Z1341⟩,(R (R Z2767 u118 118) u125 125),Z4799⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z6875,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R u36 Z1832 36),Z3335,Z5099⟩,⟨⟨(R u71 Z748 71),Z7054,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2188 u110 110) u122 122),Z3808,(R (R Z5377 u26 26) u42 42)⟩,⟨⟨(R Z1018 u92 92),Z7453,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2479 u64 64),Z4343,(R Z5754 u42 42)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z6728,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1487,Z7808,Z1487,Z1487⟩,(R Z2873 u127 127),(R (R Z4862 u42 42) u50 50)⟩,⟨⟨Z574,Z6926,Z574,Z574⟩,(R (R Z1923 u69 69) u97 97),Z3451,(R Z5178 u50 50)⟩,⟨⟨(R Z809 u96 96),Z7239,(R Z809 u96 96),(R Z809 u96 96)⟩,Z2241,Z3881,(R (R Z5395 u26 26) u60 60)⟩,⟨⟨Z1082,Z7488,Z1082,Z1082⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4567 u42 42) u50 50),Z5793⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6788,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7845,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2914,Z4906⟩,⟨⟨Z635,Z6974,Z635,Z635⟩,(R u71 Z2012 71),Z3591,(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R Z912 u81 81),Z7295,(R Z912 u81 81),(R Z912 u81 81)⟩,(R Z2293 u100 100),Z4079,(R Z5421 u42 42)⟩,⟨⟨(R u71 Z1161 71),Z7613,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2662,Z4695,(R Z5854 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u58 Z6337 58),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1232 u96 96),Z7705,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2717 u100 100),(R Z4778 u50 50)⟩,⟨⟨(R u66 Z483 66),Z6851,(R u66 Z483 66),(R u66 Z483 66)⟩,(R u36 Z1820 36),(R (R Z3121 u92 92) u122 122),(R Z5081 u26 26)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7023,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z2080,Z3758,(R Z5336 u26 26)⟩,⟨⟨(R u28 Z985 28),Z7391,(R u28 Z985 28),(R u28 Z985 28)⟩,(R Z2448 u127 127),Z4239,(R (R Z5497 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u58 Z6697 58),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1388 u92 92),Z7779,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2826,Z4805⟩,⟨⟨(R u28 Z549 28),Z6880,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u36 Z1836 36),Z3353,(R Z5149 u42 42)⟩,⟨⟨(R u32 Z770 32),Z7077,(R u32 Z770 32),(R u32 Z770 32)⟩,Z2198,Z3827,(R Z5382 u26 26)⟩,⟨⟨Z1023,Z7457,Z1023,Z1023⟩,(R u128 Z2497 128),Z4387,(R (R Z5759 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6749,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7824,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2878,Z4869⟩,⟨⟨Z583,Z6932,Z583,Z583⟩,Z1951,Z3458,(R Z5190 u60 60)⟩,⟨⟨Z864,Z7262,Z864,Z864⟩,(R u36 Z2260 36),Z3885,(R Z5400 u26 26)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7535,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2623,Z4607,(R Z5800 u60 60)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6802,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u32 Z1614 32),(R u128 Z2924 128),(R (R Z4942 u26 26) u42 42)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z6979,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u71 Z2019 71),Z3614,Z5282⟩,⟨⟨Z948,Z7334,Z948,Z948⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z4111,Z5426⟩,⟨⟨(R u71 Z1169 71),Z7625,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2666,Z4733,(R Z5866 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u58 Z6513 58),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u121 Z1268 121),Z7714,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2743 u54 54) u61 61),(R Z4790 u26 26)⟩,⟨⟨Z493,Z6856,Z493,Z493⟩,(R u36 Z1824 36),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z5085 u26 26)⟩,⟨⟨(R u7 Z725 7),Z7027,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2115 121),Z3763,(R (R Z5367 u26 26) u50 50)⟩,⟨⟨Z997,Z7425,Z997,Z997⟩,Z2454,(R Z4271 u26 26),(R Z5566 u50 50)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z6713,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1392 u92 92),Z7788,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u63 Z2834 63),Z4809⟩,⟨⟨Z557,Z6905,Z557,Z557⟩,Z1871,Z3382,(R Z5154 u42 42)⟩,⟨⟨Z780,Z7154,Z780,Z780⟩,Z2220,Z3831,(R Z5386 u26 26)⟩,⟨⟨Z1064,Z7463,Z1064,Z1064⟩,(R u121 Z2538 121),Z4407,(R (R Z5774 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6759,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7828,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2897,(R Z4877 u50 50)⟩,⟨⟨(R Z596 u92 92),Z6945,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1973 u118 118),Z3498,(R Z5201 u26 26)⟩,⟨⟨Z903,Z7274,Z903,Z903⟩,Z2275,Z4023,(R (R Z5405 u26 26) u50 50)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7563,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2638 u59 59),Z4635,Z5820⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6813,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1755,(R u121 Z2961 121),(R Z5036 u50 50)⟩,⟨⟨Z663,Z6990,Z663,Z663⟩,Z2030,Z3654,(R Z5316 u26 26)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z7340,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z2339,Z4135,(R Z5465 u42 42)⟩,⟨⟨(R u71 Z1175 71),Z7630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u36 Z2685 36),Z4751,(R u58 Z6057 58)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 Z6641 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7727,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2758,(R Z4794 u26 26)⟩,⟨⟨Z525,Z6864,Z525,Z525⟩,(R u36 Z1828 36),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z5092 u42 42)⟩,⟨⟨(R u71 Z740 71),Z7033,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z2183 u110 110) u122 122),Z3789,(R (R Z5373 u26 26) u42 42)⟩,⟨⟨Z1006,Z7440,Z1006,Z1006⟩,Z2472,(R (R Z4307 u26 26) u60 60),(R Z5732 u50 50)⟩⟩,⟨⟨⟨Z288,Z6719,Z288,Z288⟩,⟨(R (R u28 (R Z1418 u26 26) 28) u60 60),Z7796,(R (R u28 (R Z1418 u26 26) 28) u60 60),(R (R u28 (R Z1418 u26 26) 28) u60 60)⟩,Z2855,(R Z4853 u50 50)⟩,⟨⟨(R u28 Z563 28),Z6919,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1911,Z3422,Z5162⟩,⟨⟨Z797,Z7198,Z797,Z797⟩,Z2237,Z3866,(R (R Z5391 u26 26) u50 50)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z7481,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R (R Z2607 u118 118) u122 122),(R Z4531 u50 50),(R Z5779 u42 42)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6775,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1591,Z7832,Z1591,Z1591⟩,(R Z2903 u64 64),(R Z4887 u60 60)⟩,⟨⟨Z609,Z6965,Z609,Z609⟩,Z1977,Z3531,(R Z5212 u42 42)⟩,⟨⟨(R u66 Z907 66),Z7288,(R u66 Z907 66),(R u66 Z907 66)⟩,Z2284,Z4051,(R (R Z5410 u26 26) u60 60)⟩,⟨⟨(R u7 Z1135 7),Z7601,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2649,Z4659,(R Z5838 u50 50)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6818,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1759 u97 97) u100 100),(R u121 Z3046 121),Z5064⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7006,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u36 Z2047 36),Z3677,(R Z5320 u26 26)⟩,⟨⟨Z970,Z7349,Z970,Z970⟩,(R (R Z2346 u110 110) u125 125),(R Z4191 u26 26),(R Z5470 u42 42)⟩,⟨⟨(R u32 Z1197 32),Z7655,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2697,Z4759,(R u58 Z6097 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u58 Z6321 58),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1221,Z7699,Z1221,Z1221⟩,Z2707,Z4765⟩,⟨⟨(R u66 Z480 66),Z6837,(R u66 Z480 66),(R u66 Z480 66)⟩,(R (R Z1816 u67 67) u100 100),(R u121 Z3060 121),(R (R Z5078 u26 26) u42 42)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7020,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R Z2077 u100 100),Z3738,(R (R Z5325 u26 26) u60 60)⟩,⟨⟨(R u28 Z981 28),Z7388,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u63 Z2413 63),Z4223,Z5489⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R u58 Z6681 58),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u28 Z1346 28),Z7772,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2769 u118 118) u125 125),Z4802⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z6876,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R u36 Z1833 36),Z3341,(R Z5100 u60 60)⟩,⟨⟨(R u71 Z749 71),Z7055,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2189,Z3809,(R (R Z5378 u26 26) u42 42)⟩,⟨⟨(R Z1020 u92 92),Z7454,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R (R Z2480 u46 46) u64 64),Z4355,(R (R Z5755 u42 42) u50 50)⟩⟩,⟨⟨⟨Z293,Z6732,Z293,Z293⟩,⟨Z1490,Z7810,Z1490,Z1490⟩,(R Z2875 u127 127),(R Z4865 u42 42)⟩,⟨⟨Z576,Z6927,Z576,Z576⟩,(R (R Z1945 u46 46) u54 54),Z3452,(R (R Z5181 u50 50) u60 60)⟩,⟨⟨(R Z810 u96 96),Z7244,(R Z810 u96 96),(R Z810 u96 96)⟩,Z2242,Z3882,(R (R Z5397 u26 26) u50 50)⟩,⟨⟨Z1088,Z7498,Z1088,Z1088⟩,Z2613,(R Z4571 u42 42),(R Z5794 u60 60)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6789,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1605 u127 127),Z7848,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u128 Z2921 128),(R Z4911 u42 42)⟩,⟨⟨Z641,Z6975,Z641,Z641⟩,(R u71 Z2013 71),Z3594,(R Z5272 u42 42)⟩,⟨⟨Z917,Z7302,Z917,Z917⟩,(R Z2294 u100 100),Z4091,Z5422⟩,⟨⟨(R u71 Z1163 71),Z7614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2663,Z4699,(R (R Z5855 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u58 Z6341 58),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z1233 u96 96),Z7707,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2718 u100 100),(R Z4784 u26 26)⟩,⟨⟨(R u66 Z484 66),Z6852,(R u66 Z484 66),(R u66 Z484 66)⟩,(R u36 Z1821 36),(R u63 Z3231 63),(R (R Z5082 u26 26) u50 50)⟩,⟨⟨(R u7 Z716 7),Z7024,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2081 u100 100),Z3759,(R (R Z5338 u26 26) u60 60)⟩,⟨⟨(R u28 Z987 28),Z7396,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2450 u127 127),Z4243,Z5500⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u58 Z6701 58),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1389 u92 92),Z7780,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u63 Z2827 63),Z4806⟩,⟨⟨(R u28 Z552 28),Z6883,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u36 Z1837 36),Z3355,(R Z5150 u42 42)⟩,⟨⟨Z771,Z7078,Z771,Z771⟩,Z2207,Z3828,(R Z5383 u26 26)⟩,⟨⟨Z1051,Z7458,Z1051,Z1051⟩,(R u128 Z2499 128),Z4391,(R (R Z5762 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6755,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7825,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2884,(R Z4870 u50 50)⟩,⟨⟨Z590,Z6933,Z590,Z590⟩,Z1954,Z3469,(R Z5193 u26 26)⟩,⟨⟨(R (R Z887 u2 2) u50 50),Z7265,(R (R Z887 u2 2) u50 50),(R (R Z887 u2 2) u50 50)⟩,Z2269,Z3886,(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7542,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2632,Z4611,(R Z5804 u50 50)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6803,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 (R u28 Z1623 28) 32),(R u121 Z2955 121),(R Z4945 u26 26)⟩,⟨⟨Z653,Z6980,Z653,Z653⟩,(R u71 Z2021 71),Z3615,(R Z5286 u50 50)⟩,⟨⟨Z950,Z7337,Z950,Z950⟩,(R (R Z2319 u46 46) u61 61),Z4123,(R Z5429 u60 60)⟩,⟨⟨(R u71 Z1171 71),Z7626,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u36 Z2672 36),(R Z4735 u26 26),(R Z5869 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u58 Z6521 58),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u121 Z1274 121),Z7723,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z4791 u26 26)⟩,⟨⟨Z503,Z6858,Z503,Z503⟩,(R u36 Z1825 36),(R u128 (R u126 Z3301 126) 128),(R (R Z5086 u26 26) u60 60)⟩,⟨⟨(R u71 Z733 71),Z7028,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u121 Z2121 121),Z3764,(R Z5369 u26 26)⟩,⟨⟨Z1000,Z7435,Z1000,Z1000⟩,Z2459,(R Z4283 u26 26),(R (R Z5575 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z6715,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7789,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u63 Z2836 63),Z4810⟩,⟨⟨(R u28 Z558 28),Z6911,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1879,Z3384,(R (R Z5155 u42 42) u60 60)⟩,⟨⟨Z785,Z7163,Z785,Z785⟩,Z2224,Z3832,(R Z5387 u26 26)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z7469,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u121 Z2544 121),Z4411,(R (R Z5775 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6760,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7829,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R (R Z2899 u54 54) u64 64),(R Z4881 u60 60)⟩,⟨⟨(R Z597 u92 92),Z6955,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1974 u110 110) u118 118),Z3505,(R Z5205 u26 26)⟩,⟨⟨(R u66 Z904 66),Z7276,(R u66 Z904 66),(R u66 Z904 66)⟩,Z2278,Z4031,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7584,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2643,Z4639,(R Z5821 u60 60)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z6814,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u66 Z1756 66),(R u121 Z2962 121),(R Z5057 u26 26)⟩,⟨⟨(R Z673 u30 30),Z7003,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u36 Z2041 36),Z3671,(R (R Z5317 u26 26) u42 42)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z7341,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R (R Z2342 u110 110) u125 125),Z4163,(R Z5466 u42 42)⟩,⟨⟨Z1182,Z7631,Z1182,Z1182⟩,Z2693,(R Z4752 u26 26),(R u58 Z6065 58)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u58 Z6661 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7728,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2761,(R Z4795 u26 26)⟩,⟨⟨Z529,Z6865,Z529,Z529⟩,(R u36 Z1829 36),Z3318,Z5094⟩,⟨⟨(R u71 Z742 71),Z7034,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2185 u110 110) u122 122),Z3801,(R (R Z5374 u26 26) u42 42)⟩,⟨⟨Z1008,Z7441,Z1008,Z1008⟩,(R (R Z2475 u46 46) u64 64),Z4315,(R Z5736 u60 60)⟩⟩,⟨⟨⟨Z289,Z6720,Z289,Z289⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7798,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,Z2863,Z4856⟩,⟨⟨(R u28 Z565 28),Z6920,(R u28 Z565 28),(R u28 Z565 28)⟩,(R (R Z1919 u69 69) u97 97),Z3425,(R Z5163 u60 60)⟩,⟨⟨(R Z805 u96 96),Z7199,(R Z805 u96 96),(R Z805 u96 96)⟩,Z2238,Z3868,(R Z5392 u26 26)⟩,⟨⟨Z1076,Z7482,Z1076,Z1076⟩,(R (R Z2608 u118 118) u122 122),Z4535,(R Z5780 u42 42)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6784,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7837,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4892 u50 50) u60 60)⟩,⟨⟨Z621,Z6969,Z621,Z621⟩,(R u7 Z1987 7),Z3533,Z5219⟩,⟨⟨Z908,Z7289,Z908,Z908⟩,(R Z2289 u100 100),(R Z4059 u26 26),(R Z5412 u26 26)⟩,⟨⟨(R u7 Z1146 7),Z7602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2658,Z4663,(R Z5840 u50 50)⟩⟩,⟨⟨⟨Z440,Z6831,Z440,Z440⟩,(R u36 Z1773 36),(R u121 Z3047 121),Z5068⟩,⟨⟨Z679,Z7010,Z679,Z679⟩,Z2058,Z3719,(R (R Z5321 u26 26) u50 50)⟩,⟨⟨(R u28 Z972 28),Z7350,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2401,Z4195,(R (R Z5471 u42 42) u60 60)⟩,⟨⟨(R u32 Z1200 32),Z7656,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2699,Z4761,(R u58 Z6197 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u58 Z6329 58),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1227,Z7701,Z1227,Z1227⟩,(R Z2713 u100 100),(R Z4766 u60 60)⟩,⟨⟨(R u66 Z481 66),Z6848,(R u66 Z481 66),(R u66 Z481 66)⟩,(R (R Z1817 u67 67) u97 97),(R u128 Z3103 128),(R Z5079 u26 26)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7021,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R Z2078 u100 100),Z3739,(R Z5333 u26 26)⟩,⟨⟨Z982,Z7389,Z982,Z982⟩,Z2438,Z4227,(R Z5495 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u58 Z6685 58),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1347 28),Z7777,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2770 u118 118) u125 125),(R Z4803 u42 42)⟩,⟨⟨Z546,Z6878,Z546,Z546⟩,(R u36 Z1834 36),Z3351,Z5108⟩,⟨⟨(R u71 Z751 71),Z7068,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2194,Z3823,(R (R Z5379 u26 26) u42 42)⟩,⟨⟨(R Z1021 u92 92),Z7455,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u128 Z2488 128),Z4359,(R Z5756 u42 42)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6733,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7813,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2876 u127 127),(R (R Z4866 u42 42) u60 60)⟩,⟨⟨Z579,Z6929,Z579,Z579⟩,(R Z1946 u46 46),Z3455,(R Z5185 u60 60)⟩,⟨⟨(R u1 Z814 1),Z7258,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z2247 36),Z3883,(R Z5398 u26 26)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7508,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2619,(R Z4575 u42 42),(R Z5796 u50 50)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6794,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7852,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u128 Z2922 128),Z4914⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z6976,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u71 Z2016 71),Z3595,(R Z5274 u42 42)⟩,⟨⟨Z926,Z7328,Z926,Z926⟩,Z2295,Z4103,Z5424⟩,⟨⟨(R u71 Z1165 71),Z7615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2664,(R Z4703 u60 60),(R (R Z5860 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u58 Z6345 58),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z1234 u96 96),Z7708,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z4788 u26 26)⟩,⟨⟨Z485,Z6853,Z485,Z485⟩,(R u36 Z1822 36),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5083 u26 26)⟩,⟨⟨(R u7 Z719 7),Z7025,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2082 u100 100),Z3760,(R (R Z5363 u26 26) u42 42)⟩,⟨⟨(R u28 Z988 28),Z7418,(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2451 u127 127),(R Z4255 u26 26),(R Z5501 u60 60)⟩⟩,⟨⟨⟨Z247,(R u58 Z6705 58),Z247,Z247⟩,⟨(R Z1390 u92 92),Z7781,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u63 Z2830 63),(R Z4807 u50 50)⟩,⟨⟨(R u28 Z554 28),Z6887,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u36 Z1838 36),Z3357,(R (R Z5151 u42 42) u50 50)⟩,⟨⟨(R u32 Z774 32),Z7109,(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R Z2210 u41 41) u59 59),Z3829,(R (R Z5384 u26 26) u50 50)⟩,⟨⟨Z1053,Z7460,Z1053,Z1053⟩,(R u128 Z2500 128),(R Z4399 u50 50),(R (R Z5768 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6756,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,Z7826,Z1553,Z1553⟩,Z2885,(R Z4874 u60 60)⟩,⟨⟨(R Z593 u92 92),Z6937,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1957,Z3488,(R (R Z5198 u26 26) u42 42)⟩,⟨⟨Z901,Z7267,Z901,Z901⟩,Z2271,Z3983,(R (R Z5403 u26 26) u50 50)⟩,⟨⟨Z1103,Z7557,Z1103,Z1103⟩,(R (R Z2634 u49 49) u59 59),Z4623,(R (R Z5805 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z6807,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u121 Z2956 121),(R (R Z4950 u26 26) u60 60)⟩,⟨⟨Z654,Z6981,Z654,Z654⟩,(R u71 Z2022 71),Z3619,(R Z5292 u50 50)⟩,⟨⟨Z952,Z7338,Z952,Z952⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z4127 u26 26),(R Z5462 u60 60)⟩,⟨⟨(R u71 Z1172 71),Z7628,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2673,Z4736,(R u58 Z6037 58)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R u58 Z6581 58),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R (R Z1282 u73 73) u81 81),Z7725,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R (R Z2745 u49 49) u61 61),(R Z4792 u26 26)⟩,⟨⟨Z514,Z6859,Z514,Z514⟩,(R u36 Z1826 36),(R u128 (R u126 Z3302 126) 128),Z5088⟩,⟨⟨(R u71 Z736 71),Z7030,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2164,Z3784,(R Z5370 u26 26)⟩,⟨⟨Z1002,Z7437,Z1002,Z1002⟩,Z2461,(R Z4295 u26 26),(R (R Z5711 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z6716,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7791,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2852,(R Z4811 u60 60)⟩,⟨⟨(R u28 Z560 28),Z6917,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1899,Z3385,Z5158⟩,⟨⟨Z791,Z7167,Z791,Z791⟩,Z2233,Z3854,(R (R Z5388 u26 26) u60 60)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z7470,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2589,Z4523,(R (R Z5776 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6761,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1566 63),Z7830,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2900 u54 54) u64 64),(R Z4883 u50 50)⟩,⟨⟨(R Z598 u92 92),Z6959,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1975 u110 110) u118 118),Z3527,(R (R Z5206 u26 26) u60 60)⟩,⟨⟨Z905,Z7277,Z905,Z905⟩,Z2280,Z4035,(R Z5408 u26 26)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7586,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2645,(R Z4651 u50 50),(R Z5824 u50 50)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6815,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u66 Z1757 66),(R u121 Z2963 121),Z5058⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7004,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u36 Z2042 36),Z3672,(R Z5318 u26 26)⟩,⟨⟨(R Z968 u67 67),Z7342,(R Z968 u67 67),(R Z968 u67 67)⟩,(R (R Z2344 u110 110) u125 125),Z4171,(R (R Z5467 u42 42) u50 50)⟩,⟨⟨(R u32 Z1193 32),Z7639,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2694,Z4753,(R u58 Z6081 58)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u58 Z6669 58),Z141,Z141⟩,⟨(R (R Z1339 u94 94) u122 122),Z7729,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2764,(R Z4796 u26 26)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z6867,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u36 Z1830 36),Z3320,Z5095⟩,⟨⟨(R u71 Z745 71),Z7036,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2186 u122 122),Z3803,(R (R Z5375 u26 26) u42 42)⟩,⟨⟨Z1015,Z7442,Z1015,Z1015⟩,(R (R Z2477 u46 46) u64 64),Z4335,(R (R Z5741 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z6725,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7799,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2864,(R Z4859 u42 42)⟩,⟨⟨(R u28 Z566 28),Z6921,(R u28 Z566 28),(R u28 Z566 28)⟩,(R (R Z1920 u69 69) u97 97),Z3427,(R Z5170 u60 60)⟩,⟨⟨(R Z807 u96 96),Z7220,(R Z807 u96 96),(R Z807 u96 96)⟩,Z2239,Z3875,(R Z5393 u26 26)⟩,⟨⟨Z1077,Z7483,Z1077,Z1077⟩,(R Z2610 u122 122),Z4539,(R Z5783 u42 42)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6785,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7843,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u128 Z2909 128),Z4904⟩,⟨⟨Z628,Z6970,Z628,Z628⟩,(R u71 Z2007 71),Z3585,(R Z5220 u60 60)⟩,⟨⟨(R u66 Z909 66),Z7293,(R u66 Z909 66),(R u66 Z909 66)⟩,(R Z2290 u100 100),Z4063,(R (R Z5413 u26 26) u60 60)⟩,⟨⟨(R u7 Z1149 7),Z7603,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2660,(R Z4675 u50 50),(R (R Z5841 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u66 Z477 66),Z6832,(R u66 Z477 66),(R u66 Z477 66)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),(R u121 Z3048 121),(R Z5071 u60 60)⟩,⟨⟨Z680,Z7016,Z680,Z680⟩,Z2059,Z3722,(R Z5322 u26 26)⟩,⟨⟨(R u28 Z975 28),Z7364,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2402,Z4199,Z5474⟩,⟨⟨Z1209,Z7657,Z1209,Z1209⟩,Z2701,(R Z4762 u50 50),(R u58 Z6269 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17212 ok17212)
