import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s21431 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (node (lf 1044936279761125512) (lf 9150593983432754987092) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040714443) (lf 1044936278955327514) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640382)) (node (node (lf 9731940489) (lf 9150593965840568942644) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 1117019159881777254) (lf 12148170915) (lf 12148170915)) (lf 1843413) (lf 3522881)) (node (node (lf 12416458889) (lf 105560230330426) (lf 12416458889) (lf 12416458889)) (node (lf 4362592315) (lf 1130514567479771162) (lf 4362592315) (lf 4362592315)) (lf 7181475939) (lf 1116987274916986924)) (node (node (lf 2886000675) (lf 8412697187890150195264) (lf 2886000675) (lf 2886000675)) (node (lf 15503843529) (lf 134706147819630) (lf 15503843529) (lf 15503843529)) (lf 16040902862) (lf 864776898818342940))) (node (node (node (lf 4630585349) (lf 11543756844) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9150566962934502342742) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 828759099599880230) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227913)) (node (node (lf 12013723795) (lf 1116992771199549494) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1103486371437723656) (lf 30239992635415) (lf 30239992635415)) (lf 9224371956933029675210) (lf 3490135)) (node (node (lf 18143888236557) (lf 1117009263874179130) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 1103509462792863776) (lf 106115691421873) (lf 106115691421873)) (lf 128108474179749) (lf 136348770959466)) (node (node (lf 11611185315) (lf 1116998269160849472) (lf 11611185315) (lf 11611185315)) (node (lf 1477237857751474244) (lf 1103512765488545886) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 2023603) (lf 117658213859356))) (node (node (node (lf 17716813828) (lf 1026919677798334516) (lf 17716813828) (lf 17716813828)) (node (lf 846771849111306380) (lf 8412724223781565628506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 46734814781461) (lf 8781650071668893925418) (lf 46734814781461) (lf 46734814781461)) (lf 3195173)) (node (node (lf 117110136283283) (lf 8265096208204882935862) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 1130531059214909452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690034775) (lf 3309929)) (node (node (lf 8117414157133615939732) (lf 15301640250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 1130507971215212582) (lf 15235326147) (lf 15235326147)) (lf 66527500755045) (lf 8043591149838238384156)) (node (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 828743704692031500) (lf 58829979623499) (lf 58829979623499)) (lf 8523800679) (lf 10469851164))) (node (node (node (lf 112710479126669) (lf 109963242962996) (lf 112710479126669) (lf 112710479126669)) (node (lf 20401618993) (lf 1026943868799320160) (lf 20401618993) (lf 20401618993)) (node (lf 1827031) (lf 8781532989073698357310) (lf 1827031) (lf 1827031)) (lf 3506485)) (node (node (lf 14429642899) (lf 1026920777712959542) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 138001058545686) (lf 16711688377) (lf 16711688377)) (lf 1843297) (lf 3219847)) (node (node (lf 6509830173) (lf 8265060184905422045248) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311491) (lf 1103486374122078256) (lf 125907840311491) (lf 125907840311491)) (lf 7449960523) (lf 954848888547131420)) (node (node (lf 15637815463) (lf 125358016593996) (lf 15637815463) (lf 15637815463)) (node (lf 5436448781) (lf 1071957876316946452) (lf 5436448781) (lf 5436448781)) (lf 25233924200) (lf 94565114003500)))) (node (node (node (node (lf 1335429) (lf 8412724198492798189612) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 9150611997831264501844) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 828759099197227040) (lf 1712209) (lf 1712209)) (lf 17248821441)) (node (node (lf 10805715081) (lf 9150611980239078457396) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 16644030584) (lf 1482805) (lf 1482805)) (lf 2040033) (lf 3162443)) (node (node (lf 828750302433935496) (lf 954875276826345530) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705591) (lf 1130493677161185312) (lf 69823216705591) (lf 69823216705591)) (lf 15369789603) (lf 1008905281906409524)) (node (node (lf 12013838499) (lf 8486511185782886891584) (lf 12013838499) (lf 12013838499)) (node (lf 15503909059) (lf 1130525565012131902) (lf 15503909059) (lf 15503909059)) (lf 974899) (lf 7896125283639350624284))) (node (node (node (lf 4630814725) (lf 7896026217641687826484) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 9150593984532266614870) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 936849888703545382) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 8486367065097252634678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1103496267042521096) (lf 105015777091751) (lf 105015777091751)) (lf 9224371956382669815962) (lf 3490139)) (node (node (lf 1279039888305635340) (lf 1026938369496236090) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744817) (lf 1103478676735262756) (lf 141300197744817) (lf 141300197744817)) (lf 1099004218327990436) (lf 8264916049926136627228)) (node (node (lf 125906229436579) (lf 116561655005256) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646789) (lf 7674512142180183867400) (lf 1646789) (lf 1646789)) (lf 1859763) (lf 8412724189696705167388))) (node (node (node (lf 1122437) (lf 7527136372163099492404) (lf 1122437) (lf 1122437)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 936853188446388286) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 12147925125) (lf 8265105215404137693238) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 1130507970007253012) (lf 12953526455) (lf 12953526455)) (lf 6510338135) (lf 3391859)) (node (node (lf 270363) (lf 15435874362) (lf 270363) (lf 270363)) (node (lf 14161633475) (lf 1130525563401519142) (lf 14161633475) (lf 14161633475)) (lf 1621353597059760200) (lf 98966515908636)) (node (node (lf 12282290339) (lf 954875279644983372) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 828753600296828940) (lf 120410416439491) (lf 120410416439491)) (lf 7986798647) (lf 1116978477951549468))) (node (node (node (lf 112711552835717) (lf 112162266251316) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 136354475212896) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 8781650092559614853200) (lf 14430134423) (lf 14430134423)) (lf 3424567)) (node (node (lf 10805764245) (lf 126456051843126) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629418) (lf 1130514567211335702) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 193520556703776) (lf 3408255)) (node (node (lf 10805813393) (lf 112163071557696) (lf 10805813393) (lf 10805813393)) (node (lf 125908377215173) (lf 1130525564072607792) (lf 125908377215173) (lf 125908377215173)) (lf 61030076801099) (lf 1116978477548388380)) (node (node (lf 11879620745) (lf 1035940072937799756) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 828750302432985110) (lf 121509793800333) (lf 121509793800333)) (lf 2056411) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597579) (lf 125355869110316) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 1117009263874359380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 184724396580940) (lf 828753601907441700) (lf 184724396580940) (lf 184724396580940)) (lf 3293443)) (node (node (lf 14027071633) (lf 98964503085108) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 1130488177992351752) (lf 169328347742228) (lf 169328347742228)) (lf 52232909905947) (lf 3391829)) (node (node (lf 6107389979) (lf 1035940071326974010) (lf 6107389979) (lf 6107389979)) (node (lf 12886466734) (lf 1130500274231050272) (lf 12886466734) (lf 12886466734)) (lf 7047258211) (lf 136348770959418)) (node (node (lf 12013887651) (lf 125357211287616) (lf 12013887651) (lf 12013887651)) (node (lf 126458200129730) (lf 1103503967650562116) (lf 126458200129730) (lf 126458200129730)) (lf 2023669) (lf 9150503880653881835548))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 9150611998930776129622) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 7231979452087373643814) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 46732801187861) (lf 7896107283534492270646) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 1130493675819008012) (lf 105015642841239) (lf 105015642841239)) (lf 14832853149) (lf 3408225)) (node (node (lf 88521223397517) (lf 119853881704506) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 1103489671851704356) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13208400242012188368994) (lf 94568469331996)) (node (node (lf 12148056197) (lf 119860189937736) (lf 12148056197) (lf 12148056197)) (node (lf 15638077641) (lf 828753600028393480) (lf 15638077641) (lf 15638077641)) (lf 2007269) (lf 1008892086894460956))) (node (node (node (lf 1269899) (lf 8265006135112823734324) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 14630600794) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 936856486981271620) (lf 121510330671253) (lf 121510330671253)) (lf 3244331)) (node (node (lf 117108525670533) (lf 963870384271835190) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 1130491477466808342) (lf 16711622839) (lf 16711622839)) (lf 123710025195735) (lf 3375481)) (node (node (lf 221207) (lf 8456585274) (lf 221207) (lf 221207)) (node (lf 46734412161093) (lf 138001058709546) (lf 46734412161093) (lf 46734412161093)) (lf 15638257893) (lf 7084369465202851627036)) (node (node (lf 127005875364007) (lf 8265123241897275113548) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1044936278015803404) (lf 1679437) (lf 1679437)) (lf 16712130743) (lf 810742498040643628))) (node (node (node (lf 7527046280383705464964) (lf 8265096207105371308084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 15301689444) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711868629) (lf 3440955)) (node (node (lf 1319063) (lf 136351656640566) (lf 1319063) (lf 1319063)) (node (lf 12953559221) (lf 1130534358420930582) (lf 12953559221) (lf 12953559221)) (lf 141302345490593) (lf 810733704162213916)) (node (node (lf 123708011454621) (lf 8412670166292385923136) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 138001461477438) (lf 125907840311429) (lf 125907840311429)) (lf 876645) (lf 7822284264148849655836)) (node (node (lf 15637717129) (lf 13691240524) (lf 15637717129) (lf 15637717129)) (node (lf 990904631520952460) (lf 1044936278686892054) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105589) (lf 864785694911365164)))) (node (node (node (node (lf 873787397950750852) (lf 11543593004) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1417261) (lf 1117009264277127252) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 999900283352629284) (lf 123709085556937) (lf 123709085556937)) (lf 3547567)) (node (node (lf 10403094675) (lf 954863182198292534) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1103475376321282056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1558297154224209946) (lf 3539285)) (node (node (lf 981870491076804746) (lf 112158642372666) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 1103489671583268896) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789) (lf 1026943869671735392)) (node (node (lf 55528894341157) (lf 1035933475868033088) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1103509465611436106) (lf 57729796874309) (lf 57729796874309)) (lf 2007219) (lf 8486457122796149047324))) (node (node (node (lf 13221666949) (lf 918833285130829876) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 1117010363385987158) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 7231979454286396899370) (lf 14430134419) (lf 14430134419)) (lf 3440925)) (node (node (lf 12147925139) (lf 7896125297933001785398) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1130507969470382092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832804045) (lf 3506533)) (node (node (lf 103914654638221) (lf 15033172026) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 1130534359360454692) (lf 5033730115) (lf 5033730115)) (lf 16577798375) (lf 7084360458003596869660)) (node (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 1044936277747367944) (lf 15638012101) (lf 15638012101)) (lf 8523817079) (lf 9150611967044938924060))) (node (node (node (lf 1206988891270258692) (lf 105565196386356) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1450033) (lf 14630764634) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 999913478834339920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309873)) (node (node (lf 1237015) (lf 981884782781349942) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 1130496975025029142) (lf 1515701) (lf 1515701)) (lf 123160269373654) (lf 3473785)) (node (node (lf 778263) (lf 8043681241621995257920) (lf 778263) (lf 778263)) (node (lf 97926681079912863791333380) (lf 1103509463463952426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241481) (lf 100066027552796)) (node (node (lf 11208532105) (lf 1008918473831350348) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 828750302298767380) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 819749697295401004))) (node (node (node (lf 1433739) (lf 119858847760436) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 15301853284) (lf 3557187619) (lf 3557187619)) (lf 16711868617) (lf 3375425)) (node (node (lf 12416458901) (lf 981890277923356730) (lf 12416458901) (lf 12416458901)) (node (lf 12685058205) (lf 1130496975293464602) (lf 12685058205) (lf 12685058205)) (lf 141302345375905) (lf 1008900883859898412)) (node (node (lf 1335331) (lf 954868682575216704) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 138002669437008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 827437) (lf 8486367050803601473564)) (node (node (lf 15637880969) (lf 119860995244116) (lf 15637880969) (lf 15637880969)) (node (lf 14966989007) (lf 828753601236353050) (lf 14966989007) (lf 14966989007)) (lf 2007229) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 1161964990027153412) (lf 954857687458938924) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1044936280432230536) (lf 1008922873220038740) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1827023) (lf 828752502127362080) (lf 1827023) (lf 1827023)) (lf 1720444884563509310)) (node (node (lf 10805715085) (lf 1008905281033994292) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 16643981418) (lf 12148170899) (lf 12148170899)) (lf 1745097) (lf 3547567)) (node (node (lf 1319049) (lf 1116998268757737530) (lf 1319049) (lf 1319049)) (node (lf 69823350956091) (lf 1130525562596212762) (lf 69823350956091) (lf 69823350956091)) (lf 7181492323) (lf 864790093830291508)) (node (node (lf 3422871587) (lf 119859653066816) (lf 3422871587) (lf 3422871587)) (node (lf 15503909065) (lf 138004682702958) (lf 15503909065) (lf 15503909065)) (lf 16040902830) (lf 8265042150715703230492))) (node (node (node (lf 1409392645) (lf 819754092120686644) (lf 1409392645) (lf 1409392645)) (node (lf 3020251173) (lf 8412724221582542372950) (lf 3020251173) (lf 3020251173)) (node (lf 1008921229322158224) (lf 855785095410728998) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293449)) (node (node (lf 14161207443) (lf 7822284278442500816950) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1130507969201946632) (lf 34638307581975) (lf 34638307581975)) (lf 9224371956933029675162) (lf 3359067)) (node (node (lf 15944730714125) (lf 116556688949306) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1130531060557086752) (lf 106115691389105) (lf 106115691389105)) (lf 1099005867797004484) (lf 16644137080)) (node (node (lf 12148056227) (lf 112163608428616) (lf 12148056227) (lf 12148056227)) (node (lf 1477224663142137864) (lf 1130534363252768862) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2056419) (lf 8265123215508996046876))) (node (node (node (lf 145140366778372) (lf 12080070708) (lf 145140366778372) (lf 145140366778372)) (node (lf 846773498580074636) (lf 1008926170412744794) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 186922681647172) (lf 936849889374634032) (lf 186922681647172) (lf 186922681647172)) (lf 3227941)) (node (node (lf 10537312389) (lf 116560447045686) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 1130534357749841932) (lf 106115288719541) (lf 106115288719541)) (lf 69825498701915) (lf 3342697)) (node (node (lf 8117414157133615939724) (lf 1117018059967332410) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 1103489671985922086) (lf 1663171) (lf 1663171)) (lf 57731273498697) (lf 8264952078723155656732)) (node (node (lf 161631833481250) (lf 13422805064) (lf 161631833481250) (lf 161631833481250)) (node (lf 1486237360156401730) (lf 828747003226963980) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8523800663) (lf 85770363551772))) (node (node (node (lf 112711552868493) (lf 7896125296833490157620) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 126458870415456) (lf 11879702701) (lf 11879702701)) (node (lf 14967038103) (lf 8781695118660283990078) (lf 14967038103) (lf 14967038103)) (lf 3522869)) (node (node (lf 14429905047) (lf 125356540198966) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 1103486372377247766) (lf 16711688377) (lf 16711688377)) (lf 53332689952801) (lf 3416479)) (node (node (lf 6510092321) (lf 8412634137495366893632) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182403) (lf 1130507971886301232) (lf 125908377182403) (lf 125908377182403)) (lf 7449960491) (lf 981870486714007580)) (node (node (lf 15637880999) (lf 9150611993433217990732) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082829) (lf 7674728321559367811092) (lf 114912724082829) (lf 114912724082829)) (lf 16712130793) (lf 11543199788)))) (node (node (node (node (lf 1597573) (lf 1008900881645305900) (lf 1597573) (lf 1597573)) (node (lf 1342104577746755618) (lf 1026937271729553492) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 53331750395977) (lf 855785095008075808) (lf 53331750395977) (lf 53331750395977)) (lf 141303889002688)) (node (node (lf 11879456905) (lf 1026919679543509044) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 1103458883646619656) (lf 169328347856932) (lf 169328347856932)) (lf 2040009) (lf 3244369)) (node (node (lf 1269787) (lf 963882476215304250) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1130494776672829472) (lf 8523341883) (lf 8523341883)) (lf 15504007363) (lf 1026919680415924276)) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 15503909071) (lf 1103509464806129726) (lf 15503909071) (lf 15503909071)) (lf 811059) (lf 8265060165114212745244))) (node (node (node (lf 9463472261) (lf 8043600170231632674868) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1008923972731666518) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 999900283486847014) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 1220629) (lf 864791191127326774) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1103509461182251016) (lf 105015777091735) (lf 105015777091735)) (lf 15101305051) (lf 3539291)) (node (node (lf 1279038238836817932) (lf 117654858416186) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7121298999747529801888) (lf 134702523777060) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1099005867796758692) (lf 8412490002516081475612)) (node (node (lf 12148121765) (lf 9150539933640156676168) (lf 12148121765) (lf 12148121765)) (node (lf 15638012101) (lf 8559955857719852957704) (lf 15638012101) (lf 15638012101)) (lf 1728691) (lf 8486511165991677591580))) (node (node (node (lf 1187977) (lf 7822284277342989189172) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 9150612001129799385178) (lf 16040468655) (lf 16040468655)) (node (lf 186922681532436) (lf 999903583229689918) (lf 186922681532436) (lf 186922681532436)) (lf 3227943)) (node (node (lf 14295408773) (lf 963870382929657910) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 1130534358286712852) (lf 12953526455) (lf 12953526455)) (lf 8523620447) (lf 3424627)) (node (node (lf 270359) (lf 126452293746746) (lf 270359) (lf 270359)) (node (lf 15235375299) (lf 1103509463195516966) (lf 15235375299) (lf 15235375299)) (lf 1621361843598311496) (lf 9150395794262824747036)) (node (node (lf 12282355879) (lf 8412679180088710447180) (lf 12282355879) (lf 12282355879)) (node (lf 927853687049044106) (lf 828755799320117260) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986667575) (lf 7527082324569524437036))) (node (node (node (lf 112711552966797) (lf 9150503893848021368884) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 15033417824) (lf 11879686289) (lf 11879686289)) (lf 14967038103) (lf 3522871)) (node (node (lf 10134659209) (lf 1035927978309894198) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 1130525562327777302) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101321425) (lf 3441023)) (node (node (lf 12953329821) (lf 9150503900445091135552) (lf 12953329821) (lf 12953329821)) (node (lf 125907571875973) (lf 1103509463866605616) (lf 125907571875973) (lf 125907571875973)) (lf 61030076801067) (lf 85770363158556)) (node (node (lf 15637815461) (lf 13691076684) (lf 15637815461) (lf 15637815461)) (node (lf 990906280989769924) (lf 828753600967917590) (lf 990906280989769924) (lf 990906280989769924)) (lf 2105595) (lf 8412580083304722071596)))) (node (node (node (node (lf 1335443) (lf 9150611975841031946284) (lf 1335443) (lf 1335443)) (node (lf 95669055742090) (lf 116556689129556) (lf 95669055742090) (lf 95669055742090)) (node (lf 184724396580936) (lf 828755800930730020) (lf 184724396580936) (lf 184724396580936)) (lf 3318163)) (node (node (lf 14027202705) (lf 136351522422836) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1103469878763061256) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 3424597)) (node (node (lf 120407060603027) (lf 112157300195386) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550638) (lf 134702523744288) (lf 105565935550638) (lf 105565935550638)) (lf 6778806309) (lf 13422911560)) (node (node (lf 15235113123) (lf 9150611986836148224064) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178888) (lf 1103509465208782916) (lf 126458200178888) (lf 126458200178888)) (lf 2056437) (lf 918820094346887196))) (node (node (node (lf 11074117765) (lf 9150404814656219037748) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 126458199326806) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 8781505954281794551846) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 46732801122309) (lf 8043681236124437119030) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 1103473177566429196) (lf 100617327796375) (lf 100617327796375)) (lf 15101305045) (lf 3440993)) (node (node (lf 103914654638235) (lf 14630469690) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933327044768) (lf 1103496268921569316) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13208400238713586335782) (lf 774704906270769180)) (node (node (lf 15369412773) (lf 123158724870216) (lf 15369412773) (lf 15369412773)) (node (lf 1908937) (lf 882806691161735176) (lf 1908937) (lf 1908937)) (lf 2007253) (lf 8486529180390187106332))) (node (node (node (lf 1400971) (lf 8412580087702768582708) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1117012562409242714) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 999906881764573252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178801)) (node (node (lf 117110136348821) (lf 8265123229802647207990) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 1103472078725873686) (lf 16711622839) (lf 16711622839)) (lf 123710025195727) (lf 3408249)) (node (node (lf 516123) (lf 16643981370) (lf 516123) (lf 516123)) (node (lf 55530505183301) (lf 1130507971483648042) (lf 55530505183301) (lf 55530505183301)) (lf 16712016103) (lf 7822239228152575868956)) (node (node (lf 1035927981531652258) (lf 119860458373196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 7231979437793722482700) (lf 44535388921925) (lf 44535388921925)) (lf 16577781975) (lf 98967589650476))) (node (node (node (lf 1187979) (lf 116560312827956) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1117018059967381604) (lf 1466419) (lf 1466419)) (lf 1761493) (lf 3506491)) (node (node (lf 1237129) (lf 12214845494) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 1130491477735243802) (lf 12953559213) (lf 12953559213)) (lf 123709890896033) (lf 1026906486276390940)) (node (node (lf 12953329809) (lf 954868681233039424) (lf 12953329809) (lf 12953329809)) (node (lf 125908377182341) (lf 134703329247300) (lf 125908377182341) (lf 125908377182341)) (lf 876621) (lf 8043645193033766928412)) (node (node (lf 12416589961) (lf 1117004866230616140) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989720716) (lf 1071957876451164182) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105565) (lf 109962706092076)))) (node (node (node (node (lf 872488965) (lf 1116987273641803820) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 8265123247394833252438) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 7231979450987862016036) (lf 114912724066449) (lf 114912724066449)) (lf 3383707)) (node (node (lf 12013707411) (lf 1026920777309962294) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1103478674856214536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1558295504352788506) (lf 3359063)) (node (node (lf 119857170497674) (lf 1008922871206674490) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028272) (lf 1130514567882424352) (lf 175926223028272) (lf 175926223028272)) (lf 6778560549) (lf 15301959780)) (node (node (lf 10773132750418740527108) (lf 12885770304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 1103509466014089296) (lf 44535120437257) (lf 44535120437257)) (lf 2056439) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 954862082686664756) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 136353804124246) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 7674701312056231444522) (lf 14698569923) (lf 14698569923)) (lf 3490077)) (node (node (lf 14295408787) (lf 8043699250522946633782) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1103496267310956556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832803997) (lf 3539301)) (node (node (lf 121506840682637) (lf 1117015860944044090) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 134702523793446) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 7379508363183486566428)) (node (node (lf 125905692565637) (lf 9150611991234194735176) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1071957875511640072) (lf 13490495625) (lf 13490495625)) (lf 8121147495) (lf 1026906485403975708))) (node (node (node (lf 1207006483456303108) (lf 9150449850652492824628) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 167130062790700) (lf 1026943867457142880) (lf 167130062790700) (lf 167130062790700)) (node (lf 1540295949585891350) (lf 1044949475108126800) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3375413)) (node (node (lf 5838921751) (lf 123157516910646) (lf 5838921751) (lf 5838921751)) (node (lf 16711622837) (lf 1103478675795738646) (lf 16711622837) (lf 16711622837)) (lf 123160269373646) (lf 3506553)) (node (node (lf 778303) (lf 8265042170506912530496) (lf 778303) (lf 778303)) (node (lf 112713432342723) (lf 1130534359763107882) (lf 112713432342723) (lf 112713432342723)) (lf 16712016073) (lf 819740902544556060)) (node (node (lf 15637733541) (lf 123158993305676) (lf 15637733541) (lf 15637733541)) (node (lf 5167996941) (lf 828753600833699860) (lf 5167996941) (lf 5167996941)) (lf 206716307161192) (lf 100067101294636))) (node (node (node (lf 1695883) (lf 981883683269722164) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 15435907174) (lf 3959873587) (lf 3959873587)) (lf 1761481) (lf 3408193)) (node (node (lf 1319061) (lf 1008911876090232890) (lf 1319061) (lf 1319061)) (node (lf 12684992669) (lf 1130500273828397082) (lf 12684992669) (lf 12684992669)) (lf 9445746397716005126304) (lf 1026915282369413164)) (node (node (lf 2617548835) (lf 8265105220901695832128) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 134705074077790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 630829) (lf 864776897476165660)) (node (node (lf 828759099600830600) (lf 9150566961834990714964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040730831) (lf 828755800259641370) (lf 16040730831) (lf 16040730831)) (lf 1810621) (lf 918828890439909420))))) (node (node (node (node (node (lf 1138821) (lf 117659287601196) (lf 1138821) (lf 1138821)) (node (lf 1044936280432214152) (lf 1026937270387376212) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1958095) (lf 828753601639006240) (lf 1958095) (lf 1958095)) (lf 17249018081)) (node (node (lf 11879456909) (lf 1026919678201331764) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1032298) (lf 12282388643) (lf 12282388643)) (lf 2040021) (lf 3195205)) (node (node (lf 1515681) (lf 963880277192015930) (lf 1515681) (lf 1515681)) (node (lf 4362592311) (lf 1130531060154433562) (lf 4362592311) (lf 4362592311)) (lf 15504023779) (lf 954862086377865268)) (node (node (lf 11208532131) (lf 9150566950839874437184) (lf 11208532131) (lf 11208532131)) (node (lf 14430101699) (lf 1130514569895690302) (lf 14430101699) (lf 14430101699)) (lf 16040706222) (lf 109961632350236))) (node (node (node (lf 2483134469) (lf 7084369478396991160372) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1008923971389489238) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229187940496) (lf 882806693175001126) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326217)) (node (node (lf 12013756563) (lf 8265006136212335362102) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1103489669972656136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9224371956933029609626) (lf 3391835)) (node (node (lf 18143888187405) (lf 981902372551442490) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 1130534359092019232) (lf 106115691389089) (lf 106115691389089)) (lf 1099005867797004452) (lf 7527046286976412385308)) (node (node (lf 15369281699) (lf 9150503904843137646664) (lf 15369281699) (lf 15369281699)) (node (lf 12101532530700077006856) (lf 1103512766159634536) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2056371) (lf 119857237147676))) (node (node (node (lf 145140366778372) (lf 1116991671687921716) (lf 145140366778372) (lf 145140366778372)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647124) (lf 999900284157935664) (lf 186922681647124) (lf 186922681647124)) (lf 3309861)) (node (node (lf 12147990677) (lf 954863185017077814) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 1103464382010146836) (lf 12416639157) (lf 12416639157)) (lf 6510338139) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 125352782102586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1103496269055787046) (lf 1728707) (lf 1728707)) (lf 66527500755017) (lf 8412526031313100505116)) (node (node (lf 161635054706722) (lf 116561923440716) (lf 161635054706722) (lf 161635054706722)) (node (lf 120410416455883) (lf 828750301761896460) (lf 120410416455883) (lf 120410416455883)) (lf 8523800631) (lf 136349911810076))) (node (node (node (lf 95118293049477) (lf 8265060178308352278580) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 15033253984) (lf 106114751783085) (lf 106114751783085)) (node (lf 2023639) (lf 8781695121958818873412) (lf 2023639) (lf 2023639)) (lf 3359031)) (node (node (lf 118209782145171) (lf 9150611981338590085174) (lf 118209782145171) (lf 118209782145171)) (node (lf 2039993) (lf 1130507970141470742) (lf 2039993) (lf 2039993)) (lf 193520556818512) (lf 3359103)) (node (node (lf 53330676293661) (lf 8486421113790339317824) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 1103496269726875696) (lf 117111747322053) (lf 117111747322053)) (lf 7181459499) (lf 1026906483658801180)) (node (node (lf 15637733513) (lf 1026932873683042380) (lf 15637733513) (lf 15637733513)) (node (lf 121510062301381) (lf 8560226080294565445652) (lf 121510062301381) (lf 121510062301381)) (lf 16712016057) (lf 7527136367765052981292)))) (node (node (node (node (lf 1204363) (lf 123156845821996) (lf 1204363) (lf 1204363)) (node (lf 1342130966025822242) (lf 126458065109076) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1513262256791060552) (lf 882806692772347936) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3187075)) (node (node (lf 14026940553) (lf 126455917625396) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856916) (lf 1103464381204840456) (lf 169328347856916) (lf 169328347856916)) (lf 1117015867253227720) (lf 3342673)) (node (node (lf 3959660571) (lf 1008918473160097850) (lf 3959660571) (lf 3959660571)) (node (lf 106115691372719) (lf 1130496975696117792) (lf 106115691372719) (lf 106115691372719)) (lf 15504007331) (lf 12080734260)) (node (node (lf 11476983971) (lf 9150593972437638709312) (lf 11476983971) (lf 11476983971)) (node (lf 117661570236610) (lf 1130531062570352702) (lf 117661570236610) (lf 117661570236610)) (lf 679987) (lf 918820093004709916))) (node (node (node (lf 11074084997) (lf 8264961099116549947444) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511147) (lf 8486529212276024311894) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1044936279760633894) (lf 6107619411) (lf 6107619411)) (lf 3326221)) (node (node (lf 46732801122323) (lf 105565330604086) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 1103512759717183496) (lf 101717107859607) (lf 101717107859607)) (lf 14832853205) (lf 3318163)) (node (node (lf 1279039888305586188) (lf 14362001466) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602264933595545776) (lf 1103486373316771876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1892455) (lf 8486276978811053899804)) (node (node (lf 11611185285) (lf 117661166649416) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 828747002958528520) (lf 13490495625) (lf 13490495625)) (lf 9224480056518695862450) (lf 1008892085552283676))) (node (node (node (lf 1646729) (lf 7896071253637961613364) (lf 1646729) (lf 1646729)) (node (lf 11745452199) (lf 1026940570264436826) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 1044939579503476798) (lf 14295916741) (lf 14295916741)) (lf 3162411)) (node (node (lf 14295670933) (lf 117659958689846) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184567) (lf 1130488178931875862) (lf 136902151184567) (lf 136902151184567)) (lf 69825364451415) (lf 3506547)) (node (node (lf 516129) (lf 868410) (lf 516129) (lf 516129)) (node (lf 1613893) (lf 1130534359494672422) (lf 1613893) (lf 1613893)) (lf 136904835916005) (lf 810733703289798684)) (node (node (lf 15503581351) (lf 117661435084876) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300426) (lf 828759097855049740) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712130791) (lf 7822230229749414133804))) (node (node (node (lf 6346382602072256233604) (lf 918833288486420532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1117015861346893920) (lf 106114751766673) (lf 106114751766673)) (lf 15101255893) (lf 3359035)) (node (node (lf 1237141) (lf 12214681654) (lf 1237141) (lf 1237141)) (node (lf 1414164371814563866) (lf 1103509462121775126) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15101321377) (lf 3506559)) (node (node (lf 15100813469) (lf 8043735284817523802176) (lf 15100813469) (lf 15100813469)) (node (lf 125908377247941) (lf 1130534360165761072) (lf 125908377247941) (lf 125908377247941)) (lf 61030076604459) (lf 7379562406379015110684)) (node (node (lf 12416491657) (lf 1117004865827848268) (lf 12416491657) (lf 12416491657)) (node (lf 936861435992506508) (lf 882806692101259286) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056413) (lf 864785693569187884)))) (node (node (node (node (lf 1597587) (lf 1026915281496997932) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 136353669906516) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912858317001) (lf 828759099465662500) (lf 114912858317001) (lf 114912858317001)) (lf 3449251)) (node (node (lf 1543675923) (lf 12080627764) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1103472077786349576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1558297154224275530) (lf 3473749)) (node (node (lf 85772310036618) (lf 13690830906) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819284142) (lf 1103486373048336416) (lf 12819284142) (lf 12819284142)) (lf 7047258181) (lf 112159515033676)) (node (node (lf 8338730055520019054755) (lf 1026926276613275712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178882) (lf 1103503968053215306) (lf 126458200178882) (lf 126458200178882)) (lf 2007267) (lf 8043735265026314502172))) (node (node (node (lf 13221601413) (lf 819754096684089396) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1035945570495938646) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8191291208715307974694) (lf 14698602707) (lf 14698602707)) (lf 3293463)) (node (node (lf 10182836931262867980292) (lf 109963377180726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 1130500272888872972) (lf 105015642742935) (lf 105015642742935)) (lf 15101305037) (lf 3490145)) (node (node (lf 86322065875085) (lf 1117012562409111610) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602263833815416992) (lf 1103503965503078436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638257891) (lf 6715425576528734748700)) (node (node (lf 15369281669) (lf 1008916276150272072) (lf 15369281669) (lf 15369281669)) (node (lf 1646729) (lf 936849886690279432) (lf 1646729) (lf 1646729)) (lf 2007221) (lf 1026906484061798428))) (node (node (node (lf 1663115) (lf 8486367063997741006900) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 119855224012890) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1044942878038360132) (lf 1761367) (lf 1761367)) (lf 3211569)) (node (node (lf 117110136283269) (lf 981884781439172662) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1130493676490096662) (lf 12953526453) (lf 12953526453)) (lf 122610245099727) (lf 3424633)) (node (node (lf 778267) (lf 1032250) (lf 778267) (lf 778267)) (node (lf 55531042054213) (lf 1103503965905731626) (lf 55531042054213) (lf 55531042054213)) (lf 15638257865) (lf 8264961085922410414108)) (node (node (lf 11879637157) (lf 981896877409255500) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 828744804740546580) (lf 44535388921869) (lf 44535388921869)) (lf 16577781943) (lf 810742499382820908))) (node (node (node (lf 1433745) (lf 954862085505450036) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 125352782151780) (lf 3691421747) (lf 3691421747)) (lf 16711950551) (lf 3522875)) (node (node (lf 1515671) (lf 1116992771602710582) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 1130493676758532122) (lf 12953559197) (lf 12953559197)) (lf 15101206689) (lf 864785695783780396)) (node (node (lf 15101075617) (lf 116561118134336) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 138002266783818) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 876589) (lf 8265006121918684200988)) (node (node (lf 15637881009) (lf 117661971955796) (lf 15637881009) (lf 15637881009)) (node (lf 14027448523) (lf 828750302701420570) (lf 14027448523) (lf 14027448523)) (lf 2105533) (lf 8265060173910305767468)))) (node (node (node (node (lf 1409359877) (lf 94566456573996) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 981902373625217110) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 8781505953182282924068) (lf 123709085556881) (lf 123709085556881)) (lf 3178761)) (node (node (lf 14161191059) (lf 1035927976698921014) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 134702523547656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610245001371) (lf 3408215)) (node (node (lf 1286173) (lf 1026937269984591930) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1103496268653133856) (lf 175926223028256) (lf 175926223028256)) (lf 13134550210374361710628) (lf 15436177510)) (node (node (lf 10773348923200854310916) (lf 105561572851776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1103509466953613406) (lf 57729259970569) (lf 57729259970569)) (lf 2023651) (lf 9150539909450900865052))) (node (node (node (lf 7231862348606289805445) (lf 981883680853540916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 14362329174) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 8781505956480817807402) (lf 14698569875) (lf 14698569875)) (lf 3244321)) (node (node (lf 99516339626131) (lf 8412634131997808754742) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1103503963892465676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832738461) (lf 3457383)) (node (node (lf 6936696433977169445004) (lf 1035953265466703930) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 138001058676774) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266394278) (lf 7527082315773431414812)) (node (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638077641) (lf 7231979435594699227144) (lf 15638077641) (lf 15638077641)) (lf 8121147479) (lf 126454307012636))) (node (node (node (lf 1207006484530044932) (lf 864790092957876276) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 167130062790700) (lf 125359358771296) (lf 167130062790700) (lf 167130062790700)) (node (lf 1540295950055694358) (lf 1071971072872398928) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3391797)) (node (node (lf 1252047979033059346) (lf 9150593966940080570422) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711622837) (lf 1130500273559961622) (lf 16711622837) (lf 16711622837)) (lf 123160269340878) (lf 3539321)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 134702523875376) (lf 125907571876035) (lf 125907571876035)) (lf 1117020816129425608) (lf 864776894657544220)) (node (node (lf 12416589991) (lf 9150593979034708475980) (lf 12416589991) (lf 12416589991)) (node (lf 5436448837) (lf 882806691967041556) (lf 5436448837) (lf 5436448837)) (lf 206716307161192) (lf 918828887084318764))) (node (node (node (lf 1695919) (lf 8412724202890844700724) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 136354877866086) (lf 3959840787) (lf 3959840787)) (lf 2040023) (lf 3440961)) (node (node (lf 1220745) (lf 1026926274868150330) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 138001058578458) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 94567328989228)) (node (node (lf 2885984291) (lf 117660629778496) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 138003608961118) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1957999) (lf 105563585773596)) (node (node (lf 1044936280432230564) (lf 981901275455766612) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695947) (lf 936849887898239002) (lf 1695947) (lf 1695947)) (lf 1153058959936684220) (lf 8412670155297269645356))))) (node (node (node (node (node (lf 1204357) (lf 119858310889516) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 828755800662294560) (lf 16040845519) (lf 16040845519)) (lf 17249018049)) (node (node (lf 14026940557) (lf 125356405981236) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 136347898544234) (lf 12282388627) (lf 12282388627)) (lf 1843401) (lf 3457353)) (node (node (lf 1515657) (lf 13422362682) (lf 1515657) (lf 1515657)) (node (lf 69823350956087) (lf 1130534358689366042) (lf 69823350956087) (lf 69823350956087)) (lf 15369789635) (lf 981883684142137396)) (node (node (lf 11476967587) (lf 8412724209487914467392) (lf 11476967587) (lf 11476967587)) (node (lf 15503843523) (lf 1130517868430622782) (lf 15503843523) (lf 15503843523)) (lf 974931) (lf 900805695837372444))) (node (node (node (lf 2483200005) (lf 7822239241346715402292) (lf 2483200005) (lf 2483200005)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 909828290939273254) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 14161240211) (lf 8412580088802280210486) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1103492968507588616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9224362949183415074970) (lf 3440987)) (node (node (lf 1279039888305635348) (lf 1008923970718318650) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691323553) (lf 1103473179177041956) (lf 106115691323553) (lf 106115691323553)) (lf 9003056068993060733092) (lf 8043555121041219354652)) (node (node (lf 125905692565667) (lf 8265096218100487585864) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 828743704423596040) (lf 14027399365) (lf 14027399365)) (lf 1859795) (lf 981870489130188828))) (node (node (node (lf 17717329929) (lf 98964502691892) (lf 17717329929) (lf 17717329929)) (node (lf 11879702695) (lf 9150593986731289870426) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 882809992917844030) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162407)) (node (node (lf 14295474325) (lf 8043744286519220420662) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 1103486372243030036) (lf 12416639157) (lf 12416639157)) (lf 69825498701911) (lf 3359091)) (node (node (lf 8117414157133615890572) (lf 126450951569466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1859779) (lf 1103503965637296166) (lf 1859779) (lf 1859779)) (lf 66527500738633) (lf 8486313007608072929308)) (node (node (lf 1324114369164140578) (lf 9150539935839179931724) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410282221763) (lf 828752500785184780) (lf 120410282221763) (lf 120410282221763)) (lf 7986798679) (lf 10470015004))) (node (node (node (lf 112710479093893) (lf 918833287144243252) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 1117015860944126048) (lf 12953460911) (lf 12953460911)) (node (lf 1761431) (lf 8191291228506517274698) (lf 1761431) (lf 1761431)) (lf 3408183)) (node (node (lf 117659959222418) (lf 1026920779055136822) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 1103489670912180246) (lf 34638576050203) (lf 34638576050203)) (lf 193520556818464) (lf 3383707)) (node (node (lf 1297089473536073756) (lf 918839884214009920) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 125907840344261) (lf 1103503966308384816) (lf 125907840344261) (lf 125907840344261)) (lf 7181262891) (lf 10469457948)) (node (node (lf 12416589989) (lf 126457528238156) (lf 12416589989) (lf 12416589989)) (node (lf 114912724033677) (lf 828747003898052630) (lf 114912724033677) (lf 114912724033677)) (lf 9445854497302812360888) (lf 7822284272944942678060)))) (node (node (node (node (lf 1335435) (lf 1008900882987483180) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 14227947604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 184723389907016) (lf 936849888300892192) (lf 184723389907016) (lf 184723389907016)) (lf 3219847)) (node (node (lf 11879587985) (lf 12080463924) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 1130485978969063432) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1794139) (lf 3375445)) (node (node (lf 50031738724379) (lf 1026932871938015290) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886466742) (lf 1103478676466827296) (lf 12886466742) (lf 12886466742)) (lf 1876069) (lf 1138746)) (node (node (lf 12013854883) (lf 1026926275271098432) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258818) (lf 1103496271069052996) (lf 126457663258818) (lf 126457663258818)) (lf 1666396739890462770) (lf 112160655638556))) (node (node (node (lf 13221568645) (lf 819754095341912116) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 125358687682646) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1071957877524906022) (lf 14698586323) (lf 14698586323)) (lf 3195157)) (node (node (lf 46731190509573) (lf 9150449851752004452406) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 1130534357481406472) (lf 105015642841255) (lf 105015642841255)) (lf 14832853197) (lf 3375457)) (node (node (lf 88521223397525) (lf 1008926169741606970) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 1130507971080994852) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 61029942616103) (lf 774704904928591900)) (node (node (lf 15369347237) (lf 9150548940839411433544) (lf 15369347237) (lf 15369347237)) (node (lf 1712329) (lf 828750301493461000) (lf 1712329) (lf 1712329)) (lf 2040053) (lf 123155772080156))) (node (node (node (lf 1155211) (lf 8043645206227906461748) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 1071961177267748926) (lf 14295916693) (lf 14295916693)) (lf 3195179)) (node (node (lf 99516339626117) (lf 9150548930943806783542) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 1103469879702585366) (lf 1515703) (lf 1515703)) (lf 8523604055) (lf 3252619)) (node (node (lf 778273) (lf 136347495776314) (lf 778273) (lf 778273)) (node (lf 46734143692867) (lf 134702523826218) (lf 46734143692867) (lf 46734143692867)) (lf 128108608659657) (lf 819740897981153308)) (node (node (lf 15503646887) (lf 9150548943038434689100) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 999900281742016524) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130775) (lf 8412526040109193527340))) (node (node (node (lf 7526974222789667537028) (lf 8043735278220454035508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460881) (lf 126459138850916) (lf 12953460881) (lf 12953460881)) (lf 14430150857) (lf 3391803)) (node (node (lf 10805764233) (lf 100064014712886) (lf 10805764233) (lf 10805764233)) (node (lf 1414162721943142426) (lf 1130531059885998102) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025113761) (lf 3539327)) (node (node (lf 106113677893777) (lf 8265096213702441074752) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 134702926594110) (lf 117111747289221) (lf 117111747289221)) (lf 58830516477995) (lf 7527136358968959959068)) (node (node (lf 15637880997) (lf 136353133035596) (lf 15637880997) (lf 15637880997)) (node (lf 990906280989769868) (lf 936849887629803542) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056381) (lf 105564659515436)))) (node (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 14228111444) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085573325) (lf 936849888569327652) (lf 123709085573325) (lf 123709085573325)) (lf 3514795)) (node (node (lf 10134659219) (lf 1116991672091082804) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1103473177297993736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1558297154224275482) (lf 3490133)) (node (node (lf 119857237680266) (lf 1117004865827602490) (lf 119857237680266) (lf 119857237680266)) (node (lf 1581121) (lf 1130507970812559392) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 13691347020)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130525565817438282) (lf 1646665) (lf 1646665)) (lf 2007251) (lf 8265096193911231774748))) (node (node (node (lf 11074183301) (lf 864790088797077556) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 14362165334) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 828759099868315690) (lf 14430134467) (lf 14430134467)) (lf 3391773)) (node (node (lf 10537312403) (lf 900819989488533558) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 138001058463756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101304989) (lf 3514795)) (node (node (lf 121506572230797) (lf 123152416636986) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1103509463061299236) (lf 1597507) (lf 1597507)) (lf 16040927463) (lf 810733698726395932)) (node (node (lf 99517413499013) (lf 8486529204579442917448) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 999900281473581064) (lf 14027399365) (lf 14027399365)) (lf 2023543) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 864790091615698996) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (node (lf 1540295950055694418) (lf 936859785516154954) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3244337)) (node (node (lf 7822230220957683957892) (lf 119858981978166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1130494776001740822) (lf 12953526453) (lf 12953526453)) (lf 1008928926708973774) (lf 3449251)) (node (node (lf 516119) (lf 136347898544186) (lf 516119) (lf 516119)) (node (lf 55531042086981) (lf 1130525563669954602) (lf 55531042086981) (lf 55531042086981)) (lf 16712016101) (lf 8412535038512355262492)) (node (node (lf 12416508069) (lf 8412724216084984234060) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 828747003763834900) (lf 5167996997) (lf 5167996997)) (lf 16577650871) (lf 8264961094718503436332))) (node (node (node (lf 1695889) (lf 117659824472116) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (lf 1843415) (lf 3350935)) (node (node (lf 10805747849) (lf 954868679756480570) (lf 10805747849) (lf 10805747849)) (node (lf 12685058221) (lf 1130494776270176282) (lf 12685058221) (lf 12685058221)) (lf 17248821409) (lf 918828891312324652)) (node (node (lf 1008911880453062800) (lf 9150539929242110165056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7822338331541218279556) (lf 134704134553680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 827469) (lf 8412580074508629049372)) (node (node (lf 15637815433) (lf 8265123246295321624660) (lf 15637815433) (lf 15637815433)) (node (lf 1712335) (lf 828752501724708890) (lf 1712335) (lf 1712335)) (lf 2007261) (lf 112161729380396)))) (node (node (node (node (lf 2483101701) (lf 136350985551916) (lf 2483101701) (lf 2483101701)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322191048) (lf 828755801064947750) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 10403111059) (lf 100062672142390) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 138001058430984) (lf 1499191) (lf 1499191)) (lf 120410684874907) (lf 3424599)) (node (node (lf 18143888236565) (lf 14227767354) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 1130525562998865952) (lf 175926222913568) (lf 175926222913568)) (lf 128108474425541) (lf 1138794)) (node (node (lf 10773348927599370608644) (lf 136352327729216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729796874249) (lf 1130531064717836382) (lf 57729796874249) (lf 57729796874249)) (lf 2023635) (lf 954848891365916700))) (node (node (node (lf 1122313) (lf 1008905279020417076) (lf 1122313) (lf 1122313)) (node (lf 846773498580123788) (lf 1117010363788755030) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1744981) (lf 8191291210914331230250) (lf 1744981) (lf 1744981)) (lf 3178789)) (node (node (lf 117108525670547) (lf 112162400469046) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1103509461450686476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826911) (lf 3228009)) (node (node (lf 8117288054694580748428) (lf 125351439925306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 1103486373450989606) (lf 14161584323) (lf 14161584323)) (lf 1908841) (lf 7822230220953321111580)) (node (node (lf 8412526040113556504708) (lf 13422641224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8781505937789120135176) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 1035913684658733084))) (node (node (node (lf 95118293082253) (lf 8043681235024925491252) (lf 95118293082253) (lf 95118293082253)) (node (lf 20401496108) (lf 9150612004428334268512) (lf 20401496108) (lf 20401496108)) (node (lf 1761491) (lf 1071978769453793374) (lf 1761491) (lf 1761491)) (lf 3424565)) (node (node (lf 12282159251) (lf 1008906380545622070) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 134702523662358) (lf 1581241) (lf 1581241)) (lf 122610177982670) (lf 3187075)) (node (node (lf 4362346525) (lf 7822338327135587500096) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289283) (lf 138001058758704) (lf 117111747289283) (lf 117111747289283)) (lf 7449960547) (lf 918820090991296540)) (node (node (lf 11879637129) (lf 1008918475173527628) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 936849887495585812) (lf 44535388872717) (lf 44535388872717)) (lf 25233924214) (lf 954857684640153644))) (node (node (node (lf 113261375783050) (lf 123157382692916) (lf 113261375783050) (lf 113261375783050)) (node (lf 12282405043) (lf 15436071014) (lf 12282405043) (lf 12282405043)) (lf 15101239497) (lf 3506497)) (node (node (lf 1515669) (lf 1035933474257109050) (lf 1515669) (lf 1515669)) (node (lf 35738356244535) (lf 1130507970409906202) (lf 35738356244535) (lf 35738356244535)) (lf 6913040483) (lf 11543863340)) (node (node (lf 6644080675) (lf 8265123235300205346880) (lf 6644080675) (lf 6644080675)) (node (lf 15503794371) (lf 134705745166440) (lf 15503794371) (lf 15503794371)) (lf 69826438324327) (lf 9150449837458353291292)) (node (node (lf 1044931881714614408) (lf 123159530176596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966972619) (lf 999900282681540634) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640414) (lf 954857686116761644))))))
set_option maxRecDepth 524288 in
private def p21431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c32585cd11009e2b541098ab7049e085c118801319f62bbe0a5815115e52b56393864d01d2084c3358ab715aa2b64029824f042e08c40098ad119f605245664ad58ada060457781ef15aa086c327c20d0c9e195632a825e95df168c2cd853d15de2b862978a7a8e4f084c5708ab704262d34118807d0b36169415e830f02a205642f48afd0e4e2df2326cab70c9a2cf256bc01d00811c9e6808d0e8c9b2adc3268b0b064b0c94307465399c21772326cab70426052c56b460f859e0c3a118c5a50b36341c15e831484272adc10982308c1b1b843144231972e08c45b680e90bd215b430687271606294454284cd08ce28da306c0e9046215b455b860d0c1e1c9c5a4460f8bd22c42306c0e9046219ac10f81810ada0976106864d0c9e183430786530c92044414f830f062e0972118cb6d04610aae019806c84632be4393815516ad084e029824f0426085c118831503420aac0fe85ef0bd607c40fc823b01de093c67e4d0583022d6c10686490dc2193a64ec17106692e5e39385e919462db45808155172d1c9e20187268463014c1278213046234423d9c22504bd1d1e027802b00d91cb6396874703321eca1e6c3f5079908c6027824f04260c5411882ab03f52d6e0c081c4879b013c2f483cc969b17bc2f585a50b360af419a830e9623124c52847278bd22d6a335c5e9169a0c3c18a807900fa1c9c5888c9d15ba19ac0ac8d0f16d234060b884da8e4f05240a58afb0e4e2b7264ec5e916da2bec0aa8b6916b711ac26f4b4d956e2d345b68afb02aa05245b48b5b16212db6028872696b7100c2f484ed09b52d362d2859b15870b3c15e4ab781d2094c5618d11169a0c4418a82c9039e2d7c55b821d102e20642bf8820969b2b0c688812f04a62d441548314967315b45ba4b2580b2096c32cc6290cab1b8432a46138c261962578caf1160605645664af182a205545754ac384a617bc2f58311062a0aa415a83351a322b840a88afc8cd72bec0a88adc821b2be40a88ad881d317bc0868d13009e03a43358253158608ec565c18d042d19ae0748b39169a05ec08682190bde19ac592832716da08ec127831506222abe14f8317193903e6682864681d3344c3358b251a322c1c680829f021a08c45ad80e90c1a191c0888b4d056a054457840e99a02344c086823516da345c557866b164a08642d2859b0c3a194c02080e904b6007418b8acb062203e468dc253057934660988d0e9a0319ac5928d01061d03a60748041003a2b2a68bc1ed1705327612d8c9d0385345636f86469a2704346888ac3864e2b0a688c5ef047e090c029824f030e085a193c249064e0c42086c10d1705343e2f48d0d80a2045a685c31504920cd2086c10d1a0e2b0a684c647003e183430e80409a0f0c94188410d821a0c3c1928ac38cd62c92086c07500f204bc5ad810d04922db410d8b39043a2b0c019806d05562bc43358b250262054458346318c62341636f861c9a071b843174d01864a2e0a5d1c3f700fd04be029812e879b0f8c1e647278bd23402097c24f042504363358b25021a2c1c0a88af117060aac192830e821b19ac59285e900a2045c097811d02622b2c561802300b218a430786550cd62c940868311062e0c9c12d8b6c8cd717a40a4814b160e2bc4105c0511a0104460c081c2821b17a403c807d04a609241278d03169a2db45ad8ba30302136c086830f02222c1c08d809f15e2052c2768b24822305443358af0821b17a418b8d0504b62c1c32981490c1a2c9432681710416044408687269a0b17a408b811b02e2027c592814b15e1340e2f4815902aa2bc45838d01813e046a67fc075062933f619a831099f717a467cc051023532062dc8c808cd70aac5c146198c3219aa65ec28d197a19b267bc44519eb1a5c2ef86178c2e1b6a679c61b198533c62dc8ce30c37186c3724cef85d6163424b4ced81c60af2675c34d07e533a62dd85450bb5339e087812699cb1a5c13b86170cc20a32671c5b90c0532de65b866c99c30a3466fc6d30cbb1b8c32e4cdd8da6177a66bc5b519ad185636a86150cfa0c6a30dc61b0da2177a66dc429088933662e3845699af09fc14b4cd581560a32669c6e50c36196c1464cd18b1a0a32667c5b90bbd33360c58018999705942734cc98c3619e2663c6930889331621584969987171430146658dce1992660c1650639197e32f831d0c2a19f265fc6e5197b1b9c32d4cbb84ea0a32365c6cb0b1d1a4e36b869299731a3c351c6e70d4532de37386d0996b185433482a69967115c347869b8dce1a6a658c6d70cbd32be17a85fc841f093c1074cad849a0842655c4b906da0faa654c5db194f1394212c6d50dae1aca20fc41f00ee1092291c5b10a4532962148442994701541fe8343079d32862da82d505e20a5264fc25f193b191c36f865299370bcc2fe4c99871e174c1c64c9780f600620c5c189031616b264ac3fd0719324e25a83ee89df13bc27cc3f9084513ce27c84f30bf932462da81b30a55323e1fb83a7191b0cec1c74c8b89de0fe426d4c89837a06a400c4c87897a0bec2fe4c85831a083a641c4b50bf932062ee8c7f8c0231f63688c7b8dce1b9263cc5bd0bbd31de2df85de98eb10c4219801898e731cc2ba81b3111d31ce0d781b30fa531c613d82ff05d131be0c6824d03a531b62608c6b885a12521d0c40b0741) (ReplayFast.packedGroup 6 0x2b2e56a8aca96932b542018b0296830144687811b013201fc042808f028d2c0e0ab815b15d62db45814b23880a01fa521c61d008d287652a8a43098e2872588cb110bd22c8c26f4b2f80a6091403f4b2388062c460a9815517110fe61fc807e961b17a45c38c8b162d24660428aee879f01541e74911922624642bf891095df091c03f440d8736103212ac40704a92b5656a85e90806137a12ac2550b09137e23084de95ab05540a98b8915aa0554086824915de0c42583c01b00b92b560aa8ad504ae054c5c44aef86462df2200c4010b092ba612b858495cb13d42114acb80462ba458349d58ae627524cec3250d151b2637186c90b1d25461d78422929f0c9432b494787520e3249fc33b0719240600f804091df0c6413048ab99462e12115c1870455227e1258584849b014c12648918e8e0c7a115c05304560852417c3250c55207621684c1092d1fb612483108fc30c0c18d466f8dc619ba316c68d0cee18b2155c04f010a08d415547478cd619f2126c18d049a085a30bc6170d2d1b5621284e68d4b16e42ee46918dd219b637186a48cd71b5c36a465595fe2db45724593864e344213ecb6d15f904d635086b70dd9045e371869080b309dc1464023826a164c13e866d16da19ac5728b01133a19ac5b185e90236045c68c8099023a2ae4564802300b21954314466b96da26742f785e90b46166c2f5866b0fc222ac480832d06620b8416a811b022e34640098171047e090c10b81d703de06bc03e82510a7a136c3f6881d112223bc13b8746903b1fb418488ec8fdb17a44a88931129e24dc49f8947098615045cf47e1933a17bc2d2859b05820aec0e58acb03ae0b2411d87e08cd726742f785a50b360c5c3f0866b05820aec0e58acb105d19b613e8aff0fda2074335c3170cda19ac4a8481d8bd617bc2c9827d15fe1fb457789008fdb227c13e85a50b36072c42b47e18fc2207418187ec913f09f42c98135161a227c57b4b0d95fe26742f785eb15962c4458687e1103a0c0c3f682c906592c362f78b0c96232bfc2f788ab161b08ec0eb8afc920319b448048ab91561f8244fc59304fa17bc2f581c1113e2bbe16f832c933b17bc029804f047e1bf244fc27d15fe26744a88901060e227c1678afc933b09f457f85a50b3619b442bc2cf057109f62c9827c905f075c11d4593826a20bc09a85930cf32ad41884593929a164c57f885706062a122c9c94d0b4a166c5b6867903ba0b042c9866d04d222ae40e83090fb119b633682ff06122672336c8ef060622aa2c9c5a30b2619e40f381f50a4a2db42d2859b03ba0b045978b8d10ae19b428b88e08cdb253412c827b0cda0baa42bc82f133519b618d8cc90cd920be13488188cf32db44a685a50b360aec33c8269103a20bc3ec46798b4a166c15d894d0cf222ac4ce882f86122dc233cc5a50b360aec4a68b7106060bfc477466b860e227a307ccdf051504d609a894c84fb2c3455a8ac103022d7a09ac5a50b3609f433686e70cb604d455a860f16222db458d82bd039e19ac2c1810c8cd7164c2d181d503c214943358b0b033229c2317c5c3098e180a307c60f026b2bbc42b827d0cda1b9c33c813516c618bc0f38b2f063620ba317c85716e104d6577885715fe2db4572821915ea2d4c13e866d0dce196c10d821d157204d456480950c5e2c2e13b828a95df215c13e866d0dce196c13d8b11053e2c6c10c8af516a62bbc1108ab916da2b9468c8b0095eb014457a4aef96e2014410c8b2f051607b40f38aa316c62bbc55c821d16a6061c10a4aef96122db457281351592025456b8aef16152c6e55a83149623215c57f8b0d8c1e2bf257ac215131f004c67d427d84fa215e1858a84808b0084022482f8b26168c0fa852510ae22ac4708199105d215e16482c510ae06644c74747832e0b8416a8a8711220a2c33186830dba31da323c6630d061b742ef427d85d60bb413e827b04ee18be31786470cd62a4457e81f303da2bec10d8af48c8f086457f8aa30c8e2ae45b68ae501021d1c0988b0182962c5a323c221043a2cbc0f48b628c5f2c0457f8b090082187430f86df0dc2191c317811116822c2c55c8221043a2cbc0ea8b62961701442f48135159202d408e8116826b01442f48134961301442f4801b003a2ae45648135813204d408c4b01956a19ac1888afd105f0b2416a882e8cd72ad42f785ed0bd20144393811715820604188866b00ae051c1938b5e956b095c124810c8cd71c9c2f785930b4a19ac1918297111d19ae2f785eb0cd62ad412b8d1903020cd2560cb6d0b4a166c12c810d04ae060418a8ac105792be613d830905d50fee1fd85848dcb1b9c3728ce295df18bc370861e95d32be42b68b0095c3101c2c24ad984ae2b562028584959b0fec03f4ac1839e160a558c0810e8d1c9e04c8cfa8c9b2c6c0a58ae88c972bbc566814915a11886586814902962be45b68ad88a5f1b3c32543258d9e1882086c5e91946183c0868b7484bb1b9c336418186220b2418a410d81d204342b68ad50e4e19343358ab7029605440c0821b043a097419281ef15ea346455843258b46166c29e8a7b0a5e2b0468c8b0484bb0c940f78b088303060412e460f85be183a192c5a30b3614f45708b228427337c2ee410d95aa0434097821302962c32109c3250e4d043656a82131a222c2c0a5810d1a32)) (q (ReplayFast.packedGroup 6 0x163c34284428e3315e438c4bc1897a0fba38ac57b0e2904865ec8bd702422f0237ec6d30cba016237bc6fd0ded35be323828c8dfb15cc37e4d6d861232026b5c6d30cba2c2a6b4c53f0a491c562ba87149acf0f0424a4d65885611126adc05500a212b46ad4d638cc21a1466d4d61888a357e1468d5d8cc61a626adc42f094d356602780530481354e17b8d529aaf1c7c2ba86fe9aab09a411f471b8e3615c438f4d53835609026a8c5bf1aa132d665a86ea8c3318641534d51854e177c30cc6190db92d262da8b489a9f108c1f74d4d8986125a6a5c435094d352600d8043105f20bc5834d4782d60cba6a2c04f00a212dc0b681428d431a843754cc985e63322114c65d04520a426a1c191032616b26a0c66d0d62139a69fc17b033534f6064829c9a771704300408f811e01fa69cc405072534de1fb8420937b151c4de4d358af229e2699c5450a8226e2372c6e50da134c65788c768d231a4424b4d2f8ada193a696c6050bf934ae4ce840e9a53029467c4d278a1634962ea85ac9a47027c0734d2188c2347e2018392972f0ff45cb4d1d84fe0be414b4d17810a01c2689ccb10cf933ce1848cf29a2312f4035814685bb0b7414b4d0798f617fa670c42919c13406263862f19fb139c67dc6970dd9338631784450d261baa664c2690669331e0628296995b06ac14a4c95819a0b5c14b4c8b8c0e17f2642c43509452e8e04c8114973f0d342214b9786860e3a5c6c06b04850df62ab852486eb0dd4005837c97130cf41bb4b878b52137a5c2c4c309cd2e0e214811708852dd6217845296e306e414d4b6985ae0a725b1c5d705752d7e26384e696af0bc40d9829c96a709d418382a696930bc42fe4b4184fe0a6259cc36d09bd2c963388cb100b12c8e2eb80e305752c7e25f84a2962f05c41974b118a120062586c42b198e1a9a584c24f06212c0e35886b3022e19ac22285870bbd2bfe57f828c96031424283801895ff16242ef4afb888a110c055834d028e0fcc0ae840909d12bde21784a095e716c42fe4af18e8e0c72575c0d305352b86058812a95bb09dc1774ad784d20cb2094c16502512b5633585de95a310ac24d4acb849e0c52564c04f010601fa560c4af094d251e19d8946957300d40374ab7896e051a55ac02b00dd2abe26a843509412a8e04f81148d8b01dc03a858488d70cec23586c48c9f086c0be864e953f04e42fe4a91803e010a547c2370bf922ae25d85fc8dcf092413846e3868e0d142d646e185f20a5231ac19b0c8218d219fc33f06ed1b7e1fb838e8daf0ebc1c946cf8b3a12a2366c27f05291b2e00d839b07be010c417805a8ca312e42fe420d82fa0834328819c8d8f00ec1bb46c588060e32361c27705d11b0600d80408d7f0fdc1c646bd847217f20c5c33b06ed04460c581be81f303e408846b7880a323235ac25716451ab619d83ab06f11aa6343858e8c630cec1bc43418c62010219fc341067e16b2192c325008119463218650857f00941128b24856f0adc2d082be8d431b5c365469f8dae1a7a334c6d70cd118de37186368d131b3c35f46438d9e190a341c6df0d111a0634186808ceb1a0c33a46638d06198a34bc6b70d691a3635b86a88d0f1adc35046858d6e1a5a31dc6b70c7519de36286bc8cab1b1434346118dce1842326c6770d85192e33b868c8c8b1ab436046418d5a1912314c6e10d09188637086408b1f1b342c746118d8e163a001c6110005060655a81808bcf014c656420f80a6083a277c09109dd01c602780708a4b16c429242998b6a0a6214dc5b505350f2e02a83ca842f014c10b421180a60842295c053190908560298214894717a425144a58bd21292253c5e9094d12862f484a080df013c037406d809e01b2294c5b10a55149e2d8852689bf16c429444538b66114a14bc5b5052d0a762da829c852b16d414a44a98b5e179a08ac051022904660288118880f17a425444018686325209fc0e9152104f609f85fb02790fe617b823a86670c6412d432b89b6137421a84a684630ccc2fa832a820308c40808b70846308c41fc810308010fe60808b71080e08c2080c23107f20404085840716021952203c15716da053456843f996da03a41fc8aa288032db407483f982ae2a3a0b7c05102dd0dee0748a9e86472ce45c1427d802e0dea12ac0df015108c61188b1101d22a440808afc84632c4457f814d15e505e60498ba282df024c1fc411b84ce01fa074c11b02f2094c18a82b501d205bc193864b06460ffc5a0416f846203a608d8255158205e408d80e9156e095402882531a1e0c442f585ef062a0aa419a816f00fe101c15a8add02b22da2074c255023605e41298315056a09341938b4109be0c8c20380e884ab046c0bc8253062a0ad41268af104aa2b2a0bcc27d02f208c608d810d0236095c200417982f209f408d82310219137e56a80230c4215b4326423182362db412b823115c20c8e5b683230296056458f432395a2053c575417984fa046c56a8af715f60c8c029812f049e085c10c8311062a05e4557432382362b64565427d82362b542d2859b04920c4418a832304fa0af208dc5e909be22ac56a84df0caa2bfc2f48051023602645648d0f023a2c2456b861f0dc218a40ac814b17122c5c5868d1915720f5402d44df969217a426f8ad516052d36135807e968317bc2f685e91681) (q (ReplayFast.packedGroup 6 0x2082758c58709353abe1b68d8d9b1a15cc2ba87f69d5b102c4d84eab94a215d44034ea9950627b62ba881e8ff31fe44f64ea78aea1f6a752c15d04613a8e2058c669d4317540e78e9f8a0a154429e4cd5884e163466a48578baa215a74ec4bb0b4e14242838e5508a53a6e2668da88feb15d42b987f49d3314f474bc4050719367e71983071b3d335666a84529d2b042c24d4e938aa612a26bec5531af93a465078c431c593a3e22b869f0d4d3a365388547137d3a2e53885791031394672882909d1327642bd880a9d0f0c1c317450d8baa14342d64031806202140364e85899a130c5144e8384ea35ba740c40b09c939fe28481a50a4927a62dc85bb13d122f62b988bc9cdf09647374e579cae176a73ec355088539ee01d83789cf315fc2e085fe99bb09d43648cdc9cef15cc4f94e2782ca389a73ac08300d9357e6af844a9ce7131c2ff4e7184ea17243084b118a0615fc2984a058a5214941b88b108fff1ffc7388579140939c62ba87ff8ffa15c43ff4e6b8d0e170c21484c708ad22162ea82bc8e5f22142b8872e910b22143da460f8c1e31da397c5790e5d22162ba872a901315d440447d19cd61f442bc88849cdf057418f4e6d85a212a242bc1cf10ad39ae2b885750f9d0d2e13a828a86930d241a547f98ae615d43fc47cb8aea15cc3e54e67815638b24f6c81b0af627b2433c7d10af6219a731c0b11c591aee13a8e628d731ae435d86630d0a399c1474e6984b208ea716cd611c59389e1838e269ccb399452d857713b1399e2c684489ccb15cc2b889d69cc7065c1454e618b3a148a72fc3f50795334666884489cbb0d0c1fe83ca9cb714fc3724e59835e08ea307c2750c1d395e369866d18d9383e1798e0e9c3f387c2ef4e55817e0062729ce211901394666f85e09c9f151c3c243f3879e0fd41f9442589ce10942ed46718ce239362dc8ad49c970bcc6454e49937e15c44dc4e0b9c162a0a723c1651c8b0bfc6984e4382ca39061838d309c7f042c56e4e3d885638ee03582fb15f6178271cc571149138de2b88a788837106c03f4d2d8b5e34b271ac4370031224644885de949b15c45264a4b8ae2292a719c5c5060e180257dc4bd0da61b6c08b869715f536c628185bb1b6138c618186a5196e1b0a0c9c05919be1a920c3c193030e1492717c3670a9d046604f81189c5b177c6f2c6d30cba045c6f24e2b8122108a714c60f0bc1389e32f8cba9bfb155c7004dc38a9a370a622c2691bf9310e3e080b1141d30266218c0909c63112712c57f14c5388e2bf8a0c9c4315fc4464e1f9b5a1b4a689c0b11a25387621c85ac9c3710ac5688cb90885344e0b28cbb1a260c7a67bc42919ed386667a844a991716bc6454e17860624b270ac69f08ad384e0588cda9c231a1436d86a49c1f09a41214cf7816233da706c5510a49382e2b88a7699ef16f467b45018a021b226dacdb518ed38261b881bb09bd381e3e280b1142938160d784de9c070b2c15b4e01835e14a26ffc1af0a4937f60d782429bf705940934df99be2266a6fbc571145d37d60b2899e9be737b43e04df18ae226426f7c26b048537b62b887b69bd715c452e4de98ae2281a6f3c88d0afe22526f2ccd10889378e4438571111d33ce2e28cf29a6716f4699405d804a017269fc01f1a7d26f62a089bc9a6f024c69b4de18492023a663c2f9198d369e25e8da6992b0bc464a4ddf860e330a5abc2d516ad35e617b8d789a3b031468e4ddd880611844a34d8782e2361a6edc21b0665376601b80d69baf3754538857713d537562b9857113c134ce214845a9503171c2de85c3150126de4dd8d33136d2ad60408ab49ba710bc2514d9b8a1a00626c8c33b0d7d0f0e19c83d30785179e29b8d90831b06342f3458385ee366a0c2c18503a516062c0807d0b0537462bd840e8c8700d4036462b897a051a0cec62b0c8606726e7c4b908a5373621584428c37186c2ff46158c2a17826e5c5b1193536ee2f0842b1b751906320819c9b930c0c372463d864a18f26e3c5231b8b169c229405d844a01726e1c5050a4537060bd81c29b7f08246384dbd8c2e17826ddc617088536e60b284e88dcb1b943524db78b7e084c65d46478c8e01626dac6d30cba32ea6d9c117089536c62ed86110da136be28285249b5b19741484dab8c2e3292547c3e9151d36a62dc85fe9b4f01ac1f946d58daa17826d2c30319c51bf637e85e08c53057408443598042010c1ac86290c3d368e2e882cd1af5341e4a7825e8d5f341c3574da1860e330c6cfc31b0ddf1a043774d1185f634426cec65d0519366e0dc8d99970e0a52354c5c70d5233626cbc4b1028d36560bd81c49b27325c1c74d91880a0e3a1a5c34b0b5914ae123822f0a552abe25783c5155d2bc657885e09b1f15cc45f4d8d93d615ec40c49e78ae6279a4e2c57313891a362b9878e8ce719cc34684969b17175c2d64c9b8c12326a6c4c47b1b0935862c385891ac1361e25b84fa9a3b0b1c68e4d85886a2e5c2504d8385c235ea2a7c5050a9d2e26292852300762e226c0c28301820a6a1b5c2fb00d608fa1aec35d06d600626bfc307063935f62e68d7b8c0e12a26bbcd771aad35e60278053037209026bbc04f00a609a40d5823c9aeb06ac14e4d738d3611622a7c54f0a4535c61788294979708945e54d4f80f601cc02a804f1a9d2f5e0ba83348b1f) (ReplayFast.packedGroup 6 0xbcc56b44f989d613e237fc6ff0e3e0824387455b8ab639b27d2cb970dbe0fba7d1c1ab1e19371625c836d1b8a2ce2560c015087604545604fa1878a134c2504f9f84823e76042806e9f3714240d38b389ee70c0c7b98f269f3307940844f9787363e5a577c5b10b5e073c2ae44d7893a135a1facaef0a79060e0bd81830515071e0bd81c6842716fc109834a87c70f8c04383f49f2f2e4c01d8f8e934f269c05887829f2b07bc54e4f9387ce2ae27c8c4ff1ce128c62b88a309f1f16c42d986309f1b09dc10482ee9cd30bfc638831b040e39a2455c5b305f622aa7c0c4610801387670e80189cdb174473649d1897a12dc25889d084f309e4146425b84b624027b1c5b30bd23d8a7a0c4c31b5132a62de84c1195104d62e181350c05359e2fd823e805700ac7a04cb3994a10a465942e9861209ec1744bc3885a359a092c1251f022f0a4ccc4bb08a523fe16286cc824b04945e148a9933223fc18488a884a3094410b4f8b87ee0e4a70bc2c91aff073c0fe46ef8dde35fa5e2c97d1c2e28f25e1cbc5023e2f0a7c0c12317e906760128225033a017231ecd430421059e31e8166929f14847c0425b929e096a1fac3f5084104fe687813e9f130e9c6c842eb84f60baa15ac2b5055a08c27c3c5050a9a14921cac3fd06860e52706c5051c193e16066829c9a0f341c021427d807609f40df4f8387123c746764f81807606fa367c2db03663dfc14a85f50d9e14927bfc5a90a493df6790801901720a5a708c4291c221112350c6a10c05349e2da8d269ef70bc47bd4ec78af21ca266bc2cb1d8d0b0e1618cd69ef70b0c3664dab80763cc265acdab199d2a7e2e28cb5198504ee09d8a9e9ee73dcc33d4dd3895a374a7bccd6300b13dde337867b1e4d3dd616782b69ee719bc7b74f71816232ea7b7c27705d53db621484569ed7042c57c4f698cde0ba27b3c0b108953d960cb8e508c2309dc3084f63895a17f27b0c27b05fe0a927afcdc509bd31161798c449e0301ac7804f0d85f23c326c3c6091b0d3d761d88d369e6f12ac79b404587360112016c02d19993d6e0d78dae995b0bdc6564f598a4639fc1ae4f57816201627aac2f70bf93d4e541857313dd0996121824104ca085a7a8c4c319853d3e027805507e13d360288055094d3d2e5cb86df07d53d2607282bc85830aec0eb82c09c3b3c7470e4f4781be0af232fc3030cbd3d161b685229e8717540e78e989e8302040384f3f8a0e0d8c2914f3d8a52149428383769e7716a42ce82ba9e730af415d81cb06212ade17a8171156d3cae28481a70a49061e0c382169e33044c05b81449d0b3a1478c8a4695033cac4d044378bae10da51aca811469349e13f8d269e6f134464247e58ae61f9279ac21b063530de1b1843108a5304e2fa8146979730dc5e58c129e6301547984a218bd22882769c30305d5288678e8a209b17167c7694a21886a362a195c32b09490f0651083c114713cce0a18727028d3cc619e80189e5f093c10b465f8cbe0a2a248c66f0d9212441754f2d88060e3a5a9c5c516a53cae4ab82ff11e93ca667c81409e4f0c0c18e4c97878e0faa1e5c4b1087a044c1e58ed5094d0f2e2588eff09460f2c0898c968c3316e430c8cce9e37175478e85ac9e0f3c1c78d4f25848e14f2791c33b1e41028e15e80a30b5938762eb8e1c817b02f400c4f2185020a0c00c4f1d850a3c72070ccf901c2042278fc4351dfd3c76143801898ff16e463f461b8b72186a78dc903061222ba78cc4c714413c5e08984a69e2b360414d828100313c4e2eb8439050e16b2676c5d719d93c460358bc09e1f038c15b4f0d818a0a72785c30305d13c2647b830911453c1e183830311413c1633486ea9a5b12dc6964f03813602742d646918b721a42780c4bd07e13bfe25884a09ad735ac3524a358b7628d277ec2fb00d606bc1204efb8ba614f277cc5b90b7a28f277bc5b90b7e23ca77acd2302813bce0e482bc9de30cec1c845438a8629f21e0c3c1139d3bbe76185da969310ac2148a1e934b18245a4441d9dda0a521abc357083918b63168410919f207c0cc88928d23170c2e288ce8bff170c266842d0d2217fa20ec3551349105e20e841700fd1fee2bb87fa9b37130c678450d8ba616b4285c50b1b351166286801886bf0d7c2294135826a1162726c62f1c9a1baa6b9cd730da13bb60d181b100313b462eb8ed09027204c2ba8a72903315e42b88818903715e42b8881a99bb16fc66e4eeb8d361b42404c80914b538967128a6a9dd3042c0a04cfd99fa180a6bec2e11af93a2e74585750ae22042357c6af09cd3b9e26184c7143d3b966ef8cbf0695106e1aa8dcc882b105420d4ee38982139a770c6e3072931fe63f85de9dbf0b5c6634edd8366149a21bc4370b593b6e01a81449db30b942544ed786ba148a6c1c5571b053b561ff83ca9da710d474c4ed1859e33b267ac2cb1645329e2df8cf51b99219e65385de8f971f2c4334e898012005c1bb4d258b6214146924d4d885635323fac7f51d113b3e0da85289d9b09cc7144ecb86c2137a764ca0f0aea2002763c16b0461019e25e800b00ce0dc41f94ec584ea16fc1524ec38b7216fc2dd88ea9d8314240d284de9d7f0f047514ebd80ee135a75dc051009e051275cc0c708a50fce1f983f09d6f0fd41e74eb5810e108a759c5bd0b7e2322410ca850aea)))) (q (q (ReplayFast.packedGroup 6 0x18bc22e82a3186922ce45988d9117620762638e808d9314fc200838d08062bdc2b785bd0ad2176c3688c7b0d3a235c4998c7b149a0c24317469d943a295446a89310d230c24661456f9bee28da2b4c5bd085a130480685da832311cc241840107220e3420183c103220a142d485a1031e3a642b484850aa21a445418e97071a100c1398a3b0ade172c4784691890a2bdc5258a528ad312142408a670ae2154452f45018b7e16e446843c1987e12042418473090a0e3403d901707821a442de8501080601f474b827311ea30fc240848308e612141c6807b202e0f04348850104e629ac21685bd099a115c34e86870cda1b243768da90ad231aa348c501144e0e3420186bf08021a442618a3c8d2326b475f89cd195637da280ca3714ca10b42de84c108ae1a7434f866d0d6620740a48ee2878310fc1e08a1114ce2a1c21684c10b86115c34e86870cda1bb440e81530c5d0f06200838d08062bdc35f8273078210b434889b71fb6170c5e1845713ba1a74655850114bd1a4620086bf071a01ec20183c100fa3a5c4d785ab0b861a4478e8fd11ced26be13988f5842e15ba1e0caf714520f046558a308d231a442e588f48adf10b426084570d3a19b43648c6d0ad215bc62043c1878228fc4d789cf1d0a3a8a5e1c42d1d1e2f0a61fc47309060e342008403090230fc57b8a44987f11cc241901908020e342018af700fa3a5c35f8c3f195638e45284c3f95ee3ab46338c6914a215b410b8c3ea03311cc241838d0802100c57b84811f89405e05d80cb003139ce2e18e7295830f1c56043cb80260f2a6c5c5a71b152a461cf8a90a02b165480a41b785ee06da1afc4b906bd3e862558fa09f470b647d14919809e24627c9c01b008528d62ec8a3495ef12b457b46cf8aae1b3a574c40515d20402799c0871f25028e14380a284cb0bcc13243cb800e0f2a6c5c43b1b1536462f78f32992f12bc64b4a358b7228d2666c4011b220fba0c2c18504050ca601b8ccc86430c8419485fca02b16742d485a31fb9404e25a841906ce0faa808cf270e8e333a24ac4e5092a10241df8fbc95f710a457d46698cd20a9267dc4c71d0e33ec665500f8da619bc175500d8da21a6c22b4d4785ea351a377c1650ddd3b3e2ac8ece9ae735cc2ed4ee981563ba2805c505167140261b390078ab23802802c55919dd400e2d88c82a0030bfc175811f1a613d660d28f589fff043c1818ce29cb30bcc1348e589ffb02c40934ffb94b2043c3e34ff994fa15fc5414ff7895e0f1c1b083f08a5f14bc32b87b29feb053c0a686e48f0325e405887809fe7070412c81fc9fe3155c6d14fef84a6074a7f6c27b0d9128e62578d88942328e42398a10953f2a7c374866f02a23b4a7b4c5631ed13426684853c9fd70c0c3174a218b6238245104cef86ce14a2671cce30dd219bc3368cee9fd3015c10e8bca9fcf1b8c1c64fe58026005c7448a0506f1351e1658d469fc701cc0bb4e35839233b204ec09d1c693f8616781cb061a3c3a693c5230a0e0fca22cc27f1a4e116253ac5770ae629d27efcb010372137a7eec6e307213f6e2428a6c970f15cc4f84363837217ec1b18b8705353f6678388f48d5f130c3574d418986350424b4ead9d5a274a4dbce8514d9150e4db85430a8e151453745438a8629da7ebc04d0aaa081210ac01704293f5616c8f0c9eb32c042934ecf9eb239fc580835d1d9d32fe1a58cbf1c653f4e17b8f2105353f461b78dce96d30bc45b442c385e23dec01b82c2858f09fc16380c905312c8e13f82c716453f3e1678f0e9f9b09fc1638cec9f9716e452c4b7185ee2dc27e4c2f7035623fa7e3c4c114793f165228ee714b13c5653184c314fd2c5e30482f5162d3396230840309b911460588ce508950d8e1b1837308a23c527aac5b51ea92bae17c8aea9d7312ec75c4cb5869a32d27e1c19716713bd677a8108836f06dc06a829a9f8317cc1f583f1010e01b2684c5a90b3a0ae2682c1af1c19304e17a8330937b17cc60949b7936e26f44e04ca384320632207c399081d0ace0c782b303a52b360bd8ca287570cec1d544d781262b321ffc3ff09ad328e68481c4959b092c5664b259a86085a259c4b308a525164a281c29487086c682494b893a328a4a2cd15148523f61e88e5c8bcf2c947b743ab8756179a02fc2fb00be051a3fdc5790ff50486092812091d725c4181891c915322a44a582ff11d5229e473899505fe251244ec89d114e0c2447e489d860e0c0c44d446591520c1c181889c88bf119422f85ac830b06141024a819e0e2a024bbc9770efe02c442d4fbf9e3a2d8a7dec4bd07d53ec60928bd89f1f00e406b440f87a6103a7adc0351f1d136e26d832b00fd3aee0528114918b231449182ff12f11366244847d09b11c7e004801706f11c760b28ce68e2f034c75d47138e36355c29f8713035e14a41b3871f0ae61c5a389c7131f6214fc2a28f5b0e393aee17c84bb1d753eee0628eba9f7306cc7064cb798ee32dc6384d53809e014c6a94fb789720db47a74fb5832e3832377c6ef1bbd3ece02a804f07dd3ec67d88722865717a403d805500a20caa7d8c07b0022122c23e838c9f5f013c02985f504813eb616f804f00a20bd40b581430be60cd41348d569f5701e41884fa99a9e0d9c7a74fa780f201cc1384d55877614a256bc04f00a6355c1798d548e1f) (q (ReplayFast.packedGroup 6 0x1cdc653842b0c1e0d3428d8cdd032e15a427e84de8f870bec3bb87c308e61d823e1c2f305ee0bec3bb875d08ee11cc48d875b82ca39043ad475d8eba20dc058847311ed1dde11e82f305f61f0c2df82f70f92208c3b987390856183c66e85df032e144c27e86d30eee045c5cf84de904702c442c47c985e61f0c23989748f8709ec17f8d31029635423cec871098621ba3a3c31d0e8e1a923c9c57310d11e464a687818ae624523b7c0150016035a3b5c5a90b4e1da607280a88ebf11e44ac4673821e10ac33982ea8e97043c671407980f23c743a5474f90461d3c05888988eb7211c3b580b112451ab601d85210d591d460d081ad00311d2e2eb8d1b1f7d19f618e867b0cfa19743358afe8cff38b447b465f906e2be441245e585fe0baa26dc96106a2256a26ac1651e4d11462d482871dad08f623d823c86fb1f0c7318a1284d70d54228423d86fa17ec17d88b10e961354268867f0bae10d47a682f3059e3ce41358dd705e60bec5608f1d09b601a40d6823c86fb19fc16784730e960df42fd82fb116212fc33f85d7118e10d47a682f705e63ce42d48ebb050a0a1c6a585e5069a0cf47c78dab1e622884292802f0a7e04240ae865f0ea2245c3c88451138d1d463ad87511212398c3af475b8eb6257a3a8d0110d7b1e4c73189c88bcb16a43a584d1097e0bec33f88c7086a17ec7a682f705e617e42f785f509be065c35e81bb1e3a148c7fb853f0bca197e424883910da372443545e584e63b344f989dd122e1e444b581650cbd0df62fd82fb08e610d41be80150a0e2b040c8855717110df617d85fb116219fc2eb84351e9a0bcc1be8f1d05a23ce21bec5fb05f622c43a5867f0bae10d41798007037606441be85a91e723b542f283710a511d2e3a585fb0cfe1d441d98d051b091d6e731876e8ea310d42fd84a106863d342f787511a4a36bc0dd8f1c8ea310d42fd84a107fa0d0c1c783a91c011d2e23d87510cfe0bec2fd8c8515461d2c15b81cf1b0919c6338869c8ea319fc17d847305ee1d423aac87d0e8a0594429475391d6282a3a8c2d11bc622cc2b88e9115051d2e33f82fb0bf6321455185d705e60c441298ebb15851bbe2b8894c8cff11cc17d82f705e61da43a886ef0cfe0bfc181875b118a02c47168fd908f222dc228834d06aa37f444e467f88ee19fc3a882f305ee0bec23987690e961d543a988c10f0211f4500475385f611cc3a8867f0e961d5417982f70ed205943a9847d0f021e723aaca0302ca1e7a3a5c67f0dde1d4417982f705f611cc3b4874b08fa1d5405881651c5a29b23aac2770f921d6c6a88c7702a2403a3a5c67f0dde1d4417982f705f611cc3b481630e96053c482474b8eaa02c4716847d11b919fe17982f705f611cc3b486ef04ee1d4421a85fb063a19ec33f865d0cde1a5c1468f6f02163cdc25184bf09ce1d2c05887b1120a1d523a5ca03120a2302377c75105e60bdc17d84730ed21bbc41a873508ee20b40b2847d202220ca377c75105e60bdc17d84730ed20bfc3778d310f021d340b2847711051bbe17b86ef08fa225a377c75105e60bdc17d84730ed209ec2fd847d08ee22043a581650dde12fc642810b1eee3b4a3a8c2f305ee1d44422847d10b5211617b82f30ea2209442e82fb08e61da43c0c5c5061217ec67885df097e1b4c642866f1ed51d4617982f705f611cc3b4827708fa1d444d088af12ee3c1c3c084bf11e91e06179847305f60bdc4bb88af04ee17ec642810b197a0baa3a8c2f305ee0bec23987690bf610d43c087511cc6228a3c0c5bf0bbe191c36986d10f0219bc63d830915f21b2466147698ed223dc41b875d016211f471689028ed311dc3b488470e6e20fc411830702ca34c423e88448ed311f44928769016222823b4ce2d12761da44ab4925924e2262450c761124a1d3a3b4c8a104ea17147138d6f0ed1228644c8e2d1141249e49189210ec2390c48d492584ea02c43b58769060e35440ac8cf08ecf247c3b380b11085241617f827b153e377a47accd31985237e48e8f710ec9236671b8a8491ab238c2b888ec89b72c2412682b684d7098c13584da918f11cc46348d394d237d43e248c788fa231a468c11f1e4d231e46388d10ae60bec74848d18ae62a0a465c34d08a10a3e6ae828e918f15cc17b888e91770c0c67848b98eee02c44b848b38f6e221c5038e6314ed22c62318aa31909229e5058e630f75227644e88a68d93042c58f469d86063dba2b4c841123a1d947318942894f16842cc85a50b562c9222ece4f0f6d0f060a882ea8143028407342a38b5216842d285ab1a860934128853c83230454253418f8b5216841398481090611cc200838d0722100c57b83c1031e0a1474c853f03220a8c759845d0ad2234c46f855f1dd61a922b4c48108e6120c1e08285031e06441518a6b04e61204239848308020e342018af707820a142d485a10722063c74c853f03220a8c22e8eb30d4a1b4434d855f125e0c247e28cf08abf10b4266845688bb3acc5128a1b1456249c46486a506121b4c3728c810abe1242151c5a90b420e4474c853f08020e342018af70d7e1b2465582a30a02176c3688c7b08ba231c45888cb11a222e42618ebe88bb2bdc51e845d06122494495890509863afc485445d8c063d447e242a38b7a15a42ed8ead0da21b6c63d869b0d2e1a7445989d5098e) (ReplayFast.packedGroup 6 0xa1c12a405788fa0bec04a87c508ee025411e847d00ae049c094893b015e291c08780b11eae196c330825d0c7602d2094c129012a11f411e8a56825304a404a847d021e254a0a9c0b11ac904a609381290162015c0b28095047a11f47fe863919621a4c6b28f57126904a602b8165012a08f423e847313f62484087809508fa015c49081271ee6286202bc127012a11dc11e82fb05e617ec09488fb12fe1dd44c6810f08e225bc23c8f57016210ac32d86610d4618ec3428ad115c211241df8057069a0fc426d4129847a0bcc17d8127012a04a44c2877311f211c44b68153130209ac3af4153825208f417982fb012a2614238896d11f21dcc09388cb1bf904a604a82f3133e0bcc094847112e904a604a82fb05ee0bcc094847d1206043c3bf412988fa10ac21f89771aca1a3c35184c5092d049e23e82f7012a224a05ac69d1bf629b2057c473140102560948127015e02d404a86fd0a8a151c0a982f3132d054e1798d05132104a617d823d012a02bc05a812902a6016432d825d0d4611dc32385871f96043c56e849b0ace29920a9c0590cc61b74330863b199e3fec6fd4129815e025405a80590cc61b7409385d905f611cc71685e119d2151c3cc8d050f3d049e23980af012a02d409480590cc218ec093823d05f6058c38e815282c7025405782fb1c5a1e6a0a9ce2d00b2197433d879509aa27f2094c23d05e60bec09380af016a02542398e2d00b2196c12e86a304ee25b43b8810f05dd049e093847705e6262a093c0af016a09dc04a823d0252049c0878152824f02bc04a80b500b21984342812708ee08f417d87830f4611bc3cb842b08920d348034129815e025405a80590cb6097423b82fb0d3a058c09487b082c702bc04a80b504ee08f40a9cfcb1add04ae07182cf16c504a60578095016a016432d825d0d3a198431d86a3024e11dc0958057136a11bc09483db15a2280a094c0af012a02d402c865b04ba09dc34e86a3047a0bec23786bd0bf60d9c69383f10a7e0efc7588652824f02bc05a809508ee08f417d82f3024e261c3d48a41021e016432d825d0d3a2982093c57108ee299206ec05d0cb21eca05ac477127203742398095015e0bec71680b50ec1037623980af012a0bcc33f40b582ca02d418f88910cf616246ce40b581ba02d470f85b912a902d60b2867d0a2e049c2ef8589051a198431d80b4824f1b4c36d86370cba1a5c096827909d20f840ce40dd82ca19f42f086d30c6e02d60a98126815f025423b823d05ee0bcc05780b5107e20dc41e80dd08e620ea06ec16516062e1442340b585ee11dc43f80af047a0bdc17980b5109e05941eb40b5815e11dc11e82f705e6025408780b502ca0374239884b1aca32e466240dd82ca130c42e40b599ce18e43498d65016a11cc42540b588e61262057c2f705f61d2204ac47308ee08f417b82fb02c60bcc39b85fb012a1c4c38487070e0a1bc40878128812b0df407182f702c608f417d87370ad2115417982cf1a1a02bc0ae8103016a025408783d7109d02565f38bad012a037400e8340816b058c17b8477047a0bec39b82f30e721d0c3a087630e9902be17d823d06fa0b3c68680e302c60bdc23d84730ad202ac22a8109009202bc05a873f0e761d0421587ab08ba1d142f081af0da6045c6e6834d0ed6137a05ac219024a047c119823917ce2fec5fb809501ba009c0be8634815f0df407180ab059e042417d823d1a1a0bdc239816305e61cdc2b4845504322fa45fa809501ba18cc6818621016a0bf4173810f024a213c437885f04722bc40578547033e300a173c16305ee0bcc17d87390e76117457840b597d202545fa80ab18160adc17381d9180e300c11980271f6202d21ebd01110f504a62f086d30c6e045c3368dcd15a235341a683d7077e2174436812900ae0fc224cc87506061e743a5437d82c615a417b82fb0e6a11cc413823d10560bcc23b8825105a059439b810f0856350441a416388e6058a177c2ef0eee1db424c416385e6058c1be89748eef159c4b9476d898625e21bec2f3047a0bec0b180b10ee610ac3b6873704ee0df40cb87770a7e178436981171b9a0d3426f85050ef636c43bc47778a5236bc292834d0ef213f42dd858e86fb0bcc11e82fb02c602c43b9876d0a1e1cdc2ec8b0b0cc2198c34286dd1b9a17842ef834d0eee16ec1be87788edb058c11e82fb05e61e1c21f80b111721dcc21587ab08f61db23c3c47305e6058c4ba475d86061d1a3adc9c5141d058e23d816286fb153c3cf41638e6e09dc11e82fb08e61d6c3ae80b106fa058c808437d8f0e1e9c21587ab0f760df42a28d050f7d0df621585e11c521b4c0cb81171b9a0d3426f850506fa36c43df47ab8a8e36f473e476b8ed62c023cfc2fb05ee22ca3bbc45d05f61e1222ec2fb0a8a1ef4682845c8ebb1d6c2398737047a0bec3ae87950f3e1d8e26188ba8ebb1cdc3ad847302ca404450b475b88e61cdc23b823d05f61d6c3ae89f7021e1e5a3aec47708e60bec4d3823d0e6e09dc05887a308561d742f086d3022e3734714834d032e146c3d484df0f5a14146d887aa8ebb151c2a287a91a0a1eaa3adc47705f61cdc338875b01621ec23adc73708ee11cc3388a028e6f11cc17b82fb0ecd15a63e1843f05e60bdc17d87770eba11dc2b480b10eb620fa2b4c43f047a0bec2ec82f70ec6))) (q (ReplayFast.packedGroup 6 0x1e62228c4730269105644783678aea1f4a054c0b701510c8625b8366826b1b1419080b5026a1054506854513521eac3ad4415882a29fc2a2848713851056228848708291eae1ca9012882b15144d68415137d1e1e2b989a2882b02d429f8575082a1fca228ca33016a14fc3cc8415835e32d429443678c1232ba09ac6c5064204d44ff8a17141e388c3d541358d8a02d409a8a7f150a15144e188210ae640244f84135859e0c843628ef9016a1c4c29f87870f5a01341b38d8d1d9e037c09a8dff05fa3cea09ac415146e04d453244158afe31fa1b3c2cf016a16c4389853f19de40241b38e7f08a23b3c0da852301be168c2ce82bd039610541ca8ee11f7a0fb403b806c8f5b15144d989ad137e15fc3b6478786423be405a853f1466298c2638799035e14a41a68cb28d8b02d43898ea10d8a101403f824b0a7e17540e785050e260b3c30d81fd0f0e1e9a3d5c76d13e91e8e0d988fe8f071e0c434432188f602d419081af0f461e642a2833f937e15d43f9432188f60b3c07180b50a7e149479d82fd0f4611dc2d485a30a52175c2d887ab067e0c843d685451366270c6cd89b08f5b29fc5278f1519e10c8605a853f0a4a16a476881cb059e038c79d85a30b621c4c2578aaf00fe012c10283210fd91eae29f8529009200e4102832702111e8e2d885051d420e245748f130f451e9e0da81a500311e8e389853f1c1a39fc0da80188f3f14fc294479d8a0e1424060479994f615d440b4797970e2a123cac5051ad11e1e19d85228f0715cc447477f86c2148a3bdc52906c228123bcc4c719951dde389853f1e7e0db426d85230a12405a3bac6df07d918a640a857b13c904d62638429026a338467e80ab01b218a2255c4ab0bf91dce26388668d6b1f3c73187fc8d4316cc63a8f1a8ce32e0c37445ff94ea279206ac0570481030606a80c08a2b151c4e144d3999e39ac36d411388f6150a05ac0b50a8e392423d811288b315c450743c98a8e3922089c0b50a82044c2ec85431466150463c86d3022e0f242418a0c822702d42a381131c910f2628a8ca4832315c451b41138baa073c167861b0e260dfc29f804d0ee6080205ac0b508ee176408984d28183030400c4113879202d416589410a7e175451781130f6e29e424381cf0c3610040c88a49021e19c435085fe832312ac6c581908793264451781130f6e29e41e48a49099a3ffc4a043c9945e0f240e781130f6e02d4389853f0bd2362c22c888719ee120450346a18afa067222cc5d5039e0b3c30d85b50ee21162338c4cd085a0ae415e82fd01b204d230dc2871e8d044e08985d909a7150c1e4c48701690df66888dd6822729e451785bd016a1c4c29f81cf1a3a221c1be82f5059218240b883c9065e0cd44a082fd061a09bc13b807f0226292421684cd0d4213f41c38f4286fb28bc05a848718f21b4463d837d09a629221becc7b14f213341be44d39a3a221c0e780b5096e14fc6c5899114f225041be86c90ce10f2617a817105921824197830d066a09bc1c0807e822712dc6c584d309423e846c383c91cbd02d605a8a5c8153044c05440b58bb202d42a18a6f0c3611ec517461b8b76177c368869b0906281c21485bb1a66056422b40b5816a073c389853f059e186c51787751e1e33b40b486b50339186e16781cf0a7e29e42ea84c70c3633c42be82fd1a111dd60e7871301c63e0c061804902111dce3a88e8a816b02d46f687b4816b176405a85430ee61dd205ac0b5128229744c88165202229e23bac4830a191dce7e48e8a816b14fc4a08a79199e3a2c3698fc904d2197444380b51c2d0a3e21480b1051e11123b8c1b1058d1db6263861a8a1b1edc5038e63110d027604e80b90a191dae16f875e8ec70bec175c06b097a050a12ec30918f6097466184bf05d6042c6e947618c1205c4609475f8c122f5a3a6ce45029e33ca3a5c4b51ea91c1625e87048e870b7c3874587819a161a3a0c26316991cfe03a81768e77065c3844739869632ec0cb873781561c266888e6f0c691af617d86bc8e0f07c477a411b84de046a359cee30d6616f456a458f8852171c27f858e8e0b0bec0358f01028a0efc74a46f185e609a417380fb06691af603582408d5f15c44df46a385e60cd2349c08504e10d5e4d5835713751a3616f8230817b033c05e467f802633e233ec2d705e218240ba832e8cf706e41214661896a269232cc60905ea3272328c0d315d616ac4cc4647980630642718c168c7710a42c744ad895a2dd231cc2ff1e6a31c231ac2fb171918ce01c8eda8b0f32545b48d770506161c7764589902215ec4f04587992a16ac1af8dd68ad3067c6314567849e129a293c0cd0a030b5c17344db86da12e46e344c58b3a149a095c2870255126e126823a89333a34541449780a201fa23cc5f10bf20cd2238c21b178d117602b824288a73d9c058828e889316f4280443d98ea114a21bc4371c3910ee21e843b003110fe34687c087c337647c784de87b7170435743d787d22ae21a0c34112b90df64a089911b4a29e21a0c9c113862184718890685df297451784c714f10b9e17b8d7484f33894532418d831a04bc15c40a9887a02a2135c5b30ca108f663b8c7d1c6508e609e8d97041508ce0498422833f3fe4544419d8b4216a429e416387de190c1f5412980d60fca093c81b102502d60cb8b0a815f) (q (ReplayFast.packedGroup 6 0x3b0428380d11ca91e764028dbf12591dfe59c8fb70f3a37120dbc2f71b02174c26f85a9036d0d762ac835c8abf170c2af42a38b320a8a3b5c00f0f3d1c5e1cb876a8b0f0bc42c340d38e2e034a218c5ed1b210ac6283877e81430ac4050435f88620d7a3d8c2591fd11e7e0048fe48ed70e7c7cb43639af20d8a2e9cd791fbd161e16a85d30b0d107620e876b01ef0b6465682e7035609a41fc824d0ace07ec07b82308ed710747e48d050e1300b446c8df911aa3fd4720406380c637ba382c3891e41186612184db0481145e35e863509b7098c10b41cd839a098c0fe441d9f723a2a01cc1b100720a721e5c2d91e4210721b2c34d0e0902565388991140e0254443402d816a0d9446a80b506ca23b401685730aea22fc80487da86cb0d941e58e8b1f46378c7458dd700d616fc2ef860f1d061b740cb80ab0d02383c3848df8879700b41b285bf0a7e0f2c67781970c1e31ca1e5c02d0e263b3c00a84830c321d6c1e585df069a1b4c08b847b0f6111be1348d8c86cb1f3c3b583650f9e0b64016804d09b611bc28b85bf0a7e1f443cf81651122096410281ab1d151f463e78365005a013429f8464883b3df4009841c88cb0bc474581ab04d211923e7c53f0e2600b41ae83648f7f17d411d46518ae625a21aec1b306ba0b6414c80b91d9d034e0698651133206f43df47c98afe08f23e1cde7111d0d762d4828105060d7476e4235846a345a3cfc9910a82265a3b9cde9141d1dae016876b06c91db60d880c916d11dae16c87131d1632b41738281050603241bf80188a23274c2b98a5088df121c01643b79a0a36321b2c02d06ca14441db876b08de38bc1ca8caa8ed7144401683b706d21866362802c876f1444016853f076e18646398cee8c331e0c1dbc511005a186480483b68dc332943d04619816a149c6da875b016210fa293c8bf0ae623b228bca5d0a82298a288c02d0906145a26dc7bd0a821eda1dbc0b50a4d0d961db802d0a2214fc6778365016a1b8426d80ab0c3236d463946e1876e00b4288853f19de0d9405a8c730a4f3a4429385750e61149e7648575016236d43ed451186ca363223fc79f11850ede7458365805a0edc23f8364876f00b429383b689370bcc134876a876f0d9401683b708ff401c7998c44876f0edc241802c876f0edc23d802c876f102405a850d08920edc43f88770ee622521dbc0b509350d9601683b708fe00b43709009076e1b8420480b5005a11bc22483650972378c6fc80b50bbe1b4c36d865d0d2e33543b685710a223374476476d94ba36e43db46e18dc20ede016876d076d1ec65a484428f3f398c3ac476da012145a370c02d1bae0da480343b7805a375c1db90068a8b27342b98a368a4f10646eb4517816a17646f188b30937145c2b8860f11d9119624d81fe87831194454433f8e5e1ffc73187d085f33aec5d18296819f183c42840bd819e06c40d180bc819f0be4370829d019e3c8205ec2f9017a3c8414b41358aea15e447040c185be3f5a016c5d90e2614fc01681350a860cfc29385bf0f923cac6ff8c910b52141c1a68b710156030470c89a8867f00b42ec8543026a02d4389853f0a8a23a43e18f2b1bfe32442d48507069a2dc463b80ab01821b4c6d98a0c826b00b429f81350782392419f81af0f3e14a219fc3c1067d04d6016853f0f920f04724876d135206bc294834d0f621e143e7825904d225740168e49035e14fc294834d0f621e1429385bf112236d40ae80ab1a2204d23e7c2fb0f9d1ec629382750f610f060168545078222323d8c0b11abd0f0605a88e90f620f0453f47cf8c6a090c0328f3c8f930cfc3e1c545005a1e62293c0b5116900b60168d050a4e39223dfc1a918e910ce2198c888153238c0548a78805b363429f802d1d1614147a245278a4e341429f8527005a14147a28d8c8f6706cc7ea45d383663e12293c5470a5a02d44718e8b0432149c4c885d312811e563848dd68d7731dc36e8681060a33022e9cc770dba1a0436886650b7e0bfc65b8f610636327c5ad4527805a151c13480b511c616fc29388870bbe09d436986d10cba199435d82df0a7e08140fe81c1054a0bf40818230878316fc2ef86d30cde09d418483c11aa100b60168d050ba6065c01680b518e61d3630786199d4e23b22e9c7950059134e6e68878879302c46b1402d805a02d4724854714f228bc50388e31d160f242e940a9860e02a467843c985e609a4269876b14b9025613a85bf18ee398c3078d6f0dba1edc0cb80ab0d021c246ea402d812a0f240168e8b016a238c0d58c770da2199405a88e30b7214fc4a0827b061231fc152857d03820674650874d132114561a889e0805b00b404ac51514f100b674583c9005a02542e9cccf0da231ec4c88ddf0153053c7204095816a238a016c0950ba602d4389853f05be09a43af8a5d110e238c5038275199e1b447318c7b0cca1edc0b5823108f20cd417e85eb18fe3b1430c8f510afa070406c8a490712067410181fd015210d401647b19292151448347ad85f62bca3d5c50506763a62154c205055207fa3cfc36d026b1e1c2a281348f0f279c53d476d90c2151444646c5a00e363209ac787137d02d609a84830169114621987a6816b114405a8545138626fc2bf89ad026a1db424089b2816b1b1409a80b514f61e7c1b689e68f3f1b1405a879f035e) (ReplayFast.packedGroup 6 0xa2a054c027012a1c247db836d097200b42ba80a9105a1f5c7cd80d3015602ec0658e5116023f0a054c0270e123a9c01680270bc21b6c34b86d30c6e02547db836d08e612e47cd80a90186034c05580bb0196059458088291eca2ce2069c0d31ebd05962de8fb7097202ac05d80cb089e2c0459c81971c3e1cd40b283050d6620aa061c027115902a61b684b9018e3c046d38c37095a3ada04acd8f004f02540db820d043e009c06182a705360a8423b85bf005a177436981170cde3b243e0894d015228da153c1b71b19087e0db8095053616fc01680c30bba1b4c36e866f0d020a9c49b821f10150a9e3e081651c8a2532150cfb7019a0d8a14dc0270f660832013c095111e00b4106850f133625342df85dd0da619741a586dd0d0219bc31c8026843f0bfc638821f0635083674581b78b7e02540db82f7018600b42ee86dd0d021b4c337894d035639a2013c5bf0bba1b4c337821304ea194c013820d18e106de04a888f04ea06dc2df802d1336194c62187c109021aec53241b79f46025406185bf005a177436986dd0d0219bc17d888f0426065c734894c81a706ec21e40c39336025604a80d30b7e00b42ee86d30aea0a843f140958186025402b829b036e00b404a80d3053611cc15385bf0bba1b4463d842706e634143e143738b7e177436886650da619747b883730f8d109e2df85dd0da2199450b887306e70c1c3a3814b16a50a9e14d809500ae030c15380c503510a9e06980c3012a0a6c23982a708ee015c25e85e915e60d962ec860a854f16fc01685dd0dba1a04369865d0e72045c153816d1a2202ac4398d6510f10a9e2df85dd0dba1a04369865d0e720a9c439433f9aca37340558364854f21fc71e8878853716fc069802d0bba1b4463d86d30cde15c446c829b12810a8633785e50292391214dcc710ac638ca069c7ef012a030c06980571be206de6bc81a9019202e42e98361079506a60dc829b035216a476541a9837235e414d8fd30b523822069c7ef012a00b42398427012a030c01680d300d612f402b816d0286042c31580ab0b7e1774369866f0ffa194c32f885c81a7176404a80c31be211cc016897501a612f402b85e90c162bca069c98b1c7a260a061cd8d0ca231dc36e86810da619bc04a8057018637540dc833e81871e4c01680950ca2015c63b86dd0d021b4c3378213032e0cfa04ac095036e034c2df80c3005a177436981170cde15d476488050e62336c80087e28153400466d409581a6025406180a90b7e00b40d440a9818615c405441a98bba1b7434086d3022e19bc17b81b91cd2247c49681b9035106de04a87b3036d06f6141828109be0d841b88018836f02547d18e8a83530dcc65240d38902025406682a101a61dfc7db84b906da06a40de843c81a7030c04a82a101a603340db85750ae61fd43928e470fb9034e06681b71d5e034a150c095092a3a2a04ac2a106ce025415082a71a0a00b42238872854310bc04a82a7018600b4109819708a23b247068e63054111462288e631a0a0a862df85dd0da21a6c36c86770f420a843de44519a0a1f22217c0c3085e16fc01685dd0da231ec43b8895099e377a223c5bf0bba1b4434d86d90cee21dc150888c885f10bc15385bf018600b42ee86dd0d021b4c32e87390b7e00b42ee86d30cde15d4764879d0fc610a465b856519b910be153842f0f2615cc3ad8e630f1d10be6c682fb012a16fc061802d0bba1b7434086d30cde06bc19fce690f010a9e24082a7012a16fc061802d0bba1b6c34b86d30c6e1e4c25c836d067e1d2443f88771996130443c842f095a02ac182433f8f260db47db80c71d7237141af8450860b332c3648dfa854f16fc061802d0bba1b4c32e8cbb0156025410981971b8a00b42df85dd0da2199413a80db0a89025618282a70ae2025419f43059bc616fc061802d0bba1b7434086d30cba084c65d819701561e5474542a789023a2c6f180c3005a111c6f586bb1bd9036e18280db054d111e2df85dd0da6197436e86810e7237521b9ccdb069a02ac37a84de81871fbc4be8df9018616fc01685db0da60dcc08b897519b602ac22346f58b522dc21b9c0cd06e510ce1b684ac86e706dc2ba87e50dea0d8e1b6877f06be10cc6e741b786c635e40dc81b716e230dc1b98f20892b0334223c2d905cd030e061802d1be2109c42c85bf0bb61b4c32e8cbb069602ac0cb8dc50ca1109e42c85bf0bba1b4c32e877d1ee225d2061cdf10f66030a067c3611e41030e0678df1005a109c06187ef02da344432840c38b7e176c368869b0db219dc36981170cba02ac06180b71976213438184291602111c1a682a10a46154442a4427890225d2067c0cf0b7e00b42ed86d30cba37c4213896f12f610a447d8fed0a06262440887b310a1109e01680cf12ea19444be84291c761fba067cdf1018e109c328836d1b8a034c0cb80ce884f00b42df85db0db61a5c369866d018e19441b68dc51d72034c2568197084e183c427884d09821252411c5711179206e0d384de8ffb09d43fe481586c2325a068cdc5167202fe06880bf1601204e6d38f311e211f962ba87e490233ed41a547c9942e1f2450647c38f8638cc44a47ef8aea1fba3fec27b106d1f4663781fa854310a42df82a08f9f15640d98cee848f091c0e942a18a0636c429982a11a651e7e25d84df1ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0423b81c500e10096128848705260b9c05581ab1f0a027418783751c920c140138297004a15742a1819f0b023192012ccad050206ac0d882890a5a0c5460d821904c63e7410b8bd3187200940be819b0c7e188468a861f16b61b0461881df17790c561218ab505ad0a767cf823a84a306c41498dd71aa60f2c65682810356086404e830f05120c541cb804d06b6009c1288a8106fe067c60e8c61177e00a414e4315852632b404e81b11aa60f2c0d58f8505ce02ac1878e49060a009c2468281035609441c4855d0a8615a2128c58104a208ec13183870b090c1644e8a8105e2151c1aa844b0d0a1b6c77b85da853b010c30f8621033634fc0be8c3318de30f214bc297053a2822178c8c51e120c0c1838898836306c469e4293843e0a4a123c205048e080216ac0e1158200347be42ab8e2a1bda14ec35106aa278a14bc35306aa271a14ac70104121c42149cea904cf02740134239804e3aa211ac6cf0071068e2f484aa82eb2a040cf8c4e81ef09b462540e1958212bc1958018813b03dc0188d7706ba3a2a038ca1511e21f1452b867312a500e62c485770af21fda019c57914ed00c6019803101fa2d5a019ce8b006203f4280403180663474018403380663e8c018403380623b7c01c8d5700620b540ba82f102d60314786810904620cd44de84630be600cc0a083151e42038403a8f1f078e01c201cc0391dbe00c201ccd57013a00e20c2c515140d0276149828300620b540ba82f104ce09bc0d8816b021208e403f8235155e12f4794403985aa3c34018c03108ee05d2018c2d506f605d423e80311f9200c417887a31d1500c62c3809d05aa0bc40188185052a2e5c18281a3053a0a5c01c83ed00660bc416a829705022d5c280855d05550c165cb83f7191e0d2c21185f3010e0fc20d1cb9705aa0bc418281b30356068c0d8855d0c620aae7e0832c852b02740188295030b014c0278d571ace353a018c587013a0b5417880c9030a00c414e829705560a0c01c83ed06863bb2018c09d0b0e03240c2829500610616002804f00aa355c1f68d790c6100c65cb826704d200c40c281b3036218c40bc83ec830b2e5c16a82f11ae2061401c8774852b05d416a82f107ae0a540d181b106c50f5e0ba83890eda3c821b9ccad1d150b0e0d98e8a830b0b54178829d060a0f5c133855d0309027604e82d504fe05d42eb85b50dc60b0c7bd82f103460dcc6c9800d06c50dce0ba81cf1f99027604e847d02e90d8e2da845f068e3df204ec46f013906166b882010502074a04ec41f05aa161c04e818516ae39241ba82ff8aba08320c2c2d5060a06cc2ae81850406094c17f430585aa35c40fd82811fde0bfe07d8230813b35dc16a817505e2027414e829703621c1204ecd7702ea16d417f80370526068c04e42ff85aa0b5e102853b03f500e601c8f22853700541bc417585ae0a6c16a82d702ea0bfc32c81e91e190b5e0ba83050c0e0b5a182c17505fe182416b42ff8b0e1232030c41f08020fdc1f8806108450b761fb842285af05ac06282d682eb161c0ba42d785ae0bc41b1832e82eb05d414d82dd09360bfc75442dd82ea123414dc2d705e20c146bd80fd0b420b7210fc6cf1d1505d60ba82d5043e122433e849b06e63dec650820105020a6c7f7437382ea06cc232429b883a3aa210fc48d02ea1b3c232417585aa0bc40ba8d770eda0f2c10f849b05360f5c6c6429b86e6109a0bac317051205d40d983730535109e1448175062e0a6a1f9c44b1d910f3e29c8fe683730b6c67f842282eb05d40dc82ff85ae0bc417f82d70bb20bc40f483f283730b5c0ba82f1079e35c4366828103721074102820104ce074a1f9c75f09190f5e1b08d98837305d41b982d705e20f3c6b885a507ae18243af8661037236321ebc5d909190f3e0d9817508ca0dce2ec841d0ab903261fb823280df0a7406485b5018619ec11d806f00ea2c921b1c29701420422196c2031fde0cb2182c2f103e20bfe07e829c8543100c49f420d841a0a841cf839917650a865dc839b18a9071651d8a57099a2a220bdc17b0a5e0712136c2ff060905d610f848905e20b5c3af81750f8a0a8407e837b0ae229dc30482f105ae1d7c4f681b985ae0bc42c181b9018609b457983d71d12099210fc21f09190d2e1198e2b06690c6e26387c6860b289c53584cd1f890bfe7738fc71f890be626e82db80fa0c5214dc88f0536266a153cea901863d4a150c29d05f20aac090429b9506087e36782d70c0e1bc4745420d98b62ed41ce8c50836f173416d8e92835317a42588af282cb3edc1b68e9c819f033c6e240d396222592067cfb706da12e461b83f3006610f47cd806d00ee021c1e78caa81532b0478e40958d3a234402c4027804e23b4067809501a61c24013802d1d4e0bdc6c781a9089202e406485dd0ba61b4c1a68117118632944664095804e034c04a87591186233467b8830812b02a404a80d3004e05b40168ea71a2202ac46188f31c222332069c4810151033e23b80a881773edc6e28b390176032c58040c385ee06a46bc81b90b060a5406480ce8153009c016809501521c2475382a105ee06a405580b90192174c1a685e10da6045c22588c28153009c46d80d3004e20c40168027012a02a4456847f0bc21b7434086d30cba230c061883081a7009c75340c39c7638b42c680ab0e76) (q (ReplayFast.packedGroup 6 0x7ec1428b010561072672c81c90396085a182ca8914ae29f446983da858f175c1824287850e0b1a158c04900320ac41b081f109bd0a060588b0d05010d0e05d80d281cb40547788522817f147c05f4079800e005407280791f7d0cb63f7899a814717442a684a91b8636bc2f585050b5e073c051833b0f4d0cae20589e0861f1eec187888a862b0d841b88f1c861f02c45054305850e3d2217bc269024d0bb63388e7285cf100466683f085b3073c4424285850a38d216ace21111d0b1e21c876880f301e4188403d809200f2162c35506a6257a065c50f1bf100f603480cb06de00f2161c23b049a07ea15ac65d0cde0a3a155c29d004d0a9e08180fd1a210a665dc81ab17a104a62638128852709a414982988547342c197429d848205ac120828910320a74565826906d50a7640c829984d21a32149cacb06d508d617a82df04690a3e02c8ee91edd0a262878dd6850715e43ef4281821e3532120c027005a090213fc19904ea0a3a120c24104cf143c46c42558a1e37cc7318a0e848315c401288190d4a1b4c32e850f111e1f0412088d51ee2283c2dc8a6508e609a416f8a37098e393421282fd1d49090624d881881830b7c026826905e608ec06087d084530bf430a421f81620a4428d8cd0825b08a409641d381a6375a0dec0df110d06de3b7839082fb00240be4111804a04420d4caf50c7905f60078f58826f15dc4f840df8aee21a2069c3b700c902de2ce861b1601019605b80d302fa176430580651b1a22ac33c810080cb176405b817d005a0094069860b1b1a0bec0d485e10da6045c6ac81d30f061d6c71681bd01560d3426f80650b4e168c2d4850904aa1eb409b8618816f12040698d8d05f6074c0b68d45036e137c29480650b52167416780b701be3e6415e406585f601920dbc477146a00b42ee86d3022e0d3410f406589be142458080650c31034e12080d306d21b12069c281004a05f40168241036e099c4f889e90bc21b7434086db0d2e1b4463d86d90cee1b4c337865d01a5099e2ec860b0bc21b4463d8d8d0f0e015c7b189f113d615fc4ed8f4113a506de140802d0bc21b6c34b824108e615cc0db8545137e207453240d38506034c133827f05123fac04a878a851324344888e728507259c3c689d909aa244a133c2670f12025443140d38ae6034a140c48104830094016824084ff21943bc873c84cf242c2b9892a84a310b430842418eb61e0c0d8843e847301f4188423582d60cd205fc5a7017e266210fc75b194a15120bec17d03a611bc2ac82c91aaa081210acf0307c105f6237817c830f0424071848c82fb074c0be821f0aa235fa0bec1d3005a061c10a82f50976363411d820700a61e7c1a682c90cb211cc0638cd702d6050417e810b146a176c36c86550da619bc176817c830f074c10a82f51b1a08ec66b830d030d087e16481d2842b074c6c682f30476090c1268ab5059207ea104c2c903f60ad408440ef859608c40778e0283a7149c0168d8d004e396410385bf0bba1b4c337879105d21e5a0c3c187042e15647448ec0821b09a408641bd8eb6373428841b78ae62a120d9c4d310e506c60588d611bca176a0d5c82f0d81068e1dc848c82fb245449c83a1120d051e2fe814702da182a0bac609034504a62de8d7281d71f6c2bd88be819f10cc0674097897a04a2012c097004a3f2410f40c5882e324a04bc0251f92025c09382d9012e0a9a05cc1d9056d027614b8356812f027404b8fc9004d025e20e8e8b0366027413382c50f4609fc5a085fb1b1a02e426f8f4f0b3a03140e583110576025c1638b0081733a2c0d98d8d0efe099c3d185ef058a2d040ba80b91f9a07240754175869a02ac05a8a350bb61b4c08b83f281ef03b415b40eb84fe02742da877116463eac21b8347003103363fd8628818b09fc15c809d16821fb415e80eb03f5030e2de85bb1459009616c8024807301f40e94025813a009417b8039091608e205ec8090af22032038c3bb048d00e601c848900e100e601282f7058600942fd80391a9e02f414c85a9037a031205ec0bd019a030c062c02505ee3a2a061c6cf091902f623e8071813a009417b82388073009417b8235013a009417b80270ff1009603886cf06e600e401280710b4a34b2038c0710b020274013830f02e901c60128cc7013a0c3c01c817d0186009425b85ab050603dc3d98fa3018a35140b680bd0282348c084804d1c920854038833b004e2a0467c8eff09d6313424c8953103e082461c8399187505f630281b681ef030c0128039096e0314786816d0e0d030e23b803880c301f41894039804a00e405e8fbb097a030a01cc017004a00e40be806105623a2a030c039004a005c0be80610f9e3a2a030c0250072005c0be8061043e03da0cdca171c46283a0bec1ab0a2d01861bf83890072009425e8071067601841f540f78f661572061cd53055501c602a8343017900e60128fa30f6600e2037c5c50c0219a43754025852600940d881ab01860a7465682810b4216942d584db00dd00961498cad004a05f40d88dd7050206ac24482d51f0a027423e84d904e601c418780f682fb06c41498d5307960b9c65681ab004a154c15180fd07f209041008387123101c644e82f1078213fc1368bc516921aa2012c29303563e141288cad0b4a00943a581b11f5e0f2c04e8ac1004e) (ReplayFast.packedGroup 6 0x252c03b405580aa023c08183fd08020ecc0788beb006f00dc0ab8c2281370564615408f88c20222046c33b091a11340c785ac8113119c041c2eb185500be2338bea803b006c041833b003a00bc1d6837906ee3bc42008e971a0a15441ae84b51f66058c6168e7f091200b461580d103890076614808306760ea42008c27010a2ec40398bdb003a138420883250d1502161e883d506ee00d45e44083984a13846148083010a040c5d84085808a02043128c270c9623f42064083984a13846148c0501062ec40408c27090e1002041c14b04150206022899d06c501de0a48bf880e703ec076821680b700b409340379bc2080a00dc01b0102118401b8c05029a052c61180a117d500de01b8c2500e601dc03a808f18422b245e480891762016c614808307a20f54613833d1da9020e0468f930c3e183404080751a92017410c821d1822307c0c48210806f01cc03b8075011e30845648bc901122ec404085a10b56023402d8c2916762cf41ef808317f21b2c6a48123043208945ed8c11013600dc1948111066e143c1ac408380ea01dc5648bc900b630a41ef8073011e30840448bb108c2020c58386270d0613b475e83ff091e0212041c0810b4216ac03a8b3b0432087404140858786309a041c1a9183d020600d807716762cf4041809f179202040428202813f006c6ee8c2500b630a41ef808d03760ed404f8bb0810711841d983cf1a3d006e02d8c2900ee01d4615801b09c630140448ac917622f24041809f811a016c6148d2b1f25020e00d807500ee016c6148c2b09c630145648bc907a20f5472e8c26803730ac00d8bc90106027a00dc05b185202340d18c0501122ec400d80430c4a192c209408d80b630a40468c2d073e0e645d88c250112069a046c077056230ac0468c25128e0c1623382eb82b22faa046c2b11856016c614839b1762022c040808918422f2460283df011a138c31642b180b630a46ee8c2507362ec411bc10301e6085e602814b17d5082e0798bea811b01740f88c1080b7082c615808d1762021c5e48091180a05245fc805b0d81082e048809f829e301202dc61f0c1a085c612808d1762021c5e4801b012230140a58beb013e016c1ec8c27093a082a02dc05b023a045210bc091034f30146ee81a3829e30aa0b7c145040e38fa086c2770bc21bf4714837f0db9034621d8f17003103160d780d2816f02d43724079835e01e42948d05201204340d780790a5216c404c85fd07d203442578d59200603141b88dff0b3a0f4410c80b71db205ba05bc02d004e0b3c05b81df05310316179826901a101e606281a31a0a031428f8507201201e42578f4a80f33414062851f0a0e402403c85fb1e9501e603c80992006155c0b7cd05012e067c1828a6880f3031428481af02de015c6ac81a3004e0b3c03c41a38a123964797874282df341480480c50a0e0e42062c1af09be16c404c80c501a24024682810d80ae3bc206ace07112503462fe83e9048503160d784df1672155c04c85b104c60344086807b018a2a3c0d180d5094e117a062c0990b62031411b8c82821b06bc26f8361201234141c740d1a01234145cb40999a0a1604080810d0cf1025e2d8806b012e02642188c8681333bf40b785eb012e344417d82eb0132014403585b101a2069c1b08ff71e0234a41a440d1812e344417d82eb013233e431a824505f6025c17580511a2202643bd80d102de17ac03585b1042e2c941588435093e03142ab81a282df025c17d82eb00a2167c77e81af0c6a09141d0816f078a1d020b7c4bd1e2205bc25043a185f6025c1758d11013233e204bc169012e03ec0d782fb097a01ac0a28bc10d7a18d459783c50cfe186204bc09700d60bec79581af0c31025e0b684bd1f520e8404b86bd0c6a09140bc409780d612f417d8521034e3c6404b43a186c2141c702437f832e1a0439b437388063eb408d436f80323c747794341832e3fca0ddc1bb06de00b44e041bb938639241a0895d006221841b789c10d4a1b4c32e81bb032e0dca0ddc34112ba00c443081bb0f0a0bd41b789c10d4a1b4c33780d3097a241c0c980ab02d634440a087f302163e344df434186de270435286d30cba3924012886106820dce585890686830c5c1b789c10d4a1b7434081bb0f0a065c069890706821f84103821b0d7a1fca0ddc1bb06de27041b981d3134615dc2bd89b9035e1fca1b9c36f13820dfc4d481b106de27041bf80b506e622d21bfc36f138200b408e86af13720dbc4e080cf015639440cb80ba86e726a4058836f1b6a27021b7c36f06e60bf423e89ad06fe257401886071a8e12144308785135202c47bc890686ff270c1b98303120d0dce23e89c3091226cc4d6862f0dd61a7c26385c3090a3db44d4436f938622d4483830908fa26b44e185c5090a12244d489b30852131c1b7862e858f173416342a58b8a0a947828cc28377009443040958d02198c33a8094834f06ec0d3801886df3854375436b88023e2c77883ea86d314dc69c436387a610321aec4031e5a326474f429b8d060f0a003c00705350196802806486b701941abc36d0a510d4e6e280648697004c00381be868f02d46404295852a1c8211fcb090fda08fa163c54d0951099600481bb00d20992158c509103501e60d7805700f218640348b011d9600620e4c1af04d2311403481c9058e))) (q (ReplayFast.packedGroup 6 0x44a115c1f503ee2a72089c11304560346013802d01a108ae2d885af1c15046e2d88e8a8227046c24382df005e0e042fb8597072a100c250826d16f500be089838b005e2b5c08d412787322dca017c113005e07dc0f081f503d614b454e801b159a2caa017c113070608bc0898fa7005e09c40458263045616540dd82f703ba3bec2be85af0b6208f41558126847b16c42d78a771322238c11e8a7885ef2dfc5bb839f153900be2ca859100fa00ba131cfa70b2a164404984d71e4a09c2117c22f0456098c189422f845e044c0f3836107161d02122c1eb16fd08be1158b6f0b5e009c540422b822616640e78ed0833f16040cf8b80835716442cc824906cd044e08985af0b620ecc2ae41138b6216bc11582f708ee16bc2d881130b5e16cc11582590b6216d45bf81ab140e222452f8993059e239468987b90b5e069a0d5cb7f03e62aac1b985af0b6608ac12c85b5142a057c4678a69133e15dc2bc89ef03560b3c55f88f100d6344c3e2422b8b6216d40168581174a0ddc1158245166e0dfc1c782ab053e2dfc2bb8571111e06640ee82c903e62d2c5558dc10c9218345838abf045e1a4a1c7ca710afe29e21bfc5b114de15c453d4377805a16045d2802d16b2158c2d88a71005a2dfc16782aa86e72cdc0f38b7e86c72e6c555836303750d9e15c802686c71adc1cd8b9286c317e46ac8fa681b7199c06d4119842604646db428f8eba0574181828e82fb182404c817c86bb00b401281b1011d0d6e43f81110f510d6646f874e81d703ac3e542c185821f8a001c64100050d4e012808e843b2f2c10e847117990d260fc81f704610cf63db808f0362281a0dec197037908d61b98234837b06f4307833c867f00b40e9819704260cf641188e08673065c0128328866f15d43e043298bb21d340af432582763bba0c7c18f10fd0c1605d848c85d7377c1838681029e0c72168c35b017e027a166c2fd051d0b062ba894c856312d404c8dca85070a0c48e429b8e321be210ac5b104290a4e1e48f70850b1e9413dce6313f108de2b88a50844b06bc0324165835e0d0a033c0d300ce059404f421d97961ec41108c14842f00b470540eb8c1e03aa108c06b156d020e055808282c3058426584e6841700940af41ed861a01fa0e2c6d30cba06ce148815e83530a2c0af40b983da02e20d3ce0b1ea6025c754403987220e4c00b803883471bb4317418f961624e208fcf6f023e01620c4c2cd06f505f625b87ac80cb3834032416f859e0a120b1c01302f9057e0478892829334642c985a516da17bc4c786190b360b0206dc5cb01b504ee05a85e082472c2c02c8119832e02ac706835280f306bc03c80d2822306c44ff4085822e19b404240f9a02224e2051c2d10145037e5448303133d03461678b7e818b0ef42ae409f9672034a04dce0f0c15023e20a8895011e026c1a680c4811f225401686a50da231ec04788791e823a6c04f887e8137225401686a50da6045c4478de3011a21cc04782d50a9e21840d9835110d2025c2b0809a818b023c0468ccf0c2e06ca054c0970189026e44a85b91086023c43c808d10e61d240878ad10d4e1aac33586750bba2be404d409f88ee21da047cde3011e027c069408f9086023c418827b005a223c44a86a506121b4c7b48c80811f2254068887f111e210c01685e1011e1d241b386dd0d021b6c34b8de30e1a135442c82650152037c17e816116be33d443b40df805a17843688c7b111e17a46f1862f1ca621dc21a8d2481a3223c421802d011e1d241b384af1bc617a42d88c9b10b222540af875c813f06bc3e5408d811a1f2c04f8887011a031204fc0df011b378c0478481019e223c046887f005a1c342de85db0db615d434b87d31f36027c43c8895098e13942048815202d027e2de802d1952395c20483bf1955026e05a8830811f223c6f1809706cd02362398876811305ac149408588560cfa041c4bd05f601ac0b786bc80ef005c00581be80e7043c57c405586060d1a022c4b503a500de07c8f92805f01d412583f48037006c11b8bb100aa309c1d783b3075230a4616808f184900761fb8ae4803701cc6158305003a30a4017809f180a006c572401d80aa309c00e8c25067208dc5d8839b07a61abc1ac402f803a309411b8bb100aa309c1fb8403185230ac1cd8045010226b430e84c10535007619d801d08aa0e3404f8c0501e2100c041401d803a3774044401d803a00bc59d8b3d1de214e429a85530119007601b801d00ee00dc02a8c9308da01dc25a809f180a2cec59e80350c62021409d813109e22fe40aa8c2a810b027c6028b3d1cea015c27b8af280ef01dc01b802f075630bc00e846d08ea0e2c356837501a6067a00ec481003901de01b8c29005e0cec02a8c27071a11b423a80850d5a0dd406989ee806f006c1fb8421167a2cec00d8f8907ee015404f8c0507ca00dc5f5846b08d230ac250842309e605545fc8133023100de0ac80d1185500be00d802f185204445f58077013500be616823717620e7c4d6802f046e30b4389809f180a05646158403006d027e0a7809e8223119c7c4409f813e30aa068c01b09f1027e02a8c27003637746128077185201cc1da83b3176230b4047c0450c4a192c2074073803601cc03b84611bba100c1c6834519ca12cc00e4077880613ac4a8405580aa30140d18055180a) (q (ReplayFast.packedGroup 6 0x2c2d885af072e00dc54b8043154a016c0ff8a950aba14b40bd8f5b1515016e1cb85b10b6600dc0218aa5067639ea021c017006e2aa41cc8aab1f2a00dc010800b010207ea01bc3970042005c2d885af006e2d140218b8f03ba2e6c2ae852d16ee07bc02d4043806e0e5c021405b959a2cca021c5b10b660dd400b8021168a00a42fb833b1eb639ec7d28abb166614b40bd4037872e00a401085b10b660e6c1cf803716962d0c1ba8f5b0d5a0f4455980dd164d00de1cd80370e2e07bc5b985b30d5900de1cd83970042002c2d885af03fe07ec2ae80371662377407a8b3502b22b4a01bc52d159900a60058b5d01ea04140364021804200dc021802900ba08640f185b10b5e016c0058b6b166e086c5ac402980860084014805d859e31ba014c04303c600dc0058017004217e411d807516d62cdc5ac8029072e0d8c5cb8ba51a5e2e62014c04303c6002c2fc8037047601d402e802880eb16bc016881e80bb002c5b5805d166d010e0058037004200a410285b10b5e15741cb800b16ba2cac113801f0016341c5ae40378042075c0ed8b7f005a16bc0cf40298052075c54e4029804200a4555802d0b5e16c40058a770b6a17e41028a95119e08ec63782a9055a2a840ab8a8c804300dc0108017008614ec5cd8075166e075c5bf40758b6216cc02e839707362e4c1ba8f5b07a2037455f405d803e089c68340438042010a01bc021001614ec5b54021806e002c01081d716b900de00580211536005c5b2839f0a5a2ca45488623039e191402e40218a5a008400b8037039e00ee1cb803b00bb152c1558548807719343128046806f16c42d981bb03ba0e7c5c7863106ea3d6c01d83d1157603745994021802e16c42d980210376077455283751eb618c41e88a8b0076037454a4021839e14b42d8839700423bdc155854911c629e434485df0cae1b4436e8c7b05d60982010c5b10b5e29dc54e81d707522a5428c8aa4802f005c2d785b1042d005e1d78021006e002c2d885af00ba157415481ff1fde005c36f405d80ba00dc00582d7003a03d40a78159159d0176010808700ba008401b800b0b6216bc03a807d04ae093c129842303fe13ac2ae8b3516ce2d1c5d08b550a5a05ec5218abd0ada0f8c5ca4087806e002c1548aef059e07ea02ec01d00ba0b7c189405d801611e4189405382962a32010c02115560ef400e8021154205345494043955600a60f18a9c80430ebc0108029006e002c102810500162dac5c58b210632089c12d40218052008429680370086014c00e805d09d604240f189010c3a34546ca8b4702b62cfa036cb0f02962b6a02ec01d083e0f4408481e305ba007c00580870082187430f8d150c1a01745b0815715b501766ca805d15650076048801c80a702ac005806d05ad010e0108037001603d416b4029804200dc596800b05ae03d40ab8ad2804300840148043083217dc27a8b2106d6119c0a58aec808717c401080291716002c5b585f909ea0cc459083190b6625d42d88c8f075e2e4c0dd8351058a258a010c037001617e408d8243010e0b7401083bd1716056c5ce402180420ebc2774021801600a45558037166e323c0108b210086188c309805303fd010e02183971a41014e0058b6b1716376c1998ca316b100a62d885af018900860108aa500522a5201bc053006d01b607f80f5158e055c5624037875e00dc03681ef01ea2bb4082814b164101b6036803703760e74040c0f5151a04140a58a9280db00dc07a8ae7020a052c58c4037806e2dcc029c03b0b6216cc1d38630806f2a7401b8b7f073a0ebc0dd40378b5e16cc1d88037091a13ac27a8b7b029e2c4a01bc46108ce00be5bd815915bd002e01780370376014c005806d04960204202893f01262a940bc81dc8127079c0f98b77006e00bc03681f3080a24fc040812703750206005811280db01b401b85b10b5e150c04081f303ee2dfa040c081001600b454e81f5155502060368037005e17dc1b5808080db002c11585950b2201b429e4081801600dc2d885af0b660202036c02f006e002c2fb85b10b5e16cc0ef81d5155a2aac54a802d00da0b9c040c375013a2a92036c02d001600bc01b8401154e16c42d78f5b0a562a9454c85190ada29ca005c0370bee00bc03682e71eb61004005805307d60fdc3a0400b806e00bc20085f700da0b9c7ad83eb0d7e16c42da8077001501b601b85b10b660dd403681f516e600dc0dd806d1eba07d41cd8b7680db16c42d9803706ea00bc200803f037616bc24684e11a6e01b41cf81dd171d01b65cc8b9b01022e4a005c037005e3e240dd85af0b660084005848d09d613d4036839d173a053c590406d8b6600bc01b85af091a13d42758b19029e2e42005c02f006e1afc0058015012617dc0fa81e11eba0324173806d023a1384073816702e22c4a0b3c0930b2216642d782710dce06ac15c8a8102da2c52073c093005e16442cc85af02ce052c18b82710dce06ac15c8a8101ce2b8a010c021003e2cc20f3c1df03ee00dc01785950b220fdc7c5889f0a7907761ce83991551044e1158aab03e62dfa029c02f00f600dc008838c806f17e40898713006e014c1228d5880a700dc08980530dfe2d3a01bc11300a617e4389804f072e16c42d781dd03e607d40f38b4b15562d6455f8b371ab20a5411080370df60a7c15541138766) (ReplayFast.packedGroup 6 0x45407182cf03b62fc40a88c00801b001400b873f06223f3c0424005810a05bc0248005035a09a40e9806908b900160b980850596001423980e30bae005c00680150c363efc0f6847b03760de408180fb050e343455781d303b61b7c106400d810a001400c81731fc20e1403f4005801e0014006801108f6364a024c085004a11cc00b8049001e0014006829b037e074c03b80e1001602dc26180be809311cc042813b0da618dc00b815d009201dc25f8a39001602dc04f80bf098621fc4ff87a9016204b205fc8a7111502de09d86d3022e15e405b84c30e661f540a98802816f15e409d86d3022e197443f89ff043e1ca203bc15d002e02142398076813f1ad43954077816a1b5443f81111d8e0d6a024c473010a038c2eb81d304fa0b3c1a5807706de012423d81bb010a0b3c2ec86df05fd005e00b808588f600c200bc0851a3a05b443f893908e627fc00b813b0da6045c337865d016a05ac0ae809f0af215dc05b80bf1b9a01644e88961051e277a05bc65d0a36063a04fc16d010a05740b5809c810b05740b6847302d6005c05b813b0dba1a0405a86d5010a031404f8994818b057405a84cb0da902160ae80b50daa132c0b580b50276057436a85790dba1a04042809f0fe102160b4816b016a057436a84bf01c6021421a8f1f096204142518d8907fa04c424b81d1047e0ada042c13b0da6002c0428136816f25d44ff80b50daa04ec36e8681013f056c18e40179a3a02d40b5816d08e605742fd8057027204cc04f8579017e02dc3f387cd0506005c40140bf901e03e43f440b782761b6c34b86d3022e02d405b409f82761b74340809f02761b6c34b86d3022e02d404e80b789d21b5420484bf190a002c2618dcd19d6033204fc9750ea60c7204ec98701f2298204bc5ed0c32263c0a1404382fa010c6eb40938b4a06345a840918162179a039c4b500e5023e2bc8a0681071f4c058880080b32c2c02c8197010500060008174810f00040a3408180023f7203ec0011e3501d60008c8680e7000464d406d80021b8a02fc0010b5901760c58aaf1919016e0d7803a80a70b9c1fb8eb4808f00c40298047019e11cc2ec80250076065c05584490eee07142ed4053806200ec0cb8025035e03aa023c03101523634018803b032e009404b8328807700c4069803b008e027c1ab8fb7017d011e01880d3007612f404b802d004a17642f086d31d92011c733815e808f19bc01382f50bb2057c1948821058205ac0a082b502160c2456e8ea704461f6201dc031068600c40168e0d00760c9436c867703363b0c5078a0d0a0614c201dc0311c1a00b40128ec30bb61b6433b85d902be06c43e087bd16221f1a01bc4af001500c601880268067000419040319d1600c401b8033053a1432019c29d0066297401d8053008e002a029c03b053a235466786d104ba2502023cccf0db61a5c3688c7b0b72130c5c2814d0c0500de044829d0bfe00b4019841f03760a7435286db0d2e29744f08e8108160bbc2398375030a0b7c6284033806e00b401d8043096e05c430480330156017c134876105fa0b6c37284bf084213ea019c02d007600cc14e81931281010e00081710c12084464387270ec500ee14e8a78806f00cc14e8031005a00dc47382750b7e194c240830e806f000401682f300660a74018803702ea002c01d86a51b6e1b4c32e866f00e612041ac403b800200cc01b82f3007605d400584b51936343c14e802d1136043c09f8b0503f22bf201dc29d067d00de016829d0eae1ed413a86a50da61b4463d80010cde16e417981750eca002c6b6869106120ba42b58490806700c414e8886805f1744254400b846e2924005802f100e025c288402f84323aaa00bc6a50da231ec369866f0d3a05546d2400b8016005c52b402986aa06ea00bc7a5002e0d744fc40218dba1a04369866f0fc2193c78540178902291401084e104da005c0058a5714b202dc18589328043002c52b8025011e11cc005828514ad002e012887908fa002c50f89331ef202c43d24017802e008452b82411491008600b8a570042235c3d2802d023209ea010c02510f1005e012887908fa002c50f88d705261e92005c48513f1000600580f30001002e0108001001617dc2d885910b3217e42d785b3076a005c6ee8f81037613ac1f581070ebe00bc0f282bd004e00a2017c1bb0bf2002c3af85f707d616c42d785b301a200a614b8b72804300bc0838000802f16bc2d98461091900060058043006e06ec01480210b6216bc2da815f00b6005c0fd8203032e14fc2aa801b1626053c02380010c3a341c68a8052802f00a400b80370086016c16780470c46184c12f803b00ba2c744778033029e2c7202ec029006e010c02386230c26097c312864b1ba100ee2d881348067011c311861304be00cc2d785b502be002c0218029004200dc02386230c26097c13082cf037616c401d8197033207fc72d8a78807716bc2da815f0b623b941098a790a8200ea000c5af0b6a057c02386230c26097c13085b10002007c4a28ee51a69016e082805a806716bc2d8803280b716bc2da815f0016010c01b81bb005200842d881fb0406065c29f85550036011c30e86231a2a184c12f80538066084c0e1832519be060a021c043020a2a72021c0211526002c021820301ea014a021c037076606ea01bc0290042)))) (q (q (ReplayFast.packedGroup 6 0x24c1fd8322810f182411a408598b2124c5fe400b8216002a03cc3a3037501de1cd81ba80eb0e7c0dd406b873206ea034c39d0375002e251800a80cf12940054065880e002a02ec3c50015016e1e3800a80b313440054055886a002a027c3f70dad000600080de809b000406a4047800229f2022c0010e4501060008ff8807b000451d403b80021f12016c00114d1009e0008a88804300044a9401f8002285200cc0011505005e0008011001a382c0d780ba802b3c7467a401180023aa2006c0011ea500160008e0a8007069c000c0030042011c000800d00060d0c002400d800a000c1b68ec102761b4c32e80250bb2065c0da8011015606ca000c0011b19001674580018002074c0d78dd68003005c0018481001a00642398015035e068416781ad032e04ec369865d004a063c016835f004e3c7455182d90002030c09d86d30cba02d400f8b0b051624a449e858d0009007e00f8001001a0094429875510820c04578402d8006006409d86d30cba18dc006801f004a0004055901705222b04429874510821c740054027802a06b40d08003002e31d400c835f015e1d4200bc003090200641678015035e065c09d86d30cba003400f80250002014402786f30e160a447f18124802b000c25c848308e60dac0018015003204ec369865d016a007c0128001039e1c6c00b8273004e3c741af82cf015603b407e81fb051a0adc12c822910a5009e01e8002802f000c01e80030032120c25c8017039e175400f82cf0902215c442861b1a9e03b4079850b0cf20d7c0fd86a1032a08b41354017804e007c1b2400d807615d4006802d00060084023813b0da619bc32e801f004a000400b804110a601643f54041801a005c7458021005a000c02380b5004a04340464017801a005a01dc00d000229c2018c38f14dd0036001802d001a06d40d2836d018e0042016cdd701523632010c4830005007e010813b0da6197400f8003004a176416080671d15009e2408002803f007c010c0190005007e179826902760b24369866f0042065c1a9823b0586081c12680ef05fa1b0c00f402182761b4c32e8003004a007c585808c803f005400bc001128100560b280038042176400181af00f2016c0698faf059e00540e484770c15005601080031a0a06bc069822500f217cc1b54003807600841a98001005a0bec013813b0da61974337801f00d202ac001806b1a2201640ae816b002e027457d8928800700ec013813b0da6045c000800308f600546528a2e802b00c4013801f000600ec03480ab002a0b3c02681090002399406c844108f602d402083dd0252272a020c01f0006399423d801f004e04ec36d869700020bbc2724031800229e200ac027000611ec00f813b0db61a5c0ae801502761b6c34b80010ae60f742748a5a802b00044f2801513ad000e00f802d0bb2000c00b848c800700ec013801f037600c403480ab02761b6432a86d1059e02d400085d9030e00fc0208351000616e44f24041837600040208a5c800700041a88003121d0106000832b0749000e1a980b3015a008410c8001069e1104308817f000500c609d86d3022e19741a9800105162c2c2c6844306a2243a00fc02d004e04ec369865d00420d4c0b6801f052202ac1be401f805a009c167816d0042010c05a8219032e00c400f83d100d618d468882990fda078407b401f859e121c05a829f0bb20dd40228c551766157400f80410a5a073c30e801b1a2a071a022c487037600040c24031805a00841538dd6804f009c018802d004200940008089037a0302016c02d004a000419e403b80421764022803b035e01e402d80d31f5e0b3c02a82b10392123202aca17004200ec02d8d0500aa066c1a3405592ea0c0c48f4045804200041128a06807700045034021805a00ec09d86d30042065c32e835316160b02010c8210b723a2c09d86d90cee383402284df09fa16a401087991da2070429940219d16034c03280210bb20c12022ce8b00ca034c01085d9060a3a2c06980651d920d346dd800b06e2383402e403b9d160ce401d4021904200b47458353004200ec0cb8d6b0581008616080210592208401686a50da61974764835316163d5c0cb804500ea19bc32e82f502e20b3458b4021904200b435286d30cba0d4c19682c100aa38c413b8b0b0ac6008203ac3370e6100ee032803a80d338b41a9405b844a016a033c12302bd0126370879a8033120c023401596be272a006c06701a6402c6ad82d0800b04ec368869b19b2056422d400185120004155813b0da60d4c337865d1032143c2b8894d00b237ca000c2ab06a6099c09d80050ae21b6c34b86dd1032253404a80cb05e600040b08a64800b0d4c155813b0da61974368800b0dde2c2c002851300190016002847303210016155813b0da6002c08b80050376106c22c401189723d3c21e40058ae20014241825506a5001615588190bb212f417d806b000a34440a2816b0292021a002c81909060d4c155813b0da601ac17d86dd0d02045c28785d9015636b40cb863504b2001404b8075090e026a002c15d02da05ac002831f12fa336c4ba400f8942002a006c5bd04a10016042813b0da6197407185d9000a0b3c16c81cf04e63c3c1938103039e00940fd81970351001600b80050e7e0034188804900ae021405a800f03a6018c0bb400f8256) (q (ReplayFast.packedGroup 6 0xd340078029004e010c008801f0f6e238c1498a2e801f00040058009069a181c66488010af2007c50340098002002c004860719923b22004c001003a11f40138009002635ec2db802b0f42003c3e3402b8002007400480131af616dc23e80430022114c13a88f3001e2332009c0010086004429f8557002602c422986b90b1609d428e88e28027000423e800b002a009c01587bc8013000400e8607199211f40058015004e009400480130aae1cb4015c0490d1e1a6c3d084290b8e0c6c22b4013832e000423e8043002a004c0154009832e004c020803b0011010600080110162357c2c68f670d32198c7b8868f0c0e332402180150aae010447140098086005401381090012091a01dc00101e611f40218015005700e4100401d8002181c664847d0086002c00c8015004e004401189ff0f5e01142ab8d830b6e0074009802b08961a3c34d8047021203640268453032e091c3b5803a809b010c00c80110b1a09d422d88c8808f0134000402b802a009c012800b00d601dc0db8baa803b00043038cc9008a155c0118043002a009c015801d0012091c0cb8047069a007a023c02700321ebc00589ff00860044229827511b5011600c80bc803b000423e8015003a2f945d48ef100d22f8a015c00108fa000400c8607199200ac2ab80bc8057000401f86071992011c34a8655005601141a68078808f006400589ff0046112c222834d005210a45118045800239846bd402b808600640138011001627fc3d788db14ba289c13f880c802700043038cc908fa009c02a840900ae01146bd859d005608c40f4852500261cba015c00108fa010c00a802a808b000401180270c0e33245588043001600640088025062e07dc1a481f1008a011c17e84c71a0218bc37482f90ece19743378c090c8e2f3c08f82be80af03cc07e805680ab000423e80151f1601460798c0f02962fba021c0010c0e156c00e805116f211f42e88015004e347c1c88b9701020d1475d804300c90146000805500463fc4303800b004e011402384c700b20d34028815d09ce340435882fd022e1c3c65287fe80a30004028802700aa181c2ad805b1fe2002c02c8007022a1c7c6d180251992253c104826f0c860494397405b80023fc4303810319923a2a02cc00100aa008c303855b008e009c02284c7004a002c3b3847d1fe2174400a8d1f07222e5c5be8c53068a01b403b8ebb176e2ffc0328103021e3324397405580020144303855b003a2f7c02a8bdd00ee2e9c08180f300af2f640a58bd480ab0004303855b08fa005477840518002122c026c47d002a009c012800b036d011e01380110016285c05887c6808b0004005847d00221e8405889f48047008c0138011001627fc05887ae803b007400c80450372032411840458002107c02283e51a9e0f9c01385d11b46011c0c48e4b07ee08cc118804d0a3e0c5402f812f00a2029c08a404d8462009c00580070e3e0454107804c80a3009c012800b009a148428f821d042a0484398404d804e009400580070e3e3e3c4a78121043a1cc2023c0011b46181c0fb86a31fe23a2a022c0010c0e332400f8e8a80130094005800880270044012800b0162023c04140098012004c06b40418332205c7c887da804f05ac013403d8b82170c519402d8aae0002013c00105ea181c19a802700420cbc6be81eb1b4635ec2e7802b85b60e4a013c00105ea181c19a82690002009c30382f5065e0cd4124802d0056022c07e813d03ee014403f8da305b500ee00084c51af500b60008021001635f401685571fe2091c3b58162805b000430382350042009c00c841f00160dd401d802d181a053c629402d80ee00b201dcbb7006f053c5d7402d98b2053c60740278002181c01382f50545009e000860705ea0cd425e8da303ee0dec64540218916000200acd7d000100460008d7d004a002c4398015069a00440128887003f00046c185571cc100560128019002a21fa00cc4890001005600a8017804a225200ac00d004a00541768876802b009416a40118002122c000802505c6122443f800b10e600a4008855300020094244887f001621cc014800d10ee22342e384c919650046000800b004a21cc00688770c0e12a444a85b7001f131c659400d88fa0002005c4850001001600085cd0a9a1eac6e140038aa6000600b800d000a082c00780030076007c0058021021e0004048400b807a004402b8099001e000c01b8af30042015401d801f0002182c04880590015003e0088027013201cc016802502be000c01d801f008a00f400c804d004209947ab82810cb600dc02a8c7b00fa011c0208e791a7612fc17e800f00b6005203ec0550a0a0e2403e404d9a0a009c0018025009a160402081af1cb209a463782df03f603f45f0403d8042000c01e801f004a057c0268f7880eb0b4c03a8bb91cda17cc169847d090a1224200805318b601dc62a894706763bc403d808680eb39b42f982d308fa1214389808500ea2ed4200806b17660cec0438ef080eb1c4c73685f305a611f4242806900ea314419d83910802021e04383ef006a028c31840878d8e3e1c1ba40859cda17cc244847d00a7014c20f4043810a315a011c489004500ce014858e8047120401180250099008e0558ab70086182425b8171010e13ec17a81410066042c2cd8023079a040458d830d0302) (ReplayFast.packedGroup 5 0x11c0338045035e0d3400588210b86157c659868713fe00fc0d14017800e004c0168016802b001c0168e0d002a004c00bc45501c900560038e0d005a39fc03885288027007c0068015000e00b400c8025119a21dc51384cb0025005600a80071a0a208200ac015001a28ca00ac02b001a001c0168025119a21dc00a857f146d005613a83071b3e32fc1a0806e800f00342b78019002e0104003800d007a0084012801510fe298c46d82750066297200ac015098e32cc7b680290d0e238c3768e86802b00542638049004d00560188023003a0052024c029196501060058772802f005c015c00d1479005e00588f3142e005c13a8021005600cc53c402b800e29fa00fc00d00550076214802509fe00a4652801f1ce21a3a003c021000d004e13a83071dca36841a082a4800f375c0058013008210247458035000600742fa85f31b4e3c441a6871f000e0efc6d58813039a018c31984970216017470d87728083006401a8003003a00342f980530009004e009800d008201243db88e3145e33ec53c40499be6003446a88d90ae233ec51b40138032008400588db001a009443f89ff04ea004c52e8a2700522e0c06d4047814e029402f404589821334535400180ea0002017c02f00010026004823880870b1c0004041801237e201fc00905e100ee00483108073174400040358b9a0002018c009131100ae004897c804f00244c840238012261a00fc00910b100762548000802b002445240138012262a008c2e500010016000848b000a004c5da40058002001401f80750aa6348462c8159029e0072002c0130002001400f801508fa080c2a98392800b000400a801108fa12140f481eb176a316c0348c511de20cec0028e7a803f002400f80611891007e0ab814d003b2fbc0788c0e802b0004004801108fa07645da8015039e076c62d806918a224fc150806118b2056c62440158002076423e803903b601d2008c00108fa121400881c1002608042a9855706d23bc462e800f18a1004600d80110027040c0284011800200442f18553000211f45bc80390102072c15982af17de055c624401180022ed423e848500ea316c034803918a217347c383750c623b6401a85f305cd003e01880290335002600082e10002122c00080190016003c4ff800902ba11f402188c313ea285c6808309123d003e000800f000211f42b780130012057401380110852005426384e70d62045c6528e1300521eda00ac04300320054008802314ba236c53184451f221a3a009c001002611f40218015002223cc53f8a79147a09d42e4802909fe18ea009c001001f11f400a8ef1003d0026000847d0012))) (q (ReplayFast.packedGroup 3 0x311a005c0211de100260108d210b02001c010800f001603cc00480b88017001c0108001177600b4005400f800e0084007801300022edc0f0801501e200da00ac007056e092401d4013800e008407981df056e00260048392801f003c5dd8c5f01e605645f9400f80260054005c00b00423bc40078bb2802b005407980070072093415e8567056d005600a82190096040c079800700420a7c3df802f03ca006c15b800904f2108c3238c09193e370200ace8b0027001c01c8021005a00047bf81fd01e6072c01d82ba800f0084003802d0032004c22a80170086141429182a10be6100401a85eb002a251c03d83870f4e) (q (ReplayFast.packedGroup 1 0x3dd456c819c800b003401080090016013c7788005004201dc5f68d2102b2314a005c04f001203a401080070072001403b800b010234840508c5302b6) (ReplayFast.packedGroup 0 0x88019000e0014004802100060002004c00501e6001c0e7800305b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21431 : (runProg 6 (evenMask 217) (s21431,get4 s21431 0) p21431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s21431 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5274 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1020 84),Z5772,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2019 71),(R Z7360 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z361 71),Z5401,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5868 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 (R u76 Z2281 76) 108),Z3619⟩,⟨⟨(R u76 Z589 76),(R (R Z5517 u93 93) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u15 Z1556 15),Z6272,(R u15 Z1556 15),(R u15 Z1556 15)⟩,(R u57 Z2512 57),Z4248⟩,⟨⟨(R u1 Z823 1),Z5626,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1797 99),(R Z6566 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5794,Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z7578 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R Z5429 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z5994,Z1355,Z1355⟩,Z2342,Z3722⟩,⟨⟨Z654,(R Z5549 u93 93),Z654,Z654⟩,⟨Z1634,Z6342,Z1634,Z1634⟩,Z2602,(R Z4716 u117 117)⟩,⟨⟨(R u84 Z891 84),(R Z5652 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z6706,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u121 Z2957 121),(R (R Z5026 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z5334 u93 93),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R Z1127 u118 118),Z5817,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2145,Z7686,Z2145,Z2145⟩,Z3489⟩,⟨⟨Z476,Z5466,Z476,Z476⟩,⟨Z1393,Z6096,Z1393,Z1393⟩,Z2402,Z3799⟩,⟨⟨Z701,(R (R (R Z5574 u56 56) u93 93) u120 120),Z701,Z701⟩,⟨(R u65 Z1695 65),Z6416,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2668,Z4944⟩,⟨⟨Z917,(R (R Z5705 u56 56) u120 120),Z917,Z917⟩,⟨Z1879,(R Z6891 u28 28),Z1879,Z1879⟩,(R u57 Z3029 57),(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z288,(R (R Z5360 u56 56) u120 120),Z288,Z288⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R Z5842 u127 127),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z7775,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3569⟩,⟨⟨(R u76 Z523 76),(R Z5495 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u84 Z1438 84),(R Z6196 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2454,Z3868⟩,⟨⟨(R u15 Z762 15),Z5601,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1744,Z6498,Z1744,Z1744⟩,(R u54 Z2722 54),(R Z4969 u93 93)⟩,⟨⟨(R u84 Z1003 84),(R (R Z5740 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u54 Z1940 54),(R Z7136 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5777,Z1032,Z1032⟩,⟨Z2030,(R Z7434 u28 28),Z2030,Z2030⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z365 71),Z5406,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1288,Z1288⟩,(R u108 (R u76 Z2287 76) 108),Z3661⟩,⟨⟨(R u76 Z593 76),(R Z5532 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1566,Z6296,Z1566,Z1566⟩,(R u121 Z2542 121),Z4288⟩,⟨⟨(R u65 Z845 65),Z5633,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1805 99),Z6592,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u57 Z2941 57),Z5003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1095 54),Z5800,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2086 57),(R Z7592 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨Z436,Z5438,Z436,Z436⟩,⟨Z1372,Z6010,Z1372,Z1372⟩,Z2347,Z3739⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5553 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1641,Z6358,Z1641,Z1641⟩,(R Z2611 u118 118),Z4930⟩,⟨⟨Z899,(R (R Z5669 u56 56) u120 120),Z899,Z899⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6743,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u121 Z2962 121),Z5036⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5341,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u71 Z1163 71),(R (R Z5825 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7736 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u76 Z480 76),Z5474,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1425 84),Z6136,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u15 Z2408 15),Z3835⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u65 Z1703 65),Z6440,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2689 u20 20) u56 56),(R (R Z4949 u56 56) u120 120)⟩,⟨⟨(R u84 Z945 84),(R Z5716 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,(R Z6961 u28 28),Z1908,Z1908⟩,(R u57 Z3033 57),(R Z5056 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5370 u56 56) u120 120),Z292,Z292⟩,⟨(R u84 Z1219 84),(R (R Z5850 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2230 99),Z7847,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3575⟩,⟨⟨(R u76 Z573 76),(R (R Z5500 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6212,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3882⟩,⟨⟨(R u76 Z795 76),(R (R Z5605 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1752,Z6524,Z1752,Z1752⟩,Z2731,(R Z4977 u93 93)⟩,⟨⟨(R u84 Z1008 84),(R Z5746 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1968,(R Z7192 u28 28),Z1968,Z1968⟩,(R u126 (R u121 Z3156 121) 126),Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5300 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5784 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z7491 u28 28),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,Z3325⟩,⟨⟨(R u71 Z369 71),(R (R Z5414 u117 117) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5968,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2308,Z3708⟩,⟨⟨(R u15 Z615 15),(R Z5537 u93 93),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6308,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u54 Z2561 54),(R Z4416 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5640 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6618,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2949 121),Z5010⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5324 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5805,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z7597,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨Z459,Z5445,Z459,Z459⟩,⟨Z1379,Z6048,Z1379,Z1379⟩,(R u126 Z2384 126),Z3759⟩,⟨⟨Z680,(R (R Z5562 u93 93) u117 117),Z680,Z680⟩,⟨Z1656,Z6370,Z1656,Z1656⟩,(R Z2634 u35 35),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u84 Z904 84),(R (R Z5684 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1850 99),(R Z6808 u28 28),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5345,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z7743 u28 28),Z2180,Z2180⟩,Z3521⟩,⟨⟨Z484,(R Z5480 u127 127),Z484,Z484⟩,⟨(R u84 Z1429 84),Z6176,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2428,Z3858⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1723,(R Z6456 u28 28),Z1723,Z1723⟩,(R u84 Z2696 84),Z4953⟩,⟨⟨Z961,Z5725,Z961,Z961⟩,⟨Z1924,(R Z6999 u28 28),Z1924,Z1924⟩,(R u121 Z3048 121),(R Z5204 u117 117)⟩⟩,⟨⟨⟨Z296,Z5375,Z296,Z296⟩,⟨(R Z1232 u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u108 Z2271 108),Z3593⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5506 u56 56) u120 120),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 Z1539 126),Z6232,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2490,Z4060⟩,⟨⟨Z800,Z5611,Z800,Z800⟩,⟨Z1757,(R Z6536 u28 28),Z1757,Z1757⟩,(R u62 (R u54 Z2777 54) 62),Z4981⟩,⟨⟨(R u84 Z1012 84),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1975 u118 118),(R Z7255 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3200 126),(R Z5246 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1076,(R Z5788 u127 127),Z1076,Z1076⟩,⟨Z2067,(R Z7528 u28 28),Z2067,Z2067⟩,Z3339⟩,⟨⟨(R u65 Z418 65),(R Z5421 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,Z5982,Z1338,Z1338⟩,(R (R Z2319 u46 46) u61 61),Z3715⟩,⟨⟨(R Z650 u93 93),(R (R Z5541 u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1614,Z6318,Z1614,Z1614⟩,Z2576,Z4652⟩,⟨⟨Z882,(R Z5646 u127 127),Z882,Z882⟩,⟨Z1830,Z6666,Z1830,Z1830⟩,(R u121 Z2953 121),Z5016⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5329 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5812 u117 117),Z1119,Z1119⟩,⟨(R u121 Z2125 121),Z7652,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3454⟩,⟨⟨(R u76 Z469 76),Z5455,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1389,Z6068,Z1389,Z1389⟩,(R u126 Z2391 126),Z3782⟩,⟨⟨Z692,(R (R (R Z5569 u56 56) u93 93) u120 120),Z692,Z692⟩,⟨(R u1 Z1666 1),Z6400,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2647 99),Z4939⟩,⟨⟨Z908,(R (R Z5695 u56 56) u120 120),Z908,Z908⟩,⟨(R u108 Z1858 108),(R Z6846 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z3019 57),Z5045⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5349 u56 56) u120 120),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1182,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R Z7760 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3550⟩,⟨⟨Z493,(R Z5487 u127 127),Z493,Z493⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6188,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R Z2450 u79 79) u127 127),Z3862⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5590,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1735,Z6486,Z1735,Z1735⟩,(R u84 Z2708 84),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u84 Z999 84),(R Z5734 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,(R Z7072 u28 28),Z1931,Z1931⟩,Z3071,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5394 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u108 Z2276 108),Z3614⟩,⟨⟨(R u76 Z584 76),(R Z5513 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1545 126),Z6248,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2500,Z4228⟩,⟨⟨Z811,(R Z5616 u127 127),Z811,Z811⟩,⟨Z1762,(R Z6552 u28 28),Z1762,Z1762⟩,(R u62 (R u54 Z2790 54) 62),Z4986⟩,⟨⟨(R u84 Z1016 84),(R (R Z5765 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2012 71),(R Z7322 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3206 126),Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5276 u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1021 84),(R Z5773 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7401 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z5402 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 (R u76 Z2283 76) 108),Z3620⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5519 u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1557,Z6284,Z1557,Z1557⟩,(R u57 Z2518 57),Z4264⟩,⟨⟨(R u1 Z825 1),(R (R Z5629 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1799 99),(R Z6568 u28 28),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4995⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5313 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u54 Z1083 54),Z5796,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2081 u120 120),(R Z7588 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),Z5433,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5996,Z1358,Z1358⟩,Z2344,Z3733⟩,⟨⟨Z657,(R (R Z5550 u93 93) u127 127),Z657,Z657⟩,⟨Z1637,Z6344,Z1637,Z1637⟩,(R Z2607 u118 118),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u84 Z892 84),(R (R Z5660 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6708,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u121 Z2958 121),Z5029⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z5337 u56 56) u93 93) u120 120),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1128 u118 118),(R Z5819 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7692 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3491⟩,⟨⟨(R u76 Z477 76),(R (R Z5470 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1421,Z6100,Z1421,Z1421⟩,Z2404,Z3800⟩,⟨⟨Z702,(R Z5575 u93 93),Z702,Z702⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6418,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2669,Z4945⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6922 u28 28),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z3030 57),(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨Z289,Z5364,Z289,Z289⟩,⟨(R u84 Z1209 84),(R (R Z5844 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2222 108),Z7796,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3570⟩,⟨⟨(R u76 Z529 76),(R (R Z5496 u56 56) u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1439 76),Z6198,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2463,Z3875⟩,⟨⟨(R u15 Z768 15),Z5602,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1746,Z6500,Z1746,Z1746⟩,(R u54 Z2723 54),(R Z4971 u93 93)⟩,⟨⟨(R u84 Z1005 84),Z5741,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1954,Z7147,Z1954,Z1954⟩,(R u108 Z3105 108),(R (R (R Z5232 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5294 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5778 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2041,(R Z7444 u28 28),Z2041,Z2041⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z5407 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5954,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u108 (R u76 Z2288 76) 108),Z3691⟩,⟨⟨Z599,(R Z5533 u93 93),Z599,Z599⟩,⟨(R u15 Z1569 15),Z6300,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u121 Z2547 121),Z4292⟩,⟨⟨(R u65 Z847 65),(R (R Z5635 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1808 99),Z6594,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u57 Z2946 57),Z5005⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z5801 u127 127),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z7594 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨Z440,(R Z5439 u117 117),Z440,Z440⟩,⟨Z1373,Z6022,Z1373,Z1373⟩,(R u126 Z2377 126),Z3741⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5555 u93 93) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1653,(R Z6362 u28 28),Z1653,Z1653⟩,(R Z2612 u118 118),Z4931⟩,⟨⟨(R u84 Z901 84),Z5670,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1847 99),Z6746,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2963 121),Z5037⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5342,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u71 Z1165 71),Z5826,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7738 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u76 Z481 76),(R Z5477 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),Z6168,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u15 Z2411 15),Z3837⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5580 u93 93) u127 127),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u65 Z1704 65),Z6442,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2691 u20 20) u56 56),Z4950⟩,⟨⟨(R u84 Z948 84),Z5719,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1920 u117 117),(R Z6972 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3034 57),Z5197⟩⟩,⟨⟨⟨Z293,Z5371,Z293,Z293⟩,⟨(R u84 Z1220 84),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u99 Z2233 99),Z3579⟩,⟨⟨(R u76 Z574 76),(R Z5502 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6224,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u108 Z2485 108),Z3883⟩,⟨⟨(R u76 Z796 76),Z5606,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1754,Z6526,Z1754,Z1754⟩,Z2732,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u84 Z1009 84),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1971 u118 118),(R Z7217 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3195 126),Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5301,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5785 u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z7502 u28 28),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,Z3326⟩,⟨⟨(R u71 Z370 71),(R (R Z5415 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,Z5970,Z1322,Z1322⟩,Z2310,Z3710⟩,⟨⟨Z632,(R (R Z5538 u93 93) u117 117),Z632,Z632⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6310 u28 28),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u54 Z2567 54),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z5641,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6622,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2950 121),(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,(R (R Z5808 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z7604,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨Z460,Z5446,Z460,Z460⟩,⟨Z1381,Z6050,Z1381,Z1381⟩,(R u126 Z2386 126),Z3760⟩,⟨⟨Z681,(R (R (R Z5563 u56 56) u93 93) u120 120),Z681,Z681⟩,⟨Z1657,Z6382,Z1657,Z1657⟩,(R Z2637 u35 35),(R Z4936 u127 127)⟩,⟨⟨(R u84 Z905 84),(R (R Z5690 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z6840 u28 28),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R u126 (R u121 Z2997 121) 126),Z5042⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5346,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5833 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,(R Z7745 u28 28),Z2187,Z2187⟩,Z3545⟩,⟨⟨Z485,Z5481,Z485,Z485⟩,⟨(R u76 Z1430 76),Z6178,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2429,Z3859⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1724,Z6460,Z1724,Z1724⟩,(R u84 Z2701 84),Z4956⟩,⟨⟨(R Z969 u67 67),(R (R Z5729 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1925,Z7001,Z1925,Z1925⟩,(R u121 Z3058 121),(R (R Z5205 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5379 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5858 u117 117),Z1235,Z1235⟩,(R u108 (R u76 Z2272 76) 108),Z3595⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1541 126),Z6236,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2495,Z4100⟩,⟨⟨(R u76 Z801 76),(R Z5613 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1758,(R Z6538 u28 28),Z1758,Z1758⟩,(R u62 (R u54 Z2780 54) 62),Z4983⟩,⟨⟨(R u84 Z1013 84),(R Z5752 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1976 u118 118),(R Z7256 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3202 126),(R (R Z5255 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5308 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z5789,Z1077,Z1077⟩,⟨Z2069,Z7531,Z2069,Z2069⟩,Z3341⟩,⟨⟨(R u65 Z421 65),(R Z5425 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,Z5986,Z1339,Z1339⟩,(R (R Z2320 u46 46) u61 61),Z3716⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5544 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6328,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u54 Z2579 54),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z6682,Z1831,Z1831⟩,(R u121 Z2954 121),(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5330 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),(R (R Z5814 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),Z7655,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3456⟩,⟨⟨(R u76 Z470 76),Z5456,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,Z6082,Z1390,Z1390⟩,(R u126 Z2393 126),Z3783⟩,⟨⟨Z693,(R Z5570 u93 93),Z693,Z693⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6410 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u99 Z2649 99),Z4940⟩,⟨⟨Z909,Z5696,Z909,Z909⟩,⟨(R u108 Z1859 108),(R Z6847 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3020 57),(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5350,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5839 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z7761 u28 28),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3563⟩,⟨⟨(R u15 Z512 15),(R (R Z5491 u56 56) u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u84 Z1435 84),Z6190,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2451 u79 79) u127 127),Z3863⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5591,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1739,Z6492,Z1739,Z1739⟩,(R u84 Z2712 84),(R Z4965 u127 127)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5735 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u54 Z1934 54),(R Z7097 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5219 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5396 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 (R u76 Z2277 76) 108),Z3615⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5514 u93 93),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 Z1546 126),Z6252,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2504,Z4232⟩,⟨⟨(R u1 Z814 1),Z5618,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z6558 u28 28),Z1763,Z1763⟩,(R u62 (R u54 Z2792 54) 62),(R Z4987 u117 117)⟩,⟨⟨(R u84 Z1017 84),Z5766,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2013 71),(R Z7333 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126),(R Z5267 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5282 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),(R Z5775 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7413 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z363 71),(R Z5404 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 (R u76 Z2284 76) 108),Z3633⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5523 u93 93),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u15 Z1559 15),Z6288,(R u15 Z1559 15),(R u15 Z1559 15)⟩,(R u121 Z2535 121),Z4276⟩,⟨⟨(R u65 Z840 65),Z5630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1802 99),Z6580,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5798 u117 117),Z1088,Z1088⟩,⟨(R Z2082 u120 120),(R Z7589 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3359⟩,⟨⟨(R u65 Z430 65),Z5436,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z5998,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2345,Z3735⟩,⟨⟨Z663,(R Z5551 u93 93),Z663,Z663⟩,⟨Z1638,Z6348,Z1638,Z1638⟩,(R Z2608 u118 118),Z4926⟩,⟨⟨(R u84 Z894 84),Z5661,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1844 u44 44),Z6710,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2960 121),(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5338 u93 93),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5820 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7694 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3495⟩,⟨⟨(R u76 Z478 76),(R Z5472 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1422 84),Z6102,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u15 Z2405 15),Z3830⟩,⟨⟨Z703,(R (R Z5576 u93 93) u127 127),Z703,Z703⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6430,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2674,Z4946⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5714 u56 56) u120 120),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1899,(R Z6936 u28 28),Z1899,Z1899⟩,(R u57 Z3031 57),(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,Z5366,Z290,Z290⟩,⟨Z1210,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1210,Z1210⟩,⟨(R u108 (R u99 Z2223 99) 108),Z7817,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3572⟩,⟨⟨Z535,Z5497,Z535,Z535⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6200,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3880⟩,⟨⟨Z774,Z5603,Z774,Z774⟩,⟨Z1749,Z6514,Z1749,Z1749⟩,(R u54 Z2726 54),(R Z4973 u93 93)⟩,⟨⟨(R u84 Z1006 84),(R Z5742 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1961,Z7165,Z1961,Z1961⟩,(R u108 Z3117 108),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5295 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5780 u56 56) u120 120),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7445 u28 28),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3318⟩,⟨⟨(R u71 Z367 71),(R (R Z5409 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5962,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u108 Z2289 108),Z3696⟩,⟨⟨(R u15 Z602 15),(R Z5535 u93 93),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1584,Z6304,Z1584,Z1584⟩,(R u121 Z2548 121),(R (R Z4304 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),Z5636,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6596,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u57 Z2947 57),(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,Z5802,Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z7595 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380⟩,⟨⟨Z450,(R (R Z5440 u56 56) u120 120),Z450,Z450⟩,⟨Z1375,Z6026,Z1375,Z1375⟩,(R u126 Z2380 126),Z3756⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5556 u56 56) u93 93) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1654,Z6366,Z1654,Z1654⟩,Z2613,Z4932⟩,⟨⟨(R u84 Z902 84),(R (R Z5677 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1848 99),(R Z6769 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2964 121),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5343,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u71 Z1167 71),(R Z5827 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),(R Z7739 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3517⟩,⟨⟨(R u76 Z482 76),(R (R Z5478 u56 56) u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1427,Z6172,Z1427,Z1427⟩,Z2413,Z3840⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1712,Z6448,Z1712,Z1712⟩,Z2694,(R Z4951 u127 127)⟩,⟨⟨(R u84 Z950 84),(R (R Z5722 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1921 u117 117),(R Z6982 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3046 121),Z5198⟩⟩,⟨⟨⟨Z294,(R Z5372 u127 127),Z294,Z294⟩,⟨Z1222,(R Z5852 u127 127),Z1222,Z1222⟩,(R u108 Z2269 108),Z3589⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6226,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u108 Z2487 108),Z3885⟩,⟨⟨(R u76 Z797 76),Z5609,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1755,Z6532,Z1755,Z1755⟩,Z2735,Z4979⟩,⟨⟨(R u84 Z1010 84),(R Z5748 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1973 u118 118),(R Z7249 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3198 126),(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5302 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5786 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2057,(R Z7512 u28 28),Z2057,Z2057⟩,Z3333⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5974,Z1336,Z1336⟩,(R (R Z2316 u46 46) u61 61),Z3712⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6314,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u54 Z2572 54),(R Z4540 u117 117)⟩,⟨⟨Z859,(R Z5642 u127 127),Z859,Z859⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6662,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2951 121),Z5013⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5326 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5810 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z7624,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428⟩,⟨⟨(R Z461 u12 12),(R (R Z5451 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,Z6060,Z1384,Z1384⟩,(R u126 Z2388 126),Z3762⟩,⟨⟨Z683,(R Z5564 u93 93),Z683,Z683⟩,⟨Z1658,Z6390,Z1658,Z1658⟩,(R u99 Z2642 99),Z4937⟩,⟨⟨(R u84 Z906 84),(R Z5692 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6843 u28 28),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5347,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5834 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z7746 u28 28),Z2189,Z2189⟩,Z3546⟩,⟨⟨Z486,(R Z5484 u117 117),Z486,Z486⟩,⟨(R u84 Z1431 84),Z6180,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2438,Z3860⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1726,Z6482,Z1726,Z1726⟩,(R u84 Z2702 84),Z4959⟩,⟨⟨(R u84 Z997 84),(R Z5731 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z7043 u28 28),Z1928,Z1928⟩,(R u121 Z3059 121),(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5381 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R Z5859 u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2274 108),Z3596⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5508 u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 Z1542 126),Z6240,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u108 Z2498 108),Z4204⟩,⟨⟨(R u76 Z803 76),(R (R Z5614 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1759,(R Z6548 u28 28),Z1759,Z1759⟩,(R u62 (R u54 Z2781 54) 62),Z4984⟩,⟨⟨(R u84 Z1014 84),(R (R Z5758 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2007 71),(R Z7297 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3203 126),Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5309 u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5792 u117 117),Z1079,Z1079⟩,⟨Z2071,Z7538,Z2071,Z2071⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z5426 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R Z5990 u28 28),Z1340,Z1340⟩,Z2336,Z3718⟩,⟨⟨Z652,(R Z5545 u93 93),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6330,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2584 u58 58),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R Z887 u20 20),(R (R Z5649 u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z6702,Z1834,Z1834⟩,(R u121 Z2955 121),Z5019⟩⟩,⟨⟨⟨Z87,(R Z5332 u93 93),Z87,Z87⟩,⟨(R Z1125 u118 118),(R (R (R Z5815 u56 56) u120 120) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),Z7659,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3471⟩,⟨⟨Z472,Z5458,Z472,Z472⟩,⟨Z1391,Z6090,Z1391,Z1391⟩,(R u126 Z2394 126),Z3789⟩,⟨⟨Z699,(R Z5572 u93 93),Z699,Z699⟩,⟨(R u65 Z1692 65),(R Z6412 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2661,Z4941⟩,⟨⟨Z910,(R (R Z5699 u56 56) u120 120),Z910,Z910⟩,⟨(R u108 Z1861 108),Z6848,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u57 Z3021 57),(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5351 u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R Z5840 u56 56) u120 120),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z7762 u28 28),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3564⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5492,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u76 Z1436 76),Z6192,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2452 u79 79) u127 127),Z3864⟩,⟨⟨Z758,(R (R Z5595 u56 56) u120 120),Z758,Z758⟩,⟨Z1741,(R Z6494 u28 28),Z1741,Z1741⟩,(R Z2713 u120 120),(R Z4966 u93 93)⟩,⟨⟨(R u84 Z1001 84),Z5736,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u54 Z1936 54),(R Z7129 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5397,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R (R Z5866 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u108 (R u76 Z2278 76) 108),Z3616⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5515 u93 93),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1553,(R Z6256 u28 28),Z1553,Z1553⟩,Z2507,(R Z4240 u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R Z5622 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z6560 u28 28),Z1764,Z1764⟩,Z2825,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u84 Z1018 84),(R Z5767 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7357 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R Z3210 u118 118) 126),Z5271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5289 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5776 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z7424 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5405 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R (R Z5871 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u76 Z2286 76) 108),Z3656⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1560,Z6292,Z1560,Z1560⟩,(R u121 Z2541 121),Z4284⟩,⟨⟨(R u65 Z843 65),Z5632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1803 99),Z6584,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u57 Z2940 57),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1089 54),(R (R Z5799 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2083,(R Z7591 u28 28),Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u65 Z431 65),Z5437,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z6006,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2346,Z3737⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5552 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1640,Z6350,Z1640,Z1640⟩,Z2610,Z4929⟩,⟨⟨Z897,Z5665,Z897,Z897⟩,⟨(R u99 Z1845 99),(R Z6738 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2961 121),(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z5339 u93 93) u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u71 Z1161 71),Z5821,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7733 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3498⟩,⟨⟨(R u76 Z479 76),Z5473,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1423 76),Z6134,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2407,Z3833⟩,⟨⟨Z704,(R (R Z5577 u93 93) u117 117),Z704,Z704⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6438,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2680,Z4947⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5715,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1902,(R Z6949 u28 28),Z1902,Z1902⟩,(R u57 Z3032 57),(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5369 u117 117),Z291,Z291⟩,⟨(R u84 Z1213 84),(R Z5848 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z7834,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3574⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5498 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1461,Z6202,Z1461,Z1461⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3881⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5604 u117 117),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1750,Z6522,Z1750,Z1750⟩,(R u54 Z2729 54),(R (R (R Z4976 u56 56) u93 93) u120 120)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5744 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1963,(R Z7178 u28 28),Z1963,Z1963⟩,Z3119,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5297 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z7448 u28 28),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,Z3320⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5964,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2295,Z3707⟩,⟨⟨Z609,(R Z5536 u93 93),Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6306,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,Z2560,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z5639 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6610,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5323 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5804 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z7596 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413⟩,⟨⟨Z458,Z5441,Z458,Z458⟩,⟨Z1378,Z6028,Z1378,Z1378⟩,(R u126 Z2382 126),Z3758⟩,⟨⟨Z679,(R Z5559 u93 93),Z679,Z679⟩,⟨Z1655,Z6368,Z1655,Z1655⟩,Z2620,(R Z4933 u117 117)⟩,⟨⟨(R u84 Z903 84),Z5678,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z6783 u28 28),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5344,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5829 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),(R Z7740 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3519⟩,⟨⟨Z483,Z5479,Z483,Z483⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6174,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u15 Z2420 15),Z3854⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5582 u93 93) u117 117),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1714,(R Z6454 u28 28),Z1714,Z1714⟩,Z2695,(R Z4952 u93 93)⟩,⟨⟨(R u84 Z952 84),Z5723,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),(R Z6998 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z3047 121),Z5202⟩⟩,⟨⟨⟨Z295,Z5374,Z295,Z295⟩,⟨(R u84 Z1225 84),(R (R Z5854 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u108 Z2270 108),Z3591⟩,⟨⟨(R u76 Z577 76),(R (R Z5505 u117 117) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6228,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2489,Z3886⟩,⟨⟨Z798,Z5610,Z798,Z798⟩,⟨Z1756,(R Z6534 u28 28),Z1756,Z1756⟩,Z2738,Z4980⟩,⟨⟨(R u84 Z1011 84),(R (R Z5750 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1974 u118 118),(R Z7252 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3199 126),(R (R Z5244 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5304 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2058,(R Z7526 u28 28),Z2058,Z2058⟩,Z3337⟩,⟨⟨(R u65 Z415 65),(R Z5417 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,Z5978,Z1337,Z1337⟩,(R (R Z2318 u46 46) u61 61),Z3713⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5540 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1606,Z6316,Z1606,Z1606⟩,(R u54 Z2573 54),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨Z864,(R (R Z5644 u56 56) u120 120),Z864,Z864⟩,⟨Z1818,Z6664,Z1818,Z1818⟩,(R u121 Z2952 121),Z5014⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5327 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1116,Z1116⟩,⟨(R u121 Z2123 121),(R Z7633 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3452⟩,⟨⟨(R u76 Z467 76),(R Z5453 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,(R Z6064 u28 28),Z1388,Z1388⟩,(R u126 Z2390 126),Z3763⟩,⟨⟨Z687,(R (R Z5568 u93 93) u117 117),Z687,Z687⟩,⟨Z1659,Z6394,Z1659,Z1659⟩,(R u99 Z2645 99),(R Z4938 u93 93)⟩,⟨⟨Z907,Z5693,Z907,Z907⟩,⟨(R u108 Z1855 108),(R Z6845 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3018,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5348 u117 117),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5835 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z7754 u28 28),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3547⟩,⟨⟨Z491,(R (R Z5485 u56 56) u120 120),Z491,Z491⟩,⟨(R u76 Z1432 76),Z6184,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2449 u79 79),Z3861⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R Z5586 u93 93) u127 127),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1729,Z6484,Z1729,Z1729⟩,(R u84 Z2707 84),Z4960⟩,⟨⟨(R u84 Z998 84),Z5732,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u54 Z1930 54),(R Z7058 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u121 Z3060 121),Z5215⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5387 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R Z5860 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 (R u76 Z2275 76) 108),Z3613⟩,⟨⟨(R u76 Z583 76),(R Z5511 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1544 126),Z6244,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u108 Z2499 108),Z4212⟩,⟨⟨(R Z808 u79 79),Z5615,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1760,(R Z6550 u28 28),Z1760,Z1760⟩,(R u62 (R u54 Z2789 54) 62),Z4985⟩,⟨⟨(R u84 Z1015 84),Z5761,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7310 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3205 126),(R (R Z5265 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5310 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u54 Z1080 54),(R (R Z5793 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2077 u120 120),(R Z7568 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z5427 u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5992 u28 28),Z1341,Z1341⟩,Z2339,Z3719⟩,⟨⟨Z653,(R (R (R Z5548 u56 56) u93 93) u120 120),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6340,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2589,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R Z890 u20 20),(R (R Z5650 u56 56) u120 120),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1837,Z6704,Z1837,Z1837⟩,(R u121 Z2956 121),(R Z5020 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5333 u93 93),Z141,Z141⟩,⟨(R Z1126 u118 118),(R Z5816 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2136,Z7679,Z2136,Z2136⟩,Z3488⟩,⟨⟨Z473,(R (R Z5461 u56 56) u120 120),Z473,Z473⟩,⟨Z1392,Z6094,Z1392,Z1392⟩,Z2401,Z3795⟩,⟨⟨Z700,(R (R Z5573 u93 93) u117 117),Z700,Z700⟩,⟨(R u65 Z1694 65),Z6414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2666,Z4942⟩,⟨⟨Z915,(R (R (R Z5702 u56 56) u117 117) u120 120),Z915,Z915⟩,⟨Z1871,Z6855,Z1871,Z1871⟩,(R u57 Z3022 57),(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z287,Z5355,Z287,Z287⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5841,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z7767 u28 28),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3566⟩,⟨⟨(R u76 Z522 76),(R Z5493 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6194 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R Z2453 u79 79) u127 127),Z3866⟩,⟨⟨(R u15 Z761 15),Z5598,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1743,(R Z6496 u28 28),Z1743,Z1743⟩,(R u54 Z2720 54),(R Z4968 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R Z5737 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,(R Z7132 u28 28),Z1937,Z1937⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5400 u56 56) u120 120),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u121 Z1265 121),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 Z2279 108),Z3618⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5516 u93 93),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1554,Z6260,Z1554,Z1554⟩,(R u57 Z2509 57),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u1 Z821 1),Z5625,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1794 99),(R Z6562 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2836,Z4989⟩,⟨⟨(R u84 Z1019 84),(R (R Z5771 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2018 71),(R Z7359 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3232 u61 61) u64 64),(R Z5273 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21431 ok21431)
