import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981890277923356683) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 1053941275965177908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1117024657037197398) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 8781587032269226901566) (lf 25233924214) (lf 25233924214))) (node (node (lf 9887797105876965343236) (lf 1080983764853276679) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226795) (lf 900825483422728246) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348809) (lf 87970057289736) (lf 53332287348809) (lf 53332287348809)) (lf 3211559)) (node (node (lf 47832447000599) (lf 83567984427032) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819259563) (lf 8633977051981774651456) (lf 12819259563) (lf 12819259563)) (node (lf 1153045214564843680) (lf 8191246162823429537812) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391845)) (node (node (lf 10671579287) (lf 8264952087519248678956) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 9150611991234194735176) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929895) (lf 855771896036704288) (lf 62129856929895) (lf 62129856929895)) (lf 810742494416699403))) (node (node (node (lf 1597587) (lf 109956934729739) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 8265042163909842763828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62127843418185) (lf 8855491117547673960538) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018081) (lf 114362497499206) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695903) (lf 1080987063388209163) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1117002666804314166) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287405265141786) (lf 8191210127429340741640) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391797)) (node (node (lf 48930482233367) (lf 9150449835259330035736) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575583) (lf 105561572687936) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069)) (lf 3375473)) (node (node (lf 15100813465) (lf 8043645201829859950636) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 136347495612492) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 101166210547750) (lf 131407411994799) (lf 131407411994799)) (lf 98959670804491))) (node (node (node (lf 11074117765) (lf 119855827861580) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1008905279020646452) (lf 1417261) (lf 1417261)) (node (lf 1080978823360086160) (lf 1080987064327864416) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3547567) (lf 130856782774366) (lf 3547567) (lf 3547567))) (node (node (lf 14026940553) (lf 1080990363466727526) (lf 14026940553) (lf 14026940553)) (node (lf 1482931) (lf 136347495612470) (lf 1482931) (lf 1482931)) (node (lf 52232909938767) (lf 122054918258696) (lf 52232909938767) (lf 52232909938767)) (lf 3522881)) (node (node (lf 828750302635278472) (lf 1053925882802569240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 141300197695665) (lf 9150639008433912496192) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 882787996242837526) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 15235063971) (lf 1053936877918847020) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 1053967664244621388) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731837104) (lf 936849889374634032) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1053941277911760948))) (node (node (node (lf 9739988966106397196292) (lf 125353386082390) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907596) (lf 8634085131775761973300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1720468) (lf 7010429355525432049672) (lf 1720468) (lf 1720468)) (lf 3277077)) (node (node (lf 29138736029701) (lf 8264916047727113371672) (lf 29138736029701) (lf 29138736029701)) (node (lf 65424633159703) (lf 125352782102582) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338129) (lf 108861046964236) (lf 6510338129) (lf 6510338129)) (lf 3178833)) (node (node (lf 10738679956) (lf 981868290106933272) (lf 10738679956) (lf 10738679956)) (node (lf 15235326147) (lf 1053952271081717832) (lf 15235326147) (lf 15235326147)) (node (lf 130307900137643) (lf 107762474844186) (lf 130307900137643) (lf 130307900137643)) (lf 864774700399067160)) (node (node (lf 99517413499043) (lf 9150593961442522431532) (lf 99517413499043) (lf 99517413499043)) (node (lf 128657491869899) (lf 119855223881814) (lf 128657491869899) (lf 128657491869899)) (node (lf 135255098540210) (lf 108863999901766) (lf 135255098540210) (lf 135255098540210)) (lf 123151745204235)))) (node (node (node (node (lf 155659) (lf 1026926277217255488) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 7379562419573154644020) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 8486511200076538052698) (lf 14027448523) (lf 14027448523)) (node (lf 17181909238) (lf 130854635290686) (lf 17181909238) (lf 17181909238))) (node (node (lf 139275) (lf 1117012562409111563) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 1008911876090232886) (lf 16040583343) (lf 16040583343)) (node (lf 48934106505241) (lf 91268592222216) (lf 48934106505241) (lf 48934106505241)) (lf 3326247)) (node (node (lf 84023517438318590189256710) (lf 1026904284635512856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752076954) (lf 105558888251456) (lf 12752076954) (lf 12752076954)) (node (lf 7181475939) (lf 6051252714582900473878) (lf 7181475939) (lf 7181475939)) (lf 3359079)) (node (node (lf 14966579351) (lf 900814488306368556) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1035937873914544200) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 909815091565248544) (lf 69826572574799) (lf 69826572574799)) (lf 94563100622859))) (node (node (node (lf 1409359877) (lf 1008916276754251848) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 8855337974269622157364) (lf 101166882275464) (lf 101166882275464)) (node (lf 101553310987325458780586000) (lf 1080983765792981082) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 122059079008326) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473613) (lf 123153758814219) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 123151745384502) (lf 16174686381) (lf 16174686381)) (node (lf 122060489244874) (lf 882780299661443080) (lf 122060489244874) (lf 122060489244874)) (lf 3522869)) (node (node (lf 48929945329673) (lf 8043681219631762702360) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 8634058116775067467840) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 855785094336987158) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 123708011454617) (lf 900814488574951468) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852103) (lf 1035947767908483148) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317645164718) (lf 8191210143922015158310) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 98961147199495))) (node (node (node (lf 13221798021) (lf 125351037075467) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1080962874132316212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 1543675923) (lf 126452897923174) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1035947767908483126) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 5903651734897633214476) (lf 69825364418591) (lf 69825364418591)) (lf 3227975)) (node (node (lf 10404368998033136959498) (lf 1008889885857857560) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231119008) (lf 981894675969966152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1108016365720846502) (lf 8781541974282720559126) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3416479)) (node (node (lf 15235113123) (lf 1008900880974135340) (lf 15235113123) (lf 15235113123)) (node (lf 110514207752328) (lf 1117019159478976588) (lf 110514207752328) (lf 110514207752328)) (node (lf 974947) (lf 11811881008) (lf 974947) (lf 974947)) (lf 1116991671687872523))) (node (node (node (lf 10268778629) (lf 126450683002891) (lf 10268778629) (lf 10268778629)) (node (lf 3288719399) (lf 8634103146174271488052) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587207) (lf 6051207670890045292552) (lf 48934106587207) (lf 48934106587207)) (lf 3293463)) (node (node (lf 1220755) (lf 7379508360984463310872) (lf 1220755) (lf 1220755)) (node (lf 11437512780695877238806) (lf 1080992560946430006) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 828744804740546580) (lf 53332689952801) (lf 53332689952801)) (lf 3424599)) (node (node (lf 2214846491) (lf 8855446045267516456984) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 8265123239698251857992) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458690218) (lf 999883785980543002) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 83571944030232)) (node (node (lf 11611185285) (lf 9150620983040286703660) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 1080987063388209238) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 1071967774337515594) (lf 8121147479) (lf 8121147479)) (lf 131950455947318)))) (node (node (node (node (lf 1106053) (lf 1080969472745799744) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 8265006135112823734324) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 1008926171754922074) (lf 13893198023) (lf 13893198023)) (node (lf 17181909176) (lf 111063828348996) (lf 17181909176) (lf 17181909176))) (node (node (lf 1187975) (lf 1026943869403299936) (lf 1187975) (lf 1187975)) (node (lf 62126769446957) (lf 109956263641142) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 855785093397463048) (lf 66526963769369) (lf 66526963769369)) (lf 3391789)) (node (node (lf 83573018345606) (lf 7379562404179991855128) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823350956087) (lf 1116998268757835840) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 7674566193072293806102) (lf 15772459235) (lf 15772459235)) (lf 3359083)) (node (node (lf 10625612834976808763408) (lf 1008900880973873196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 122056528871456) (lf 69826438291535) (lf 69826438291535)) (lf 1008900880973791243))) (node (node (node (lf 2483200005) (lf 1053952273028038728) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 981883680853688372) (lf 11745468587) (lf 11745468587)) (node (lf 132505178595529) (lf 8855464099248444571744) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195139) (lf 999913472794493008) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 1080989262411497479) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 136347495530550) (lf 16174817457) (lf 16174817457)) (node (lf 794715) (lf 8191246156226359771144) (lf 794715) (lf 794715)) (lf 3522871)) (node (node (lf 101715094462613) (lf 8633977029991542095896) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926222913568) (lf 8412724209487914467392) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741859012) (lf 936849887629803542) (lf 129757741859012) (lf 129757741859012)) (lf 3424627)) (node (node (lf 2885984291) (lf 8633977040986658373676) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 119855223881804) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 114360350015526) (lf 202317723713616) (lf 202317723713616)) (lf 981883683873701940))) (node (node (node (lf 188423) (lf 131948912148491) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8412697181293080428596) (lf 97318390292645) (lf 97318390292645)) (node (lf 12470404365078690807826) (lf 9150666053121420951658) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3162383)) (node (node (lf 10134659219) (lf 1117024658043895920) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 119855223881782) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195679) (lf 8781343810401557757964) (lf 123710025195679) (lf 123710025195679)) (lf 3424585)) (node (node (lf 14698111123) (lf 1116976278525362200) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 1053952271081635912) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 999881586957287446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441023)) (node (node (lf 55528894275619) (lf 1116987273641639980) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 1117024657037197388) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 999903583229689918) (lf 679987) (lf 679987)) (lf 109960223064118))) (node (node (node (lf 13490135177) (lf 1008926169741606919) (lf 13490135177) (lf 13490135177)) (node (lf 7449468971) (lf 9150620987438333214772) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 7305586267904576503816) (lf 52232641470535) (lf 52232641470535)) (lf 3293467)) (node (node (lf 1253525) (lf 8264952076524132401176) (lf 1253525) (lf 1253525)) (node (lf 136902151184565) (lf 131949851967542) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287299617) (lf 720657310145576980) (lf 53332287299617) (lf 53332287299617)) (lf 3440987)) (node (node (lf 2080595991) (lf 1026904286380720152) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 9150566955237920948296) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177963) (lf 7453250305681208459296) (lf 16175177963) (lf 16175177963)) (lf 1008889888475185176)) (node (node (lf 15369281669) (lf 9150666019036560490540) (lf 15369281669) (lf 15369281669)) (node (lf 12248998395249496195084) (lf 1080989262411497558) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800631) (lf 122058139484248) (lf 8523800631) (lf 8523800631)) (lf 9060728886)))) (node (node (node (node (lf 1204359) (lf 109956263641095) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 9150449850652492824628) (lf 12416589989) (lf 12416589989)) (node (lf 16040714439) (lf 1026940570264436826) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640414) (lf 122058944790596) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302663) (lf 1053965465221332999) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 1026930672914726966) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087627) (lf 101164197281800) (lf 6376087627) (lf 6376087627)) (lf 3178801)) (node (node (lf 18143619768341) (lf 8265006119719660945432) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672799) (lf 1035933474257289280) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 738672808166719510) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 12953329823) (lf 94566456148012) (lf 12953329823) (lf 12953329823)) (node (lf 8486430125394151096454) (lf 123151745466444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090855) (lf 122056797306916) (lf 132507192090855) (lf 132507192090855)) (lf 1116987274648551468))) (node (node (node (lf 10000343173) (lf 1117002667811340360) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715875) (lf 1080962874132234292) (lf 129204361715875) (lf 129204361715875)) (node (lf 132505178546321) (lf 1035951068054077536) (lf 132505178546321) (lf 132505178546321)) (node (lf 3318163) (lf 130855843250256) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 1117018059967332363) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 125351037157430) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 6789122479188201341064) (lf 83568655695896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691323553) (lf 1026926276613275712) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757741613220) (lf 7305766419586253045782) (lf 129757741613220) (lf 129757741613220)) (lf 3408249)) (node (node (lf 3422871587) (lf 94563771973676) (lf 3422871587) (lf 3422871587)) (node (lf 12101424440460528091144) (lf 1080987063388209228) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507191877809) (lf 122056931524646) (lf 132507191877809) (lf 132507191877809)) (lf 1008905279020367883))) (node (node (node (lf 1237127) (lf 8456339467) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 9150566944242804670516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 7453115184498247565320) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 10403111059) (lf 10403111059)) (node (lf 99517749035156) (lf 1080987063388209206) (lf 99517749035156) (lf 99517749035156)) (node (lf 123160269275294) (lf 7453223273088327909388) (lf 123160269275294) (lf 123160269275294)) (lf 3293515)) (node (node (lf 10805797005) (lf 8486484142194890063896) (lf 10805797005) (lf 10805797005)) (node (lf 5570650179) (lf 981894675970048072) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545429098570) (lf 130851950936086) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98965106622475)) (node (node (lf 10773348923200854310916) (lf 8855419034664868462636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 1035947767908483158) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023603) (lf 999906881764573252) (lf 2023603) (lf 2023603)) (lf 9060401206))) (node (node (node (lf 352267) (lf 1035947770123173978) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1053941277307781172) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 84671522357256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244321)) (node (node (lf 1220741) (lf 8855247886883911794712) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 8043681241621995257920) (lf 16711688377) (lf 16711688377)) (node (lf 141302345375905) (lf 936849887495585812) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 10805829787) (lf 1116976278928293912) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 8634085142770878251080) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 936849888300892192) (lf 16175177901) (lf 16175177901)) (lf 1053925884748972056)) (node (node (lf 8412526040113556504708) (lf 98961818304564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 1117019159478976598) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 15973417070) (lf 16712130791) (lf 16712130791)) (lf 105558217064459))))) (node (node (node (node (node (lf 155653) (lf 1008911878707740736) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 1080962874132054068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 131949851967574) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 999903577189843006) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11611021453) (lf 1080983766396960858) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 105558217064502) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 738665111585325064) (lf 66526963769431) (lf 66526963769431)) (lf 3227943)) (node (node (lf 47832446984211) (lf 83568655515672) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819194011) (lf 8855337980866691924032) (lf 12819194011) (lf 12819194011)) (node (lf 140752589553824) (lf 108861583835156) (lf 140752589553824) (lf 140752589553824)) (lf 3424613)) (node (node (lf 12819095707) (lf 8412526040109193527340) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1026930674659786824) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 891800693055733792) (lf 69826572574827) (lf 69826572574827)) (lf 94561624227851))) (node (node (node (lf 1597603) (lf 981894678989979720) (lf 1597603) (lf 1597603)) (node (lf 101166882275492) (lf 8412616116499787612212) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192781) (lf 9150639022727563657306) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018049) (lf 999907975236354118) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695919) (lf 1117015861950873696) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 109959619084342) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066955) (lf 104462731952136) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 48929945346057) (lf 864774699795087384) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935485086) (lf 8265123235300205346880) (lf 105565935485086) (lf 105565935485086)) (node (lf 55531981545509) (lf 91269531746326) (lf 55531981545509) (lf 55531981545509)) (lf 3408241)) (node (node (lf 12953329809) (lf 8265006130714777223212) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453701) (lf 8456421452) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796814) (lf 999900283486847014) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 864790088797028363))) (node (node (node (lf 13221601413) (lf 119852807847947) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1026919677798563892) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 1117015861346893920) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3383707)) (node (node (lf 11879587985) (lf 1080990361923141643) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 8456421430) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451415) (lf 5903633720499123699724) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 828750302635262088) (lf 1080947480969445400) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 141300197630113) (lf 1053947874377547840) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012121219142) (lf 891795195497594902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321)) (node (node (lf 11476983971) (lf 1116987273641558060) (lf 11476983971) (lf 11476983971)) (node (lf 114362699792580) (lf 1080989262411497548) (lf 114362699792580) (lf 114362699792580)) (node (lf 1085498367919390896) (lf 12349472816) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1053941275965161483))) (node (node (node (lf 79791760533807327459983364) (lf 125351037157387) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 8855446060660679245876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14094467220) (lf 7674512142180183867400) (lf 14094467220) (lf 14094467220)) (lf 3162391)) (node (node (lf 1243006692703223812) (lf 9150359763266782461976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437260579116744491030) (lf 1080990361923141686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338081) (lf 909804096448970764) (lf 6510338081) (lf 6510338081)) (lf 3342673)) (node (node (lf 10738679948) (lf 8412724187497681911832) (lf 10738679948) (lf 10738679948)) (node (lf 13624729795) (lf 1080973869248593992) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 108861986488346) (lf 131407411765419) (lf 131407411765419)) (lf 900803493189844999)) (node (node (lf 125905692565667) (lf 1008900882987483180) (lf 125905692565667) (lf 125905692565667)) (node (lf 128657491845314) (lf 1026943867054456918) (lf 128657491845314) (lf 128657491845314)) (node (lf 2023543) (lf 999907981276201030) (lf 2023543) (lf 2023543)) (lf 125351036895243)))) (node (node (node (node (lf 286739) (lf 1026926274868150283) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 864790089602433076) (lf 15503581351) (lf 15503581351)) (node (lf 14027448519) (lf 8634085152666482901082) (lf 14027448519) (lf 14027448519)) (node (lf 140754200477880) (lf 7674737355146901635140) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 139271) (lf 119855223881735) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1026926274868150326) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 7453250292487068925960) (lf 66526426882073) (lf 66526426882073)) (lf 3195179)) (node (node (lf 84023517546408279781031942) (lf 1053925882802389016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11946770586) (lf 981890277923455040) (lf 11946770586) (lf 11946770586)) (node (lf 6778806339) (lf 828750302432985110) (lf 6778806339) (lf 6778806339)) (lf 3408231)) (node (node (lf 14966841503) (lf 94563100704812) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 8855491107652069310536) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826572574767) (lf 114359947362336) (lf 69826572574767) (lf 69826572574767)) (lf 94563771711499))) (node (node (node (lf 2483101701) (lf 1026930675263766600) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 9150485879449511854132) (lf 101166882259080) (lf 101166882259080)) (node (lf 101553901283135817486237712) (lf 1117012562812010586) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1157561459784024256) (lf 8781650087062056714310) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5435957261) (lf 1035953267681312868) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 125351037075510) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060489244826) (lf 107761266884616) (lf 122060489244826) (lf 122060489244826)) (lf 3359031)) (node (node (lf 48930482233353) (lf 8265042148516679974936) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028256) (lf 8855419045659984740416) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848296484) (lf 882806692101259286) (lf 195719848296484) (lf 195719848296484)) (lf 3539313)) (node (node (lf 8265006124671624741008) (lf 900814489246040108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 1053962166686400588) (lf 44535120453641) (lf 44535120453641)) (node (lf 1076488969238724782) (lf 104464745218086) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 98961147199499))) (node (node (node (lf 7231862348606289805445) (lf 126452897726540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 1116991671688151092) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 9150666050922397696102) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 5570207763) (lf 126452293746699) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 1053962166686400566) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 6272586616372495335436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743)) (node (node (lf 1302683) (lf 1026904284635775000) (lf 1302683) (lf 1302683)) (node (lf 1153027620231053472) (lf 1008916274136842312) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1071983720075411622) (lf 936831191771381782) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 1026915279752052780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699792520) (lf 1080992560946430028) (lf 114362699792520) (lf 114362699792520)) (node (lf 974899) (lf 882809992917844030) (lf 974899) (lf 974899)) (lf 98964502642699))) (node (node (node (lf 13490004101) (lf 136348502523990) (lf 13490004101) (lf 13490004101)) (node (lf 4228259887) (lf 8855464075059188760628) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 6493929528659879837704) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 12147925139) (lf 810731500911099928) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503480342) (lf 1117021358502264886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288977) (lf 7305586274501646270484) (lf 6510288977) (lf 6510288977)) (lf 3490135)) (node (node (lf 2214846487) (lf 9150593950447406153752) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8412697192288196706376) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458493610) (lf 10335485978) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 83571944112152)) (node (node (lf 15369347237) (lf 8855491092258906521644) (lf 15369347237) (lf 15369347237)) (node (lf 5167996997) (lf 1117015860944044118) (lf 5167996997) (lf 5167996997)) (node (lf 8121147447) (lf 114361558040656) (lf 8121147447) (lf 8121147447)) (lf 131948911968267)))) (node (node (node (node (lf 1204357) (lf 1116998269764829248) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 8412580087702768582708) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 8634103167064992415834) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 936856480538820676) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 1026943867054456843) (lf 1302673) (lf 1302673)) (node (lf 62125695672337) (lf 109956934729782) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426767385) (lf 891813890416492552) (lf 66526426767385) (lf 66526426767385)) (lf 3440941)) (node (node (lf 86871620378758) (lf 864774696439644184) (lf 86871620378758) (lf 86871620378758)) (node (lf 69823350956079) (lf 981890277923536960) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 720658409657204758) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 10625756950164884619280) (lf 1026915279751790636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768226848774) (lf 1080973870188331080) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 101166076330020) (lf 69826438291503) (lf 69826438291503)) (lf 1026915279751708683))) (node (node (node (lf 4630683653) (lf 1080973869248479239) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 1008905279020564532) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353743) (lf 1026943868799320160) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 13959364688) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1080989263955099748) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 8456339510) (lf 16174686353) (lf 16174686353)) (node (lf 745549) (lf 108860778528776) (lf 745549) (lf 745549)) (lf 3277119)) (node (node (lf 88520954912905) (lf 8855337958876459368472) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691389105) (lf 8486511185782886891584) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741858980) (lf 101165136805910) (lf 129757741858980) (lf 129757741858980)) (lf 3539315)) (node (node (lf 3422855203) (lf 8855337969871575646252) (lf 3422855203) (lf 3422855203)) (node (lf 48933166948361) (lf 1026943867054456908) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 8781587019075087368230) (lf 202317723713584) (lf 202317723713584)) (lf 981883680853491723))) (node (node (node (lf 319495) (lf 136348502523980) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8486484157588052852788) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 1080992561886003306) (lf 1794259) (lf 1794259)) (lf 3244303)) (node (node (lf 10403094675) (lf 1117024657037197323) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 1026943867054456886) (lf 169328347742228) (lf 169328347742228)) (node (lf 123160269373646) (lf 7453205258689818394636) (lf 123160269373646) (lf 123160269373646)) (lf 3457353)) (node (node (lf 1794203) (lf 83571340132376) (lf 1794203) (lf 1794203)) (node (lf 5570601027) (lf 1080973869248512072) (lf 5570601027) (lf 5570601027)) (node (lf 1925227) (lf 10067050518) (lf 1925227) (lf 1925227)) (lf 3473791)) (node (node (lf 29140078338053) (lf 8265123224305089069100) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 136347898544204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 12752191550) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 109955995058187))) (node (node (node (lf 7379382255801213173892) (lf 1008926172358901850) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 1035926878798266420) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470487) (lf 675614716802023432) (lf 52232641470487) (lf 52232641470487)) (lf 3326235)) (node (node (lf 10268876933) (lf 8412526029114077249560) (lf 10268876933) (lf 10268876933)) (node (lf 12416622745) (lf 136347898544182) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 747678907909849108) (lf 141302345490641) (lf 141302345490641)) (lf 3490139)) (node (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 981894678385999944) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906726117) (lf 792721501253402656) (lf 15906726117) (lf 15906726117)) (lf 1026904286984699928)) (node (node (lf 99517413499013) (lf 1116987274044571692) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 125352782102614) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 1507416) (lf 7986798679) (lf 7986798679)) (lf 8456159243)))) (node (node (node (node (lf 1335431) (lf 109960223096904) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 900818886621462580) (lf 11879620745) (lf 11879620745)) (node (lf 16040845519) (lf 8855473103149164445786) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640382) (lf 111063962566726) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433735) (lf 1053965467167572064) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 1035937872303685686) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586635) (lf 999900281473581064) (lf 6107586635) (lf 6107586635)) (lf 3211569)) (node (node (lf 13745439023113) (lf 8412580072309605793816) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 1053947873035206720) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331)) (lf 3244399)) (node (node (lf 15100813471) (lf 7379562415175108132908) (lf 15100813471) (lf 15100813471)) (node (lf 1035937878814244998) (lf 125351037157452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192090831) (lf 855785095410728998) (lf 132507192090831) (lf 132507192090831)) (lf 1116987273641295883))) (node (node (node (lf 11074084997) (lf 109960223506504) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 1116991671688069172) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 8855491120846208843872) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326211) (lf 14898937944) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 125353386295396) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 126450683002934) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 114358336749576) (lf 53332690034775) (lf 53332690034775)) (lf 3408193)) (node (node (lf 720660063086346376) (lf 981868287690899480) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 141300197744817) (lf 8855473088855513284672) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 855766398478565398) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 6644097059) (lf 981879282807177260) (lf 6644097059) (lf 6644097059)) (node (lf 12101460473106039078920) (lf 1117015860944044108) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507057660081) (lf 101166478983210) (lf 132507057660081) (lf 132507057660081)) (lf 1026919677798285323))) (node (node (node (lf 1368199) (lf 119855827861590) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 981883683269722164) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 5534689829625983565832) (lf 14698569875) (lf 14698569875)) (lf 3178773)) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 123153758814262) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610177917086) (lf 7453250294686092181516) (lf 122610177917086) (lf 122610177917086)) (lf 3342667)) (node (node (lf 10403094669) (lf 8634058094784834912280) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 1008916274136924232) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 7674566195271317061658) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060401163)) (node (node (lf 11611185315) (lf 9150566939844758159404) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 1053962166686400598) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 13154844740) (lf 1859795) (lf 1859795)) (lf 119855827861558))) (node (node (node (lf 614411) (lf 1035947767908483083) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 9150666023434607001652) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 828750301493461000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277089)) (node (node (lf 1482901) (lf 9150395792063801491480) (lf 1482901) (lf 1482901)) (node (lf 136902151184537) (lf 8265042170506912530496) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668560) (lf 101165002588180) (lf 140752589668560) (lf 140752589668560)) (lf 3342687)) (node (node (lf 10805829783) (lf 7379508371979579588652) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 8855446071655795523656) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 101165807894560) (lf 15906676909) (lf 15906676909)) (lf 1080947482513244184)) (node (node (lf 1368103) (lf 981883680853508148) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 126452293746774) (lf 7449747535) (lf 7449747535)) (node (lf 16645021926) (lf 891817185730150462) (lf 16645021926) (lf 16645021926)) (lf 105558888153095))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232843) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1116991671687888948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 136347898544214) (lf 7449731143) (lf 7449731143)) (node (lf 25233924184) (lf 12751405118) (lf 25233924184) (lf 25233924184))) (node (node (lf 11610988677) (lf 1080983764853276683) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 105558888153142) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348761) (lf 747672310840082440) (lf 53332287348761) (lf 53332287348761)) (lf 3260711)) (node (node (lf 47832447049751) (lf 981868287690719256) (lf 47832447049751) (lf 47832447049751)) (node (lf 12752142506) (lf 9150485886046581620800) (lf 12752142506) (lf 12752142506)) (node (lf 1859683) (lf 999880487445659668) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 14966579355) (lf 8633886968994110799916) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 8634112164368642523208) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574823) (lf 8191246169420499304480) (lf 69826572574823) (lf 69826572574823)) (lf 864785690750451723))) (node (node (node (lf 873787397950718084) (lf 981894675969933323) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96768164659336) (lf 8486403092794760036404) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192777) (lf 1053962168028708954) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952545) (lf 13288276038) (lf 17248952545) (lf 17248952545))) (node (node (lf 927837191354318982) (lf 1117015860944044043) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12953460909) (lf 5771984950) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 7305793433487435923464) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 18143619751945) (lf 900803493458673688) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 8412697187890150195264) (lf 1581121) (lf 1581121)) (node (lf 195719848542276) (lf 7305703369191469744150) (lf 195719848542276) (lf 195719848542276)) (lf 3441009)) (node (node (lf 15100813457) (lf 8412580083304722071596) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 1008926169741606988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317913796782) (lf 12349390886) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 900818890580885556))) (node (node (node (lf 11074183301) (lf 123151745384455) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1035926877187522612) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 9150621013826612281444) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3178761)) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1008926169741606966) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451407) (lf 675616915825278988) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 1269787) (lf 1116976278525280280) (lf 1269787) (lf 1269787)) (node (lf 869299194036617376) (lf 1080969472141819968) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012121219110) (lf 8191246163922941165590) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 12013854883) (lf 94566456328236) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 1117018059967332428) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153054011731607728) (lf 108863462883376) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1080962874132037643))) (node (node (node (lf 9740205138888510980100) (lf 126450683002887) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 9150593965840568942644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1605780) (lf 666607517547266056) (lf 1605780) (lf 1605780)) (lf 3227927)) (node (node (lf 10268876947) (lf 810731499434704920) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 1117019159478976566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018385) (lf 111060070252556) (lf 53332690018385) (lf 53332690018385)) (lf 3342675)) (node (node (lf 10335977612) (lf 8486511163792654336024) (lf 10335977612) (lf 10335977612)) (node (lf 14161600707) (lf 1117002666804428872) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 8781559990880253329434) (lf 129207851638955) (lf 129207851638955)) (lf 900803497418096664)) (node (node (lf 125906229436579) (lf 8855464070661142249516) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 1035951066443415638) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 13289062470) (lf 8523817079) (lf 8523817079)) (lf 126452897726518)))) (node (node (node (node (lf 548899) (lf 1035933476472012864) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 864790090273521716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 8855446081551400173658) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477880) (lf 891820484265033796) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 253963) (lf 119855828156506) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 1053947873035026486) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 792708307113869320) (lf 66526963769417) (lf 66526963769417)) (lf 3244331)) (node (node (lf 711652314142883974) (lf 1116976278525100056) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 1008911876090331200) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7010483406417541988374) (lf 7181492323) (lf 7181492323)) (lf 3424615)) (node (node (lf 1318945) (lf 94563771793452) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 9150639012831959007304) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 999887084515426336) (lf 69826438324327) (lf 69826438324327)) (lf 981879282806915083))) (node (node (node (lf 1409392645) (lf 1035937874518523976) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 900818889976905780) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 114362765934666) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 1035953265466703883) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 128649974612022) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060489179290) (lf 7674737322161552801800) (lf 122060489179290) (lf 122060489179290)) (lf 3408183)) (node (node (lf 10330573015638421454868) (lf 8412616101106624823320) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441187619047604256) (lf 9150566950839874437184) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909316706469) (lf 891813891356016662) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 1335331) (lf 8043681230626878980140) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 1080983764853276748) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 8191246172719034187814) (lf 1974385) (lf 1974385)) (lf 98965106901044))) (node (node (node (lf 1105927) (lf 126450682920971) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 98964502921268) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151171) (lf 1080990362862747750) (lf 5839151171) (lf 5839151171)) (lf 3293449)) (node (node (lf 1812127763) (lf 1117021359509012586) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 1080983764853276726) (lf 169328347856932) (lf 169328347856932)) (node (lf 105785658228184424395685918) (lf 7453178237092054122508) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293511)) (node (node (lf 14698143899) (lf 1053925882802651160) (lf 14698143899) (lf 14698143899)) (node (lf 1153027619828400288) (lf 1026930672914759752) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1108012517094375590) (lf 114359276273686) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707)) (node (node (lf 1351717) (lf 1035922479141011500) (lf 1351717) (lf 1351717)) (node (lf 114362699776136) (lf 1117021358502264908) (lf 114362699776136) (lf 114362699776136)) (node (lf 811091) (lf 891817192172601406) (lf 811091) (lf 811091)) (lf 105557411676171))) (node (node (node (lf 10268844169) (lf 136347495612427) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 1026919679543509044) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 828744803935240200) (lf 52232775720983) (lf 52232775720983)) (lf 3408153)) (node (node (lf 10268876933) (lf 810731501582188568) (lf 10268876933) (lf 10268876933)) (node (lf 12953526453) (lf 128651317035062) (lf 12953526453) (lf 12953526453)) (node (lf 6510288929) (lf 675621313871790100) (lf 6510288929) (lf 6510288929)) (lf 3359067)) (node (node (lf 4228128799) (lf 1008889887871205400) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8634058121173113978952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062978719843958954) (lf 747685504979615776) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 981868287690473479)) (node (node (lf 12148056197) (lf 9150638997438796218412) (lf 12148056197) (lf 12148056197)) (node (lf 5167996941) (lf 123153758814294) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 13960151120) (lf 8523800679) (lf 8523800679)) (lf 136348502523958)))) (node (node (node (node (lf 1335429) (lf 1116998268757737483) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 8633941016587685855284) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 8855464095949909688410) (lf 16040714443) (lf 16040714443)) (node (lf 2097388) (lf 114362363281476) (lf 2097388) (lf 2097388))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 981894675969933366) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 909828288926007304) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 86871553228934) (lf 864774697110732824) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956063) (lf 1008911876090413120) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 87970996813846) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 10625756967207516225552) (lf 1053936877918666796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007083520195) (lf 1117002667207360584) (lf 127007083520195) (lf 127007083520195)) (node (lf 110620845065368920025317422) (lf 12349374500) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035922479140667403))) (node (node (node (lf 4630814725) (lf 1080973870792310856) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 1026919677798481972) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353737) (lf 8634112177562782056544) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 122059750096976) (lf 3260675) (lf 3260675))) (node (node (lf 5436219409) (lf 1080989262411497483) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 119852807929910) (lf 132504104607889) (lf 132504104607889)) (node (lf 794701) (lf 111059801817096) (lf 794701) (lf 794701)) (lf 3309887)) (node (node (lf 101715631349909) (lf 9150485864056349065240) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691389089) (lf 8855446067257749012544) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909249589412) (lf 999900282413105174) (lf 125909249589412) (lf 125909249589412)) (lf 3252619)) (node (node (lf 6644080675) (lf 9150485875051465343020) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852041) (lf 1035951066443415628) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792661942320) (lf 999890383050309670) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1008905279020367879))) (node (node (node (lf 581639) (lf 136347495530507) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 8634058110177997701172) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 1117021358905032810) (lf 1728707) (lf 1728707)) (lf 3260687)) (node (node (lf 12013707411) (lf 136348502573176) (lf 12013707411) (lf 12013707411)) (node (lf 101167217918116) (lf 1035951066443415606) (lf 101167217918116) (lf 101167217918116)) (node (lf 1008928926708908190) (lf 7674566187574735667212) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490121)) (node (node (lf 14698111123) (lf 8265123213309972791320) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 1117002666804346952) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 1071939182068957206) (lf 61030076801067) (lf 61030076801067)) (lf 3506559)) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1008926169741606998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 891820490707484740) (lf 2023651) (lf 2023651)) (lf 9060319286))) (node (node (node (lf 106507) (lf 1008926169741606923) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 8855491096656953032756) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 8191029983444245594120) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 12147957909) (lf 8486313005409049673752) (lf 12147957909) (lf 12147957909)) (node (lf 16711622837) (lf 900825483691229248) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 7453250299084138692628) (lf 123710025113761) (lf 123710025113761)) (lf 3277149)) (node (node (lf 6375596055) (lf 9150638986443679940632) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 8412724213885960978504) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726061) (lf 855785095008075808) (lf 15906726061) (lf 15906726061)) (lf 1035911486239457304)) (node (node (lf 125905692565637) (lf 900818886352879668) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1053968763756265558) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 130854232637528) (lf 7986798647) (lf 7986798647)) (lf 900825487650652224)))) (node (node (node (node (lf 1597575) (lf 109956934729735) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 900818887292551220) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 9150621008329054142554) (lf 1712209) (lf 1712209)) (node (lf 1720444884563509310) (lf 936857580050448454) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695879) (lf 1053965465221333003) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1053952271081603126) (lf 11879702701) (lf 11879702701)) (node (lf 6107521051) (lf 12349145096) (lf 6107521051) (lf 6107521051)) (lf 3260721)) (node (node (lf 48929945346069) (lf 8486367048604578218008) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732696719070564040734) (lf 1080969471202082880) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 7305658333195195957270) (lf 15772442819) (lf 15772442819)) (lf 3285391)) (node (node (lf 10805780625) (lf 864785691555921964) (lf 10805780625) (lf 10805780625)) (node (lf 1035941177416278150) (lf 126450683002956) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090799) (lf 891813892429758502) (lf 132507192090799) (lf 132507192090799)) (lf 94566456066059))) (node (node (node (lf 13221568645) (lf 9060401228) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 98964502839348) (lf 15771984035) (lf 15771984035)) (node (lf 1080987069898670280) (lf 9150639026026098540640) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3449251) (lf 1071978764487606360) (lf 3449251) (lf 3449251))) (node (node (lf 14026940557) (lf 125352782102539) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 128649974693942) (lf 3557187619) (lf 3557187619)) (node (lf 69825498701915) (lf 999873890375893000) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 828750302635278484) (lf 1008889885857775640) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 141300197744801) (lf 9150620994035402981440) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808365607) (lf 8191210135125922136086) (lf 61029808365607) (lf 61029808365607)) (lf 3449251)) (node (node (lf 11208532131) (lf 1008900880974053420) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 123153758814284) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303419117745) (lf 7453367404769078444074) (lf 141303419117745) (lf 141303419117745)) (lf 1035926879402246196))) (node (node (node (lf 1630343) (lf 119852807929867) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 8412724202890844700724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14161584277) (lf 5903624711100845686792) (lf 14161584277) (lf 14161584277)) (lf 3195157)) (node (node (lf 1220629) (lf 774702703892070424) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1035953265466703926) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 101164465717260) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 10805747853) (lf 8855419023669752184856) (lf 10805747853) (lf 10805747853)) (node (lf 13624713411) (lf 1026930672914841672) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 7453250302382673575962) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123154362793995)) (node (node (lf 12148056227) (lf 981879285223211052) (lf 12148056227) (lf 12148056227)) (node (lf 119860593516738) (lf 1080983764853276758) (lf 119860593516738) (lf 119860593516738)) (node (lf 1859763) (lf 1071964475802632260) (lf 1859763) (lf 1859763)) (lf 119852807667723))) (node (node (node (lf 1155085) (lf 1053962168632688730) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1080962875072053300) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 720650713075810312) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3309861)) (node (node (lf 12147925125) (lf 810731504266543128) (lf 12147925125) (lf 12147925125)) (node (lf 16711622809) (lf 8412616123096857378880) (lf 16711622809) (lf 16711622809)) (node (lf 123709957996704) (lf 855765298966937620) (lf 123709957996704) (lf 123709957996704)) (lf 3514795)) (node (node (lf 12819112095) (lf 810742496027377708) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 9150593976835685220424) (lf 15369543875) (lf 15369543875)) (node (lf 1080994218402152620) (lf 999900283084193824) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1116976279532273688)) (node (node (lf 56628540137507) (lf 1008905279020384308) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 1117021358502264918) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 8191246185913173721150) (lf 2039929) (lf 2039929)) (lf 105562176667712))))) (node (node (node (node (node (lf 548869) (lf 1026926274868150279) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 98964502659124) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 8412724223781565628506) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299961) (lf 1071961172301512766) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 94567664820356) (lf 1117012563415990362) (lf 94567664820356) (lf 94567664820356)) (node (lf 16040452263) (lf 981890277923356726) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 8191102041038283653128) (lf 66526426882121) (lf 66526426882121)) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 1008889885857595416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752142490) (lf 900825487046672448) (lf 12752142490) (lf 12752142490)) (node (lf 6913040483) (lf 828747003898052630) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 12819095703) (lf 810742499382820908) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 8855473093253559795784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856897103) (lf 108862389141536) (lf 62129856897103) (lf 62129856897103)) (lf 900814492534374444))) (node (node (node (lf 872488965) (lf 1008916274136809479) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 8633977045384704884788) (lf 101166211170440) (lf 101166211170440)) (node (lf 62127843385361) (lf 9150666044325327929434) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952513) (lf 1071965570348023878) (lf 17248952513) (lf 17248952513))) (node (node (lf 1140957193) (lf 123154363039840) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 119852807847990) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 7674728314962298044424) (lf 120410684874907) (lf 120410684874907)) (lf 3506485)) (node (node (lf 48930482233365) (lf 900803494129762328) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356162593) (lf 8486484164185122619456) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542244) (lf 792716003695263766) (lf 195719848542244) (lf 195719848542244)) (lf 3457393)) (node (node (lf 15101075617) (lf 8633941012189639344172) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 1026940568519524428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913600174) (lf 855775194571587622) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 900818886352863243))) (node (node (node (lf 13221666949) (lf 123151745384459) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 1053941275965440052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080987069898621072) (lf 1080989263351119972) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3211529)) (node (node (lf 14027202705) (lf 1117019159478976523) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 1026940568519524406) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 82472767504396) (lf 69825364451359) (lf 69825364451359)) (lf 3162439)) (node (node (lf 1270031589404983306) (lf 981868287690981400) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1153027620231119024) (lf 109956934762568) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720846534) (lf 108861718052886) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3219847)) (node (node (lf 12013887651) (lf 981879282807259180) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 125352782102604) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153054011597390000) (lf 114361021104176) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1116991672695062580))) (node (node (node (lf 9740205143287027277830) (lf 126452897726550) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719403) (lf 1008905281033994292) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721043) (lf 5903633718300100444168) (lf 52232775721043) (lf 52232775721043)) (lf 3277079)) (node (node (lf 10268876947) (lf 7084360455804573614104) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 126452293746742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 5903633724897170210836) (lf 53332690018337) (lf 53332690018337)) (lf 3359063)) (node (node (lf 10738630796) (lf 8634085116382599184408) (lf 10738630796) (lf 10738630796)) (node (lf 15235342531) (lf 109959619199048) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690250) (lf 114359544709146) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 900803493189845003)) (node (node (lf 12148121765) (lf 1026915281496997932) (lf 12148121765) (lf 12148121765)) (node (lf 5436448843) (lf 1053965465221333078) (lf 5436448843) (lf 5436448843)) (node (lf 8121147495) (lf 111063023157322) (lf 8121147495) (lf 8121147495)) (lf 126450682740747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933474257109003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 8043645206227906461748) (lf 11879637157) (lf 11879637157)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 16712122552) (lf 108864805060676) (lf 16712122552) (lf 16712122552))) (node (node (lf 81605370723245044590002182) (lf 1026943867054456839) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 1080969471201902646) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287234073) (lf 96766150443016) (lf 53332287234073) (lf 53332287234073)) (lf 3375405)) (node (node (lf 711652314142883974) (lf 83571339870232) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356211759) (lf 1026926274868248640) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 7305631311597431685142) (lf 15504023779) (lf 15504023779)) (lf 3457383)) (node (node (lf 53330676293657) (lf 981879282806997036) (lf 53330676293657) (lf 53330676293657)) (node (lf 98530627489893313900199942) (lf 1053952272424058952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324303) (lf 10738139168) (lf 69826438324303) (lf 69826438324303)) (lf 1008900883591462956))) (node (node (node (lf 2483134469) (lf 1035937872303685643) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 98961818484788) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085573321) (lf 8634103170363527299168) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 13556711498) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 1053967664244621323) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 131948912148534) (lf 12953460881) (lf 12953460881)) (node (lf 120410617757850) (lf 891787498916200456) (lf 120410617757850) (lf 120410617757850)) (lf 3424567)) (node (node (lf 88520954929301) (lf 8486403077401597247512) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441187619047604256) (lf 981890280339488832) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497435301) (lf 909828289865531414) (lf 130307497435301) (lf 130307497435301)) (lf 3391859)) (node (node (lf 2617548835) (lf 8265042159511796252716) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1117012562409111628) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 108862791794726) (lf 62129856716849) (lf 62129856716849)) (lf 98961818288139))) (node (node (node (lf 73735) (lf 128649974611979) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 8265123228703135580212) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839151123) (lf 1117019159881777254) (lf 5839151123) (lf 5839151123)) (lf 3195149)) (node (node (lf 5570224147) (lf 1117021358502264843) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856916) (lf 1117012562409111606) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195727) (lf 84671790792716) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 1269907) (lf 1080947480969527320) (lf 1269907) (lf 1269907)) (node (lf 4765294659) (lf 1035937872303718472) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 8781587010278994346006) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408255)) (node (node (lf 29140078338083) (lf 1053936877918928940) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 128651317035084) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 104465953390654) (lf 811059) (lf 811059)) (lf 109955995058183))) (node (node (node (lf 13490069641) (lf 9060728918) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 8634112153373526245428) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 7010438362724686807048) (lf 48934106488855) (lf 48934106488855)) (lf 3162395)) (node (node (lf 12147957909) (lf 8043591147639215128600) (lf 12147957909) (lf 12147957909)) (node (lf 106115288703129) (lf 1117024657037197366) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510223393) (lf 8191029990041315360788) (lf 6510223393) (lf 6510223393)) (lf 3391835)) (node (node (lf 6375612447) (lf 9150611964845915668504) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8855419050058031251528) (lf 1613893) (lf 1613893)) (node (lf 1071985919098699946) (lf 8191102054232423186464) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 981868290710913048)) (node (node (lf 15369412773) (lf 1053936879261270060) (lf 15369412773) (lf 15369412773)) (node (lf 5436448837) (lf 1035953265466703958) (lf 5436448837) (lf 5436448837)) (node (lf 8523800663) (lf 1071971072872398928) (lf 8523800663) (lf 8523800663)) (lf 136347495350283)))) (node (node (node (node (lf 1597573) (lf 105562176995392) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 8855301945472603127860) (lf 12416508041) (lf 12416508041)) (node (lf 14966972615) (lf 9150612001129799385178) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 13154058308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 1035951066443415563) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1008916274136809526) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087635) (lf 936849886690279432) (lf 6376087635) (lf 6376087635)) (lf 3522861)) (node (node (lf 1253401) (lf 8043645190834743672856) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 1026926274868330560) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 7305649325995941199894) (lf 15772475619) (lf 15772475619)) (lf 3457387)) (node (node (lf 10805829785) (lf 1080958476085542956) (lf 10805829785) (lf 10805829785)) (node (lf 927851487757353094) (lf 119852807929932) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110621361574202983892762670) (lf 108862657576996) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1053936877918584843))) (node (node (node (lf 9463472261) (lf 1080973869248479243) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1053941275965358132) (lf 15772000427) (lf 15772000427)) (node (lf 123709085524113) (lf 9150621011627589025888) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 8781650092559614853200) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 1117018060974129252) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 123151745466422) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 191321466421324) (lf 936823495189987336) (lf 191321466421324) (lf 191321466421324)) (lf 3350935)) (node (node (lf 101715094446217) (lf 900803496814116888) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744825) (lf 1008911878103760960) (lf 141300197744825) (lf 141300197744825)) (node (lf 1062975421309026468) (lf 12349259798) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375481)) (node (node (lf 2886000675) (lf 900814491930394668) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 1053965465221333068) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317723467824) (lf 11140792358) (lf 202317723467824) (lf 202317723467824)) (lf 1008905281637974068))) (node (node (node (lf 1122439) (lf 9060728908) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 8855419039062914973748) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 1117024657439916144) (lf 1728659) (lf 1728659)) (lf 3293455)) (node (node (lf 14161191059) (lf 136347898544139) (lf 14161191059) (lf 14161191059)) (node (lf 101167217918100) (lf 1053965465221333046) (lf 101167217918100) (lf 101167217918100)) (node (lf 123160269373598) (lf 87970325725196) (lf 123160269373598) (lf 123160269373598)) (lf 3244363)) (node (node (lf 10805797013) (lf 8412697165899917639704) (lf 10805797013) (lf 10805797013)) (node (lf 6644359235) (lf 109959619117128) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 122055857782806) (lf 61030076604459) (lf 61030076604459)) (lf 3539327)) (node (node (lf 55528894275589) (lf 8634058105779951190060) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 1026940568519524438) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 107764488273988) (lf 2023635) (lf 2023635)) (lf 5100716043))) (node (node (node (lf 221195) (lf 1026940568519524363) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150639001836842729524) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 82472499068936) (lf 52232641372183) (lf 52232641372183)) (lf 3211553)) (node (node (lf 12147925125) (lf 8633886957998994522136) (lf 12147925125) (lf 12147925125)) (node (lf 12953526425) (lf 900825484362317888) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 855785094202769428) (lf 141302345490593) (lf 141302345490593)) (lf 3277151)) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 11953832472922519257092) (lf 8486511190180933402696) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177957) (lf 909828290536620064) (lf 16175177957) (lf 16175177957)) (lf 1035911484024225803)) (node (node (lf 125906229436549) (lf 98961147215924) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 1080990361923141718) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 14899675230) (lf 7986667575) (lf 7986667575)) (lf 105562176585792)))) (node (node (node (node (lf 1335443) (lf 109960223178824) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 8043681235024925491252) (lf 12416589961) (lf 12416589961)) (node (lf 53331750395977) (lf 1035947769519194202) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018097) (lf 8191291226307494019142) (lf 17249018097) (lf 17249018097))) (node (node (lf 1433759) (lf 1080987064931844192) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1080973869248479286) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 855758701897170952) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 18143619768329) (lf 8855301930079440338968) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 1116998268757917760) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 747680007421476886) (lf 15772442787) (lf 15772442787)) (lf 3309935)) (node (node (lf 12953329817) (lf 864785692227010604) (lf 12953329817) (lf 12953329817)) (node (lf 1035941177349128326) (lf 128649974693964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 936849888703545382) (lf 131407411994831) (lf 131407411994831)) (lf 98965106638900))) (node (node (node (lf 10000375941) (lf 5771984907) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981860438178) (lf 981883680853770292) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1008921229322158224) (lf 1053965466563592288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3482023) (lf 15972810840) (lf 3482023) (lf 3482023))) (node (node (lf 10805715081) (lf 1053968763756265483) (lf 10805715081) (lf 10805715081)) (node (lf 3557187603) (lf 131948912230454) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701911) (lf 9127526408) (lf 69825498701911) (lf 69825498701911)) (lf 3473729)) (node (node (lf 828746454143238280) (lf 1026904284635693080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288670369) (lf 1035933475868033088) (lf 106115288670369) (lf 106115288670369)) (node (lf 56631493189671) (lf 104463671476246) (lf 56631493189671) (lf 56631493189671)) (lf 3473785)) (node (node (lf 11476967587) (lf 1026915279751970860) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1035953265466703948) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011731837136) (lf 909820589123387434) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1035926877187244043))) (node (node (node (lf 1122313) (lf 123154362794070) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 8486511179185817124916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1720516) (lf 828743704423596040) (lf 1720516) (lf 1720516)) (lf 3227925)) (node (node (lf 29138736029715) (lf 8043555118842196099096) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307581975) (lf 1080989262411497526) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338137) (lf 855760900920426508) (lf 6510338137) (lf 6510338137)) (lf 3391821)) (node (node (lf 87971266199692) (lf 9150566928849641881624) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 1035937872303800392) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 101165405241370) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83571943850008)) (node (node (lf 15369281699) (lf 8634085127377715462188) (lf 15369281699) (lf 15369281699)) (node (lf 128656686538946) (lf 1117012562409111638) (lf 128656686538946) (lf 128656686538946)) (node (lf 1728691) (lf 936857586492899398) (lf 1728691) (lf 1728691)) (lf 123154362794038))) (node (node (node (lf 9887652990688889487364) (lf 1053962166686400523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 1116991672091082804) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215052822) (lf 8191075019440519381000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162407)) (node (node (lf 1237015) (lf 900803493190090776) (lf 1237015) (lf 1237015)) (node (lf 1116998273120764056) (lf 8486403099391829803072) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 140752589668512) (lf 891794095985967124) (lf 140752589668512) (lf 140752589668512)) (lf 3375461)) (node (node (lf 14966595743) (lf 8043591158634331406380) (lf 14966595743) (lf 14966595743)) (node (lf 15369576645) (lf 1008916276150272072) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 12349341728) (lf 1957999) (lf 1957999)) (lf 83571944439832)) (node (node (lf 56628540203047) (lf 1026919677798301748) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 128651317035094) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 108864402407486) (lf 206716307161176) (lf 206716307161176)) (lf 981890280943468608))))))
set_option maxRecDepth 524288 in
private def p26291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c102425b84b618523a4c023070d1d1e273846d03263be408446758ca219d2330c0e30c6b198431a47458ada144428f81f88e7b0d6c1cf47358c761a7a399c2890b511cc62ba825e8e5f10d42e340b98172021a396c64900c11ca605e84408e4f15d4130471f8d820caa1afc36106be178238ec289064502a6355869e80ff187c308402f815200bc122807e8e2f3b6c1c8410b82ee042a03fc07500fd1c46029872e800f0154003470f82d61c9a14dc26b05351c3602e8f0680cb0ed473c404f809e0192030c04f00c1018e0278062828f01dc0a3420180a608020a4c07702910e4602a839087ab01ec1ea438f80aa0e3a1c9c05507250816029820482130144084410780a2041a1e9c07b07a5020603a80808e071cf439846fd8e7a1c32374c73d0dd11b4639e86d08d5f1cf435746df8e7a1c0a361c7490dbd1a463a486908c671cd4319465f8e6a197a328c7450ca118b63a2862c8d831b0c36046a98d861aa234bc6c30d2d1bce37e86f28dab1bf436a47098e521c5a382c7290e1d1b4e39486d28df71ca4382463b8e9a18ea37cc74d0e211ade3a6870888a31adc22846f78d6e1bea371c6b70dc51bd637c871e8cfb1be433e44b78e3a12da372c71d0ded19ee38e867a8c631d1c31845d38e66174a31dc72d0ba512de37a84b688a31b94228400f8c76003a31bc637001d18d631a800e8c6718cc00746318c62003a316c62d001d3af62fc8608841b016c106439980ba0e62089c0590225045602c811480e7015c039411180b20442087c059021d0e6e02e839a873b01741ce4e6f8bf23ab2359c3631cdd09fe02d827e825f04ac0c9410d82f60164097810c8d371474012465d8c8e1d1c32e80e28d2b0934345c6a50cd31ca434a44c1815e3af218ec69b0d15042e2608ee70216131433486b50639130626184c10d660c721cfc05d073d1ad637c86b48db71adc36d466f8e8a19ba72ec0d30049195601e8e5c8407014c101408f8caa023a784c037016e021a783c0c708160292782c0c7081a0292781c2a10149198638e86608d0b1a143224f018a861a1c3854eff84f20292769c08f1da6042277ec41307c13b5e20684da9d930b7c32646598cb2023a328c651011d1cbe76482028d671acc04746878e921cbc2e94663815e3b1a033c04f00cd0a6e193829a8c9b013c32686f90d0e080400580050cc51936027864d0cd23b5a359c6550e3a1aca362c7350d891b3e35b86ce9df73bdc198422f80f208ba77cc6650cf13bde39d86bc9deb179430046ef8e921bba39dc73d0e75195e32b808e8dd71bac37e87549de704641674ef19d760b32777c1a706953bb62f784bf0c391d2e3a6874b1d813bae20780a48d071cd434146498e6a192275ec0531d793ba608f81909dcf01440478ed302153b961668ee39d76180273bc0391ced3af601480608d333af4300464f8e8e193a14cc6990531190e321874b0c393b8672786fe9da3174c76886fe9dbf0dbc22f4edd8d021d1c3454ed9834e0d32366c0410cff02f4043463980a63b62317c40907c1001e33f86870c5e18e432286cd000d194e329808e800f001c03246c98e6a1b2276dc6870df21b3276cc1b704053b5e0308003020d01fe03f82970c9e1a6e3a3869a9dab102405246658e6a1992769c6650e6a194a003c00707211c9e028802b015a047c030808f0e4e19121dec3bd070d1b1e3a2867e8d0b1d1436346758cea064a086c0d10219199e333871d0d09198e08380610cc61d1432246778cee1d1c32e4ed18e9a1cb2767c6390d0d3b360d385009d971d3c389c7490e253b26343808f0c72195a763c2970d33023c34c87278e8a194231fc63f0e4d3b162f28eb90c353b0e1bf845e9ca7105c26d46b18bca394a320c6410d613ae675c874a9d83179430e4ebf8c063af61678ebb8e721a863a486a08c7b1cec31e86bd06513ae632187370c053ade14583289d6b17cc1c684789d67028c26c4eb181ba0b3a757c61f0c153ab630f86089d5717943014ea98be21872753c18f06553a9607d84609d471ae4355c74d0d553a860ce80f102c13a7e07884608d471a8c195863d0d793a763a5874d0d3d3a661798e989d370aec1674e9985823a5e07a82d69d2b04041734e938c460be430647318e62174a376c74d0dd93a460d385029d1f18f435782e68dcf1d343734e8d860e0c24163823e856b1cf435142a3856a0a8c0524e8b8bee1214744c10108f53a1e2ea8e858c421822741c6190b62111e3a5874d0e4110f621e8097088d3a062f8831105c939fe183830b037e39f6140823e9cc70d8c7314e7b8c42184273cc3a919650e5e02e83969cef015c05f813300e539d638e86669ce70b0416a4e71813a0092737c05d08220e5a680c41b014933be6828cef08de3402736c17f09a939ae31186109cd317e43074e6781860ada732c27d0b51398e20883dc89f313e430a4e6189e6185272fc6290c29396e1ae8e5a89af102c02e83bd06b60e62269c4d70142134a72ec05701820f040394e5b88120f720fbc1f703ca009272cc6010a4e395e39c87018e921c0272ac42f086e0292729c6010c36394639b8e4f8e9a1d2a726c5e90916180a725c5eb0c05392622a84570049391e14885b684ff070c13f820c9c8b3914241848715f5391657b848d1629390e7218a93091a2ada721c483090e2a5a124c2910491) (q (ReplayFast.packedGroup 6 0x3fe61888ea91fef0ca47fac6c10ead1da625a87689fe7054c0b04ff18d420b3a7f7c28b04493fb64148765031e1fd27f5c05900ae34c464b811f1af13fa62bd85389fcf143c2a645658ac615942a3471184d21c42003c00704053f962ed85df03953f8e13a8202806f00dc05b80728d8b005c00e802307a73924231437787ea0f941e983770d8a1b5a37ac59f0a2e151a36cc35d07b916561ea85950dea1b627f0c4a51cc5171602383cb070d170e2e186130b893f7e06d81149fbb016402b81a902753f6e39c87010a493f662f385fe9faf119422a83869fab14242924fd386ea14927e8cfd10df6149c2e485cf0c023aec1684fd18d4a1cfc16885cb0c013f3e3098eee9f9b05f47bf4fcb8ab23b2c30c4fc982c63c5678a81609f8f143c2984cd98a1233642ac40eb858a03ac16c43838b0214342ac437b86f60e0c0124fc586220caa7e1c3471f830a2c2d94fbf8dbe1c927dec5090a4e1d563aa87069f771a841684fb986fe0f227dbc6e708f53ed621085b09f6717e43054fb19c9e186a7d7c5770c293eb62bf861a9f57112476f4fa98a4e33f637d86a499e714242934c6198c2048c16f8cf298c331840918cfc9d2b17dc74a4fa787a2157a7d2c453095d3e8e31f85b09f4317ac7d04e8f9d1e1d427cfcf9f05cd3e8617386031f3f19043a141c98e061d420e3c1c7039217827cec4d90126110a7cdc0c708850ffe03d83ff0ca13e6613981770ca53e5e01f82538176094c0434f958bda186a7c9c17d01493e460bf80a48e971d2c39b4f8f9c7e36dc2a08e249f1b14ac7c5ce570c013e2628485289e6b3cd42ad4f878b663d2e31f873e85d73d2c72542e385c6172c1754f85804e0fa40404d41876a0ec46a04f8382fa09ee13d8322828f05c40a34f8189ea10fa019c03301c53dfe14080a48cbb0ecc32e80629da70144769431d80920092133c267052e0c741174f6f8302036408a4f63882e0e727a7c55b1e9b0c34116830484b3096405d80869e870ad435e44c5898a163c30c48cb91960d3279bc41b1cc935960d48f7e91973c1428148c78a0e149a461c6b70dfd22fe17a82d6915b0be473541e783ce0b52177c0f505de0b5a44bc6230c29203e2c1861a8de31bc47a647e788be1efe2ed85308de33d0c46386f10c2a18847a7479585020c8a378c7e71186232c03a80790c261bc4456857b1ede15cc3ca87190e1222fc34b87530b06092c4658f43118e0a2c148880f05f20d1c305830d0bc6186a378c7e71186232c03b807b00f21efc2ba88bf0b063cdc44b84530de2117c0a983791aca12ac795c4cf07bd20be229845e8f7f1e547bd80dd08a603ec22f87bf06de20ba3f3cf7b1e86231c03a80790c3e18542bc85771e561e5445687190d2e1f9c1264d659aba359414185a490f715c430a46f19e86231c7b18621112e1bc422f8453096221ea7bfc50309fe0d3478283489ed315ec30a4f638de23d4c7a18609118d3d4e2eb845e99b3149436f8714909b187c30a482f80ea01e40ea824d0d260ad436f82d10b9e14a2378c36f0de220bc7a188c700f601d403c884d08ba12d4259889710f6188407d8f530f2a33647b1868f0dba092c1f8828b083a108446185770b8d3d8e7a188c70c421be47b7861499b31e543df804700f601d4456838703aa008c1ae81f9095e056c66c4f5380f601d430a857b0af215d445688c3117e1084434cf391ec60fc23f3c1d501f61efa3bbc6090baa14ca3aac6a905991bc6378882e8de7063427f46f19ef621ec465846108923dfc43486f10de617bc26186e90eaa3e0423d861d1ea6175c7a188c70c4218347b4877702021f9a7b4cf43118e232c17d8f690fcd3e0646585ef0bae3d0c46384810912225c3bb86210c1a1f9c17d880f062218727bfc8cb00ee01ec224845310f621a4250c4c309413d0e7a1884c9efb114c2314f439e8612cc43d8f7b88a611827b7c8cb00f601e42bb85731ede230a7bcc15302c93dde1bf84649eeb189430a4f738c4a10d42814f6585760c441734f598df21a3a7a1cf4310f6114c06e88cb0bca03c43bb8153095612e44348e4d0e721cdc3508e4f1eb23d9430e4f71846e0c2a7b7c8bf1edb160c2ae4f6b8a22159a7b4c311101d3d9e0d383489eb30ae41608f589ecb0c341834f638df21b727b0c15309553d7e31382b106993d7639c86029eb7189c30a4f59859e1efa7abc0f908c53d5628a851300493d4e25888969ea3114c2544f4f9e6e225a7a6cf4310f53d2e77b832a9e9306940cd80a49e8f03ec16c4f458522092a7a1c4b310993d0634b824c9e7f08dc2b44f3d846e0c1279dc1bf047d3ce603d80791e513cde25a884c9e6b1cec38a4f33854a0d1a798c73b0c053cbe2068f2d88760292795c07b00f215dc2b888ad117e3ca6284855e8d0b0e44342804e9e4f145c2b34f258cae1ad418d4f238a2e169a3a6c35b0e993b6e2b98eda9e43010c0434f1f82fa06aa34dc51f0d353c7615280869e3709ec15b436786ce0d942f04f19868618521ccc40b07313c5e20b839e9e2b00fc0434f1389ea06aa788c5110a6116f62de85bb0c293c3e2838528828f03340a34f0d86420292782c27b03163c12785c18b1a013c1e2d485a70a2e15b21c7c34f071d3be62cd80a49dcf034408a4d018512340276dc5110ad939e628b854c8e9b105c1cb4667859a1a8435d8328840b) (ReplayFast.packedGroup 6 0x19f62f385071fb61802335c507099b404430043ff8a823f8a001c05900060ffc26683ad1aa5133602c805718ed130675c86188217125426a404d8b32152a001c3ff20721cb41ff83a7075a385c1ff8c9b00061cb408d805701ba0164026813b021640cc6d7410b88ee1daa026cc9b07fe1cb4001811b09ea01343b584771b5d013600180dd19363f7427a818d09ba0ffc39683ad0236032433e804d1b5e05d420184770982318c3ad87fd0cd61bdc30284cb099a1d0c360832b06620c4418980af021536be1ff83ad1c75318e23b8c6299370ffc80e872d8006403c08e83ff08de19f4396876b0342217c2468c6385fa21aa396c11d08de037402c8057208119f600180570cfa1cb408d811d19311cb61ff805900ae31b41d68d328cfb40d482383ff000603741d0809d0122016402b843f0cfa13d464c813f193611ac3b5467d80ae01648238c6d07fe000c06e813918f6390464c41d98cfa0762260c17508ee04221ffd04900ba406c824800300ba318c6e28e610e5a000c8248ec9023602bc06e83a1013a024402e805b009a407c7698daf1c3609a426086451f020ffc7144ed39ef6396a1ffc17507fd3b2602e80591a8d3986824805d20793516148833098c7318c1d0805d1da6407a631c05d01ba0e8400e8011207a0e1c23085db043214ca396c05d1b0e318c396816b00b201740b78d45000603741d090151cc23b240b3472d87420274048843f2092000c09280ad005241343968678a09b13748248003024a02b40c9504b80f206dc318504182761daa81fc36f1ef940ee30490318bae1182816c6e3001d3b26309809d012240b42204db79e9616c23a0c73f0c090d061a086148c9b06bc10044f98b0a150a279c58506223e52170c741076d01862f486028007318c02c903100c20eb46a983a109e64104818901500c20e9c1d682e11c2e372481d800309f2047c6c742e180b636da030c05d00b636bc02e80591a8e410402e8dc5206240541d0805d00c2048c08f8d831da613e2030c269206202bc2798175207e40543268ec905c20b74030846d0ed60bf4179886b0d321eb2030c3a100ba37ec03086151da740ec81e40618136026431483228007100c026817508ee1d6c05782690ca23b4c322800300c140fe823903180ae327480a8057197e0e84818903b2092185427c8621207d412602e80571965411e02e901aa06b017481a8ddf9bbe0eb41d58dea9bbf37841da8ddea0834104631503980ae410c81c50418742027404885bd088140fe279805900ae11ac435886f190231dc77a8e410e720bcc35087ad1d361f6281ece0f07663892810c3a7075a385a631c05d00ae318c0329021207a32b2810c3ad1975318e8079041207913ce810903f09e6318a822c1d505a633f429544f389e6410c1d683a70742185481d8e16a0870eb4820c3ab1c6540fe810805d203e017481f8e248c7309bc31c503fa0420ecc63184f307420174707861520770274048900d088113ce02e903b207a13cc714503d80ba407a81dc3ab075a38ec2798e32a043017402b90211966015c81cccbf00ae0ea465d50378e963bd281ac05d00ae324c64c83a9192d40866319021201e40c4819c3a101220274220900d1cc140c602e8057205f32cc1d28caaa05b004433f902b8af21852814c5eb1dc63a6a810c0571981318e8108c63203b0eac80e4c6398c6027404c885f09b231d2813c739204b1a8474d502187420274048805d00ae10fc8129021203e32b2812c3a1013a024421f805d00ae407c657502180ba015c032501f9c420ed471241bb894a1b620dcc1bb037218ea808c63b0e6d3906090846f0ed5318e1d0809d0122015c26e9011203e390421f8c629c83137480f8c87202240841d080571c8232da811c50f0a651d0636a8740a043123424780f10ef940761d0809d01220eb480e501fa022407c1d0809d0122017421f8e20a03f0eb41d0809d0122404480ec43f1c65153e35082d28a97153c2ea854aa03737cc1d68de4a02b0e847205011a02a0ed4808805d1c49406608f8ceca02f179430c5015990e4054246848110d54056808805700ba32ba809c1af0e2140461d583a9201f015c65f500d803a00442bb8386a017027400e800c8f331e643e381d5116d402635082cc9b5b141c292468583aa14aa006c57107bd001600680050d0936a62bb85309adb1dc4212877a8ccf0aec3334d578e6a0b32650c755118d321e8018c86990b016c02c8057190a347c08f8d6c990f402417c805b1aae36d402c8d51190e31d404d8099012232840d58d8d023e1d7c16f83231c05355e6d480591aad36a680482f9190e11bc63a81231942017404c805b1b5a026c3af82df064637f2650c2fd201131d602e805900ae32f463a846f1961321e804809b0132015c6438da9197a402c1918ca10fb1402e02c805718ea0bec3b587d90242328419a8c7e9b53402417c8da89e471534791854e9b530164437809b01321ff46d483230fb20c4469e4da98ffa402442f809901220bf40d5876b031e048c6c64c8780b221bc04d809900b6015c6da8c871a42048c3b582fb0ffa0c8c3ec83111b5140268018df6a00f17b4802c5851d05400e04e809909b1400626c8d349fff32640908c6c9c830274048843e9943016402b8c7505be32826dccdb91c5215047204ffd80ba378a7fdc4b10edd))) (q (q (ReplayFast.packedGroup 6 0x10942f68585097e3a0a8a6c1d50bca45128a5c10105f234d2576c5e50bd62bb2610cc211652275c6098acb22930a448a3c1d50ccd3aee75d82d2a28b3bd4804ce590e72173c80451438b961d528a0d13d227f12d45d5c4b1175544f6605913b89662eda89cc1db04c544de0788464a26b15fc2e05133896a2d42898c483091a2d8284fc4bd213d2e9e25a84b1174d44be1888eeca25b29642598a3aa25744ac25984b1177544ae60784b5175d44a60ad8308a24f2b3c59683111855449626184bd17d5448e51984b3149d39f61858e7d060d447e88f84b1224312d45d8511f977a12cc60851178f66445a88ecb0b161a12cc5914b0b896212d4585511b976644662598c06a22f0f8c88ac35d06d2117a889ce4908bd444659284b11661443e1868308a21b130c5f1510b8bba0c12884c48717c5441e72b85fea20b0dd47c5510386ba430e0238386a0f741ec861510181ba3a6a87fc45308be0d741c3804708c143f628a81df0a653f1e2bb8fc6a1f743447c450f986de13b606e846289bf0c4487b84ed09be0cac7fa8ea8a1ef0c4472582eb0e6e138c7278ea8a1eb30cc25a8bc6a1e7114c878c049008a118a877c58d21863b2c7ca463d8c7a1802876c323060943ae0ea90e98622199a7c5cf8b1fa9439e8618ecb21bd439685f83e0a1c7067c0b350e185762aa286fc58d0bda186286ec2bb0d0e3d7286dc2b90609436625f8618a183184c86050d78a0e179c72c50d5857617d431d42b38566171a869c50d0b1a418a75bc30d1d6d0d1e1588346a1a333f416950cf9fee423a866c1d5215b42b47254ef183aa0aec7788602a197179c30050c983aa431e15d82cc841f408c2a5820f0b8543160ea82d2a18714342c685588c17182c10985c0a18310d427d42d199fa0b4285fc40909f542f62048500a1770c3419450b988b6055425550b788120f7a85ac435212142168428a78a1670d8c20883dea1630f0c01e83ca8e3f1c7c3ab50af83d6097a825c35d209542b615d8ef0a15717e42a850a99816120c5ed454f8a9e180a853ce4908be11841ae90a581d2009275dcebb0c09428e8518b750926258a851c48d092224b2850c0a10645397622f846106ba397284fc4bf17ad3cc62f28f30a13b12342438be6a137000c41c47f580061fd2175c31105d542660018830a12f0c34172509585760b42849c6210c293bee77d8602a123189427d508f8be20c4430d508d832e0292845c14b02c5133628685e7099942261b5835d0a61421e8399053a0a61d42842c3111401420e0628444a1033bc4302507f882a169a83ec7390c0141ee2f2872b0e2941e6287906ea0ef1c4c83ac7230b6141ce2f685850c3141c61148251044d41be2fc8546a0db282418889f4970f160c2c68b868a9f153c39c506b89862f92834c4c3206d001e0038140a0cf0aac1325065813e06aa3a5c74b0c05418e1c68542a0c3160c2604e619cc22e2a82fce4f20a141762c18ec4a0b71aa41675027a04e392a82ccf6d0b06415e38487530c3541560fa8536a0a71cec77a50518b0a3e52827c179014941360e682d2a09707ac29b47a580061e92824c1eb0a71411e2f28e58a08701c409d50418506169a3a3c5e50bd6281a2caceab1c96281a200c4010b2913e60b7874686ef17b427c435186a20dda7ccc0531f3104be056812e9f3b10347ce503d8aea1bda81cc05320954086810903ca06b068427f44a188961282397c6250e5d0a6e059829aa0670c44754501f83161c7280ec2c106093dae2b98f6a9a0312c425a88428f4f1e9c6808086a0370f841ef845306ba118a7a0c21f0b85340600a8017047e028c1ef40058a820012434c1530f8712ac2ef830a8f4f025404b823f00460f7a3cbc1d504991d663ac87930ae61e5a3acc57b0aea22ba395c73b0c011c6679c81d51e821c6236ec2fd0c211a5e3ac87a70e561f1434b807b00ea1eac21086dd0f460a443c0857b0aea1eec3e1837510d11b7636e87ca8f67054c64d46dd8f5634043dc869705163f3c1868613034e12cc3d984530eb21e9c39587c5084201ec03a845f09fe1e841b784b907e23aa472786dc8eb31d643dc8d01896a1eaa3acc72b1a024054229845f06fe1d642be4d01a02a15ec2ba87bb0f863ce428487150dbe114c76f85248eb31a5c39587c50aea1e0414887a3202a0a2c3ac861308a63dec22f804706f203a40d38fcf004a140c27f818b0a3e10dc2178fc91a023dfc252856ea02b1ecc25987aaa02312c43d9472b8ae21f0c2bb87bb1e721c5436f85090f5614941b784b3105e1eca34bc07500f21cac3e285790ae215dc3c087c30f763ce438c869704951cae03d80790e561f0c80887130e461c6434b87150dbe1cac3e1807500f2092c3c0857b0f761eac284852507de16da808cf6d0f951cae03a80790aea1e04395824a999f17e4749472b8f56184c03b80750d2e1cac2db841d08461ee425987b302a63dec281815d199d403e22f8fe38bae18227eec5dd0a993f6e28885730a653e062db8f4b0c093b4e0578004800f044c7738142800b00140034ec98be617a42f78c4e9d7339845c48581171d39862c28583170901967308cbb00ca32fa730d043203d39060d78273040136be11a82629937114c2554c638bc20d7c3adc51b004913062f284c08e5b189481545a5837a08322d1c5a30146169237bc23704bd) (ReplayFast.packedGroup 6 0x45e600f9178a4271424903cadb17da481c5335147949e2b149069146a4232e642618bbca41f130c5cc520d958a0c44608520b898640ca904cad9181a298c5f4920783aa0aec22587358bee1cd4863516d820212241c68d42a29703e416390a696172c2c90291f309a612c425a8b9705f6480c25f9165229645b2902d1f3223d476615d85f70e050bc60ea91e485ab0b0417882d505ae055c8ec8614a4073dbc088801f059239f2900cee119e547fe2eb8e9ea3b347642be4b0b801647cc5d384b1117e47cc585911f096a2e5c4dd8a31097e07548fb8aa6917f0b0445f51fd896a26ea8fdc36f0a5147e625e84bf17b947de8198e9d218d1a560ea8694a0af415c8fac5090ab53a9e15d8ea6a3e7114c8f8c1531ec212bc8b491a49f7b0aec0ea8fbc917f03ec45f4f43a3c20ca2753cea71e860b3a8f7c4b5178147b625a8b4ca3d733f429450ff82a6114c87f84aea3d327048648aac9f4b054c7d251e786be0e1a8f2c2bb1941478e1b3839e85ab0b0417882d4a3c318fc35f40db81b604428efc0c50356477605084429d2f0bcc74b4bbb89662eea8edc58309f10b5673f82d495cf0094573809b064640728ecc2f91ebd0bee17d8e6aa3af12fc83951d58172474e0218164a3a3184c30451cf8b06423a3cac30b0f2a0c1a8e6c5ed16bd472e14885b2a3931adc39051c7851e0a3404751c58b0a16ca8e1c27906093a361918e8ca383104c1ef4fd987da3d2c7ec51bf841215328dec1b10c661a3411751bb8c2614e28dcc2bb05cd46de2bb9022a36b15dc29c51b385ee050a05cc161017205928d8c5830b6146be01e8224a35b07c429c51ab852218f279acf350c011a5634a82cca3530aec2f582e4a34f179c53951a5882613628c5c0030ec946167198d8f09d238ea8bdd17506092b9e8c5917a83cb17942f585e715cd002e005838506fe0df48c282c101f60b640f2917b2347000c40d84b5105146863db917aa30b002c8c284530f66054c257919f882621028cec423084a286a8cdc0e908c546660f782d8a32f14342c0855a801720bc005420b8a9a151c10585a6a32b12d451e5193896a28da3dfc45f0c261efa8c8d18f14b612ec526518f897e12f451f518d94c628842c18fa31d55002e005846501f6460a8c5c09b047d461e8c388f1091629028c4c34904320d2a8c3c491090623b28c2c00b230745fc891518182fa05828bfc4b5096228c28bed175060d249e2488483091a249a8bdd175004a45e60a78e7ca2ef45dc245849316b545de4958487129145d616382c9004945ce0ce8167016e04ea8b8c5eb0bd22a128b6c4b5096224ea750c0f102ca39f47508015010d459625a84b1154d45561488328a27f255487bc4b3127919de07186770325002e00590e388a61ecc0a984af214b104c7a7c84108bd38f625a8bd2975b12d45e6484186ba0f7a275c583202d002e269911f09d60dfc005884122e210f425884b506fe2eb45a48425172e12fc2408e30908313ac1bf800b108244fc25884b5175a45945a48583084a36de6db8eaa908312c42bb8f5b096a2c2c8b290f7154d16d6286858d1e9e3e52275d16d22aa002c8b890e3227e160c89d84bf0bde18643a9863f096a44ac4208613214a16d42758ebd0b4638f2852c4b513760a2c1488b0b1d260be42eb85d90baa0d34231853502ae39fa420c84108ca03e48528530a2e337bc895516d8962002a8aac00b0fce12c42f2913f21c6160c8aa90170ea21cec25a860322cb120c5cb5155897e44ee25a8b96a1c712d45d6507b81e2438a758c4490ba23ac2005c00b223d37be2bb884c8017002c89e907b181a160c89d837f174a10f45b4842122ca303c8aa8b231d260be42fc85a31bdd44ee0058c0d0b0644ec60791551646188c807515593a60a448b18ac49fef3fdc30d4fa38e7e10847d1513b97aa2b1415d846501ba03c416789550d521d0c72650a58bb6145428990a508c541ee89e907b001645542c184b322562e6486d84c30bde112c88e86190e9e455c15d86870a1a333c5da50db9732130c4de82911ff22aa283dc00b22aa12cc2c189bd1dea1ac427c873920f60c3412186a1045a436c16650df8892117a83dc5830e721cdc3898e4f1eda126480b504d8986405a27ccf871de9131606e904c87db16142d8400b8aee3d6c42684c51816274c5918c0f174a002c27c8c092046073456290c707da1a9434f86691c9e09342ab908e89f3163435883111589002e2bb884d181e17947ad8b231816274c43a87e706fe2da483d8c092046073456282bb0622431c333869f0d521a841478e4f0d561d0c35d908f20663a041738e4b1f8a163c0b787110926002c27c44c5a276456c2bb884d1eb645b41e88bbb0bca437c2628bb4a1bf437c77a47e78aee1f9a86fc7371c9e126486f516d8aee21347ad912b0aee179483d916d098b408c0e684b322ae447442382bb0622431c333869f051e393c35584c520663a04263849703721c428b6d07b22d945be2a6854908320e5a8b6c4b3176945ae2598b98a2d3027c0c58e8ca2cf10948b2cdb71de9458e84783111fed443e116910ea2c3130c30c4eb19d62118a8afc0f11eed45764e9915b896626f28acc07d0495455e562832d89662aa2127c2910d261af4124824f045a01f41828167061a0634196515589662ee28a9c36b0a6145461c68376a29f)) (q (ReplayFast.packedGroup 6 0x296416889da9b77054c2574557968239fc0ee903b225a36ec00586251cfe10cc0d091790336043c30a8c2105fe11842328d9308aa01241f1838703f243040df84db0836155a81dc00b1682189488c903aa41f28dc8b9c4b314a944660058e7f184210ca744ca5b096628f2219c00b0c4a13fc2818c3d0866136a73fc00b08a6054c73e802317f9093e0ea82d3059a03742e784652232093a610c19b02ae1e525a0c1dd241e15f430a8b411cfe177c746846108be44b406e836f184243ec25991fa9cff002c0ee920f0afa1854909912d184236ec7448ea105fe480c6c98e7f029645cc26d80a30836104c79d8556a2e713f46f8917308ca485e0b39215817a3c828b9cd9301f207e401183e324293a860788ea108ca059c7b791731e413a260d084f705fe37c474484b309862e8290ac4991bcd484e0a987b3187a1e52907c00b0afa424a4afc95f09662512744ce8918553cae2f68bf897fb1ecc79584ae96832bac5a08c5506222ff2904c09501260c8a903c9e903aa29c26ddd1fb03aa12cc4ed4bfd93da29dc5758c5122922d022abc2ff1a6637d46f38dbb0aae2bac5fe810112e948160d08502a3f7270c0ea8a3aa3e70d6c1cd4f2d88663cb28d0c5090ab1077616081dca2d312cc4114e8989662f4a574c435079527ae53a89eb219a2ba2546c4c31d11269e50a89a7219a2a327c4c1011a653d367c48a5497ff3d348fa4b4393de2d0c5ff85e90c79450e18883289f6f160c7628eab061a1ce47db83049f0f160c7c38eaa9d13112c7444c5386de19f25a1cc5305222d0a746c00b0c52177c0a98f61095e134426784f707be058c7468017221f02540434c21965a276c5678c27224e4522594cb29184a2b2c1888c20a1d70a4487550638b02418a83ac9f103aa29ea5ddc70120e9174e2f883111775125e0ea85f1219247dc15d86a9092e174a61ec14b22d12f8e2f786eb0c312eee2c18bad85223fda576c5ef0be22b024efc2f9069922fe188871f211d132e2fc8e8483db025c26d400b801607b426588be91c303e485348cd92c6122c5f144cb83da002c8f98ba6865b120c248894a85ab12d451a41ed85aa07b415c82c1065a132c5308c3d13be2b5c0ea82cd0d521d0c3bcc5eb0c01132e19681ed05920b1c15c85df09961de4230845f01ba03c407c836f119a0b443c788e1004a124c1bc89ae919b07b42ef877908c203e4078845f09960cb416082c711e24684249837914411de63bc84cb0a120cb45dd88cd1322274c72b844b139123360ea90ad22ad1de619681ed0582448c19681ed0582132c4fe85eb14ce177c0a98f61095e12e41e7910e89970b5419681ed0582299426589e0865b07b416482c70bbe0b541968aed08c2117c07880f9119a44c424883790ef245d2466c8cd12ea0094247837917192bb619681ed22862eb457684b11f132b2c86689d695db0ae42ef81531ec212bc209901b01ba2bb475f4bad865a0b545d642d183aa0b447c451f1896247f2887c6030e721cdc3898e4f1e52443c7604e97896a2a9a196cbbb065a450c2588e96a2872eec0f682c122fd2eee0f685df23e11d6e1868fa0865b0cb416a84b513850cb619684cb83da177c15c81d5059a1a9437d8edf1f110cb60f682c105aa12d451d41ed83da0cb42654529a286149a196c1ed23e645745dd850923f648142f291f303da14a4196875aa37f176c22a916e8eb7179428485291589146628c875a977707b416a91f31776303a28dc51b237d47ee8f981ed2246077607d82d705da07728a3c153060d44f6245896ca1bb12cc5de46eb8dd611ea0f6c4b103d942a682984ea9f6f08b438991f48e9717943a547418e82149a798ca311fa6287a778c26b016a3b1a1a3c627068d355e7768f310ea11f6e7db87368a5307546ab844903aa0aec16686a50df63b7c29441ed83da1f6c8f98e97896a26ec86d81d51d2e3bc428490dd08921744231836f0eab1d547c44ef1a1b62b2c8548ef0a1bb355c5534e97a1b60374078913d0a9d07b60f691f322fd1b7e36f82b505a60b3406e85cf23f6118a39ac1d505761cd2573c36f08c91f6e16a91f322551a5615d869483db03ec16b82ed0fb5077607d82d91cfe052c8bc81dd03da2b9c22a84608fb712c474b87daa1b717a42f58ab48fb7437407d82d91cfe054c89e80fb05b239fc0a981dd03da1f6c2f5914710fa436a8a3c0fb0c061ce438082d91cfe052c0e691791f120dbc231845515cd1f6e3ed90daa27b120c2488946a2330dbc36f8528a1bb0b5407d82d91cfe054c89550db83da07747248460933307740f68024930f261c72b8998a19f0c8c14482850a953ec615d85f10e051d0637d87408b5f02d42d7826d0531395e2f590dc961717fc72b8cf285ab0b54585800b117f2ecc8f991188dcb3ec439045b58622160c86742d596160b54265d1f32279023e04786e509950b568f9850916160b5445f85b522d614242f7844b096628cc4de8aa903aa355e15d8d568b6b142452789d317aa2b140ea85ef05760b34352869f0df618ec7d58f8885ab16d4311800b05a922fe608920713c516d658591f322ba2c2c8f988bf223a484c89190db03aa16d48ab84b3241e47da2dad12303aa187c56290c70d4a1a7c7568ebd0e12393c2ec85b51811436e58591f3117e142488e921324120a448a384b321b5484e608921313c5) (ReplayFast.packedGroup 6 0x34746868c6f1146016402b8771091600bc63280fb00b2015c63788a30ee2122c6398d0d1a3a00bc68980ad1e62000c2f4875d0f6e393475f854f0e6e17440d9802b0dce013c23d86450c92100c45386c71f320ffc762402f80b2015c639877100061d7404e8099012206ac19a832505da0cfc69d87b70fbe349c16d8273015e00bc6768029009e3dec32484d51aa2100c7cc402f831a03740ae812d198a19b40178fba9a3b016404e80991a6611ac8004d0d80b6016468d8d0d00b2017402d8d1d18de228c2f4809d01320bcc3ef87b705760ba435686410d421d0c167860301ba11ac7bd84d51a41343602c805b18de228c3b8848b1a3d31be3ef8c6f190e017442f847708da04043b882fd1bc131be643809b0132016463787710fbe229c68682fb10be200c191846b062234ea686cc6f0ee20bf402e80591a5931be63787b705ea47a2637d1e905f2200c08b8091013206ac3ef82bb0136016402b88a7064617c41888f6518de343435681251fe147a602c8d36a35b47d40e6822d04bd469e2bc8627055a17026d4c37f1b51468e02e805b0a9545e679f823722153cfe2ba8f3ea2ef0dfc4174dcb8ae2372a766c6291d9945162bd9048a06b188481a50198af64062630c11b18c135963148d648e2f150438b83fea25b3dd400542ab85560a7c0525125807201ca88cc231061142362bb8532a10b33ec64c811b1a65419e25e8ea8a03b020c833443fa04232fa00cc57721fa40740f582a9204614e429982650a26144402180831eea10fc00c8bfea0cb144c1be8530a0c315dc829c3852359412e2ed845e9d831794760503b834e059a816c4b909fd40762bb8f7500161444298853303e2077c1be91a317fd406628a81e30a65357e04a9064981f44946af8c0ea02f00940a7917ca01705f43ca4ddd81e23dea362c37d0d89372e2cc85688c2f372c6ec86171bb9400e0c583069fa3103426c4fb784f209f42b44f9f831e36327a6c30d0d6106060248530821f0b0416b40d9830203640874cf186ba0092632cf3119e240646324f3b81920422798cf2b18e604946894f2b8232046c63e4f0d86d20f72351c6a3059907b604981ec9d833b247954eb5a34a12ba746c5f11ec916ae1ed8f6a887f39c4012843f013616aa6facdcf1be2185c6fa415188b605447468ea1a38212ba746c4a909560f7c0a88e708153431c0548f64829b05342554deb82a6114c26c84aa924f17947cf8eaa858b249c8bb42c385860b140124dc3831205026c9c40d087d16ae2d585c29abf12fc5ef40eb81d60b64161802499bb229c44684bb10dd308622584c31d692ffe724802501d211825fec8ef098623b25b6c4bb12a5035e357875081ab035406b85e095db17945764b41812e02840d54a1582fe13620cec19d2119261e04181628f87180477a91a68f6314442ba82370ad21ec44c381530f86407c18449ef83160c8a4ebca39083e28a24e0d053202d1ec62888575046e15a42ca87b1130f08dc28885750ada15a420a904b07b9238618f8f0c8f6312740a987c30612400c785467382960c222cac5751cbd127604182ab04c110ce0d08f72885b3d847a8845907bd10ae2c18e8287eb29242438a2887e72ffc40742d1883a0634281424f882e0f2a0eec3110d6106b60a584da81573cec80e402d801600b431486150afa02ac00581a7086502ae00586290c2a069c22981531cfe36ec0b082c720162382016c1dd05a200b42ef846108be03e40d680ab070e0d746dd8a1481570b44016800b0bbe117c23080f1035a17f40ee82ff058e03e416483a106f239c41ef8dbb1bce093c2d684351ee637ac0ab815d021a0fd46af8cdd1a66051c05583e90ce61b8c215424f81ba261c4e041ad83ba00b42ef846101f20b4422f82b9049e0fcc1c3835d1b7606b21f9c00b0bbe117c2fe846101e20bfc07c82c9058e3dcc1bc815722ea39c41ef8bfd1abe1ec424e8de6849f0774168802d0bbe117c1b7857d0c2a3a3430287390e0227ba0d6c7470c06483c39c85090e023cc4343844b096628ba016c595049e0b440ee800b0c4a39fc30a85ad22f217f426e843313ae066c6108a1505fe480c3ca846108ca33ec1d090c1086a34cc0ac84551ca60e0406484db1bd6014466e83e31ce237841f98075015600b46f381ad06aa40b42164b29935212cc4d64af196a212cc5b64a15942a181439c87010d42364c2848cf31fa607544dd89b91316112c72b4a15942a12cc4d690cd152928564d490cd1521165612782d103ba16524f7cfd5241d16562ca87390e02002c73f843318421194907836f1fa927ae50f84b31435275e00581a11d41273e2848fd293833f440ea89a7938212cc4eb49958bca17ac578424f85a2285490981dd0c0a261c39c87370e862ca44d389eb0d42393c360824f13de265418889ce932f3dbc0b049878a1218143a0873903aa1c047ea836f08be112472b8987131e26344cb84c320c1285616881dd1682280453a8a15130a17ac2ff82910e861b04842832896830b440ee8e7f1d123edc5a04d939e9a12cc8f44b4383aa45124e7cb4306523b0414884c3139d2d0652b89ed896628e23c3c0030f0d155e6bf8dc3064e374a168c1dd00162d0431285570bbe0ae42ec82c708c2117c06e80f101f20dbc30481f905fe364c3cc91fb214e379c6dd82d113da075453b42d187a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a72637cfff0256047c6994c6998d204ac08f8d2698d331bc63541b998d204ac0dc4c6f82423232634cc83024231a20ddc41303752f8e2d38548914f16f40638440914718a427f813b08c206247ef489f88122102446c0131119226e0c48112912b01e403b8cca8a5b14b441448918362090c133488d80420e1a443cd9d05be3732441c57b0a6121f62ba909290f318842814873817e06aa42fc1130222024c0098072840b15cc102485b80a2014c1744221806e088242bc57904bd19963328633089a3cea098c13110a703440884187830e044a425c4cf217e12a2294c84b0b9214a2425d0090c0120f63a18060905301240fc48038906355a3fbc57706fe14e23f4c43507991f7e2ed84ab095e0dac8e041c9839218723edc0fb1ef51f562c288c70cba1c0418687231f851ede21083750f5b16c47df85248f1f160c7c591a107ca16c23a0c5170a911b2e0bb83f91e491b1e1fc81771de11ad6382875285c30b842ff467187b612a2336c5830a99161e0bb83170b0d19768288ee1118d192666782f904fe088a2c3c0b507f23b1a2a6c5090df61c248d68526899b160c7a6834b051613e223ad0770ab111a60248cf087ff15e47ad40a98be202a21c9c5411bc90cc61348ed2863717c47478ea8861f08ec118800a85b700a432e42778ac64102102c5110ad106e608f8d1882e7368416f8dce8213145c79f41078bde3a3c77640cd819a027404c84d90056017402d805904ee0b6c2f2831b1d561cdc7278109097e3bb463a8e231b6a3544677866d04e611d426680c902e6046c08381b90409042616d82770636033404e809909b20c3c001805d00b6016402b8e231b6a354465e8d0509821d2c2668405072603240b9811b0d9639d4084431b85b600ac06684831ef6192216dc277019a0b6c4358c87061f3dec1ff42db805612fc6438f7b0962221a13bc0cd00563dec2c340cd805603342a6417182a605262ef8306819b00ac13b864904ee0ffc643809d013213640668887096200aa066c02b090601646a88c7501e2033408f8ffa819b17bc015848300b636d402c8d5100ba388c23a8469013202446c681ab02ae0c946b48171019a12c40a486710e961ad4139831a84ef027404c8dea828300ac2eb830f04ee0b6c2fe8c870d8e0ffc0a08e9f1ef60cc406e848510de1eb438b8ea685b709dc3a082770bae21ac01584851d3e1df213bc30f04ee0b6c04e809909b2321c01586c70bae024474f877d03563e7a16dc30f04ee1b1c015809b01320b6c191814110de0c4470242db84ee00ac16d830f04ee1b1c3c782fd1be51e3e01584bf0fe20264048805903560cc40c781011a251b1e0158813190e1ff425f881684ef09dc1ff827709721b1a3b7c4b50fed1d76064844f08f509de8ff82768e2f1ff418887d884ef1c5c04c875d061e02440d585e30056000c04e809909b2017402d805704ee12c46f587fe84ef1d2c2608277031e35bc6c28c7f1df610142668ed28ebb00ac2eb809d013213642588f610edd1c5e1878091013206ac2fe802b013a0bfc40b84d90efe063c6be470f880a06bc38b430f80561c3c187858789622232187c75d0e1e161c015830f00ba016c260857f0a96130425888790b0a1634441887d0ee3189c43d475d861e1d0601584830c921c3e04e809909b21b1e2eb8f608cdb016c02c8db505be3542335c0f102751926258885a8b0f00ac2c384b51079161e01584bf0a9b12d442b453f8fd2108c3ea44d589c216c2266c541098111a63a582df0fb601821ffc02b19ba12fc25e885a86631dfc25f876a861f22b418782f70efa21ac3f68101005612142eb809d0132017402d84d911aa0b6c2fd854b0afe2f8c2258f61110d0c3e435802b013a026402e805909b20b6c6f18d3508de37c216dc8d5097e21aa0a0c7d9097e1fc2057c02b096a214a027c4b5109500be17b81408057217c63788a300ba016c02b85e90056013c44a80af0f6e152c2bf87df02021dc41798229051600bc44f82038b6604b67a58600805f016c02b80af0f6e00ac3ef81010ee20bcc11482b1114e00bc1888802815f1f7c02788950056027404c805d00b60aec2a5857f114e136401782df015d00be02d804f112a01742a5857f005631bc451809d0132229c26c8ec508da11bc7fe8dfd005e433a057c02b015e00bc401908f01ae3a02057c05d00b6367423b8da2809f31bc45187df015e1edc15d8003105204b4448804f099a226c0d9c5110ae60dfc298412d98de228c2f487df015e1edc30087430d821cfc31f82bb00561d7402d80571dca07340ea8227044a1e3c017828b0552200c198889f0c7a0c3c16f85b31912161c38740af80561f7c080877118de228c02e805b00ae0bcc11381cd03de36946f2889108de14fc3a0404f889645dc439402f80560bdc3b881010fbd00ae63788a300ba01640158d4309161dc42438d0d0bd234b417987df0f6e0aec01780dd1ef6013c2258872805f1dc402c805d1a5a0bcc3db87df05760bdc4018c6f00ae31c44518ceb059e04d434f86a91a1e1aac3a180ad05ce019c18783270c8a349436382191a2e06bc8658202805731bc45185e91a3a00ac17b82f310061f7c3db82bb005e11ac234804f01ba0b3c34f8e4f2066229a027cc6f000620a4451805d00b611847bb85d70bb62244335854d112900be02c8d528057) (ReplayFast.packedGroup 6 0x161482886b50a893d0e0fd8e809df308f40e54ec5896a26a274ed0d1118d39e6142820c9ce70bd47394e43a0be1bfa6d0cf090271361675182e49a1715cc6854cf98dfa0dda674c1d50e021a846c285268dbf14142e48fad0ad10a8e22986de80c3120c030429b8546189c1a54195832a0a6a657c18b02c6106c0a984da925324a4259892482d705ac0c94c97824e00ca63dc61f1cf10d9e1b3839698bf160c8fa403f82c600fc0b04ab7808a01040b2410f85da043a4d6c56d107b105436c47ad981e310a345cb7f09622dca0a6c4d10299098e2ba823704c503de07b868a8ddf15c46438c891cc615922e3d0c71d3a423a156c6270af20ab42e3459d8b3a3be236dc045007604fa36bcf430b651b262108ba48d1707cc775465988263e422f1cd3119f2046c64b458f897a2fa223dc4bb1805109e5ec84bf1811100660691f918510f5684283d519d204a463643d58246047462f43918c523d9a1b6c5a5076232ba1abc9af096226b2149c5790881091e28387ac837b016c0de41ef98de31ea0dac247020b1a2c16641038af614da02ac5e30bb2175c29d883d06da3f0c55b810300aa04142458e9f12a9041641e8eab0e721c0429d85d70bb2178c1b68ab7020601541208fc3020a07bc60341458afe0812082d0cd0cda448a02ac2410016154c22584c3020a3aac3a584c10e721cfc39b830d06320c5c377863f0dce12cc1838479028a015420284a100f60d5420083d50dae1b6c36486590722109c14985b6820b122c74f90f68207175c2ec8fc31d8a45741b682bb156e175c2ec8fc3107a178c7e08eab0e721cdc35086ef0d561b9c42d81050896130c5468e5708f61d2c23c8103061a0d5c16682cf060e06d401880e3028a196c250807b0c59041641e85d70bb23f0c55b8fc11d561d0c36087370d56393c39c87130d42390c1b682bb0bc614ec43a8c0b1b4230341ff8b23211e431c7b28e8105d6450c059858f020a404a6d0c5d70bb23f0c01585e30baa203c2c1830d060a08b411991f5180e368480b8fdd86fa117a7e0c48b1d3e44fa762cea50bae17647e191229d4b175c7524ab78bae17647e18907a2d62f520f7c7390d42002c7ed81cd03de431c5274711852a1c4214cc0b305310db641e8ef50e721c047fa8ad306da264468989fd0cdb17642eb8fdc86db3fd4569883d1dea1ce43898ab7005617542ec85d70cda3a7c483848b1d8a0dbc23180f901d2390c56b8fc1045a08cc7948025079e0db27e0c30b060a054c186906915893b1655b85d71d3e241c2458ff515a620f42f185d91f162b5c721c109046e15fc182830d1d892aa62ba8d2104be15fc7e0466d9fea2b4c2f185d70cda117c1b78f8b15ae08dc644466d8bc63fd45698a97155219b456c4aa98aea2b5c8828aa88cdb175c7fe8e431fea2b4c41e8ef50e7e19b47fd8ad69ffb03e4230466d9f0e0a2c3364ffb952e20f477a873f0c7e3fec2bf85b108422aa27fdc02b1a423c9c11a90a69feb194476185e30bae390c23080dd01f627f42a781cd1fb6002a761c5d71d853eee3138ea78c2a15c4005436d872a0db241ecea714ce20f42ec80fb23313a9e41e8ea70ae615ec0054ea78bae2b6c15d85e317da3eec41e86030e721a8475382cc9f873d847e18dba907b30cc5f685d71fea1ce4380883c9feb3eec030483d8bae176456d883d14ce3f7607d82d9039a118c1b7852a907b118415d8bed1f76037416786a910793f0e66e91a49f77122c74f896c9f3f062c26c4f998aea08dc2b64337866e0c8a07ec1f301fa0b62328c57b03d6408a0bbc3f902ee19427c9c2891f253d362d185a9082a15b2775c2c105b13ba60b58ee8837b06f418e4d0b8a2214da65bc57504c90d7e063835e9953104c25283dc86bf09f47754063815a04ac0314327802e01ca18ec35f06390656193816d032916962d28ca90756384a2d2c3a3074e32da115c5a5045531ee6bd8c7b0246342a7a5ce4b15c1339e09181290256339a774c0ad1dd13cee1cf873d06cb0d9422f4f3592ae12cc49f47418bf216643a04f338616060c1824f31839a40f2792cef306553bee28b90aa9de303048924eed8c3e1b72772c57110993b8e5bf84b516ad3b762f791cc9da7249425a892a9da3077c7ed4ec78ae23dd2753c1cd20453a3e2ef8460912302d44484c83990640ca73cc2a90b81151e2ec85dd0a8d33de08d8cf69ceb15dc7ad4e058bb23f726f5c3111921373676e86389b9715e442647079faa3e2c38385cb20b536d68838fd49b4700940aa917c9b4315ec1c290548dd317bc080831106521ba435e4d9d851215a26c6c5eb1dc6431a6c2c5cf059935be204844088a3069c27f400f88a2003a6b4ced10a49355e1fb84289a6b23ec0ea896e9a4f067c8d94d25a402203a690c5750a2e15a268fcda51a6e0b7c6e94d1d8a1a160479a4d1985f23cca2a6c28b0a99345e350836f1d61344e0ea85289a1f08cc1854749802a1d22686c1cd1cb134160f58cef8af614ca676c223044a01c417f4ceb8836104c7934cdd830a400a375c023003600548bd46778bde1bac30e40c9819205ac33b4cc58b06156a646c41b18e1322628b8dca990f16647934005880a0012205c40b07391ba635786e905ce11f62e8847c99073fd47e24c7f89f6031427f4c758b4e39e42d4412d825a16da638c2890b4d06560ca869d8cf6)) (q (ReplayFast.packedGroup 6 0x314e2488d8e95d3017402b8ae89167000c02e8057106a3ee44594823a1961ce438085070006314c292836f194e208a629cc530006206c653c05d00ae0f22411c82f22d11dbe02e805913821dbc235846d1a911e7e2f3882285e705cc001879f05e60bf441c48238b02080a179c17300061e7c3e882f30f4a0aec2f5869901ba206c2598f7b1045291e6fe8d3c809b017402d804c90273e34455480d80ba015c7dc47f18af60dfc82447d986de20ba33ec67d11651e7e3cf843301991e7e04e809100ba016402b80f10276068422183ca87ab0dbc89b42ef8af6424a0b9c17305de1dac3bf83d50ebd05ce406817311aa1fb443583d58cd6026c04c83110646204a0b9c05900ae07bc04d809900b601641ea83230f3e05cc699479f813602641ea83230cd6122c02c805710de37ac18881231a510f5604c805900ae0f540ab80dd148e1e7c3f885e50f2a0ae475f848b0fb1291e02c805701f60f52461c0fb08c6177c16b48878916207a177c0f105dd204e02c88131a5211bc6e7483180ba016c2bf85850b0620b477d88309027017402d80591025205e283838d0a4a230c1bb4813910e34e2408c09d0136017402d85f91e45203673d80cc9013017402d8f8e8fff016c02c8d1e8ffb16042d8466b8cd6205a3b7c05d00b220223b0c569001519ae3b787fd0cd61ffc3b048099c4e11dc6aa47ff80ba01646a984771c491fd66fe8d3a8ec319ac40887f51026179430187371c9e41cc3b086188feb16b404e809b099620342d485851c7d1d862bf91a3101919ae3fe88110fea016402b8ca70ffe204c2458761034219aa3ffc621099613ec406841d148e20247d6900706de130c41787fe994f20443fa809d013212e426d8ca710261884265880d20e61d3c380882f148e0dbc6d68808994f122c6ee8760902320443b787f5086a329a3b7c76f0055329e02b8ca6930f068c4c3510d8bbe41dc883c23d0615011e02391d2a20b08dc7b883090bba062c38e8f3e9d1f17a42f587d885df015c02c813e81eb03d474782ee9b433dbc6d050f78d663daa3dfc37f0f7e182286cc57f0b8d433e08080a8a17f46ec30485d50a690f961f285b0a15f15dc30f8776a01346448048a4e9b2336442788e34a157385c71283a31c65333603a807b1999128e25184131e1942162598bc2958717a45614cdb80f201d403d8cda9c0715e43974dfd9bfa11dc2368dfa9bfb37f42378e02a0ef116c22c802482ff140c0bf84faa0d310d41e1505f8e021c4c7ea83eb070534762f38d1ca0b73e6420a8f3e9e630a2c798494f8926121c4a74cf799ee324282ac2370e4d41060538004a037024c0508444a013299c2618a40a00744346195001897a12ec5b343e587ca1562728ce4b1ca2423a6c5d0011b1613948c2500189ce46121c9cdf9072636927ffd1750f2912b61ec84ad095e3c2c2ed856e9fbf133c2564f89818e1112795c2c516fa121449a4cad8c26481262acc5118a90dee2bd8cad20320dea789c237040926662ef845508ae26647a3471f8e3e4142788c2c512a22d942478bea9def11ac2368d389c1b141c7e94d859b0a0caa6e2c4b91b89382e20a83dc9b8b06346414c5b8242316a6cbc32b1dee3bd2656c5311eaa07d429c4ca780ba0f2c3fa4ca583b607a40124c87831a40b2630c0031fd9083613f820d050e081223cc44b098611e2561c5eb0bca2b0a546caed0bee2bca364cc0f185503ce21286c881cf039c079802494f317bc86c48a382fe3c4a296c1a91145004e00f8012805b148401644518c5211420e0c1c10a5909de20a827694ef15cc78848958ae2321a2d7c07511290fee1fd85ae94eb17e42a4415180be3182009c01302a129be2f78a8c94c304747954a4786fe403a107c577041d28de5ac8b73097e2da2115c22b04511696021835d070d0db61b685a5075a0ea41d28ca686db0db451b83b3075e32b251bce0b076a32921b6c36d1c19280631084fa8a3303e40748518877b0d6c1de43478202352a156d1a7068e0ab247bc2fd1cd11f061e6873d07950036006919314c100363e08a771d0a003453a87c114ee29e42fc8a6f0b0a168c51b8a471402356473d810105fa23da51bca37031233867ef8ee708c1232e31488cb072129a61bc845e8f831f0453c4a558836169a3e0ca37097240dc186920f146e133c3e08fa502a60c1c8a5901a946f28dc25987b314a9289e2c286b0930b16142f686e48b770bf473d443b905e227c7a8424589163e22006c00d222e28dc0068f5122e506562bc8e5e801b3dd425c86250aee15e45348a37130a0034523819514ee3dcc51383750a0639bc2dd843b14de3d8c1c68e0f1b8a3c843a48ce1105209146cb4195948e29e431284dd0b5a140c7b985bb144e121c3a58dc91b1e02cc0ca400da41e133c41784531ef6055c257835d00190db61b68e1c9ff715ec15290ae9feb31fc22084fa9f2707546504c519f26312c2c68c509f27160c2c28c4898ab313c62b858118a905b60b7816d0e953d7e0a980b8868f103c1a38f5f018a3e4a35ac50720e61ad41bb4bbb8b062eec7ea4fc18ada159c14185a88dcb1b942d84fad8b0a091a7b3c0c3035539ce739897b13120aec06e88ad13360b3c34f86a10d561aec7d682fd11b63d9c15d82cf0d3e1aac74a89aa9f5b26dc1888e8106523e460fd828b04453d9e18889b69ecb) (ReplayFast.packedGroup 6 0xa6e001829a8b3b000c2ce47d180063b5218ec003063911a6001846886bf000c1af47c78006368a3dec0031ea91e960018f028f33000c8894787800645ea155c00305551dfe0019016833b000c0ce477d800633c23bdc00311c11dde0018bfe8587000c161477580063cb2075c00301d51dce00191748edf000c8be476b800639723b4c003214d1d960018c628ebf000c7e6473b80063bfa38bc0031efd1a6e0018d648cfb000c7a4467180063cba2f1c0031e1516e60018f0483ef000c0fb40a5800602922a6c0031ca9009600180248a7f000c72443fd87fa2bd2237c7130e150ff62598af88683017479f4333834221e216ec63f0a9a16ca139c57918f5096e2598b6a84b312cc5b741e59c32384424f8d608373326c22984af07b23b1c7cf4171846e442c7cc41458006054c7d283db22f903d622981531f4a03d42b08308823705c46dd40f58006054c6dd861507b613dc01f917c819b177c6dd409d8e46472a04dc00320ee19c401240999ea218542b08868812312d45a7405d80061a6a02dcd4523c2472a02ccf2b1e21015e1168144805f15d430a401d800621a47b0823320ed006e7d185fe8007007400182f9003a39ac00140058a1a418a001c005194e000a002c003003a026c152802f00ba016402b836f06fe0014176833f066608641e580cd083a114400d877d0f321fb443581b90202342200dc09d0132017402d8e8f003638148a384da8037026c00e82b1003619f4460401b81360046145812c800b000c1bf809b003a0a9402d80570022006c00281e4805718a474840058136007415280110122021c158809d00b2015c07d816720760ce40158f9b000a178c3ff853e800b00bc3ff875e8007007400181a70c52026c04e88a70a05000e84d801d013600bc008802b000a0bb419f83410006462c3d287d1092217ac15d8ebf01ba09640b340058056426c04d801d056200bc14580050ef61d946b6848d0b6e1c9439d8eab0efd0016001809b013a00741588f89005620d4002833901ea3faa002c02b2136124402d805900ae1f442f580051a52366c6488cf705ba046c07d8ebf0f49001684d805900b61f442f5809b003a0ac441a809d1f120a2c02e805704b634b468d8c6d1a6209cc05880050405096e015805b0fa2026c00e82b1106a02747c482df1b3e03d6211881a805f007407a802f0136007402d80570022006c15282f703cb07e4113402f8136007402d805900ae0bdc0178339101a000c68f87d08137026c00e805b00ae0bdc114409b83ca1fb4066805d00ae0ff402d8225039a0f241bf88b7003611bc414801d013a026c5748e5f0aea16e42d391a283cb0ff423780cd15d20074314805d00ae0f241b7805b044a073400d837f10521c5c12d801d00ba016c0d384511f9e32bc2a581e51026435c3b7867c87fb11bc02d8057044a0734001909b0f4a1f441fe90ac8e2f007472f80cc8cd7037422484608b7323148f287c688df007402d805705da08a21fec3fd0926121c3b543fd910e1d92198c6291db10bd625c845085e703ec026417381f63baa0a8c4bf1be105063128fae815f40c4742404f892a0f72026cf470bbe118a00ec01d009a0bcc0b988110136017402d854b013a31d475282fe809b02bc00e88c100ba015c001882d07920f2c20e804d1192026c04e85a905e61dd4335809900b6016419187e50622381c6d38d3b1bf6327c2c5811f02a241046c0815d19bd0136464836f0cd60bcc3ba8173000620b404d809900ba01641bf88ab009a231417a87bd06461f9443382bb0622040477b831a809b016c02b85e51f1a07347f7812c803b02bc179800300ba015c0a0801d107623243bf83c907962ba48d1804d0b72227c198401d815e0bcc001801d15d2426c8c5882d110e016c02e854b0afe000c3358e510fa100761798099012200ac0d5801d2136462c6308c52803b00ac05782f3013a017402d8057003a0f2c027804d0a960f7c2dc8769066302641798091035600ac05780030cd6063c1988491090a21aa198c05d00ae321463e8d831b1235cc1fe83308283000c73787e7105902be001846f015e1f9c41d40af81360264057846f06460bcc0b980030cd601640a08ae923161f4440f8311020234fa237c773013614ec04e85a900b60164404877708de348c2a08d5888df026c04c832300ae048c2378ca30e2e21ba3bbc05d00b2015c65981231a8d1dce04d8099064614ec04e85a905e619ac3bd877f0ebe16141888e08815f1ddc3b988b700ae01740018839079610741e4836f0f0e02ba3f3cae901991e1e7d688d4815f234457480ae87cf0f9c66c477780ba015c7dc877682833ab417a81408eef1dcc1798173000619ac04d80992136462c17a883b0f4a1f4419183110f0e20d430f85770eee207c0e690ce8f0f20ec29d809d013616b441885a91c111dce17981730006179c4118773116618043a186c11a72462c41587e7043207ac43087868fcf016c02b8fdb044a1f9c84c48618cd6016402b829118d235123b7c53b013a026c45d85a90b0a1dbc4304d398bce208c3b988b30c021cfc31f805d00ae0f2c20e880d07da22ea3f3c28b0f3d1dce41180030ee6329c3f3882a8ee7208c1798d3923160dfc3b94d3985e619ac04c80911a722ba401581ab0922063c6c74d39a01a3dd41798003013202440158fed0356))) (q (q (ReplayFast.packedGroup 6 0x34e62498d389a7b3ccc8764d3ba2823f544664d39890e245223ec10108fa3a522d0c5a11d9934b606b880e9a5337746514ba79bba23365d3911a865b0cb44664a798b0629e24cbc1a1132d1d6e080875a9a47160c7284997932e410a68dc1530f2934261c483c299f70444429845708c1292655c848b121117ee524848b11f117862fd85e08307060c38e4cf7808a1192679c77706f21e6241bd09f106d33b60a7802494d333b413f825e918715dc6d4837f20a6176c8cd87bc884f109c25e906a85af177c5348772858703ec46182d707020de4161411581e23a7c22b811499e3271425a89e299bf069c7b94b6b897210ea0fbd0fd20c207da5a6cb4d096643fc5b54cafa0c215dc656d06521fa1dda653c4b3096a30220fbd0650eed05ce07d86c502e6118422b81f6994b0bdc078819f02ce36840b04ca3955612cc5634c9fa3de30ba64ccad3096a2aaa648c311101d32160d0921719592ba62818ae902c531f608c82ea98f7069c0054c6d942212d45054c6986fa1dda631c097056d3186020804502cd314e2878fe706b645ba5ffc4b313a52e2e25a8a6297072e74259882f17b12e061bf845f16de115422b8b7696f307c40ef8798901320242544b7783e2077c0124b75a04643f40f8802481cf14fc0734b6fa09614d25a1c0950146110a587cf190a01288e2cd86d88a7314e429989c1870a1ef24d9cc9919f604946bd492d897630e2464cb0f09662c92462c62501e2068423285032056485a45bc2a9207921be25a8b9c835306a47b94837a006301a419d13116f120b60218166905728f421cc4b514cd10c6218843901491dae7fe876a81cf039c230419d833a03b409c46f38de60caa40fc049235d20462498b668fff0aa470147d38fa62fb424889528fa7120c89e47cf87023d5a28cc5db0a321182388cc190cdb12cc5e343d7899e12a476683d707b242da2d0c15303d90ff603880f11a4d0d4625a8bc285eb03a4012429981d20f4a09fc4b5161d043e25f8483098100d61fe8932802300d408787ff027e00444d9914d1451004609f87ff006a043c14c82f5229a00440cb42f580223b14416413f91921ce4380886f021d00460d386290bca0bd4281830d083a004446540358ffe232439c8737021e179414c8035153e20ac380866c806b1ffc464873f0c7e1ce43898701021e0a6434d813f03ce17942c190a91f1633cc2d891a1006a0d420f3d13316f104fe14c87ff021e2324192873f0c7e04fc2d081e68cdb397c336857514522e2c15d85091f161b2e7d5863a8cdb19b4408469b854a232c135c30d05e9079e46487390d42179415281e7207a07340f481db103e3e3484a853f21f104fe54f87cf0fa62ddc2d986b1138216c413580b50d95043e14c87ff021e3aac34d87e505ee21aa087ca990e721a840878a2305760b3c06e813e85db15f472f41e785820bb40f3469b96ea01845ae45a18aea08dc084849d0b41096e17b869a827f04fc0d38ff304b516862cf85a10ef619cc05244c7861a232a087c0fb021d0ff62458b628533204c49687ff116e2ffc1fe8ef50e6e393c2f58311211e40cc2038711106e20cc5b78a29098e2d0c31e8d9704da0a62388cef50e6e393c819908f080e15fc18887430d821aac2f584f3101e23146c68b831d1a18f48d481d1104a05d438848c5970223144bd4bff82a617ac77a87390e262ffc5818a09229a266c629830d02360c241e7822d046e3ca45804c539dea1cdc72786b120a2203c2bf8aff02122c025ffc7371c9e1ce438986a102a640cc25c8f6110d23d442ef822d079e451c3ca8f2902fa206c01f80dd00063a6c0064b839dea1cdc727831120ce1aac39c86a10bd614a431e8e9b1d1a365c0eb8295019304640644b81944a042400640f7858203dc7b8814f068124b63ff88b715fa0c444098a2305762e045b587b308a612e43a5831b1906048474f892c970312cc5a64b7d8afe23560e685c68fff22dc2f58b8311921ce435087ff145a3a6c06e8b570966235245bca99153e2a8c45b87b309721f6c4fa89c1229a2ddc4c447ff858203ec7a381cd1f1a0dbc3ff846296ef15fc2c285831536042454e4ae9807e19fa45bc8b715292b9e51b84bd09862d6a321c6430d3d2666080810691c30404261831a91ab3dec5b948d1854a232e3148eee8fcb069c3f2845085eb0bd481b48c98c023bd42f58aa2918b0a448a148c18b3e168405246f58986320a208c59f0dea104479348bb911a0f4a45bc4b3152122ce8158ea683e714fc230404d88c6013422b845503e6078401242a7853a0a9c05248ab82f6044a155c14b0555229e02e856e90230b0407d88111dd5221e5ac84b3168d21be16080fb1e8e0734573852a90d72e04496848b16b9219e5aa886189662dc241dc36f1d62395a41cc48b168d096e12d8b4c906b2a5c25a8a9090632bd425a8afa905b288468989ae90572d4c25a8b7a812302445bb482396aa12d45be41979442050e25a8a1a827f47b45ba4115828604fc0cb8114903f28ac86b8a2486a312641a8481b83064602409c0fb0ffe1182408c0fb03e607848f383d28f4b0abc3d24003800644321e9c00307a52036001904e9013000c83b47ff800626623f6c0031949039e00180e686f7000c1bd44ad800612b23f3c0031ffd146600185188fcb000c46542ad80060ab232cc0030cb1) (ReplayFast.packedGroup 6 0x1664848058884b2404443441f883e10944a14909858a24224d3c0111269229e220840f0fa2229a4cbcf4d0ad126364a88e651e9a1474738495180ba15a208fcd8f197e047c6a9494b95ce28dc8008b7e92033ae44804929a04240ba48cc40d09fd2456108916e9217160c37249099212123c2408950921325ac2448bea88f7377c64e440188f61002481c4bf1bc524065c38b928e1b1c34280440197d23104261840088f747e423d8400910f39845c7479f9e4219fc0f684fc8d97329c5d484b1176919ae46f84b311b915563128435216a41a40bf8e528a17124c243894a84e319f401f413f81e204fa077c5e922d6436a055c45304420d74257403381de02ac0198aad09663774565411d839a0932077c0ef006604ec08e40ef80663a6407780ab1a5200ca077c11d015600cc48180ef0e721c041ea8fd4823b02ac01980f11ef631a2077c6010bd226343a340ab81de142c08e803301de09c4055411d84e20474019800d01de0aec2f5869901ba06847f98555182612cc5e045559a26269a138c0ef04e2142e09d803284e300cc48180ef823a00cc078850a8157068407781671dd601040438095241202aa0f0cf3923423ca413891bc823b078408e8033027604742aa800b0bfa15ec31586148aab00cc08e915f0031047608e80330f3e155433585eb0c021cfc31f80f1132e240c232801106de121c7c58bf11396472c2c18bf28cd717ac3654555920224243cf8033110e17ac08e86010e7e18fc39c86a10d22242c69185550cd629b22aac1a101e2059c4f3807d23960a442aa824a921700cc6ee85eb0c021cdc7278bf1182a482c6234909910e00cc481c0f1132e04fa480c0330bd60f546da488780662e9c07888868cd73a6c3358e568f3f17ac3cf48878bd6351c6da903f23051e7e01988c50d97180439c87011bba34ec89b46358b063ed20f0ce99006503ae0f080ea85e714243658524823b0474019813b00663a64019811d01e2265c09f863505e6121c462801085e717ac07885ff0e721c047bd846506de3f54464413f8342059c0428fd71d3d04ee0d08e9f01e2059c0b084651ede0e1409d853f20323c2208ec5eb006604fc722811d20f904fe019813f01e2447436281530443114c7508c9a827f17ac2ff87390e0200cc110813f15f62cc44e78b0c827f04fc2f58b0b1f1631b40e6836f05e508867ae811da26e0dbc6ee87011faa457c88840339a9200cc08e890b09162af208ec033023a17ac30087390d42204c00689411d3603747bd8d54823b352401985eb0bfa33ec30087390d42204c17f800d1d36047469b4033806635243cf82211206121c47f837f105e241425989008f3f088401989030bd224244808f8b09660dbc6b642219a9200cc245849304422a4c1bf8aa5105e12cc55a42219a92204c019848b149227e455284b3156a3dec41780dd06de1c1a019c033044217ac6a481730c021ce4350879f122a3a6c06e8f7b110d2456476848711d1221e4948487127212cc4a3479f82e63ddc1bf80dd105e3a6c47740338442204c2f586010e721a8401988f3127e3a6c25980dd1ef6255a019c5eb00662462110cd490442122c249879f122a17ac30087430d821ce435088871356204c50e80191d362d8c0938d44910f3524245879f0bd6180439c86a11eee0dfc06e882f1d36204c44349158f3e3524249848b0bd62bdc7bb80dd0c021ce43508e9b1227204c506479f90261e7a443c913145d18d6506899f1f7a2c5a019c5eb0c021ce43508e9b1b1a1cdc35582bb10b600ca1a9c939090e2492110c8130442221c48a40338062180439c87130a123ce47c581d10d0e032c1a98635006524562f586010e6e1aac72787390d421c0448a891911e60a6447c8c9111f924667c5836f105e23be47784b311d5245615d90c71d36073406e846108ca3dec1b78fd51e6a0e1429f85df1ac208cc0fd90970609221e6a485eb0c021ce4350879f122a36043f884930916221a48ac4910926122c5ad8f772202461a3cfcd49091617ac3cf8a43145e3e2c1b7882f122712cc51f479f8bd6180439c86a105763a6c6c180dd17363dec68e42218442239c15d85eb1a921e7c396891f0c021cfc31f89151226248c2c18fb50fe2244248acd8312351e7e48c8483122908866a48493091617f417f85eb1b1207ac32882210c02451439f837f0e0a1e7c57f4d898bd6362415d8a0c9b132c5c6c1c6010e7214247c58fab0d0d360622987b31f4a133c7a7437b81f203a43de429980321fdc1bd837f203207d414c4c69a2ca455a363c5831f0e417427586c70b6129a61c28c6884430bfc154857914d208826b9c42517650e9e77883a7193908861548579044126ce4d9885f048926ce122811310a605ec4d94d6d905e2412636cd4718d9359647884b511d5358629f82331fc9263655c8d13131934762598bd68f3f004458181eb0f3d34660e6822184be099413f82208f3f143468e85810f3e08b42a2828b04ba07ec110436586ca0e6a008c5fd00212a362f48a8c88f317bc23c4ccd8c463462451c0c51145004e0108012935b01dc6664665819e199216dc9ad0ad104f617e813c825304a416d40058be60012285cf7b22810dc61b8850b0a493556259895a9a93204c2fe82ff1be5351e30287390d421c04284883b1fa934ee1b78d3a9a7f376c6f283a31bd9)) (q (ReplayFast.packedGroup 6 0x32133c671028a3bd439c87371c9e1a8438085e504ce28e4557868510722f2a133c4b502373bd439c87010e6e17940a2867103da046c18b83190b120bcc13390e08b133bd439b8e4f0e721c04342883307fa253218cd18707fa050a18bce4f15b2298c15d868505e630ea08dc1ed0ce23bd439b8e4f0e7e18fc39c8701028a090419286df1076046c42388450d8e1a145db411b8ce207b40a286df10763bd439b8e4f0e721c04133868515ae0aec08d903709721ecc60584c317cd046e29082671dea1ce438087371c9e1a1444c8d5515ae1b9c35585e504820c941868319062e162400883fd12ce2f9c537810118160ba40a987b30236451c0fd83090fbe12e485982770bb215448438c348b133bd439f863f0da617941ba84211f6a04b41dd85890cc520ee77a87371c9e1ce435087010bca1a1441d8c3a8d0b15d415582370d0a1e3a41dcad91073142441d8f8a8f1f0a94155823720aa3cf40b881e903b60c24164846902b60f4a36fc1ed0ce23bd439b8e4f0e7e18fc39c87010bca05141528241064a298c3da87b90d8e00342ba8aa9046e41540e681e903b63e34293836f0dbe0f4c186912884cf3bd439f863f0e721c4c2f2878e81173bd439b8e4f0e7e18fc39c87130bca476c5858f3918be0744363808b04cd1a160e6830d0dbe149a0a2c1ed1072051418681ed206e12e43d98685097a463c68991fc907320e48ca8d1319e120e66c58a66828b07b400581450d0a002c0a288391a2647c241cc00b028a460a40fcda70efd1a168c18d1317fe36220a2c153028a03e40238f7c83db07b4176c2a508a200ac465831f05da0c8476b42ed82a6261c34241ed8ce214840d6c2ed034e18a440f861509fe2a9401581ed085e06b44e5481f8ce220e431488cb0642185440f8097154a136c2284aa59ef6054c5d48fa501f21dcc55248a7898628ba40fc8cb063e0c84338877b1396053c181802b081e1f44453856f002a03e42ed85171cf2207c231468588a631ca055c0ab08bd19c634282b111960c8418f84510ce200aa6edc50520b536ae6ff85411b55370e11b8d3c9b4f08f43c34da38afe04226d0c74910512c3e1638b0e9b3f3cf475b903c9b370c34145863c9b1f0a9c81e40c983ae02cc0644d8b9a26278a6c4cd13137908e611c81ca9b0741cc23583769b03141c8a840f581ea1eca587c51f1df11efe76187be88fb17dc23e46658c522c3a028c0510cc906e618181b885b715d416d44ad812e12b26b9c4b91b150aae2ba903d04c6407404282ab0ef6416c2ee805d029e3dc2639c3d718e535b67cc905b07b934761818162929b347424184911299136666e84d89aab227425a884e855708dc0b8830922f210541554cfd861a15fc8bc4aa9a07a0a2c11b8ef50e7e18fc2f28a6304062aa42c28a5e8fcb16147da46858c4e22ca2aaccfd0d0914b64178554826f03c43f2852d1e1204dc81d4d4583423512404c77d10113526049819b02963c840b14d458f3e059a416c0ed105930f626783d91ea1246648c850297572eac5db4833a13a20ca408c8110916121c49b48119022254a511c5110ae615b45118204869b067c1a6437b8bb60dec2314b7f8a9a00aa41cc02b107211421a9c353090612345b3435386a62dfa4e5c1a71f9120e606389ca86a7121c5f6420d86a6124c41c4003841a000c0198fe906fa0e143bb82331ff529a63ef80ab02050836001820d0015242611e8776800717f410680030a22423431580a38ae61852001c0031a8a342c2888573204624240518997047a29a2001c20d1a16054c5d480470ee6000c7e1420d987a15ec1068d6c987b3f6c0198451005610346a48c3d09b535266aa8d49006535b672f8032841b0504685838506fa1dcc3bb85110ae63be4811820c9aab15cc6858d4d9cbe054c5d48047000605343f34d498016069c0a98163007e19fc0154d47899a28b23fbc7f7003135162b98f5a9a8310848ce8a209a7f28b42108a3c841b15cc288827f041a081c4cb494f96fe10845de4035929e00d269dc23705b5050e69d848d028534ee5208487144134de04991dc86e708d416d40eb956e02e2026c0fb009a0e041bc80eb004907861b981e09a53093c27d4d238bb6159a68ecbe70916259a1d3cde51bb60e9c69f417b82f60892127c24f0f8132fe2108d7296df0dfc5b74cbb87023df2480c5690ad614741ee441f883e2402435c5fd0a1621aa65ac585239532ae1459134994f12d45844c91a41a2c8a448c8910b6531ce0a680a498db106c26d4c63818e3c6c8e182b6981f11842eb91be856700f4039417b807a195415980728227226c089817b09fd2fae6e18006976b37cc6bf81211a6d2ea60a9845907b612ba5d3c0a321412e1e61b84b517912bfe04a80970b511eb613e82b6884f109c3d643a5a1560e9470a83a91c1d0e961d783a51c4120de41b8c19096230ca573c44109f92af60518c62954b15841854a499d6a12aa1a1c34302c5109e2138c1f09762fea3d6c42718711b2660787ad0d9212ec6024a37896230724fcc48b09222e624f3c4bb174516f628184ff018e16f44e5c40d088124a624f8cb4887f24a421f4887910e31da484c6d91f810ece48489cb07660ebc65d49cb99560ed470a49439a96350463949099c2e38cc1d88cbe920324cc49284231255221e6a08d4c883f107c4b484211279) (ReplayFast.packedGroup 6 0x26ac2bd825e819f0be4156400f853a2d841288b5f16ce1634283800f135607548238b651526171c4568af6801f0a740078af716c22a4c0228b650c460be4666830d057609041288b5f16ce163476e85071042207430d905721de1d3c3a886870d5e0d6417382e5019e07f40ff822f0d1a18cc0eb87d5055a2d8a007c29d16c209445af8b670b1a3b742838821103a2a4c18882bb0b8e423c87781d103ae1d3c35086871d36126c0658359001d0a761288b671dba2d7c28382d916ca45344d5829d1a1a22da16ccb6705b22bdc14e85710c3e2a4c1888431135607542e38cab0ccd10c645b8b7d04e50a765b382d915ee09445af8b630b0a02744d5829d08610276674809c886309445af8b670b0a40f40e6840885b32d9c1288b5f05b22d9431182f90ee22d8c3ea81cd03aa26ac14e903c85b30b2c045425185b209421e3c81314390946128843104a22d740dc859905b201145b242d98bf22d1c25a8e8516b5094632889ab04a22d8c16c8b65199e2bdc54983c70a1e14cc16c8b650bf247421e3c291102628740e690e916cd0b665498813000628740e68d8c84a3143c68285770372166489641b9878e10fc5b1889519121acc16c820f1f8e396c0dc825085b310fc5b182d916ca01045ae443f85b22d944098a1d087e26ac2358d1316b911ae4098a1d05b22d9454982bb08d61ce435082cd08ef0734001446b85b22d9477a8b66887f19442d682d9086300445b242d9878e0b645ae8b670a2e204c50e8ccf20de2bdc3598f27112a2a4c2ba8b6321d626aa1e3c813143a0f1c5b284311b1a2a4a218c3c7039a2d94001804516b90f1e5b08813143a14ec6678af716ce0f1c5ae85091cde2d8c2c1843103ae2a4c15d85f10622473c18e90570e9e18e435087130d0e1a0474d91a106b2032c81c443196ce333c57b8813143a10262e38a92878f2d9c6678af70bf22d844098a1d0a1e19442a489ab152607ec15d83111d020c743568b630d42431c0e681d5236e2d7218ec5f11a5a0b9216cd0f720f106f623584771aa506ae47b829b031a115422b84530bbe176c2eb8e85168239b430484651cde184c4b38165029606ac7b38095037a41541e3857f07ba15b411e8909063a0e0416c8367147a252c6cc868b081210c4641911c886327d40ea898888132a6445f8afc878f175c304861308a6176c8378e631e4d06f62d3800b14ea06f4132429b88aa175c2ed87bf22de115c2ef860908ca184c0de902284a315dc1e3908905360f8c1ee8a771fb6105451185c304a200ea0fac1f503c6009214dc7f703be0a6c253876a853715dc204829b0a6510262bb90890bb614448e084aa853715dc844829b082612ac22d8b7685370f7c14d8a76878f15dc2188fdb03be15dc2188a7708121b6422983c70ed6326a218d0b7113e454a1e3c40914ee1b641ae84a514ee3f6c14dc0490edd09a62888da882bf09a43264041808201161338032808322546448041047a1da2020c0f91ffa3dec2eb86ee807720a40fc803b009210fc3f4882903f201140208f790076012421f800b061e057c231913702ce175c2ef8ab716821bbc8f1817908620f1a0afc5710c4e16740af830302960a6c218859b0b7d1676313819903461672461c12102463202414c8c3087f0064414439987660e6421f4829837e204c4144bb78c3e22ca0fcc1bf102607e22c4c58920e52eae66e84da973f3dc42ee8f988a570dd47da8fbf0a550b762c082dc853b08dc2ba829d054a265c2ee8d3c961707547874ad781e206840b34ab3829a346a556ce9f0bae183a530cc6519ce2ab4530812718cd2ab66738c5b18b9291e77b8a469553139c4a44a3d80ca182490a8621131a059a4e0d00b060d26365a09082864f0e741cd8097064d259e0b3816502f221ca2d4c40f0b51250669a88e29133344c415482983f220a467b48458972187241dc5ed1ec9039e073853f1fb920e62b98e5e8fbf073468543ed87da1384839459d886216723e9c511132d11be237855a8f5b27041bd47ab9f6e2632393c15b0e4d0c666ee83188b3b15c42ce85be8f1f14242c18fca8e8b14242c187b68a3b14740a7805d0fda021413146df82b2098230ecec10c391b4e07c804708c51a1607c8cba8ce3390c6d646639ffa33ca2e6c4cf217a3f7a2cfc9b703aa28b22c4cee11b59149e57f87ac893b1fb46b0406d80da3c6a23fce3d188510e667c8724813708d404d437384661baa1a6c575226e377474f83810bb60dcc29f41e99a4215b42cf8f0c80d71c2c3a78d82809702140f4806b070203e40254319a26e03c41c08d44830f061c6e9431783f206fc3a242e9829e0c2a133c8130115026e85c809a81cb053c072816083db1e941a54145893a1dea08dc2f70699022e0f6808b02360d4c1fe87d28237022c0a286050e721c043508267147a2acc2f5811b10722f3a133c1ed0116051421c84b50c0a1ce4350870115b6046c2f58839187d046e2ba82ab046e1e3c0e6849d0ef6376c293408b8ce2148408d808b09221234241801107fa12d449c408b83da051477a873902361cdc37386ab1c9e1c042f28241064a148413384b5062e022c3428aad05760c641d083fd12822e7c0878101097e3a2c174847f0b9a11343878526863343fc5d54317864a05141208ef50e721cfc31f811b04ce1cdc72784b50e021ea43d586c70d0a))))) (q (q (q (ReplayFast.packedGroup 6 0xfa618888e4873723ec0ee88e486ab130c5924261810a09821a4c3111fed036e06c889b01b612aa13ad0c90d421aec2f882bb0d3e18ec35584970b8e43a405491f71d023f1413a828f02ea11cc20384e3011d0d0e6b98d9123090ce66d88e390a823882149c4f51b2504be149867e805300a4031c12f00c50c9e3a481f285bf187c7d942a3892a396a14fc3391f0504be325867b025d0a1e24a86d884a743a465585c6843707347ed42158bea0c442c28ff6840f160c26a84ea838b168c6fc414782a608dc0a3409b8aea09943988085013506760e68189852243a20a3d10510d104de5118a7681772e1c0ce813701762cf45728311189d04de0a382cb026e1cb43128faf188a481c6278bc903120a8c3a8413781762cf4625813713d20a4419486b91c9e313c5e481898966307442287b2826f2f2405d84b3183a054c7bd87b31f4a2fe406e84b9220a313c1e78ec91892314430e8fcb0e9e173c7f840bb826e0ffc0e2813701760a7c4658c3704620c240a98a36817707146258137042a168c10380930142052c05d8c371792110c2118137038a052c184823704fe02ec61b83070bbe2b946278c551b66380416f8d4f03123d8471b84bd183908562ba8f3d046e17744cb4207840e071461b84b1183a451c0a985df1491081e0e288d1026d0716625813715ca0c3418f8c4f0be2071462282071892203c3a78713042a08b466285051a0908567fd8136840f15ec11b87d2838b0c7c09b81c50aea08dc4cb85dd0a3a0c2a0e2cc4b189e2b942f8830d102629c415d8c4918a21424407874f0e261a1c8d0844917920f3c1e88dbb183905a640787530c7e415c69288911215051e0e28c1c826f06745e48ae505762e1c09b8973028e0374167869f0d562fe457282bb1d2a0c340b480ba828f3dec0a341c589662f220cec81314e102ee0d388cb02c602ec01f8f1c82d3054c0a3c4b3183903de6e18f3d051203da09cc5ef0b064582092c5a3050e09fc4cb4111a0da28b2076ca470fe902c608080b080430e8419391f30736102c0108111128502c608b83a101620c9c8f9839b0816008408888868163045c6a188ab0262217c6c38d03024a32ca056c4351165029e25a88f08103081c0e28d3c80d3284453182911301019e51d84b514c9009e01382a500cd009e05382f70562009c1d0847b081a16e41c88f88804f0bdc15782b1004e10342dc83910885009e01382f7010201a40538c9280d3020403482f7054a0abc1508de5082e02b40c587a4815b105c0cf8349014a061420440818102009c1f682f7055e0a841588355015a327410a821b1b2a36943878df8815b178c79b841b033e0d2452a861311823c1c0c28343007e094a053c19f05ee0a9415782a1082e06743d24081804e0fb417b82a5192a019e784907a804f10c4013805f1dce349a013c05f033e0bdc15282af027203b401380ad014e02c40438cd4804f067c17b805f02720fb408b80670c8e193c013808102b635dc66b8f851af10206013811700ce191c327864507da067c040816907d2051c21f43e99ab63e1466441478cde051a0b4c19f05ee35da040c19f05ee017c09c80ed054a0abc0434027822e019c325867b05ee0c940c88ee902d2341c08b80670c9619ec1928ee90c8e193c0cf82f700be04e41f6815b1a5e331c013808107d234c221fcd111f0a330a218c05f033e0bdc15282af054202840cec18b030a06241a4819d0813021c1a143ed833e0bdc15282af08261e940c5818506923c541a143c7892a134a1afc35f08361402197c6590fa213ea17dcbc917a241cc5e941a38346029201dc03b21190b9e07c853e85cb34643ea4259839a3e42113c18b0e2d080e2b990651fb629dc02481df0eed01b65c9806d172200444098a2900da2e4477a87390d42080c0e690c7153d080e0368003172106e60808e9506361abc25c86bd0de501b60368b5321fe0962036ca9f00da0a2c1018b03102628a40dc82270c222e4c3108b7b05b312fc007422797260c4415d81b905c647dc0fd81cd044501b654f806d0407080c17d893280db204c51482bb172617c4581831121d23fdc19481cd0afe1af43578e8d1d0203fc0fd806d0af63c4c811842480db080c49981b9044e088c0368d1e8407080c16c8b7b17262a7c17283111606188c128c2510c290b9615d8b931332003a171c5f105ca035c75442d99cf606e600781b917262a7c4098a2905fa24cc08082f916063a340548641039a1d5c7ed8425211d06e654f85f903721822156c50f0bf224520dcc81314522e4c30986230c42408c5818b7b039a171c8fb857f097e06e214ec12302560b8c751832e84a33da42b9800a8407204c514400f801e0f1a0ffc4771b19003e0ff8af7001e2d7473a81ff15ee003c5ae820304a20a7400580a38c46028a14ec1ff15ee069c3118b4709662d640a981631f9202ec4ef425183fe2bdc1018623001e3da45ae420396c62d9c5b2825116be3bd439b8e4f0e7e18fc2c286b1061a3b740ff8af704060fb414588cb16b507fe0ff8b66848707ac00141ff801e2d741288b5f03fe161400c8b6283ff10241288edd001e2d740e681ff0486186c7fb874f0e260a745b1908d1fb614142ad8b60853b0a2c1288b5f0522465c4d58b610af61bda0ffc2511dba003c5ae81ff1fee090e1888a9283ff08b40e6828b0486) (q (ReplayFast.packedGroup 6 0x1894488820702d201b416f8eaf125e17542c688d5211905a615d83110b0616d418e82590b8d033e1038553169a24dc13a8273064a333c0678ccd125e1094036830d0bda05a2139cb4d0a1224dc40980a70ece1d8c488863503ae0744139806d11fe032e2c191cf057617c43a786a10e261a1c74d855906b2032c33042738c6a073449b891104ea2d3410382a904e623fc2bf83110be2415c11688568c6b244413a89371026029c103863500da09cc86c88fe8c6b244440980a7126e160c2e388fe84eb2d3428489371026029c3b3876311b60754312891104ea23fa312c8ad040f0b44103806d0c4a050476946258aa624d41f2c0451699081e49a8207169a24dc77a85090bca160c39c873f1f161c4c31f83e51249081e49a8521126e3bd42c191db0e7e1cdc358828b0c7e393c18682071256232c48891cf038918761c68e1c8c17434458545fb88a63e947b0815306ba470488291d48a67166429945e78bd646e2149c0c5052511ae2f3846a837f06fc53d45f580861e7a1d3c3a1074d178e2ba8d3a8b7f0c4481b45b98bd60c4431e45ab8906003a223cced1cf907165a681c500da050441a41c5969a2a8c54881c515423bd40018739039a07ac0f886a109660b4c54a80dd1ebd071655185ad088e333c17c8a9b0b0a028c0e2444795462a442d585b9131216b454084b5152e18842598a950996114c4258a9b1fea161425c91cb088e41ca2dcc7ad1a0916ae54884b5152e03a4057459d85fa2ab22c3cad518720c4459940558b362994208858700a9166e208854114c6033c02a4541882201542a08a650b0f099c1218a5c8a8301542a08a5d082215961528ffb03d619222a0c9fd0822099c5328a670822188c519805504821ed43dc84b3149e3af43ec83e914bd10464fe8a672246104400680db14c6150452e8a11239e13e63a78713081910462088a6701b6298c5198d4100aa13e452f8a1113fa17c41888da30dc9104602a857509f2297c28b85870bf21594208808519e6008c11a856d028e0f722c3c0550aea185406d862a8acb01542ba804b19e608d489c40db81b632bc52e40db81b6299427c804114bd150627c8a5f0ca2015229dc1eb215d13e629d8a1114ce13e453287c30e6e393c4fe908f206615fc25c8055006615d411b91791e7e2e9c2ed8f61120113e653380db14c6161450889fd09e61d3c3a887530e021bf431f84f914421efc52e85071b5a16c41bb836f083a342227cc7530c7e1f9451944a58a0e16143a787510ea61c0437e863f1b5a0ddc1d185b081b7187c815805480d317d42c2814280ab299c14e8a6300aa284403480db14be08544fe405580aa22b4532429d80aa2994772800a81b7002c28b805514ca17e453384a5142213e429980690a9241bc520838913fa39a418881fb05fa084c10b8ff9014e4024374810101b60a7463545338bf2187c3a085710c1513e6252800b0b3201a42bf8a1114ce458c4fe44a580aa333c532439b8bf2314c29a414386222eb202bc6010e721cfc348863f0492015c8e5405580aa297c533814314c6421c1cd806904ce297425c800303e2077c29f8f612305050e0a1862704ce3ebc52e41439422299c4fe8311206e12e40a1426984d200620a1c7b3230501564c0805514ba27f413385eb1422299c18891ab0082298a02ac00b14ee01540068a6714660dfc00c8143231901565198a670bca0154102857f06fe288400c81430036298a02ac4a50a220dbc533803b14c60dfc51985e5144235040a18fd905c2297c1c480550ac9129651985110ae6299c2f28edb0ace00ec2bf8a6306fe28840a1801a87d336b438087230dfe393c2c290511f5a41cc27985870b650e6e2c284f885a3204c053cd6507d2029c474839b11f223f425288f3099623d416885d708be23b41b7881685a30fa41cd86210996239447a88f911fa3a4c47383110e3e0b444c244a7a39216c2252c3e9014e23a41cd88f911fa129c21088ea87d323ec1f488f30736129447c40a7873623e405388fb07d212944794525a126002a1cdc52511d5029e47587bf0736029a292c4b511e2050447983e911f60e6e45688e70996149447988f511fa188429988f90b0a0e6a299cf73216a37144724525899623d447988fd11da17bc475862111d2383437f86b71b02434c47c84d590f60032253c6210f7e129c75e88f4894f23b42f785ad200a12e45fe8ff508a6212a1f4c5fd04ce23f447d88e707d240dc25c87b311dd12962528b8111d11296253873f0c7e1292253cef511f912964758421000616dc25388e7094a003431a88fc894f0a440f588d8894b20e4053449b8ef600ca058c38d016111ee4098a2a83030604299446f8a1a11bc2a1446b8bda17cc602443f8a2614da218c321069510360a9858318be468411683cf019b033418543f58b0605a2097c8c1021102f60b1803f017a04ba18cc231063e0c220dfca391716022e04581bf14d626542fd83f5226e0c641b7834d1f1600320dfc08b0bf6457c1fa408b94fa27b452b808b000643cc0df8e5f0a5e20ba0dfca03142e00cc72883110ae614442bf874b0ad216ac25c81bf21720092045c9ed14ae114c5358a030116285c72587371c9e29f481984b91ec110262c18db687db0c94019439b87363af447a85070bda0fa430d86e50e9e1d4420e87010dfa14942a1836f1a11) (ReplayFast.packedGroup 6 0x21f40948159047504a631084fe80c721f409485af02a6336c3108062825304a403d807519c904a609481bb02c508ee27d862f216e116425541bb834a066c3108231065d04a643e862102a6018e77e90e4800306544098000802f18840ac887912321ca2000c62100ee01d403c9093000221e427d80af02ae057466589ad094615848524001a1260ad4217800109ea02bc03b807500f2055c0ae8ccb135a158421683e0800310dc31084dd09fe3f2400b815b00020f048074001874200047f081bb07910006000808d00f601d46718cd300c6316200bc62109fe10dc7e481850a9a10d4044800900f601e40b38f09242a1b3433f90bf002e15f4654823b19ea322c6df81291b790ad615a869721250ad6849862100ea01e41a682b5028215cc75e90e30de211bc3fc8851109e3d147ac919688df01e4259882510ba21fc442838d0be6160423742b5856a212425990ff10ed0ad603b807b00ea01e429087970d1e43fc37682b5107e210c2508858856b01d403c87970d260ad425990c90fb90d361a6878921fe092a1a6c5730f12438c125c4b30f1906564568194836b416c0a2419584960d340ca8595119d05162ba82370289065612581b5061a0d3403d807911ae1fbc2f89059032a234a125c79b0496233c0da830d069a01ec03c88130f92143c45c814111a61fbc43685f720b2235a28ecf6d11ad143e03a80790e31092e3cd834d00ea01e441c88b910261f2434a87ee836b12441a688cb054a1e6c46b834d11960a2c03d807500f20ac43f788d3057606d412581d50d1e22e437c88391eda233a282c88909662152275c8750966211a252c4b510a1122e24588a48923204c3e4434d869a22b4245c4b510a90d3645688a485b714840268267008a0b6c1a64469911a060a1a6c34d084a099c23489910bd6180439c86a1102601542598e9b13a603741d94469896a0d362128045069a01344de8521096226ec2298ba902a6117c3698386869b013402282670a420b6e16b845f111a1d240c1c1710b4a11a41314171846e15d40b88b9f030615aa16bc5db08a611546b642c192fa051c518404d84ce0134022849122390136022849118d20114248842505ae457425282c11ede053c16b8267008a12442fe834d046e01340ce805509d62e9449e844b0916040472b90ad0a0a148c16d8d2a89d7052c02284b312aa122c28e90ad20b607346c744a585ae0114248890685830b5c0228491094a0b042128bfe858308dc16044a585ae011421289bd17320d3411b8f71127a0c2415c848b0eb50b5e25a804509220b5c2588b9685af12d4022849100c212c439b8e4f225e2ec2160c30b0582177c3e742c185ae0c2a07bc2c101ed12463428ba902a6120e484877306151096409889910264534120800b23060fae2298ba902a63f0c3698772876717ec7be402199f600846a1439b838a28aa1b9c35b21850d6602e8359069101ce73b8073016e058a1a8c35118610d661ae8f9886a7008c2ba851f046a0b7a1a4c0250ee6343a16fc5691c1615b208fc11f11860b7a193c37300150be65768a8d18090b963bd830685bf31dc0958d14858b1554864406580ca47cc1d942a99a3a0972139c11702020e3424480211a86214c67f42598202028a0f1c813148905ce5a6848d04e500d6871804500690166051848b001d00d601a84b300b205cc106913703422b5c74f80f1105a14fc193800303c617d20b9c03509660aa4001817322be3ddc0e680dd04b20b4c35487431dea18042f48ba284b3096451742a9806a12cc02c8b9b1782122c2f4893f0c02231439b8bc31c9e09d609c8bc6806b016486d86010e6e393c019804504b60aa401a8b8104e900d622884b904b600d4275881083c30afc1f581e085532f6c245895a84eb2f5c245895684b3122c05340ef890e2fca01ac035028221aa02cc25900b23dec3ed882f01ba03c402a836f058a25341bf870706590166077805884e744245a640ef84b203bc89f848b17aa12cc4fc40efa2be44dc8a080ef06de3e2c88d4259892212d42588483172e377449c40598bfa016441983531d3e03c422a845708ca096424685aa84b317941b78f8b2236000c0fa800a840f06cc01940cd82a603320d7c72f086a39ec265821f049e42420cec81305fd05ee2f5872a819f129482840a3814601b4067893102f609a45a6417b814601b40bd89350c3e033c43d893082f7028c0bd82d1126e073403680cf1262453445b88da82f7204c29480a68147028c2d689a7019e080c49840a391fe24dc0bd8623019e24c417c8ccf125e028c46d85750aca0a941728b4c814705ec667892f1026029c15d80cf12623e4c0518b4c82f7244447f89370622204c05387670ec605ec5a69149033a24bc27985070e9e1d447d88d1707d106764888813014e23fc49b831102f62d348a488db033a0a2c067893102122df481e419d819e24c42f882150692368c497417b819e24c43d888db033a3f6a067c0cf126d05a6287839a819f204c05386251222033c29087670ec6071418882bb02d201b42c191cf0b6a0c742e3874f052206bc0e686a111b633bc74d85050062032a0b4c169019e148440980a7038a189448882070c3e15dc0bd857f0b1a17044978219236d05ee2bb85f10576171c8478349039a1d4414591b50d5e3d0c0bd4169819e148440980a7038a))) (q (q (ReplayFast.packedGroup 6 0x1bec6d6402180f6006c5b980211832436c30087390d42000c2628f768043008468989dc8043010400d8b730a52012c67990db0c021ce438987010e6e075c120888b17620d4c61280351b6a0784179401b8036008461582fd01ea37ca010c81314b617f400d8ad10156363423b8c188037006c59780211856204c52d80f501be42b456840df839a000c1338c188083090c60c401b804230ac40980f521b6296c08e80dd00363064657824300061b1461489dd039a07c40ef908100ae0ae4223401b8002204c52d8961023a037c0708021185603d486d86030e721c044458bb10a5238341ba89cf06e2074460f863300821c6c614842100363e04170826d080a165a08ec0211856204c07a90db0c061ce43808a5b0a9e3afc0e685cf000630647e98bb0804304742658be1183e0e344b080f515a20404010411da242304207ac11d01ea30ac17e8e7b17c21204608411d92c212245f040f5890e2f82055c3a10a4230ac16d8d13027e277203dc81314b501e6061873a80ef174433b40758642052c218816102c63e5c184400992be054c4af8453015625140048aa512bd018e00083e880c308dc28b812f036a19ca004c009124212d472f896a801300244af40499f8e396c107400992f201244b7800912ee204c053832500c225d40a388e3128206244864061881a1c243a991cf121901260048325009218ac12840498012054c4bb80490522238c3d881eb14d101260048813014e01242b9890d1a9a1f7c874404992ee25d42da890c8013251425a896b1d8e438a000c0010092002439c87788093002439c80011dea1fca00ecf7505b50026409806300c207340248263207a0214031801d064a051c1a98237001209f469e85dd0ed23e62030c0630092000403087a10f6214a43f140618d42431c03b8049902603d403080490d22000403d80750c0217a43c54075803a01d403c8f450f8a075445a407b8d2201ea07ac6910002000c0e6881300f703d43508781218e1e0a030c0630ae201ec7ba804900020474449806110c5047600090cb00821bc203dc26900c50126409807b00921a4400e807500f21a5c3c08f450f8a3dd43c08697000210940fb87ba80f7012439b8e4f00c60074192881300f610440a3901080f7018c11b8575003a00042fe8f750f5e06fc3e585e903260c443d0407780c60074192814720290126350869100ea01e403b804900f6073416980dd1efa093408e407b809201dc000869100ea01e4001807b02521e5c08ec24b0f1101ee0318f7d02a62ea407c80e90ee6441c012404980ee0074000869100c60c9403a80790092000c03d87970f1212cc3c6815317521ecc023877319ba346a03dc69100c6007403a80790f2621247a288b50ae23dd425a889280930b2c350869100c607340e0804905a6037408e807b0ae60df47af91d5103e0c0c16f411d8d42431c348807500f21e5c3c1407b81ea1e4a03bc063003a0c940a3801d0e861b04350806300ee07346cf85df0572177416785e309d901de03186a100021ec416685cf0b963964094400980c600741928575046e45e40a3800880c700041f6801d803a00045618600803b007439c806300ee04740ca871300f601e41ff81bb0ee222bc2ae855f0afe14343788fa51cfe42cc2a341bb84ce00020cac00104ce04a643b84b3109104760008267116901de40987390d4239d400087c502521faa031c01d0e7201dc031800104ce04744578595112612d442441938c3641442bf8d210de104a623b90c6823b0004121807680c70004133871300f601e47b688bd1ed218a403140778002099c39c871300f601e403b8f6d117a000400181cd0e2601e403d8f6d0f3a1a4407ac07500f2093203bc00104ce01dc3ac8789096a397c3c8407781ea204c03b40f58002099c39c869100ea01e412681cd01ea0474348807900ea09340e6800104ce1a8400187e310923a6c0a984b501ba05840d38892823b0004001887681eb00042598003109101de00082670e721a4403a80790f7604740018000803b04a43e6800100ea01e403b8785003a202c0bd869308ee093203bc00100661fe40a384b31001007603a80790d2900265d389008003000428280770cd21afc34786f9032a000440a801d0f36002403d807911ae064c46982911eda233c85d80f48327000400480770d1e1be40a088b91e723b1c4674077800200743cd8009032a205403a80791e8a234c0a088b90f2e124200ec0090002065403b807500f206ec0a9814711ae233c00e8ccb135a1cb446982770b06334200ec001032a06ec0a388cf03261c243a988d7102a021400e84b920661fba0ddc0010a09064e000800900f601e479c88b902821474469408981d20d22004c48b0003065400080090111023615d88e0801300241f5800a8013372c004406380c622a2004c08900120234252412990261e8a046c147011a12d43fc408d80c601ec03c84b5109e1f5c2f8831120b1002603d8079100a2284454814700122272044cd0109d5018e25a885880530b5c2304017810602140a3814b029e08dc81e812f06a601743d540099eda1c243a991cf0fc100060448009011a01dc03d807909ba18840008dcb2126018c12b81291aba056c0ac8cf51ae2005c6df85030742049c0148193191619e41e0865f192e36f2094c87d0252128c85241298c42) (ReplayFast.packedGroup 6 0x2d342b88001008a28b450d800d144a16342f684b3143e04448779057079e08b4066405980220104737806c8083204c02280011412184c4fa8041001a15d44bd8a2d05223fe44f584b90131010600089f5008a28243098041169a3da44bd82910b6a28b2020c00113ea01140008a09145a473c3a78713081a27aa000c001169a01140208af50ae612cc8718af8808300440008b4d1bde01b43098f690ae6010402c89b1165237740e2800f01ae028a02cc04100022d340088def00da15cc14881c5042a16d40f384cb170901060008b4d16ae15cc25990e300350006165800100b2167c4db8045160e2a8c15d819700da4524020830d045a0c240a9824716ad065e0008059136e2a8c15d82cb0b3e15c45c785090eaa0dbc00790df0e690166022805915ea0164008819700da15c45a881b70b1a39bc5a741b780b200044d481d50b8e2a420cbc059000226a40ea8189152201660008045002201640368571096a3bb4051800f032e26bc57d8a9703aa433a0cbc0110a42003c02282cb000202bc74280dd0bae117c1b78da11ce6075487d8b01153a0aec0cb405980b212d425981b683c7161404e41b7800214842d6857d036e26244d78b29057637740078197014506de14881d521d22a9454a4059800214842d6857d008a12cc5528af8800315d400081e700023b8c0008059169600446e5806d09622d2400784f914f1016602c8001096a00446e5806d09662da4229800f1d3e028c54b80d78202035a02cc045106200060088dcb00da15d4022805915222d5c5a8881915ea0aec2c18509239e0c442e380d70e9e1d5c0eb81d10d421b04792800081af473c06b8e8c80b30164290813e80b301640088dcb0aea06dc0f1836f105e091e259801a83c701b400884cb1d722e241f38246836f148425981b721fe2a520dbc2bb001e028c022819721fe2be20cbc613020b0c440dc40598aea01143098a9d16022e3c15d831115e2003c6ee81b90145011645680108033041402a4011836e004400c83e4805b00d40164019836e004400c80450a4207fc0e24045902600340a0806d008a18a40d38d46808b204c121897b001a05040368a090522476c516401980322d341288011001500660db8045002306dc00c80590021039e11e830480b300640db85710499006600c88130ae606dc036819703c6094c00181cd20a6077c07385eb04de0164301426f864a1ce43a186a10d82431c088915484d313cc0dd4253836e204c0f18003039a07ac6c6897a83c714840f14251848606da0cbc1b7102614840f182510e721a841298003039a431c0cb42538a42078c00181cd218e20e45044251836e204c29081e30ae617ac87e860303b2039c02c41b788f62d544308253172a2d340db8b0504a201b413489b503aa0624550426984a62e545a6825100da06dc00785ef028e1ecc7d28b8d09720f3c3c7425396aa094c06e84b31ef62dc2129cb55036e2c14129869f1c9e12cc5b887b309722a848198b9484a714841658e9b073508be38a875107e506de4118813145609440368aa10576094c1868b950be2096c05181b7171a203c3a886af045d06de4098a2b036e26d412d80a304a60c3455082bb10722d34864869f0d5608be74a800e836f2a841298b950be20c34314832504a201b47b48b4d036e19741fa81cd05562e320dbc241172a17c4128830d102628ac15d806d017609a45c68583063a415c0db826f1b9a08ba134c1450a2e416a129c8cb055e0a944e5815310cd0946433801921fd093600e8b4c83b307c40014137858e441a094c1d90251046e7178e3b093e35aa013c027023500ee01d8136849703b40648dab1c11092685c880883c707144fa40c981922fbc09781eb025e03245f78b83070a15ec0d490190eed03265fd8abb10de2e745f2826916320c444098a4503c61d3c3a887570d421abc36090c71d363a3419480c90655078e1348b19102629140979033097206ec3a184b317b2078c77a80ba83c71884500802f087506ee8479033080e0c4415d86c10d521904194832b218e3a04059816f037504be0f18abb04922fdc0978bef139a09a458c81d503122fea124cbfb025e2fbc1248813148a27340ea8abb04962fd428482691632432435086bb0d3e393c8fb84971f8a138c126424b8c3e09a458c857104a62fea124c12f17de273405d88131a262912097c12f04d22c644e68813148a094455d82490d3e1a8472786bb049509a645680bb025e099c5f7412f8176204c0978a4484a321bc5f2424d90ca2fec81983111f8a423c2038329016605bc136808e849718845fd9033190e3f12124c86f17ca0aec16682cf2192073406e8bef000602bc05d412f83fe2aea05ac0b507f204ba0afc5ed0b0a141c37d8705118e057c2a2423b8bbe1e520d4c37d087d032e0a08ef517e617a472685ff12e2121c0d48b4c80030004065420f80021b1a0fbc0010ce905de0008176811f00040474051800201420f0c00107f5070600091c68377000480941b5800218c20cac0010c59064e0008652825f000432b4129800218da08ec355167104168ce89d681eb2e9c7cf40e183aa3ea486340df92aa12d449d40ab8996294a03dc489091e2f52020c10504910086193877e8037447c0108c2b00362dcc3df8c191026296c56884cb183e3a1405785d701ba117c74d836f0d4a)) (q (ReplayFast.packedGroup 6 0x132c4ac85a320be01ac71f402b800a21f406f401d800a30344e9853b180d001600d8057000a00ac0198059048200ec00e85711eea301c02b8005005600cc02c82410076007459284df158d016600e80050056015c088872d00b22c945638c070622200c5eb405980b2044600e8005005600cc02b803b13a9007602b8005005600cc2b8801c81c3003c86440598486001202bc02b000a00cc01580051026015c02c8b2b182a220452b80e113b210940ea84dd159a006c86690e90b8e02a48fb828d051e05d42368407011d0386002802b00b22cac02b8c15159a17ac07090d701ef073409040e180b200ac0b882370aea306c28b810903d220f422f40598056001408880e1003603dc6898129134201643588a270afe042459340598056001418680588253001407080f71a26006c77a87371c9e1d0c134898f000a006c08885e50056048681e8d9b00b103de002801b1dea1cdc72788130056283c09089fb03ba13cc2bf80f6824300ac4098a0f000a3bd43a186c112fe0a448a189fa81c3006c02b80051dea1cdc3a18e4f01c2001477a87430d8200ac59289d50522450c5634111839a044400280571b1a14a45634111839a006c409805714a200140158a0f0bca3bd47c6873f0c7e0dbc51883ef1c8e117c16b897e80af204c015800500ae283c09081cd1b1a2a1a02bc111159a04840e680050222006c2f28057000a090c4c7412180060012088c01b000a090c40983110222220452b89d902f616e435e8751051e0cac847903302de101c0e0867b08ee02a4856812109ce05aa088c0050b7200141218813052207fc4bf40f78212294a070cac700562c9400d80f709e606ec528402b800a099c070802b1199038600280e10ae6076465640e18222001440980e10282295c0ff8acc82230014121800b000a006c31481a7099a204c00681ff1595038600282430015001600d912b175e001460b8acf0be20444613812913b62f7c070800106ea108440b8bbb0176308c08485950afe449c37240e18252276c5ef8111184e204c52c8acf01c20024895802b165a035c611817106a6012c3b441298222309c5678813225629640028c1703aa0624596802b8c52069c03a84ff1dae00aa088c81314b22b3c15d912b000a305c5d7872d1d8e276c61181d50eaa03fe1b783750a5a0002070d12b102629640028c17118a2b5c0d08e9f226e309c2fa84490bbe0b5c5ef8c230bde14242c1822f1f622b3a002c0e10f620a646138c2301c2194405d8baf1702006c5ef8001000a47243f240e181c2309c088801b01fe308c56785f1101e1d44357800b027600244098a5905763a545ef411181fe002c186912718f604442ee82c70c52462429a838506fa1dfa088c0ff061a449c005862918f601d4465830504f22dfc2de40ff81c2309c00d8baf0ae606cc000842101fe02ec4c2912b1cbe449a07fc9db01c2309c4098a590ae6006c81181cd159e06245968e5f225500ee288803a81c3050489540cd8332422a05ac4210001003e188869f0d42393c35d800f2065028e07f818d027902765638def159902664ab8fdb12b502465eb8def17b901b64c98a8b052201b440989ff01220c34184822d060e0ae42f286010d321ce406e869122b20592048ca8b13260a442f2863c80db054c6514059806608dc2ba8309002f005c13140538a220dec2898515070a111a020c3bf23e500461d78000801f321c1954001800200440208ccf10623b8c41a801100a60c44409859b05760104007831b09721ecc4a5400f802223dc12c800e80a720d402980a3031e0b646414053808223dc0084045831e320a020c09100823b8c000c00121260042020c041000200444098897008a18540888a0900da18844c2871f09de1502020c053008200040088059112e01144cd806d0622161438f85c7031a073473990931fe60d5a02cc053057601042f680010022225c022909300da003c02c874f0ea21d4c35086af218e0b3c42d81cd01ba00c404e809903cd02763d8826302e20b5c2d2846281331c4c286868705ba465c227844d036204a202cc4f323ae2bea029c0010022225c022806d00a61854310883080a716140e2805900a6026418a8313013a328446382bd0dfe1c041008e4f0e463b3c83985b1016a16ca04ec09d06260c5402985070b0a17b40eb81d11c821a0434486830d9e064c14a85b30e461c9439087010dfa393c6d6837720e60d3c1c781b508e20afc381409d8a0e16142f6809d0d6a150c1fc84a6813b0fdc20190068133141c2c28f950e3e1b5c4c2874f0ea21d4c059815f09de1c0437e86891b5a0ddc37183ef1aad016628385850bda0004008883b0a8a0c4c38587050dfa1c043a987251b5a41cc2d885b307de13841fc829508521b840bb9093104d0106020804500da161402c80990002004444b80411501026604e81c480b3204c02089f4808b00044268010808301640228b4d10260044178804080b3204c0088045169a01a4036861f0a0e038402c858d09a901660228b4d0a0e0384409801100d201b477680a30482000445f818f1eea0a72022c2410bda00446f7806d0b0a050c00090fd00b2011400782bb0022000429280111bde01b4000851114ee3f6c0c081cd059a1a7c72790730972130c1248af880b300444098041915a2822000c81300b20044020806d1bde) (ReplayFast.packedGroup 6 0xbdc1a28d791b820c3405990370d6205bc2c581910d3a0a5a034c69b04ce00043968c47178e099c57085eb0b2a069c3148421025a0a2c46584b3000a054c4c385cd0935016e133881300b629ac03482d50a8101a6409805b04ce27fc2f5800114d601a42ff873f0c7e29b431481a7146a10842db828b04d60d2a034c4871485016e13383ff1f760ac4313881314da069c4658431061a0c7c81b84b90eea140202cc4b1000900762b987732172055467584d919ba397c3f3401b81ce1f1a007cde5037a37da002c01d00b601ac0028621001e007402c8917150e006c00084fb1d7a2c9c5898f6300d101ae00e800f01322c9c002862100b2245c543801b00022c4c2058069822645b2022c8b3087900764568004803700143df801b001e001403484cb115a2c9c00e8917066640d4219841d0972401c595401d800a01a473d8813022e001403488ad001e283c58984cb0c42007400d8a8702260aec080806b086a05fc02290c1035d0116022824e80d7003c5938005165616147c98d59134221f42d14069800a22b402dc01b09a6003c5898b23150e12fc02c8917090a040467d8d5080b31674002401d801e00144568b24801f204c007805b11ee0012007c00f14a6006c02d800f147e01640008005003a29446f78a57229e16ec2a0405b800a003c00e8a511bde295c02d85410c4201640008a3f014e12244fd810119f63af469980b114a5016e007917e80b3003c00e8b8114a10076409800f13f6001400d800f003a01644098a5712fe01a452984cb23050166409800f003a295c002801b1462016400691cf0e9e460c82f80aa80b3204c007800510fa460a02bc2370aea0c1469e8ba705122402015c583001900760028dcb003a045c0158813001e001451f861f1d0a132c73d80af0bae294c06e845f04e600046a484351a5242d4022cc6d1e8100ae0078325102600ac06d401d801e0074168402b89ba006c0078813014e4024022401d9dda0012007c005003a1b74007401d800a007400d802b0be20aec007862100b6015c02c405b800a006c01583110576003c7fc91f705c60a2c0e681fb05fa088a02cc00511ee109a02bc5071d3e44dc224836f1ad100ae00e800f000a00ac7768acc8057001401588f7159100ae0158ac50036015c25f8ab480af0f542c4402b800a0bf400d8333206a3bb4734841d09722b348038ac8803b003c0788005226e3a7c00e8ab5158e02746f787bf02760a6c00080f3087a2b1456491f30902187200ec01b001e0014015801d00b2063402b8c83039a20dc857840080b3003c00280f102c23dbc09e402b9d3e177c31081a1206a24645d5401d86220aec00780f1000a00745eb8837180e041c0518c82803b0c4400780f1000a3a7c3df800101e60a6c4c286ca801f016c00e80590056003c0c7801b000a0aec2f8831100ae36144cc81cd03f62f5c3df816880b73a5c007401d8056003c0c7801d0036075402b916480b30074015805b001e063c00d84dd03aa015c02c807a80b700ac007818f003a090400d800500b60aec1888fc513321ae4727812f20a2024202dc02b001e063c00e801b000a0274564858500b5003e00e801b000a01ac0078ac5013a188475e8ac9011e1614390805b1c9e06348169072801f01ac00e801b000a02a40678621001e3a6c06e80ae819f00146038c091bde01a460640a98036007403580050132301c6f78c0d052216d40c4821b181502662658004811f001404e8cb5159101ae03580050c4200740ea801b01c2023c0028e6f1d5a2b242eb850708c2117c06e836f23d60b4a047c01b003a001431080e1099601ee00e801b159a078c564406b803a075400d8059181a06245624059976e001202bc2bb06221a8a00ec01d00ae21c45ea801b00560c945628c910576040474a831b0d5a19043578cfb09921a843ab86bd1d36423c194832b01ba07840c6812708ca298432a8d4a80af006c015913b031e12fc64191648077123c000401d803600744c7831105760014310803b0055007600e80050c42006c015805700d62b1c02c8bd680d700143ff862100f63a142ec84cb003601ac217891909f6063425c841719060f0c564836f0b1101ee0028621003600ac566805917b901ae002862100d62eac27f406b864a27040ab80ae80b30aec082405780ae0014310802f1b96000400d805906222b34553874515950166000801b00b22b345538acb156a10842f7890a80b30014310801b00560aec02c81b917b9016615d801b0056001406786210372132c0644057800a1884017801b0056304c56380570af2305406b8bd680af424c002401d800a00743108f69003a00ac00d898f0576263c18880050c4200ee0dc89c6803b00ac29080051bde006c63482bb06221efc67d8001087a00744cc913a803b01ec00e8bd501e60d1a015c01b0056237c002803b0aa6015c29081d50a4a15f473789590b1a171c4824057807600ac46f800512ae24146f785d312b900ee01d802b11be075402b895d0312241202bc02b11be075449d895b0eda00142998959120a141c15d83112192171c87491f701521a8c25a869f04da1644059816f011e11cc86a403b8056237c0028957013224146f781cd03122572015c2411276237c0028dcb0056251c00d8005096a255401d82ef12ad00ee4ad895d0b0612d44aa80050a12)))) (q (q (q (ReplayFast.packedGroup 6 0xc3138cdf1165006604582ed005243d4045802905da000c1fe832d0bfa01340288019098233f43a5404d81160bb4014800307fa0cb456186030e6e393c39f863f064a023c0268350811f00a464f404d848200a4107804d111d022e0d6800b07d600a4466407b87320002026c029009901b6014908480d70d4c11a8c3d029a0a9c12f402984ce00cc014817100a20b5c230845f1ffa0d4c074877c8053099c01440638952001202ecc9b0009015e06e8056805b3dec0024029805a17f402e852100d200a4409819d19f6018c0538d130cd501a60a990ff17521a142414063800a0b0c0348d1300c501a600284b3131609144dc40638e8e180439c84b300d20914517405d80ba03c41d98005084a12c48ad405d8342377489b85f515ad016e00f88ba80b32f14259800508a620bc7fe81531f4a1da41ae81370441015e7bd804880a3054c11b81470612261c256877a809b160c08780351736108c204404989660012018c36d078a000200ec049163a00c458b801d161212cc25a8005162a114c7bd845f01ba03ec3968e6f06de28344cf80c903aa182a024cb091226007425a8b150c4200c458b87fb09960324542860916420bc42eb8edf00c500c600e8b090062012432885f91d0a002a024c01d1bde2c7458d8b210b0603242d185ed096600143df8001084210ac5b58e38806315cc00e8ca721262c5200ecb1f003a00c458b401d8bfa0072018c207000500764898b1f00662c7c689899f05ae344c4cf846108be3ff4074805d028e178a00cc6c9009a20da006c1d51d39000e014800d00060df41c287771da200a2001c02916f2000a006c029048600cc65280011026000c01980310092003405384930c0a1cfc31f80191a7e1ff42db85b114e60a2c2bf8a070c0a1cdc37386ab10560cc44658211061a152c1c4847d14990066302873f0c7e00744098f872362417414584c70031012601481ff000200a40018033039a014406e86c5009231a40098b7680a30b4c75d86a909261d0c77a890e8093069c630903b01d6021c33f85a0806300740148003006600c4557800b1cbe14bc2598043905e0012018c5fd003a204c0df81ff0051000e0018028803b00a401880330bfa3f6c53b801d0a2215dc832906121fa14fc3b985e0806339d4014401d83be07c42b988950b3242243be86b3003a0122014c81300a20b6c02d8033005203c402140298002014402b8ef50e861b0439b8e4f0e7200a416d84dd00b200c403485bf0622423c203806b014e25f43d484931f8a0ca40b681c1114e12da035c3111dea1cdc35587390d4233a47468e9b11ba04646cb406993ee33a44c5403180b2014402b8ef50e6e1b9c3558e4f0e721a843a185e500b600a416d803304821cb4106803113ee03dc294403180d23a3474d8c7d006101a60538a2f14de0b0202cc4b321fe001202bc05100b600cc87f88110c0a1ce402b805906a60b5c234846280af0374408805b00a2181439c8ac321fe00cc02c805705723afc7444059800a12cc7448ce9138900a687f800500a2000402d802900d203c407d805880d300a407885fd00b60674074800100660d4c0b881830d660e9a014c05105b6016c0198043102600a2021ce9f15ae44dc09f8c850bb61694021856d047a07ca014c00100b601440028033005201668b88d390bfe1ce435084b31506282c864899c80a3016c0288b1700b60144545800100b22cc42468069123603c425883b3000901a62fe8117033a26ca02cc05b00a2204c509800100b226945458b390bd6201c77a8d8d20521cdc0e981cf01ba1b9c7bd8b17000a04742438a6f08f21d74071838b032a196a02cc05b00a22a2c2fe813f162e33ec0ce824512350146409800100b2014453680ef204e03747bd871080a3016402d88130622014403482bb00da428c04782eb204e3e8439b8743023201aa036c05b102601640288069022e05cc04787370e8601ae72786ab006101a618884111006290a028c05900b6204c02880331d8e17ac034898313ca180439b87431c9e09a2034c4dd062217ac00091ab011622c40348e4b090e2fc2034c2bb06221ce439b87430d42393c35586c10376423c81985e722860cac2c885931de605d414781f680b3016c0288ae1006601a456983eb00b101a602d803300da3b1c56f405180b600cc0008069011e1cdc72786e700a22b8455c8147000a30848268da315b901a6000850b027e05ca028cac300b6204c01980690c021cdc7278147000a01ac5368051148501ae6c68f310c7901a602d803310260c341888f3d14da177c16382c92052060c276405189863aa2018d027215a00c415d85eb10b61b041758e5106221d2c49381bb22863a04203826d02de14f40fe80b30326014472b405b80d6099c000850b04ce016c002866d00d6016c1338eab00d2001439b86e709662e6c537893e80d3099c651405b84ce01ac02d807b214601a48138267193101a603480dd1efa054c8ea408f9d563d2a03dc267000201ac285806900b6397c314845304ce3dec1eb814d034e2a943d980dd03da15f425c830d01961d2c39c902515c101ae652806980d2099c87a83ff00d210f41338351000201a41528267048232fc03590a3081201ec5d98bc122ce15fc2c28109177d01ee2048ef50e7e18fc3f28fb50afe12d46178109185901ae1928117033e) (ReplayFast.packedGroup 6 0xca013c013010a020c01a80a7004e026c025402780260bb404280350106062c01780270fcd00d6014803300fa0d22017c3cf00260bb4021872d0006441405391c1191a062c02690b3044e0dac05285090f2a014414285d9011e022c2a880e308ea0fbc66c4013805e03cc0218003005e013428480e1010203ac5768061061a02740318005097211242ef807d00ea07241858349045a03f482b8013057600d204ec06101c2020404e89870ef6104c02e4061813a00bc02680e1010203ac18385df000a00cc03083cf0972439c05d409d81c202043158615013a0c2418382570bbe058c00280330826285204ec02f01c20204075805104ae0c044e0816280a30c3402680810616177c2ec85dd000a00cc1e790b300d2407c87782850aa202ea017c0e1010208dc5cf802f0612044c02881450c55018618c898700c2001401990b320fe104c2a384d88123204c009408d84c20d02021c651011a010c14c87b1009a02ec07185a30a1a12cc054808b013a024411680f70fe21eb48f98882813b022c3f880b1024e130c71540918ab61c243a981390161023602182990f62013440980130972194405d850d096602c4077844b0ea247640674077809a02ec071850d0966156c76580ee80d327bc1844043853201a404080431ed218ac04d80a709ee00fc0b18083014a08c407b830b0f7a177c16380050efa220a034c0690102010c7b48077082600142ef807d00ea0c1c0fa8349067a0cec04282a880ef010c17680810632261c05282e50ef6285406685df0bba0b241638309007e0954002877d020501a617680e0808f15ec132808504be08cc0d487768087020403180290066176c1b4857b069207d40238536801b096c006402780fa0012006c00d08a1006e05980cf01160234058400d85da204c45684b900120034186818b063e006c03580a316fe035c080812900ed006e00d800d066a0c3445684b9004e010c067808b0be2190c74d40438c5212cc0408ae8801b0034465401b866200364568451001a204c05982af003606143d284b3014d00364568451001a0abc004802700860aec74d869f1c9e1aac25c8391061a3aa474a806c8087006c02180ce80cf12cc058400d801a084c19f8067055e18a427f81850035019e15086290f4a019c2a584170e19003600688ad05420abc158862900d2024407181b30ae63dac78c8d6f0a0502463148df904320cfc5b785bc80d3168c79b85a90ae61992021c4b30101003645680bb054a0ac41458813004e000c06c836f08d6003403581bf01ae02442c287530c32130c021400d854a0ac41458813115a009c00680910d4a1d4c862809d00d241cc25c84c300b1024637d863f118e4714073400d801a024206cc0031b5a1c0439180d9208a02448e2809c81b301ac8e281be80ef01dc18d402788a218a401380dd034e0584176903b01b222b40048f0914c105ee259808a82ef02a42c1808a82eb33044948c7882e712cc065416f86f210f20b6c31101d905ae0ed822504fe09720b4d209174e11120afc37f087904ae0ab805c824704fc6f6410d9bce325409581231aee043469740638032018a0aad19f000900061dc800082a70edc000414d877600020a3c3a30001050e1d48000827f0eac000413d875a0002097c3b1000104b61da8000825312240004127871a0002090c4810001047624a84da823312541f04117892a0f8a002c4af0009044e1ec800482130f6c00240a7899e001204dc4d1000902060a9800480fb1164002407588b60012033c0a106bd01260e180808057066403a401b85da272a009c06700261cb40df4013816601240598013000601ac01580bb0b0a01f400d8000805702cc2d68013000600ac03e800108a612d402a845f1ffa0de43b982ed156500ae2bf81090055004e3d880b3096600140f5857b002614e203ec42100d61edc2e48e8309723ed43908e4f0e461b0c1ba8bbb009a14ac0e68113014e0a9465b807d07e2126404d80048227423c0514111902602ca00dc453021e0c3422f8ffd06de0de43b98dad0b121bfc25c86f91ea20f3c1c1801b0099043e76f8670820f0dd4000410587860e94000406580ca000204cc099096a032a07dc0b303aa032a028c0f307fe2e9c0288171222a0f7207bc2c905d1038624a80e081e71cb487180e080b31ecc002400380060162004c003001103c600182f880cf000c03340bb800602ea077c00305f503ae001847e81cf000c83a40e380063152070c0032255037e0018c0081b7000c56040d78006292a067c0031561032e00189c28167000c51d40b180062e82055c003162102a60018bd0814f000c50c40a38006281204ec00313e1026600189e08123000c4f9408f8006315a045c00317a501b60018c0480d7000c53f406980062742026c003179a438c024404ba232029201ac00315d62bbc2c18af28057000c53f802b037d00ce2558004805342e4002401988a60012001c0030032013402580350fe200a401987ff0c0a1cdc7278005096601b45e082751735012e019804d009615d416b845f08c20de40748cf30fda01aa019c04d0fe200a44668019803201340288032809b2e040148069009a0fac4664069809a00640148b8100d223245c0804d00d200142598b81009a3b1c01489bf17860a4455585b9178d0136019801980322e0400140198032)) (q (ReplayFast.packedGroup 6 0x45e057851a822b00c422f84170bbe0d9a089ccf302c62c3c181825d0015013602689ee822301340b440038a4a000a086ca75000503d602680f4821301346af4107809a05c2081c04d0b0d0406001804d03550126026804881ff01348ef40fd809a263207dc2ad000503de02689c081e701344b340f1809a149a077c04d174d03ae0268c6280ff01fc00140e7809a399a072ca010005038e02688a281c3013443940df90f2000a06dc04d241103660268b4081af3f8c00140d1809a1e52067c04d203d03367438002819739bc00140c39d5a000a05dce7b000502e63088002816f182400140b38c42000a058c607000502be2fc80028157187c00140a9809a2cca00ec04d0039029e0268b0c814b013415b40a3809a0c8a050c04d1235027e026891e813b0134491409b809a285a04cc04d123902460268b3a811f0134547408d8c1e000a045c60d0005021e02689a28107013459a407d809a2d1203bc04d167d01ce2c78c0280e302bc0014069809a2af2033c2fd0005016e40f83268043207c0104059809a3c7a02ac0710229014e026812100aa2cd4598802b15122ccc35a85f10b0a0aec28384671e01011e734800280771dcc11983048037006c0054017809a00640408059000a019c0348413142a005a015c003005637bc6198073102601540158adb000637bc619861f058a40ac4f1402b80562ef42598019003602040aa8058805731040158c33226e00ec21e894f177a041c709402b80560dbc8a2802b06de014a015cc41008e00aa029ca77001500ae89b803b0056253c7094047809a310459b805305160a444f181eb008d014e0018bbd0966006474f803b1882253c0af8bed0b6e1c94368805b02a6053461c805f0bf2314c02982131b8d01d68f9836480e7041c5de403b8076254c090896c807704a401d8bec805305d40f2812f005101b60408004809b22b4001403f81020c1a017c02f16da25b2017c4c3097a2522015c0030f7e37bc21e401382423782006ce1f1c6204f465c40099d0a000e009800d000602ac25980088007000c004c009007e00aa001c003005e0504070402f82f605cc0178291009a12cc8b180ce809b160c004804c80d7062c08e400d801a00aa033c09f1d65018636a86a680b7049c0a940578192130c496405382463272028c005238200ca014cd671c6a127c7164009800615cc0018029039a06a400980530a6e0e140048057017203a4028800b1cbe35243f340578026000c01481cd0352014c29b83850012053c028800b1cbe04ec0ce8117004a1dcc6578b750b46038c02481cb1bd208b424c807680a717740294029902600a472f802a8053000c6578009005212cc05580b30116016c0544003800600aa025c01f0046147c028402b8026002c07080268007004c409800d00ae00ac763804b0052000c25980a9015602cc07d805b8312033a021c04309fd015e409806b000600a40ea808b00b6023c763804d01fe015c87d405b80b6022c00985ad0afa12cc025405b80b6022c259800880b700ac02584b30056004c4098e5f1d8e00a405480ab052202ac00180b301f643a40674051804a08f44a8856d082a013a025c013004d00ae01f84b3022200a4001802b096602ac0268509092e033a015c629034e1144015804392320472014c013019612cc0098027005200fe040801900ba001422f80a71081009e04080190da60204013813705ea02e2014c0130131002604086150012397c0148043026e009c01f85df00ea0c1c1858025050209c201fc027026e004c01984f702c600fc04392090efd010e02180190009010e0048e5f0c2a004c021803309ee058c01f87a7221e01a2021c009005201f41ef4029814e0162004c6150026002c01480090226018c002841b1a4500a6187830b061217746ce40098026002c01381370086058c0b0803f0efe1dcc012830b0052034407282270316002405b833703dd010e021862b00962854031404b8086012c06180c50126004c00583230612158c2e1404b814a19640be81490065010e0cc81a2804f01f408480048037020400c8005026e1b4c0848776802f095c0b1401380260bb400d814b029e005c1818027009a15d413d871d0119009e00d801305da02043968043000612cc2848027019e02c43a8844b23b20242017c4b30151005e00d8081002e112c033401780260bb400d814f0102052c39680430006012c18286eb0bbe0ae42ee866301e200bc026905b002e060c87883d3054e1c9a017c5090e061d44017404b8026006c040872d0086000c1168237009a142402887090ea612cc058808b027202a2017c4b3004f022c0bb80ab211e033a00bc575002d006e00982ed0e5a010c001802700360c24183822d046e0ae4026850900a21c54384875301e21c0c225806d01be00748e780da8037004c176801b0316009c5d3811c8037004c1768043005e012c369805b00c2006c02640618e3a0d0200dc013005e3a7c17686d30086016c1a480230cc6204c004830d004e154c030807305fe2e9c00d811907a20432030c02f08c1016e00f80e90cc6016a028c55b1f4e05da025c02f0026024c050819b103600fc044802300261cb43318ae6805f177c1858233005e021429f402f85ce0592013c05d00260bb401381630096066c0d2802f04760012025c309060e08c42ef867d014e) (ReplayFast.packedGroup 6 0x748328fdb047e1e1a00ec023001a0acc021803d01b600d4309803f006e0994059838706c200ca006c02319f6007401480010056047c0288031016602ac20f8057001a014c01791030059015e028803101660f1c00c802d220601b2028ccfb0166011c05586b300a2107c029874d0229014e0598063005e38d2028c01d023d00ae05980ab087900a605980ab00b5007605980ab0022008c07e801d00c900063098b81204641940004005804600141c08379005200ac028817d0041014623085d7018603fc07083ca8027004c908402b800a01c2014c37900220e7c03880d8800b0de4008802b000a0e7c26b8f1701ca0362002c379005611741c08029078200d402680bf02ae0014074805101ca009402c801480a301ac3b7400580ba01440028413142a196406680090ed2176411c400181f60002027c1310001013610b8000808f02c4000403f843e000201ac21d000100ae09a8000805300040038379170204d42e28029016202b400081350052176407f815703360342014c0c3001203fa003c00102ae39dc09a80110052019414982a3000d00a6008805d01c60192003c11b02ea04f40034013897a279a008c00100ce02bc05b80b301b2042400880cb0a32004c230810108aa02143bb82d704122f8a009c0af016e0044309815d01f203a40148013004a1fb46d74013805202bc05b80b301d203e40ab80d9142a00441ac8012805302bc05b80b301f2055c0ae80d9142a146408480110c26032c2d3820b00520d6c0094029800202bc06a85490fda084c1324013802602bc05b8011020a0e541b1801d005200d2009c0af016e02cc06580fe802302bc05b80b30046036450a803f031a00ac00884b11392264437a8086802302bc05b80b30196008c008810901ce02cc06c8a15007e12cc258807901f200543bb8cf30f3205bc00e8bb9014e0a44009403f825600b2015c0af016e02cc01180d9142a00440ab805d09624372011c0670001007605980371cee03ca009cdc91b8e04b4647401188ca11848ea81590201003e07780a306060a24027856e800f386c714849f1ac500066f98001011a175c05d80111bda013403f800f08c2117c69b8f9d1dce0f046bf8df718de001c554400f811a175c05d80111bda008c03f846108be3ff469b8f9d077a3b9c0074001807e00446f6804700fe007405d901b1fa20004054807702420542000c0111bda01fc05d901b007e0074023840b0002008c409812700261614015805f0182111420780531c4d00ae03f80111bda02ec02b4013817600446f6803f003a011c20580130055017e01f801d000200440268023008e001c0f780990142027409385070b0a10e42d8403f80fe00fc06d80111bda03bc220403f809a00fc2ab4057a036338202ac0b309fd00fe0088ded009a01fc063843d088202cc48c4001802237b403f80bb20360444000804700ea338401f8ae3157e015c56c403f802237b403f901b1fa20154023803f062200ac60180578242049c6f04055809a01fc6e78d7501da37442738be8807f03240b68c4c800300446f6804d008e01fc4098091011e026c01f80b30116102c00e85d7024e3784094809f09fe117c2308beb06de037402f8e9b00c2000201fc07f00fa011c04880111bda406c0418075003a3f44093890280230134011807f002202ec02a808d0bae00fc02b806900de061c5da406f92c625a4087896c80d31074034804d068501a605d80f5007e374a02bc03f002202ec02a8cfb00ae03d46e940578022015405d804d008e2ed420e834312c900fe05d804d008e00fc1e380690206015c6f884f11af901a6078830d002202342ec804700fe0c1413f806f077e1cf4114907100d101be023827f0172184c20e802300fe204c85883cb00de03dc1c985a30506041c18b80a5044503de13f8277072500fe046830d0bb200fa078cf53011901ae077806a8023011c00891f31be6050c6f2405380a60072008c41d009a011c0088dd71af6051c6f0839d1ec610640778df109fa37d4274802a8023107402680470022050c6ea839d1ec603bc27e81431baa106420b8dd90c2e139401540c588ae115424e800a80f3036c02c405b887a0192026c0bb0172184c04685d9009a01e42eb8047060e0c140bc827f20e2016c07040818962040a03cc0db01de1d7c14f86df01ed013604685d50172184c05d8081009a036c077875f0ec10136026808d0bb2008c023807f060a0c1c13f8f6f02f20314111806900f1031636d81f88103013404685d50bae02e4309804700fe03c4092822900b704cc230404d81760364023810900fe039c04685d9045602fc02c880d060d008e011804700fe080c2d14023804602e4309808d0baa06042988d0521fa02ec019c00b0efe0d742b340238172184c04685d5008e02ec03f85311a0a03bc39980f50bb243f42eb8023006639f4143856680470c0c102800a802b008c00a805a8087013406080c501be008c00f804316ee036c7ed832680871d2404b804d0182008c1cb81048077010c04040038046005401d857d000501ee01180151b4d013608b809500f632bc01180150ee603140498065087a02cc63f8043009a00fa03dc11700461d2403d4117812e008c1cb8116801b003408e8cb1028632f208ec12d027e388a08cc4bb098600aa062c0c5017e025c011839700ca))) (q (q (ReplayFast.packedGroup 4 0x2a003c003002201040068e9f0caa001c00088b3000a00dc1598167009a024c04b804f02162bfc06d824b010236e419c8119002602d40394011801a117a001c003000201140324003801a117c7fe8379000600443e04003801a117c1bc8ffd0006004607780208007000400188b3000202dc2ec8d3701a1000e006845f06f211847fe8b8101a6009400b84430022036c0014017800222ca008c44301b601ea003c0010c2a005c00d40058022003422f8461000a47cc003400d81ae000600c804d006a00040068381003a2c3c679401d8002003400c804d007e00d41bc83810166007400f80c508c1007e05980470c26117401281c704be002a00ec001001a0e0400f8cf280330074000800d06f20e0402383cb005203bc79d801908c21dcc07487648033007400083cb005203bc79d800d06f20e0405586130bb6115c00c802500960124638810c805300040068379070202cc010401d800200341bc8381016602ac69b8b4301460082006c46501f2117c22a8457000202cc012800d079a00d40268b0f0189003622f845508ae02cc01280ab1a6e2d0c0518014800302cc0558001087a0072000c023001a013403a8001181e00e41b9912500861e6200ec00d006a184c01f8023006e0994026804701560414159803d012a025c06d804318ea) (ReplayFast.packedGroup 2 0xa9c075400f801a117c1bc8ffd00e2001406f815b011219fa005c003019a001c79f800d08be0de47fe80cd000a058c40f8d49001e009a003c003000a3dcc5c080df001a117c011865500021854331816b0af9000e001800500021854008803d000e33cc05b82c7002a175401f8035009a2c3c0e5811304ae)) (q (ReplayFast.packedGroup 1 0x24642ec80070c2a02f466e803a800f000c0068ffd08be001402a8379001e00440058007019e207a008c003000a3dcc00485d90002246402a80df19ba) (ReplayFast.packedGroup 0 0x8003015e02da001c0050002000c00480df00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26291 : (runProg 6 (evenMask 217) (s26291,get4 s26291 0) p26291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h69 h78 h84 h91 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4439,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5323 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5814 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7790,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4637,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1169 71),(R Z5431 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2247,(R (R Z6791 u52 52) u116 116),Z2247,Z2247⟩,Z3500⟩,⟨⟨Z503,(R (R Z4802 u91 91) u102 102),Z503,Z503⟩,⟨(R u93 Z1484 93),Z5594,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2504 u110 110),Z7155,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3776⟩,⟨⟨(R u71 Z742 71),Z5201,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1753 106),Z5696,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2826,(R Z7457 u108 108),Z2826,Z2826⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4479 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),Z5356,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2042,Z5832,Z2042,Z2042⟩,⟨(R u126 Z3302 126),(R (R Z7825 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4663,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R Z5452 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2321 u61 61),Z6853,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3564⟩,⟨⟨Z553,Z4836,Z553,Z553⟩,⟨(R u93 Z1582 93),(R (R Z5624 u107 107) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2560,Z7224,Z2560,Z2560⟩,Z3826⟩,⟨⟨(R u78 Z797 78),Z5239,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1818,(R (R Z5723 u102 102) u107 107),Z1818,Z1818⟩,⟨Z2864,(R (R Z7593 u28 28) u108 108),Z2864,Z2864⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4522 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5383 u107 107),Z1076,Z1076⟩,⟨(R Z2079 u102 102),(R Z5851 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3339,(R (R Z7852 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z367 71),Z4698,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5479 u91 91) u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2412,(R (R Z6881 u52 52) u116 116),Z2412,Z2412⟩,Z3619⟩,⟨⟨(R Z597 u108 108),(R Z4855 u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1650,Z5648,Z1650,Z1650⟩,⟨Z2632,(R Z7268 u108 108),Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u65 Z847 65),(R Z5264 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R Z5739 u102 102),Z1857,Z1857⟩,⟨(R Z2926 u116 116),(R Z7692 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4298⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4598 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1126 u94 94),Z5399,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6739,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3417⟩,⟨⟨Z454,Z4777,Z454,Z454⟩,⟨Z1361,(R (R Z5498 u91 91) u127 127),Z1361,Z1361⟩,⟨(R u46 Z2456 46),(R (R Z7020 u52 52) u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3689⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4882 u127 127),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5676 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2755,(R (R Z7375 u52 52) u116 116),Z2755,Z2755⟩,Z3998⟩,⟨⟨Z895,Z5296,Z895,Z895⟩,⟨(R (R Z1921 u69 69) u102 102),(R (R Z5795 u107 107) u127 127),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7750 u28 28) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4446,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),Z5340,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),Z5818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7796 u52 52) u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z4643,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5436 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2251,(R (R Z6816 u52 52) u116 116),Z2251,Z2251⟩,Z3506⟩,⟨⟨Z515,(R Z4807 u91 91),Z515,Z515⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5599 u102 102) u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩,⟨⟨(R u71 Z749 71),(R Z5210 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5701 u127 127),Z1765,Z1765⟩,⟨Z2833,(R Z7475 u108 108),Z2833,Z2833⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5360,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2052,(R Z5836 u127 127),Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R (R Z7830 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4671 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R (R Z5457 u91 91) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6859 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z561,Z4841,Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5628,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7248 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z803,(R Z5247 u102 102),Z803,Z803⟩,⟨Z1823,(R Z5727 u102 102),Z1823,Z1823⟩,⟨(R Z2876 u127 127),Z7602,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4269 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4531 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5387 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u1 Z389 1),(R Z4706 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5483 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2420,Z6917,Z2420,Z2420⟩,Z3645⟩,⟨⟨(R Z625 u29 29),(R Z4869 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1655 u94 94),(R Z5655 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2661 u116 116),Z7277,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3875⟩,⟨⟨(R u65 Z856 65),(R Z5278 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5745 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),(R (R (R Z7728 u52 52) u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4603 u107 107),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1135 7),Z5404,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2191,Z6750,Z2191,Z2191⟩,Z3428⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4787,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1365 u28 28),(R Z5503 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,(R Z7043 u28 28),Z2463,Z2463⟩,Z3719⟩,⟨⟨(R u7 Z707 7),Z4886,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5680,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2767 u125 125),(R Z7392 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4006 u102 102)⟩,⟨⟨(R u84 Z902 84),Z5305,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,(R Z5799 u107 107),Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R Z7758 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),Z5345,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2016 71),(R Z5822 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7806 u52 52) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4650,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1197,(R (R Z5443 u91 91) u102 102),Z1197,Z1197⟩,⟨Z2261,(R Z6839 u28 28),Z2261,Z2261⟩,Z3528⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4826,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1560,(R Z5606 u102 102),Z1560,Z1560⟩,⟨(R u121 Z2538 121),Z7197,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3801⟩,⟨⟨(R Z779 u14 14),(R Z5215 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1788,Z5705,Z1788,Z1788⟩,⟨Z2842,(R (R Z7486 u52 52) u116 116),Z2842,Z2842⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1051 93),(R Z5365 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2062,Z5840,Z2062,Z2062⟩,⟨Z3319,(R Z7843 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),Z4681,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R (R Z5462 u91 91) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6866,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3579⟩,⟨⟨Z575,Z4845,Z575,Z575⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7252 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3837⟩,⟨⟨(R u1 Z817 1),Z5254,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R Z5731 u102 102) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7625 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4282⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4543 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5391,Z1103,Z1103⟩,⟨(R Z2105 u42 42),Z5869,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3382⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5487 u91 91) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2431,Z6931,Z2431,Z2431⟩,Z3654⟩,⟨⟨(R u78 Z632 78),(R Z4874 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1666 1),(R Z5659 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7287 u108 108),Z2665,Z2665⟩,Z3883⟩,⟨⟨Z873,(R Z5283 u107 107),Z873,Z873⟩,⟨Z1879,(R Z5750 u102 102),Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z7738 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4621,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1145 7),Z5410,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6757,Z2200,Z2200⟩,Z3447⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4792,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1433,(R (R Z5507 u91 91) u127 127),Z1433,Z1433⟩,⟨Z2472,(R Z7078 u108 108),Z2472,Z2472⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z4893 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z5685,Z1715,Z1715⟩,⟨(R u126 Z2800 126),Z7428,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4022⟩,⟨⟨(R u84 Z906 84),Z5310,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1947 u54 54),(R Z5804 u107 107),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3031 57),(R (R Z7763 u28 28) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4469 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1007 84),Z5350,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2022 71),(R Z5827 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7815 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4657,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z5448 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2297 46),(R (R Z6844 u28 28) u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3545⟩,⟨⟨Z547,Z4831,Z547,Z547⟩,⟨Z1572,(R Z5620 u107 107),Z1572,Z1572⟩,⟨(R u121 Z2547 121),(R Z7211 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨(R u78 Z787 78),(R (R Z5221 u91 91) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1814,(R (R Z5718 u102 102) u107 107),Z1814,Z1814⟩,⟨Z2852,(R (R Z7564 u52 52) u116 116),Z2852,Z2852⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1062,(R Z5370 u102 102),Z1062,Z1062⟩,⟨Z2075,(R Z5846 u127 127),Z2075,Z2075⟩,⟨Z3326,(R (R Z7848 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),Z4687,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5475 u91 91) u107 107),Z1235,Z1235⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,Z3614⟩,⟨⟨Z593,(R (R Z4850 u102 102) u107 107),Z593,Z593⟩,⟨Z1640,(R Z5642 u127 127),Z1640,Z1640⟩,⟨(R (R Z2612 u116 116) u122 122),Z7258,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3859⟩,⟨⟨(R u1 Z825 1),(R (R Z5259 u102 102) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1841 u52 52),(R Z5735 u102 102),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2914,(R (R Z7630 u52 52) u116 116),Z2914,Z2914⟩,Z4287⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4551 u102 102) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5395,Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R u65 Z424 65),Z4768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5491 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6953,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3668⟩,⟨⟨(R u78 Z680 78),Z4878,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1677 1),(R Z5672 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7292 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3911⟩,⟨⟨(R Z887 u20 20),Z5289,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R Z5791 u107 107),Z1911,Z1911⟩,⟨(R u121 Z2957 121),(R Z7745 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4630,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5414 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R (R Z6777 u52 52) u116 116),Z2210,Z2210⟩,Z3471⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4796,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u84 Z1438 84),Z5590,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2500,(R Z7132 u28 28),Z2500,Z2500⟩,Z3756⟩,⟨⟨(R u71 Z733 71),(R Z4903 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1740 106),Z5689,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2813 126),(R Z7448 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4034⟩,⟨⟨Z915,(R (R Z5318 u91 91) u107 107),Z915,Z915⟩,⟨(R u7 Z1986 7),(R Z5809 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4427 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4442,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5324 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5815 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7791 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z4638,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1171 71),(R (R Z5432 u91 91) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2248,(R Z6802 u108 108),Z2248,Z2248⟩,Z3501⟩,⟨⟨Z509,(R (R Z4804 u91 91) u107 107),Z509,Z509⟩,⟨(R u93 Z1487 93),Z5595,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7156 u52 52) u116 116),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3778⟩,⟨⟨(R u71 Z745 71),Z5202,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z5697 u127 127),Z1754,Z1754⟩,⟨Z2827,(R Z7470 u108 108),Z2827,Z2827⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4482,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5357,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2044,Z5833,Z2044,Z2044⟩,⟨(R u126 Z3303 126),(R Z7827 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4666,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R (R Z5453 u91 91) u127 127),Z1217,Z1217⟩,⟨Z2332,(R (R Z6854 u52 52) u116 116),Z2332,Z2332⟩,Z3566⟩,⟨⟨Z555,(R Z4837 u127 127),Z555,Z555⟩,⟨(R (R Z1604 u91 91) u127 127),Z5625,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2570,(R (R Z7225 u52 52) u116 116),Z2570,Z2570⟩,Z3827⟩,⟨⟨(R u78 Z798 78),Z5240,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1819,(R (R (R Z5724 u102 102) u107 107) u127 127),Z1819,Z1819⟩,⟨(R Z2872 u127 127),(R Z7594 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4523 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5384 u107 107),Z1077,Z1077⟩,⟨(R Z2080 u102 102),(R Z5852 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3341⟩,⟨⟨(R u71 Z368 71),Z4699,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2413,Z6902,Z2413,Z2413⟩,Z3620⟩,⟨⟨(R Z598 u108 108),(R Z4856 u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1652,(R Z5649 u127 127),Z1652,Z1652⟩,⟨(R Z2634 u52 52),(R Z7274 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩,⟨⟨(R u65 Z849 65),(R Z5266 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5740 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2927 u116 116),(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4299⟩⟩,⟨⟨⟨Z163,(R Z4599 u107 107),Z163,Z163⟩,⟨(R Z1127 u94 94),Z5400,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6743,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3422⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4782,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1362 u28 28),(R Z5500 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2458 46),(R Z7023 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3696⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4883,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5677 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R (R Z7381 u52 52) u116 116),Z2761,Z2761⟩,Z4001⟩,⟨⟨Z897,(R Z5297 u127 127),Z897,Z897⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5796 u107 107),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z3018,(R Z7751 u28 28),Z3018,Z3018⟩,(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4447,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5341 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2010 71),Z5819,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7798,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4645 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R Z5437 u91 91),Z1182,Z1182⟩,⟨Z2252,Z6823,Z2252,Z2252⟩,Z3519⟩,⟨⟨Z519,(R Z4809 u91 91),Z519,Z519⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5600 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z7192 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3786⟩,⟨⟨(R u71 Z751 71),(R (R Z5211 u91 91) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,Z5702,Z1767,Z1767⟩,⟨Z2834,(R (R Z7481 u52 52) u116 116),Z2834,Z2834⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4490,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5361,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2053,(R Z5837 u127 127),Z2053,Z2053⟩,⟨(R Z3315 u127 127),Z7831,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4674,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5458 u91 91) u102 102),Z1222,Z1222⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6861 u52 52) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z564,Z4842,Z564,Z564⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5629,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7249 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3832⟩,⟨⟨Z809,(R Z5249 u107 107),Z809,Z809⟩,⟨Z1825,(R Z5728 u102 102),Z1825,Z1825⟩,⟨(R Z2877 u127 127),(R (R Z7603 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4271 u102 102)⟩⟩,⟨⟨⟨Z87,(R Z4534 u102 102),Z87,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5388 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨(R u1 Z396 1),(R Z4707 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,(R Z5484 u91 91),Z1288,Z1288⟩,⟨Z2423,Z6920,Z2423,Z2423⟩,Z3647⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4870 u107 107),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R Z1656 u94 94),(R Z5656 u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2662 u116 116),(R Z7283 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3880⟩,⟨⟨Z859,(R Z5279 u107 107),Z859,Z859⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5747 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2941 57),(R Z7733 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4614 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1137 7),Z5405,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6753,Z2194,Z2194⟩,Z3430⟩,⟨⟨(R u106 Z476 106),(R Z4788 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1366 u28 28),(R Z5504 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2465 46),Z7046,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3722⟩,⟨⟨(R u7 Z710 7),Z4887,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5681,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2769 u125 125),(R (R (R Z7393 u52 52) u108 108) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u84 Z903 84),Z5307,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z1929 46),(R Z5800 u107 107),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3022 57),(R (R Z7759 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),Z5346,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),Z5824,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R Z7808 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1198,(R (R Z5445 u91 91) u107 107),Z1198,Z1198⟩,⟨Z2262,(R Z6841 u28 28),Z2262,Z2262⟩,Z3530⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4827 u102 102),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1562,(R Z5617 u107 107),Z1562,Z1562⟩,⟨(R u121 Z2541 121),(R Z7198 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨(R Z780 u14 14),(R Z5216 u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1790,(R Z5706 u127 127),Z1790,Z1790⟩,⟨Z2843,(R (R Z7527 u28 28) u108 108),Z2843,Z2843⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),(R Z5366 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2064,(R Z5842 u127 127),Z2064,Z2064⟩,⟨Z3321,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),Z4682,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6867 u52 52) u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3610⟩,⟨⟨Z583,Z4846,Z583,Z583⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7253 u28 28) u108 108),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3841⟩,⟨⟨(R u1 Z819 1),Z5255,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1833,(R Z5732 u102 102),Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7626,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5392,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5870 u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3385⟩,⟨⟨(R u65 Z418 65),Z4723,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5488 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6940,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3656⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4875 u107 107) u127 127),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u1 Z1668 1),(R Z5660 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2719,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2719,Z2719⟩,Z3884⟩,⟨⟨Z881,Z5285,Z881,Z881⟩,⟨Z1893,(R (R Z5752 u102 102) u127 127),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨Z189,Z4622,Z189,Z189⟩,⟨(R u7 Z1146 7),(R Z5411 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2202,(R Z6760 u108 108),Z2202,Z2202⟩,Z3449⟩,⟨⟨(R u106 Z481 106),Z4793,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1434 84),(R (R Z5508 u91 91) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2488,(R Z7103 u108 108),Z2488,Z2488⟩,Z3739⟩,⟨⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,(R Z5686 u127 127),Z1718,Z1718⟩,⟨(R u126 Z2803 126),(R Z7440 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4026⟩,⟨⟨Z907,(R Z5312 u127 127),Z907,Z907⟩,⟨Z1977,(R (R Z5806 u107 107) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4470 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),(R Z5352 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2023 71),Z5829,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7821 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4658,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),(R Z5449 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2300 46),(R Z6845 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3546⟩,⟨⟨Z548,Z4832,Z548,Z548⟩,⟨(R Z1574 u29 29),(R Z5621 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3821⟩,⟨⟨(R u78 Z788 78),Z5235,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1815 u107 107),(R (R Z5719 u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2854,(R Z7588 u28 28),Z2854,Z2854⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4510 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),(R Z5371 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,Z5847,Z2076,Z2076⟩,⟨Z3327,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4690 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5476 u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R (R Z6876 u52 52) u116 116),Z2402,Z2402⟩,Z3615⟩,⟨⟨(R Z594 u108 108),(R Z4851 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1641,Z5644,Z1641,Z1641⟩,⟨Z2613,(R Z7261 u108 108),Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u1 Z827 1),(R Z5260 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1844 u52 52),(R Z5736 u102 102),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2920,(R (R Z7648 u28 28) u108 108),Z2920,Z2920⟩,Z4291⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5396 u127 127),Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5493 u91 91) u127 127),Z1352,Z1352⟩,⟨(R (R Z2453 u107 107) u127 127),Z6976,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3670⟩,⟨⟨(R u78 Z683 78),Z4879,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),(R Z5673 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7302,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u84 Z891 84),Z5290,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1914,(R Z5792 u107 107),Z1914,Z1914⟩,⟨(R u121 Z2961 121),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4631,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5415,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,(R Z6783 u28 28),Z2212,Z2212⟩,Z3472⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4797,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1439,Z5591,Z1439,Z1439⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7133 u28 28) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3757⟩,⟨⟨(R u71 Z736 71),Z5196,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5690,Z1741,Z1741⟩,⟨(R u126 Z2816 126),(R (R Z7449 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4038⟩,⟨⟨Z917,(R Z5319 u91 91),Z917,Z917⟩,⟨(R u7 Z1987 7),(R (R Z5810 u107 107) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7778 u108 108),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R Z4433 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5325 u91 91),Z943,Z943⟩,⟨(R u7 Z1996 7),(R (R Z5816 u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7792 u52 52) u108 108) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4639,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1172 71),(R (R Z5434 u91 91) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2249,(R Z6814 u108 108),Z2249,Z2249⟩,Z3503⟩,⟨⟨Z512,(R Z4805 u91 91),Z512,Z512⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5596,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2507,(R Z7167 u108 108),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u71 Z746 71),Z5204,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1758 106),Z5698,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2830,Z7471,Z2830,Z2830⟩,Z4203⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4483,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5358,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2047,(R Z5834 u127 127),Z2047,Z2047⟩,⟨(R u126 Z3304 126),(R (R (R Z7828 u52 52) u108 108) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4667,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2336,Z6856,Z2336,Z2336⟩,Z3568⟩,⟨⟨Z557,(R Z4838 u102 102),Z557,Z557⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7241,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨(R u78 Z799 78),Z5241,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1820,(R Z5725 u102 102),Z1820,Z1820⟩,⟨(R Z2873 u127 127),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4525 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5385 u107 107),Z1088,Z1088⟩,⟨Z2081,Z5855,Z2081,Z2081⟩,Z3351⟩,⟨⟨(R u71 Z369 71),Z4702,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R Z5481 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2415,(R Z6913 u108 108),Z2415,Z2415⟩,Z3635⟩,⟨⟨Z599,(R Z4857 u102 102),Z599,Z599⟩,⟨(R Z1653 u94 94),(R Z5651 u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2635 u52 52),Z7275,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R u65 Z851 65),(R (R Z5267 u102 102) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u108 108),(R Z5741 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2929 u116 116),(R (R Z7716 u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4303⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4601 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1128 u94 94),Z5401,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6744 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R u78 Z467 78),(R Z4784 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1363 u28 28),(R Z5501 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2459,(R (R Z7025 u52 52) u116 116),Z2459,Z2459⟩,Z3706⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4884,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5678 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,Z7387,Z2764,Z2764⟩,Z4002⟩,⟨⟨Z899,Z5300,Z899,Z899⟩,⟨Z1925,(R Z5797 u107 107),Z1925,Z1925⟩,⟨(R u57 Z3019 57),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4450,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5343 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2012 71),Z5820,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7799 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4646 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R Z5439 u91 91),Z1184,Z1184⟩,⟨Z2259,(R Z6835 u108 108),Z2259,Z2259⟩,Z3521⟩,⟨⟨(R Z540 u91 91),(R Z4811 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1553,(R Z5601 u102 102),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z7193,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩,⟨⟨Z758,(R (R Z5213 u91 91) u107 107),Z758,Z758⟩,⟨Z1773,Z5703,Z1773,Z1773⟩,⟨Z2836,(R Z7483 u108 108),Z2836,Z2836⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4494,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5362 u127 127),Z1023,Z1023⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨Z3317,(R (R Z7835 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),Z4675,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5460 u91 91) u102 102),Z1223,Z1223⟩,⟨(R (R Z2345 u110 110) u125 125),Z6864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R Z569 u28 28),Z4843,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5630,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2596,(R Z7250 u28 28),Z2596,Z2596⟩,Z3833⟩,⟨⟨Z811,Z5250,Z811,Z811⟩,⟨Z1827,(R Z5729 u102 102),Z1827,Z1827⟩,⟨Z2878,Z7615,Z2878,Z2878⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4535 u102 102),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5389 u107 107) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),(R Z5867 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3357⟩,⟨⟨(R u1 Z398 1),Z4714,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5485 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2426,Z6926,Z2426,Z2426⟩,Z3649⟩,⟨⟨(R u78 Z629 78),(R Z4872 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1658 u94 94),(R Z5657 u102 102),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2663 u116 116),(R (R Z7285 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3881⟩,⟨⟨Z864,(R Z5280 u107 107),Z864,Z864⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5748 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2945 57),(R Z7734 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4615 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1139 7),(R Z5407 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6754 u28 28),Z2196,Z2196⟩,Z3433⟩,⟨⟨(R u78 Z477 78),(R Z4790 u107 107),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1431 84),(R (R Z5505 u91 91) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2467 46),(R Z7049 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3733⟩,⟨⟨(R u7 Z713 7),(R Z4888 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5683,Z1706,Z1706⟩,⟨(R Z2770 u125 125),(R Z7419 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4017⟩,⟨⟨(R u84 Z904 84),Z5308,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z1933 46),(R (R Z5801 u107 107) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3029 57),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),Z5348,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),Z5825,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R (R Z7810 u52 52) u116 116),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z5446 u91 91),Z1202,Z1202⟩,⟨Z2295,(R Z6842 u28 28),Z2295,Z2295⟩,Z3531⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4829 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1563,(R Z5618 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R (R Z7200 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R Z782 u14 14),(R Z5218 u91 91),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1794,(R Z5707 u127 127),Z1794,Z1794⟩,⟨Z2848,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2848,Z2848⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4502,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R Z5367 u102 102),Z1056,Z1056⟩,⟨Z2073,Z5843,Z2073,Z2073⟩,⟨Z3323,(R (R Z7846 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z344 7),Z4683,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5473 u91 91) u107 107),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6872 u52 52) u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3611⟩,⟨⟨Z584,Z4847,Z584,Z584⟩,⟨Z1638,Z5635,Z1638,Z1638⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7254 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3854⟩,⟨⟨(R u1 Z821 1),Z5256,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1836,(R Z5733 u102 102),Z1836,Z1836⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7627 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4285⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4547 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5393,Z1108,Z1108⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5871 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3386⟩,⟨⟨(R u65 Z421 65),(R Z4730 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5489 u91 91),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2449 u107 107),Z6941,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3658⟩,⟨⟨(R u93 Z644 93),Z4876,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),(R Z5661 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,(R Z7289 u108 108),Z2732,Z2732⟩,Z3885⟩,⟨⟨Z882,Z5286,Z882,Z882⟩,⟨Z1894,(R Z5789 u107 107),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z7741 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4326 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4623,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5412,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z6761,Z2204,Z2204⟩,Z3469⟩,⟨⟨(R u106 Z482 106),Z4794,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1435 84),(R Z5587 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2489,Z7112,Z2489,Z2489⟩,Z3746⟩,⟨⟨(R u7 Z723 7),Z4899,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5687,Z1724,Z1724⟩,⟨(R u126 Z2807 126),(R Z7444 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4030⟩,⟨⟨Z909,(R Z5315 u91 91),Z909,Z909⟩,⟨(R u7 Z1981 7),(R Z5807 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R (R Z7765 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4477 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),(R Z5354 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7823 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4659,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),(R Z5450 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2304 46),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3548⟩,⟨⟨Z550,Z4833,Z550,Z550⟩,⟨(R Z1579 u29 29),(R Z5622 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2550 121),Z7220,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩,⟨⟨(R u78 Z795 78),(R Z5236 u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1816 u107 107),(R (R Z5720 u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2855,(R Z7590 u28 28),Z2855,Z2855⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4518 u102 102) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),(R (R Z5372 u102 102) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2077 u102 102),Z5848,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3333,(R Z7850 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z364 71),(R Z4691 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R (R Z5477 u91 91) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2404,(R Z6878 u108 108),Z2404,Z2404⟩,Z3616⟩,⟨⟨(R Z595 u108 108),(R Z4852 u102 102),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1642,Z5645,Z1642,Z1642⟩,⟨Z2626,Z7262,Z2626,Z2626⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5261 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R (R Z5737 u102 102) u127 127),Z1845,Z1845⟩,⟨Z2924,Z7661,Z2924,Z2924⟩,Z4294⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4591 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5397,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2171 106),Z6733,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3413⟩,⟨⟨Z440,(R Z4773 u102 102),Z440,Z440⟩,⟨Z1355,(R Z5494 u91 91),Z1355,Z1355⟩,⟨Z2454,(R (R Z6997 u28 28) u108 108),Z2454,Z2454⟩,Z3671⟩,⟨⟨(R u78 Z689 78),Z4880,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),(R Z5674 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7337,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3947⟩,⟨⟨(R u84 Z892 84),(R Z5291 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5793 u107 107),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u121 Z2962 121),(R Z7747 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4339 u91 91)⟩⟩,⟨⟨⟨Z247,Z4634,Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5416 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,(R Z6789 u108 108),Z2213,Z2213⟩,Z3495⟩,⟨⟨(R u106 Z486 106),(R Z4798 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1440 84),Z5592,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7141 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3763⟩,⟨⟨(R u71 Z739 71),(R Z5197 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1746 106),Z5691,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2821 u102 102),(R Z7450 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z4042⟩,⟨⟨Z932,(R Z5320 u91 91),Z932,Z932⟩,⟨(R u7 Z1990 7),(R Z5812 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7779,Z3071,Z3071⟩,(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4445,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z944 84),(R (R Z5326 u91 91) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1997 7),Z5817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3104,(R Z7793 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4642,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z1174 71),(R Z5435 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z6815,Z2250,Z2250⟩,Z3505⟩,⟨⟨Z514,(R Z4806 u91 91),Z514,Z514⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5597 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7178 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u71 Z748 71),(R Z5207 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u102 102),Z5699,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2831,(R (R Z7472 u52 52) u116 116),Z2831,Z2831⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4485,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5359,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2049,Z5835,Z2049,Z2049⟩,⟨(R u126 Z3305 126),(R Z7829 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4670 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R (R Z5456 u91 91) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2339,Z6858,Z2339,Z2339⟩,Z3569⟩,⟨⟨Z559,(R Z4840 u107 107),Z559,Z559⟩,⟨Z1614,Z5627,Z1614,Z1614⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7244 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u78 Z800 78),Z5243,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1822,(R Z5726 u102 102),Z1822,Z1822⟩,⟨(R Z2875 u127 127),(R Z7601 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4267⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4527 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R Z5386 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2082 u102 102),(R Z5861 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3352⟩,⟨⟨(R u71 Z370 71),Z4703,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5482 u91 91),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2417,(R (R Z6915 u52 52) u116 116),Z2417,Z2417⟩,Z3642⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4868 u107 107),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1654 u94 94),(R (R Z5654 u102 102) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2660 u116 116),(R (R Z7276 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R Z5277 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u116 116),(R (R Z5742 u102 102) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2930 u116 116),(R (R Z7725 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4306⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4602 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5402 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2190,Z6749,Z2190,Z2190⟩,Z3427⟩,⟨⟨(R u106 Z470 106),Z4786,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1364 u28 28),(R (R Z5502 u91 91) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,Z7038,Z2461,Z2461⟩,Z3716⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4885,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5679 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2766 u125 125),(R (R Z7390 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4003⟩,⟨⟨(R u84 Z901 84),(R Z5302 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u46 Z1926 46),(R Z5798 u107 107),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3020 57),(R (R Z7755 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),Z5344,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7801 u52 52) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4649,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,(R Z5440 u91 91),Z1196,Z1196⟩,⟨Z2260,(R (R Z6837 u52 52) u116 116),Z2260,Z2260⟩,Z3527⟩,⟨⟨(R Z541 u107 107),(R (R Z4812 u91 91) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1558,(R Z5602 u102 102),Z1558,Z1558⟩,⟨(R u121 Z2535 121),Z7195,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩,⟨⟨Z777,(R Z5214 u91 91),Z777,Z777⟩,⟨Z1787,(R Z5704 u127 127),Z1787,Z1787⟩,⟨Z2839,(R (R (R Z7484 u52 52) u108 108) u116 116),Z2839,Z2839⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R (R Z5364 u102 102) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2061,Z5839,Z2061,Z2061⟩,⟨Z3318,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),Z4679,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R (R Z5461 u91 91) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6865 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z573,Z4844,Z573,Z573⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5631 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2605,(R Z7251 u28 28),Z2605,Z2605⟩,Z3835⟩,⟨⟨(R u1 Z814 1),Z5251,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z5730 u102 102),Z1829,Z1829⟩,⟨Z2888,(R (R Z7616 u52 52) u116 116),Z2888,Z2888⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4539 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5390,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z5868 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373⟩,⟨⟨(R u1 Z402 1),Z4715,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5486 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R (R Z6930 u52 52) u116 116),Z2429,Z2429⟩,Z3651⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4873 u107 107),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u1 Z1663 1),(R Z5658 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z7286,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3882⟩,⟨⟨Z869,(R Z5281 u107 107),Z869,Z869⟩,⟨Z1871,(R (R Z5749 u102 102) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4618 u107 107) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1141 7),Z5408,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6755,Z2198,Z2198⟩,Z3441⟩,⟨⟨(R u78 Z478 78),Z4791,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1432,(R Z5506 u91 91),Z1432,Z1432⟩,⟨(R u46 Z2469 46),Z7050,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3735⟩,⟨⟨(R u7 Z714 7),Z4892,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5684,Z1712,Z1712⟩,⟨(R Z2771 u125 125),Z7420,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4018⟩,⟨⟨(R u84 Z905 84),(R Z5309 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u46 Z1935 46),(R Z5802 u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3030 57),(R Z7762 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4466 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),Z5349,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2021 71),Z5826,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),Z4655,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z5447 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2296 46),(R Z6843 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3534⟩,⟨⟨Z546,Z4830,Z546,Z546⟩,⟨Z1571,(R Z5619 u107 107),Z1571,Z1571⟩,⟨(R u121 Z2544 121),Z7208,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩,⟨⟨(R u78 Z785 78),(R Z5219 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1813 u107 107),(R (R Z5717 u102 102) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2851,(R (R Z7550 u52 52) u116 116),Z2851,Z2851⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4503,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),(R Z5369 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2074,Z5845,Z2074,Z2074⟩,⟨Z3325,Z7847,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),Z4686,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,(R (R Z5474 u91 91) u107 107),Z1232,Z1232⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),(R Z6874 u108 108),(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,Z3613⟩,⟨⟨Z586,(R Z4848 u127 127),Z586,Z586⟩,⟨Z1639,(R Z5637 u127 127),Z1639,Z1639⟩,⟨(R Z2611 u122 122),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),(R Z5257 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),(R Z5734 u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7628 u52 52) u108 108) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4550 u102 102) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z5394,Z1112,Z1112⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5872 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3388⟩,⟨⟨(R u65 Z422 65),(R Z4731 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5490 u91 91),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6944 u52 52) u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3665⟩,⟨⟨(R u78 Z679 78),Z4877,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1675 1),(R (R Z5662 u102 102) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,(R (R Z7290 u52 52) u116 116),Z2735,Z2735⟩,Z3886⟩,⟨⟨Z884,Z5288,Z884,Z884⟩,⟨Z1908,(R Z5790 u107 107),Z1908,Z1908⟩,⟨(R u121 Z2956 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4327 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4627,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5413,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R (R Z6762 u52 52) u116 116),Z2207,Z2207⟩,Z3470⟩,⟨⟨(R u78 Z483 78),Z4795,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1437 84),(R Z5589 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2490,(R Z7128 u28 28),Z2490,Z2490⟩,Z3754⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u42 42),Z5688,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2809 126),(R Z7447 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4031⟩,⟨⟨Z910,(R (R Z5316 u91 91) u102 102),Z910,Z910⟩,⟨(R u7 Z1984 7),(R Z5808 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4426 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4478 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),Z5355,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2041,(R Z5831 u127 127),Z2041,Z2041⟩,⟨(R u126 Z3301 126),Z7824,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4662,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5451 u91 91),Z1210,Z1210⟩,⟨Z2310,(R Z6852 u108 108),Z2310,Z2310⟩,Z3563⟩,⟨⟨Z551,Z4835,Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z5623 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2551 121),(R Z7223 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩,⟨⟨(R u78 Z796 78),(R Z5238 u107 107),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1817 u107 107),(R (R Z5721 u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,(R Z7592 u28 28),Z2863,Z2863⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4519 u102 102) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u69 69),(R Z5382 u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2078 u102 102),(R Z5849 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3335,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z365 71),Z4695,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R (R Z5478 u91 91) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2407,(R (R (R Z6879 u52 52) u108 108) u116 116),Z2407,Z2407⟩,Z3617⟩,⟨⟨(R Z596 u108 108),(R Z4853 u102 102),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1649,(R Z5646 u127 127),Z1649,Z1649⟩,⟨Z2629,(R (R Z7263 u52 52) u116 116),Z2629,Z2629⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5262 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z5738 u102 102),Z1848,Z1848⟩,⟨(R Z2925 u116 116),(R Z7674 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4295⟩⟩,⟨⟨⟨Z141,(R Z4594 u107 107),Z141,Z141⟩,⟨(R Z1124 u94 94),Z5398,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6738 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z443,Z4776,Z443,Z443⟩,⟨Z1358,(R Z5496 u91 91),Z1358,Z1358⟩,⟨(R u46 Z2455 46),(R Z7005 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3672⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4881,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5675 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7358 u28 28) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3990 u91 91)⟩,⟨⟨(R u84 Z894 84),Z5294,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5794 u107 107),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R u121 Z2963 121),(R Z7749 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4635,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5417 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2214,Z6790,Z2214,Z2214⟩,Z3498⟩,⟨⟨Z493,(R Z4801 u91 91),Z493,Z493⟩,⟨(R Z1443 u91 91),Z5593,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7154 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3775⟩,⟨⟨(R u71 Z740 71),Z5200,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1752 106),(R Z5692 u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2825,Z2825⟩,(R Z4046 u127 127)⟩,⟨⟨Z935,(R Z5321 u91 91),Z935,Z935⟩,⟨(R u7 Z1992 7),(R (R Z5813 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7780 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4438⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26291 ok26291)
