import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31029 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 819754097556504628) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 9150449837458353291292) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 963886874261880904) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317645164718) (lf 8560262110191096102934) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136398098442) (lf 105562176700480) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 1116987273641672748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898653840) (lf 936845487368699952) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958525) (lf 7969786166841337839658) (lf 958525) (lf 958525))) (node (node (lf 46732801187861) (lf 1117024658043895920) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1116991671688183860) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 7674701293364533772296) (lf 66526426865737) (lf 66526426865737)) (lf 3408201)) (node (node (lf 85231410240267290920763402) (lf 7896125281440327368728) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 7896071256936496496698) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024067) (lf 7231916387398939181068) (lf 6913024067) (lf 6913024067)) (lf 3539325))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 6715425585324827770924) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 963882476483821644) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124957392) (lf 7305658340891777351716) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187975) (lf 126452897726536) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 7084387492795500675124) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 6493920521460625080328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 8560262124484747264048) (lf 3227913) (lf 3227913))) (node (node (lf 6641530511650192507012) (lf 8486276976612030644248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532535) (lf 864791188845625398) (lf 532535) (lf 532535)) (node (lf 136904298930329) (lf 8191291192222633558024) (lf 136904298930329) (lf 136904298930329)) (lf 3490133)) (node (node (lf 10537312397) (lf 1035911484024766488) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 954865381624414266) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 8781650055176219508748) (lf 135805726957799) (lf 135805726957799)) (lf 837753097467133963))) (node (node (node (lf 13221666949) (lf 963870384875814966) (lf 13221666949) (lf 13221666949)) (node (lf 401445) (lf 8264961094718503436332) (lf 401445) (lf 401445)) (node (lf 13758931085) (lf 8855473099850629562452) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 7969930278730879074340) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 8486367063997741006900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 8559964864919107715080) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 8560181070686570725444) (lf 3440925) (lf 3440925))) (node (node (lf 118208171548823) (lf 7084369463003828371480) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576050203) (lf 1116992771199664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 1745053) (lf 7453151215494289850380) (lf 1745053) (lf 1745053)) (lf 3473761)) (node (node (lf 12819095703) (lf 8486276978811053899804) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1035933474257174592) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 7674737328758622568468) (lf 7584161895) (lf 7584161895)) (lf 1116976279532273688))) (node (node (node (lf 79174032212100) (lf 918836583665713163) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758563) (lf 8486367059599694495788) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 1117024657037197402) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 8781505954281794551846) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 123151745499147) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 8855355988668131672116) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7305658325498614562824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3359035) (lf 8781623070961850581072) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 7822284261949826400280) (lf 10268893333) (lf 10268893333)) (node (lf 4362575917) (lf 8486466144289054965814) (lf 4362575917) (lf 4362575917)) (node (lf 122609909481630) (lf 7010456379322219577356) (lf 122609909481630) (lf 122609909481630)) (lf 3252619)) (node (node (lf 15100747921) (lf 819740898920677404) (lf 15100747921) (lf 15100747921)) (node (lf 44535120453701) (lf 8855401031261475225664) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 8560081966206000955414) (lf 15973564586) (lf 15973564586)) (lf 1035913683047514123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790093830291508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 9150503880653881835548) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485877828) (lf 117653784674376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856913489) (lf 8560036932408750424090) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6346382602072256233604) (lf 1035933476472012864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 9150666019036560490540) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 7674701315354766327856) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108257235091) (lf 702645109585575960) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 8855473082258443518004) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 7453367386077380771848) (lf 53332287234073) (lf 53332287234073)) (lf 3195211)) (node (node (lf 837755303000948874) (lf 8855355973274968883224) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 864796144299262110) (lf 9150449853951027707962) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1900708) (lf 8560081960708442816524) (lf 1900708) (lf 1900708)) (lf 3441023))) (node (node (node (lf 1089541) (lf 1080962875676033076) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 7527082324569524437036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1080976068271882316) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506722107568) (lf 8560036937906308562980) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1302667) (lf 136348770959432) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 7896044232040197341236) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 7969660047360073564168) (lf 14295916741) (lf 14295916741)) (node (lf 3211535) (lf 7674728344649111994430) (lf 3211535) (lf 3211535))) (node (node (lf 7822230220957683957892) (lf 6862999526919656341528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991287) (lf 864791190053584950) (lf 991287) (lf 991287)) (node (lf 1117012018962530456) (lf 8560262102494514708488) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3473751)) (node (node (lf 2080595991) (lf 9150593950447406153752) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1035930175722438714) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7969669061156398088212) (lf 128108608413863) (lf 128108608413863)) (lf 918817891967762443))) (node (node (node (lf 319495) (lf 1008906381149601846) (lf 319495) (lf 319495)) (node (lf 401417) (lf 7084387488397454164012) (lf 401417) (lf 401417)) (node (lf 5436465223) (lf 1080981565830021206) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 7010555472807673069606) (lf 958517) (lf 958517))) (node (node (lf 1187981) (lf 1117009264881107028) (lf 1187981) (lf 1187981)) (node (lf 1080969475564880016) (lf 954862082686779444) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038389123694614) (lf 7969687068957837836296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195179) (lf 8560226106682844512324) (lf 3195179) (lf 3195179))) (node (node (lf 6715326495144419672198) (lf 7896026202248525037592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584825526706189451290) (lf 8265060179407863906358) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690034775) (lf 8559955859918876213260) (lf 53332690034775) (lf 53332690034775)) (lf 3424615)) (node (node (lf 12953313437) (lf 7084360458003596869660) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 8191327227616722354196) (lf 66528037642313) (lf 66528037642313)) (lf 819740897712504843))) (node (node (node (lf 106507) (lf 1035930175722176523) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1008900880974020652) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 9150666050922397696102) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 7674737338654227218470) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 136347495645195) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 8560036922513145774088) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522875) (lf 8781695132953935151192) (lf 3522875) (lf 3522875))) (node (node (lf 14563877015) (lf 8486367048604578218008) (lf 14563877015) (lf 14563877015)) (node (lf 4094009373) (lf 1035927976699183158) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818520) (lf 6125057699778824273932) (lf 193520556818520) (lf 193520556818520)) (lf 3449251)) (node (node (lf 1008893188419813520) (lf 8486322014807327686684) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 48933703852103) (lf 1080969471202115648) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584194605) (lf 8560145016600784257046) (lf 7584194605) (lf 7584194605)) (lf 819749693805658123)))) (node (node (node (node (lf 1335429) (lf 918833285130780683) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 8486466129995403804700) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175202411205714526218) (lf 131948912263240) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454063665) (lf 7969849208440028119066) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980775231620) (lf 1116998269764829248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 7527091336166825705524) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 7231754255613330292744) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 7674728336952530599984) (lf 3260675) (lf 3260675))) (node (node (lf 99516339658901) (lf 8486204919017992585240) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 837769591081353270) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 8560172030501967134728) (lf 136903762043093) (lf 136903762043093)) (lf 3490125)) (node (node (lf 1279055281468424212) (lf 8265096191712208519192) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592317) (lf 1008908577555415098) (lf 4362592317) (lf 4362592317)) (node (lf 1892455) (lf 8191210129628363997196) (lf 1892455) (lf 1892455)) (lf 702645113813434392))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8486313016404165951532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 8855473095452583051340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 7305703376888051138596) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1008918473160097803) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 8855274923874838855732) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 6124994647185017716744) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 8191246185913173721150) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 7822230218754297856024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434201) (lf 9150449851752004452406) (lf 434201) (lf 434201)) (node (lf 1558297154224275482) (lf 5682263784414951669772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440987)) (node (node (lf 6375858207) (lf 6641602571436743295004) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 8855473085556978401338) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996358) (lf 8560036929110215540756) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 963853888912556043))) (node (node (node (lf 1368199) (lf 1080963975187660854) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 8264979109117012951084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 9150593984532266614870) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 117653784674315) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1035926877187407924) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 7305649318299359805448) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457325) (lf 8560226107782356140102) (lf 3457325) (lf 3457325))) (node (node (lf 7896026205551422750854) (lf 8855256894083166552088) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 7896161326730020814902) (lf 104466155454618) (lf 104466155454618)) (node (lf 6376087631) (lf 7231799293808627335180) (lf 6376087631) (lf 6376087631)) (lf 3375473)) (node (node (lf 15101075615) (lf 7896017197248293535772) (lf 15101075615) (lf 15101075615)) (node (lf 127007486173379) (lf 954868680159297600) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145191) (lf 8560027923010472411158) (lf 16175145191) (lf 16175145191)) (lf 85770967253020))) (node (node (node (lf 1155211) (lf 105562176553024) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 9150503889449974857772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 792710508083281932) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121032793) (lf 8781541983078813581350) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161240211) (lf 1080987063388209163) (lf 14161240211) (lf 14161240211)) (node (lf 12148162724) (lf 963869282344288308) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769431) (lf 7231916385199915925512) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 119307280490633) (lf 954846689523990552) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 8855446061760190873654) (lf 4228341815) (lf 4228341815)) (node (lf 15101321433) (lf 7674593209172499939340) (lf 15101321433) (lf 15101321433)) (lf 3187075)) (node (node (lf 1008911880117485712) (lf 7822257242551085383708) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 48933166964745) (lf 9150593972437638709312) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143398363182) (lf 7969876227838769135638) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94562832187403)))) (node (node (node (node (lf 1597575) (lf 963869282075574283) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 8486511165991677591580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980291) (lf 1117019159478976584) (lf 13758980291) (lf 13758980291)) (node (lf 13577312604388730732592) (lf 8191327230915257237530) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 253963) (lf 117656804573256) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 8264961099116549947444) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 8559919828922833928200) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 8560181059691454447664) (lf 3514795) (lf 3514795))) (node (node (lf 117110136316053) (lf 774702703623634968) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362526773) (lf 8264979114614571089974) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043033) (lf 8560181037701221892104) (lf 136903762043033) (lf 136903762043033)) (lf 3375445)) (node (node (lf 10537361557) (lf 8265105198911463276568) (lf 10537361557) (lf 10537361557)) (node (lf 12953567408) (lf 8486421110491804434490) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 8781541968785162420236) (lf 61029808136231) (lf 61029808136231)) (lf 810731505138958360))) (node (node (node (lf 10000375941) (lf 100064618414134) (lf 10000375941) (lf 10000375941)) (node (lf 401447) (lf 819749695013699628) (lf 401447) (lf 401447)) (node (lf 114912724082829) (lf 9150548947436481200212) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7969849213937586257956) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 7305586267904576503816) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 8560262132181328658494) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279781031942) (lf 8486313005409049673752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 991297) (lf 100061598515254) (lf 991297) (lf 991297)) (node (lf 1843413) (lf 6493920523659648335884) (lf 1843413) (lf 1843413)) (lf 3318163)) (node (node (lf 1826975) (lf 774704902646890524) (lf 1826975) (lf 1826975)) (node (lf 14295867589) (lf 954868679756546112) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720617126) (lf 7969849205141493235732) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008889885857349643))) (node (node (node (lf 4899151881) (lf 1116992771199516683) (lf 4899151881) (lf 4899151881)) (node (lf 102815948431523) (lf 7822284272944942678060) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 1080987063388209242) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 7305766428382346068006) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 1035945568885194763) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 7896125296833490157620) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 8560027915313891016712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3424565) (lf 8191291228506517274698) (lf 3424565) (lf 3424565))) (node (node (lf 5972893719) (lf 8486340027006813945880) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 8855392018564662329398) (lf 4094124085) (lf 4094124085)) (node (lf 1008928926440472734) (lf 8781325796003048243212) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3482023)) (node (node (lf 12953297041) (lf 8855247889082935050268) (lf 12953297041) (lf 12953297041)) (node (lf 1035941177349128326) (lf 9150539929242110165056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 7969741119849947774998) (lf 136355549880550) (lf 136355549880550)) (lf 963856091224653852))) (node (node (node (lf 1155085) (lf 954868683447631936) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 999876090942701580) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712122600) (lf 8191327237512327004198) (lf 16712122600) (lf 16712122600))) (node (node (lf 29139004497941) (lf 1080990363466727526) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 9150548929844295155764) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 8560081958509419560968) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 32437673631771) (lf 1035911484024619032) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405487) (lf 9150666024534118629430) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272273) (lf 7305676342096147333132) (lf 15101272273) (lf 15101272273)) (lf 3416479)) (node (node (lf 11208532131) (lf 9150422815860589019164) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 954875276826345544) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 7674755344256643710998) (lf 132507192058063) (lf 132507192058063)) (lf 1035922479140667403))))) (node (node (node (node (node (lf 548875) (lf 837768495797583924) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1008892084880998428) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1008922871206674504) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 8560289131788860375062) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 105559156588555) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470564) (lf 9150593961442522431532) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 1044931878425788464) (lf 1728595) (lf 1728595)) (node (lf 892989) (lf 7674728333653995716650) (lf 892989) (lf 892989))) (node (node (lf 83417800140907063963435012) (lf 6346382606463792283672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 8486511179185817124916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972287513) (lf 7969849198544423469064) (lf 48933972287513) (lf 48933972287513)) (lf 3424585)) (node (node (lf 102815008792731) (lf 918817892907712536) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 864793389076840506) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024035) (lf 7305703363693911605260) (lf 6913024035) (lf 6913024035)) (lf 3359103))) (node (node (node (lf 1597587) (lf 1008905281906409524) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 6862999537914772619308) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 8486466156383682871372) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124957360) (lf 7674593222366639472676) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302673) (lf 126450682888203) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 837768491569725492) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486509076) (lf 7231790284410349322248) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178765) (lf 8781623053369664536624) (lf 3178765) (lf 3178765))) (node (node (lf 7822122132367603810436) (lf 8855211858086892765208) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 7527136373262611120182) (lf 4362526745) (lf 4362526745)) (node (lf 1117015867454570708) (lf 8560226073697495678984) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3539285)) (node (node (lf 1286293) (lf 1116976278525394968) (lf 1286293) (lf 1286293)) (node (lf 13624713411) (lf 8486457139288823463994) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 6124994653782087483412) (lf 131407277777095) (lf 131407277777095)) (lf 864774700399067160))) (node (node (node (lf 13221798021) (lf 963870381587218443) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 8486322023603420708908) (lf 3288637449) (lf 3288637449)) (node (lf 936861435992506508) (lf 9150621005030519259220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16510501042) (lf 8191327236412815376420) (lf 16510501042) (lf 16510501042))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 8855301945472603127860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151174) (lf 8781325793804024987656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490077) (lf 7969903274725300846660) (lf 3490077) (lf 3490077))) (node (node (lf 118209782161559) (lf 819738699897421848) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455804051498) (lf 7822338321638029361206) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1679517) (lf 7674512144379207122956) (lf 1679517) (lf 1679517)) (lf 3490145)) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1080969471201968192) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 7969885233938512265236) (lf 66527500755017) (lf 66527500755017)) (lf 1116976278524854283))) (node (node (node (lf 83572078723204) (lf 963872583899070522) (lf 83572078723204) (lf 83572078723204)) (node (lf 6862972516324592599178) (lf 8855301941074556616748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 8855473106447699329120) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 7305793449980110340134) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 126450683035659) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 9150503893848021368884) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 7674593206973476683784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391803) (lf 8560289163674697580624) (lf 3391803) (lf 3391803))) (node (node (lf 84122774184073) (lf 7896071238244798824472) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 8855401025763917086774) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 15101075609) (lf 7822239228152575868956) (lf 15101075609) (lf 15101075609)) (node (lf 48933166964805) (lf 9150548936441364922432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1654954) (lf 7305766419586253045782) (lf 1654954) (lf 1654954)) (lf 1116978478555529244)))) (node (node (node (node (lf 1106053) (lf 98965106786356) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 8486457122796149047324) (lf 99517413499043) (lf 99517413499043)) (node (lf 99135754527523827993837576) (lf 1008923970718318664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129856913457) (lf 8191147086930162090010) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7526974222789667537028) (lf 1035933474257109003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 6863008549512073887796) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 6051162634893771505672) (lf 14430150867) (lf 14430150867)) (node (lf 210014640652350) (lf 7969849220534656024624) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339626131) (lf 7822122132363240767512) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 7674728314962298044424) (lf 66526963769369) (lf 66526963769369)) (lf 3375437)) (node (node (lf 837756402512576650) (lf 9150503878454858579992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144030826654) (lf 918836583665827898) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15570862244) (lf 7305766414088694906892) (lf 15570862244) (lf 15570862244)) (lf 3473791))) (node (node (node (lf 872488965) (lf 1080962874132037643) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 7896017206044386557996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 1117004865827717196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974965) (lf 7969759141945038684196) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 954875276826345483) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 837768492777685044) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8191020976244990836744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 7969876249829001691198) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957885309060) (lf 7084360455804573614104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532533) (lf 8265006136212335362102) (lf 532533) (lf 532533)) (node (lf 1117015867454570648) (lf 8781623031379431981064) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3490135)) (node (node (lf 4228112411) (lf 8855473066865280729112) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1116994970223067194) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 7305649324896429572116) (lf 135805726941351) (lf 135805726941351)) (lf 954846692946640920))) (node (node (node (lf 581639) (lf 1008906378532012043) (lf 581639) (lf 581639)) (node (lf 860209) (lf 837764093523214380) (lf 860209) (lf 860209)) (node (lf 7449747535) (lf 1117010363385856086) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7231916401692590342182) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1117009263874179083) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 963869282075738164) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441748167) (lf 8191047997842755108872) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326251) (lf 8560262135479863541828) (lf 3326251) (lf 3326251))) (node (node (lf 7895918115861830975622) (lf 819738701105381400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276715) (lf 8486421108292781178934) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 8781316788803793485836) (lf 6510338139) (lf 6510338139)) (lf 3457383)) (node (node (lf 15100797085) (lf 810733699665920028) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821735768226848774) (lf 8265060184905422045248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098345) (lf 8560262109091584475156) (lf 8121098345) (lf 8121098345)) (lf 837755296490422283))) (node (node (node (lf 221195) (lf 1080966172666970123) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1116987273641525292) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 747672312786239496) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 7969885243834116915238) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 8486457135990288580660) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 8781397851398063046664) (lf 66526426882133) (lf 66526426882133)) (lf 3309887)) (node (node (lf 119307280507017) (lf 8855301930079440338968) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 1080963973643976758) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 6493992581253686394892) (lf 193520556818512) (lf 193520556818512)) (lf 3473785)) (node (node (lf 1008911880251736216) (lf 8855256896282189807644) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 57729796874311) (lf 1116998268757950528) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 7305793441184017317910) (lf 7315497005) (lf 7315497005)) (lf 864785695515344940)))) (node (node (node (node (lf 1597573) (lf 954862086109429812) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 9150548916650155622428) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 136347495645256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577312605488510992464) (lf 7674728324857902694426) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 139275) (lf 1116998268757737483) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 7822239241346715402292) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7453115184498247565320) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 7969876242132420296752) (lf 3318163) (lf 3318163))) (node (node (lf 117108525703317) (lf 9150287705672744402968) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 7822257256844736544822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441764505) (lf 7674737322161552801800) (lf 119311441764505) (lf 119311441764505)) (lf 3539277)) (node (node (lf 1279055281468424204) (lf 8486457120597125791768) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592305) (lf 1080966172667084858) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616135) (lf 7969876222341210996748) (lf 61029942616135) (lf 61029942616135)) (lf 702645106632753163))) (node (node (node (lf 10000343173) (lf 837769590141796363) (lf 10000343173) (lf 10000343173)) (node (lf 3288653861) (lf 8855247897879028072492) (lf 3288653861) (lf 3288653861)) (node (lf 12249124497688531337228) (lf 9150666036628746534988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974931) (lf 7674638258362913259556) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 1035940071326973963) (lf 1695879) (lf 1695879)) (node (lf 7583834161) (lf 9150422829054728552500) (lf 7583834161) (lf 7583834161)) (node (lf 14295802005) (lf 6493929528659879837704) (lf 14295802005) (lf 14295802005)) (node (lf 3227925) (lf 7969930293024530235454) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 7896017195049270280216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991285) (lf 918834384642572342) (lf 991285) (lf 991285)) (node (lf 1558297154224209946) (lf 6051198665889813790732) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473755)) (node (node (lf 1302683) (lf 6715389547731715719196) (lf 1302683) (lf 1302683)) (node (lf 11953832472922519257092) (lf 9150620990736868098106) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365787996326) (lf 8191120062033862934548) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 83571944144920))) (node (node (node (lf 1630343) (lf 1080963973643681803) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833034) (lf 8486340038001930223660) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448519) (lf 8855473100950141190230) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 8191147093527231856678) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 1008923973335646294) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1080962874132201524) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 7674584199774221926408) (lf 119311441649815) (lf 119311441649815)) (node (lf 3506477) (lf 8191327255104513048646) (lf 3506477) (lf 3506477))) (node (node (lf 1253401) (lf 9150404799263056248856) (lf 1253401) (lf 1253401)) (node (lf 104466155389082) (lf 954863182601158710) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025162959) (lf 7453160222693544607756) (lf 123710025162959) (lf 123710025162959)) (lf 3408241)) (node (node (lf 10537345169) (lf 810733700873879580) (lf 10537345169) (lf 10537345169)) (node (lf 127008023044291) (lf 8265096213702441074752) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016103) (lf 6494001593950499291158) (lf 16712016103) (lf 16712016103)) (lf 918820090991050763))) (node (node (node (lf 1269899) (lf 105557948629003) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 8265096202707324796972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178595533) (lf 855760902866583564) (lf 132505178595533) (lf 132505178595533)) (node (lf 13872496543863466164312) (lf 7969930279830390702118) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 1117015860944044039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162708) (lf 8265105214304626065460) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348761) (lf 7305703361494888349704) (lf 53332287348761) (lf 53332287348761)) (lf 3195205)) (node (node (lf 14563877001) (lf 963853888912949272) (lf 14563877001) (lf 14563877001)) (node (lf 4228341791) (lf 9150593966940080570422) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 8191102043237306908684) (lf 15101321425) (lf 15101321425)) (lf 3219847)) (node (node (lf 1335331) (lf 7896044218846057807900) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 8855473088855513284672) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 7674737329858134196246) (lf 16175194343) (lf 16175194343)) (lf 954857684640038923)))) (node (node (node (node (lf 1204363) (lf 963869285632622644) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 1117024657037197384) (lf 13893198019) (lf 13893198019)) (node (lf 132507192074449) (lf 8781650062872800903194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 385035) (lf 6040387595) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8486322028001467220020) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623812) (lf 5534689829625983565832) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 7969930285327948841008) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626117) (lf 7822194189957278826520) (lf 99516339626117) (lf 99516339626117)) (node (lf 450613) (lf 8486340043499488362550) (lf 450613) (lf 450613)) (node (lf 136904298930389) (lf 8781541966586139164680) (lf 136904298930389) (lf 136904298930389)) (lf 3391829)) (node (node (lf 10537361549) (lf 8486466127796380549144) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 8855355991966666555450) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7969930265536739541004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 819738704125280280))) (node (node (node (lf 11074117765) (lf 918834388602028086) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 7527091331768779194412) (lf 3288653833) (lf 3288653833)) (node (lf 13758980293) (lf 1008922871206723668) (lf 13758980293) (lf 13758980293)) (node (lf 13651122103079349665842) (lf 8560145024297365651492) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7600842271574581133446) (lf 963886877550231636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 7896071253637961613364) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 7674521149379438624776) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))) (node (node (lf 100615582834835) (lf 8855247886883911794712) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120705049) (lf 1008906378532159542) (lf 8120705049) (lf 8120705049)) (node (lf 1843405) (lf 7010429357724455305228) (lf 1843405) (lf 1843405)) (lf 3375457)) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 963875879145504832) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (lf 1035911486239457304))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772475125814) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 7896071249239915102252) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 1117015860944044122) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 7969849215037097885734) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1080981567373705302) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 918833286070501428) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 6494001586253917896712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3506485) (lf 8560262138778398425162) (lf 3506485) (lf 3506485))) (node (node (lf 1677893641) (lf 9150422813661565763608) (lf 1677893641) (lf 1677893641)) (node (lf 4094124077) (lf 9150539923744552026166) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340830) (lf 6125012663782550487052) (lf 123160269340830) (lf 123160269340830)) (lf 3506545)) (node (node (lf 15100780689) (lf 9150395794262824747036) (lf 15100780689) (lf 15100780689)) (node (lf 1035945575395639430) (lf 963875879414054976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040681643) (lf 8191102048734865047574) (lf 16040681643) (lf 16040681643)) (lf 963856087935844363))) (node (node (node (lf 42334217805837) (lf 963875882433953856) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 963864884297777196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 1044912087216488460) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712122584) (lf 8560262118987189125158) (lf 16712122584) (lf 16712122584))) (node (node (lf 46731190542357) (lf 1080990361923141643) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309031) (lf 1008905279020679220) (lf 4228309031) (lf 4228309031)) (node (lf 53332287332425) (lf 8781442887394336833544) (lf 53332287332425) (lf 53332287332425)) (lf 3260743)) (node (node (lf 32437539397651) (lf 1080947480969412632) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405471) (lf 864793387868880954) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843417) (lf 7969759128750899150860) (lf 1843417) (lf 1843417)) (lf 3441021)) (node (node (lf 11476967587) (lf 864776895194464284) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 963882476215304264) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 7969930271034297679894) (lf 132507192058031) (lf 132507192058031)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 286739) (lf 864790093561856052) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 1116978477548503068) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 57729796874249) (lf 1080980466318344264) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946281) (lf 7674593216869081333786) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552868493) (lf 1008911878707740736) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470540) (lf 8855473077860397006892) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 972891876573773904) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790460) (lf 7674737340853250474026) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 86321931657363) (lf 6641530511643681980440) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841255) (lf 8855446060660679245876) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 8560145008904202862600) (lf 66526426865689) (lf 66526426865689)) (lf 3457353)) (node (node (lf 711654513434574986) (lf 8265060162915189489688) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144299327662) (lf 8265006138411358617658) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15637979301) (lf 7674638245168773726220) (lf 15637979301) (lf 15637979301)) (lf 3383707))) (node (node (node (lf 1597603) (lf 1035926879402246196) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 7084360466799689891884) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 7969741127546529169444) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433745) (lf 131950455947336) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 7527109350565335220276) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 7305577260705321746440) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 8560289146082511536176) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957885309074) (lf 9150359763266782461976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705079) (lf 7822284278442500816950) (lf 8120705079) (lf 8120705079)) (node (lf 1008925627905638552) (lf 8781587002582412951560) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359063)) (node (node (lf 1286285) (lf 8486511163792654336024) (lf 1286285) (lf 1286285)) (node (lf 14161584323) (lf 9150539925943575281722) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 7305586274501646270484) (lf 131407277777063) (lf 131407277777063)) (lf 864774695634010123))) (node (node (node (lf 73735) (lf 100064618561590) (lf 73735) (lf 73735)) (node (lf 303113) (lf 8855256905078282829868) (lf 303113) (lf 303113)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 8781623046772594769956) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 1035944469373550603) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 9150449850652492824628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 6125012661583527231496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522845) (lf 7969930296323065118788) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145171) (lf 7527091320773662916632) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051482) (lf 7896125297933001785398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123159531061404) (lf 7969660049559096819724) (lf 123159531061404) (lf 123159531061404)) (lf 3514795)) (node (node (lf 14966841503) (lf 6715425576528734748700) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1116998268757803072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032807) (lf 8560181044298291658772) (lf 8121032807) (lf 8121032807)) (lf 810733703893778460))) (node (node (node (lf 83572548509830) (lf 963872580610506763) (lf 83572548509830) (lf 83572548509830)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 7674728331454972461094) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 131948912263179) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 3473723) (lf 8781650092559614853200) (lf 3473723) (lf 3473723))) (node (node (lf 119307280507029) (lf 864774697379168280) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 9150548930943806783542) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 8191048000041778364428) (lf 53332690018385) (lf 53332690018385)) (lf 3408249)) (node (node (lf 15101075601) (lf 7896026204447548293148) (lf 15101075601) (lf 15101075601)) (node (lf 57729259987013) (lf 1008911876090445888) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973564586) (lf 7969849206241004863510) (lf 15973564586) (lf 15973564586)) (lf 1116978477548142603)))) (node (node (node (node (lf 1138821) (lf 98960878764043) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485861384) (lf 1117010363385823304) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856716849) (lf 7231979445490303877146) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 1080969472745799744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 7084369478396991160372) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 6124949611188743929864) (lf 14295916739) (lf 14295916739)) (node (lf 210014640521278) (lf 8560145030894435418160) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 7895909108658213191704) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322647) (lf 9150666023434607001652) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 7969876220142187741192) (lf 66526426767385) (lf 66526426767385)) (lf 3391821)) (node (node (lf 1286173) (lf 7896161310237346398232) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 963872580610621498) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1605796) (lf 7453340366678639755276) (lf 1605796) (lf 1605796)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 810742496966901804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12248998395249496195084) (lf 8486511192379956658252) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958547) (lf 7010555471708161441828) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 963882476215304203) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 8264979113515059462196) (lf 4362477613) (lf 4362477613)) (node (lf 14564368581) (lf 8559955857719852957704) (lf 14564368581) (lf 14564368581)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 810731500642664472) (lf 1237015) (lf 1237015)) (node (lf 4362510361) (lf 8486367065097252634678) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454554264) (lf 8560289124092278980616) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3359067)) (node (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 945866985711370435) (lf 8486511182484352008250) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191)) (lf 954846689523597323))) (node (node (node (lf 1122439) (lf 1035927978913873974) (lf 1122439) (lf 1122439)) (node (lf 860169) (lf 7822257251347178405932) (lf 860169) (lf 860169)) (node (lf 5302214727) (lf 8486511197877514797142) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 7305703377987562766374) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 1117009265149542484) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 98962086887476) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 6125057697579801018376) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375405) (lf 7969930297422576746566) (lf 3375405) (lf 3375405))) (node (node (lf 7896026202252887867526) (lf 8264961083723387158552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 8855355989767643299894) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338135) (lf 6272568601973985820684) (lf 6510338135) (lf 6510338135)) (lf 3285391)) (node (node (lf 12953313433) (lf 7527082315773431414812) (lf 12953313433) (lf 12953313433)) (node (lf 98531217821735768159698950) (lf 9150503900445091135552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161865) (lf 6125057705276382412822) (lf 7584161865) (lf 7584161865)) (lf 864776899422322716))) (node (node (node (lf 352267) (lf 1116994971229945914) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1044909888193232904) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 8191246172719034187814) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8855392017465150701620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603545) (lf 7674611221371986198536) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 10268876937) (lf 9150449835259330035736) (lf 10268876937) (lf 10268876937)) (node (lf 4362592315) (lf 1116992771199811638) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315920) (lf 7969732107153134878732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506553)) (node (node (lf 1008911880251736208) (lf 9150404801462079504412) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535120453641) (lf 8486511185782886891584) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7453367393773962166294) (lf 1957999) (lf 1957999)) (lf 864785690750451723)))) (node (node (node (node (lf 1204359) (lf 954862082686615563) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1035913683048022044) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 1117015860944044104) (lf 113813212455107) (lf 113813212455107)) (node (lf 13577312605488510992432) (lf 7674737332057157451802) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 253969) (lf 1116998270033264704) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 7896026217641687826484) (lf 7449600047) (lf 7449600047)) (node (lf 963886882651390098) (lf 7674476113383164837896) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935))) (node (node (lf 99516071190661) (lf 6641602569237720039448) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 7896044233139708969014) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930391) (lf 7969885227341442498568) (lf 136904298930391) (lf 136904298930391)) (lf 3178833)) (node (node (lf 10478020865789331144716) (lf 9150539907251877609496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702576) (lf 1116994970222919738) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 57731273252903) (lf 7969885229540465754124) (lf 57731273252903) (lf 57731273252903)) (lf 774702701744422923))) (node (node (node (lf 11074084997) (lf 864791193073483830) (lf 11074084997) (lf 11074084997)) (node (lf 319525) (lf 9150395803058917769260) (lf 319525) (lf 319525)) (node (lf 114912724082885) (lf 8265105231896812109908) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 7969786163542802956324) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 1117004866834595916) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 864790089333997620) (lf 106114751783085) (lf 106114751783085)) (node (lf 972894631594852500) (lf 7010438362724686807048) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227927) (lf 8191291221909447508030) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546404981246148614) (lf 810731501850624024) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120606745) (lf 954863182198407222) (lf 8120606745) (lf 8120606745)) (node (lf 1558295504352788506) (lf 6124985642184786214924) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490139)) (node (node (lf 1302679) (lf 6862963500321660567580) (lf 1302679) (lf 1302679)) (node (lf 13758931139) (lf 9150666026733141884986) (lf 13758931139) (lf 13758931139)) (node (lf 1071984270166769830) (lf 7010555462912068419604) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 83568923705355))) (node (node (node (lf 1122313) (lf 1080963975456096310) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 9150422824656682041388) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966989007) (lf 9150666042126304673878) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 8560081975002093977638) (lf 974951) (lf 974951))) (node (node (lf 1450129) (lf 1008923970718318603) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 1116991671688036404) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522861) (lf 8560262136579375169606) (lf 3522861) (lf 3522861))) (node (node (lf 1677910037) (lf 7084387477402337886232) (lf 1677910037) (lf 1677910037)) (node (lf 102816283967642) (lf 8265096208204882935862) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025162911) (lf 7674521151578461880332) (lf 123710025162911) (lf 123710025162911)) (lf 3441009)) (node (node (lf 12953297049) (lf 8264952078723155656732) (lf 12953297049) (lf 12953297049)) (node (lf 127008023109831) (lf 8486457142587358347328) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 7231871356900223533078) (lf 136905372803303) (lf 136905372803303)) (lf 954848891969896476))) (node (node (node (lf 1400971) (lf 918839882200645643) (lf 1400971) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 8486457131592242069548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353743) (lf 891789699885613068) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905775456473) (lf 8191291208715307974694) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 8486466143189543338036) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882121) (lf 7674638242969750470664) (lf 66526426882121) (lf 66526426882121)) (lf 3162439)) (node (node (lf 972861642219094152) (lf 83568924098584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96111964126363120197550110) (lf 8855473083357955145782) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843423) (lf 8560036924712169029644) (lf 1843423) (lf 1843423)) (lf 3375485)) (node (node (lf 2886000675) (lf 8264979100320919928860) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 9150620994035402981440) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194319) (lf 7969885235038023893014) (lf 16175194319) (lf 16175194319)) (lf 94564040146955)))) (node (node (node (node (lf 1335435) (lf 98965106933812) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 8855473069064303984668) (lf 6912663591) (lf 6912663591)) (node (lf 927853687049044106) (lf 8855392030659290234956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192074417) (lf 6494001601647080685604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370723245044590002182) (lf 123154362794056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8855256909476329340980) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623764) (lf 6051198663690790535176) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 8560226095687728234544) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 7895981166252251250712) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421721) (lf 8855274924974350483510) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 7674755336560062316552) (lf 123709622493337) (lf 123709622493337)) (lf 3424597)) (node (node (lf 1286299) (lf 9150548914451132366872) (lf 1286299) (lf 1286299)) (node (lf 4765294659) (lf 9150503897146556252218) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 8191291194421656813580) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 819738698689216523))) (node (node (node (lf 13221601413) (lf 918834384642424843) (lf 13221601413) (lf 13221601413)) (node (lf 319497) (lf 7896026213243641315372) (lf 319497) (lf 319497)) (node (lf 112713566560397) (lf 1117009263874228308) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7674737337554715590692) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 963886874261880843) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 864790090541957172) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 7969669054559328321544) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 7969885260326791331908) (lf 3375389) (lf 3375389))) (node (node (lf 118207768879251) (lf 9150395792063801491480) (lf 118207768879251) (lf 118207768879251)) (node (lf 991257) (lf 1035927976699035702) (lf 991257) (lf 991257)) (node (lf 1843357) (lf 7231790286609372577804) (lf 1843357) (lf 1843357)) (lf 3408225)) (node (node (lf 12819095707) (lf 7895981168451274506268) (lf 12819095707) (lf 12819095707)) (node (lf 14295801989) (lf 105559156654144) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642343) (lf 7674728321559367811092) (lf 66528037642343) (lf 66528037642343)) (lf 1035911484024225803))) (node (node (node (lf 684626317392527492) (lf 864793387331960843) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550774955) (lf 864785692495446060) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 1080990361923141722) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8191210143922015158310) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8265060178308352278580) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 7010510420318724866056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522869) (lf 8191327260602071187536) (lf 3522869) (lf 3522869))) (node (node (lf 5972893717) (lf 864774696171208728) (lf 5972893717) (lf 5972893717)) (node (lf 4094124061) (lf 963870381855916086) (lf 4094124061) (lf 4094124061)) (node (lf 123160269275294) (lf 6272586616372495335436) (lf 123160269275294) (lf 123160269275294)) (lf 3359091)) (node (node (lf 15101075613) (lf 6863008536317934354460) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575865442438) (lf 8265105220901695832128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1949898) (lf 8560036930209727168534) (lf 1949898) (lf 1949898)) (lf 85767946993675))) (node (node (node (lf 80999653353768227677749252) (lf 963875879145439243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8855401020266358947884) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 999883787524096026) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708339416) (lf 8781623047872106397734) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 46732801155093) (lf 1117019160485757030) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309015) (lf 1035926877187555380) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769429) (lf 7231979435594699227144) (lf 66526963769429) (lf 66526963769429)) (lf 3293511)) (node (node (lf 50031738724379) (lf 1116976278525247512) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 7527136375461634375738) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843409) (lf 8191120057635816423436) (lf 1843409) (lf 1843409)) (lf 3473789)) (node (node (lf 12013838499) (lf 7822284264148849655836) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 112156226453576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 8191291199919214952470) (lf 16040911055) (lf 16040911055)) (lf 819754097288069172))))) (node (node (node (node (node (lf 548883) (lf 864790088797028363) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 8486421093999130017820) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1117009263874179144) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856946257) (lf 7969741122048971030554) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552966797) (lf 1008911876090232843) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 9150620983040286703660) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 999913474338046032) (lf 6107603027) (lf 6107603027)) (node (lf 7449862207) (lf 7231979457584931782704) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516071190675) (lf 6715317487938654404632) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 9150593965840568942644) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 7305793433487435923464) (lf 66526963769417) (lf 66526963769417)) (lf 3162443)) (node (node (lf 837756402579759242) (lf 8486421091800106762264) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299327646) (lf 8486367067296275890234) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1900740) (lf 7969786150348663422988) (lf 1900740) (lf 1900740)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 1035926877187244043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 810742495758942252) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1008918473160212556) (lf 59928551710733) (lf 59928551710733)) (node (lf 1085498367650955440) (lf 8191102056431446442020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1695889) (lf 136348502523976) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 7822257255745224917044) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 7674512142180183867400) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 7305793463174249873470) (lf 3162383) (lf 3162383))) (node (node (lf 7822230218758660702340) (lf 6715425574329711493144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 450585) (lf 7896071254737473241142) (lf 450585) (lf 450585)) (node (lf 9150593986187843240088) (lf 8191327221019652587528) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3424599)) (node (node (lf 1302559) (lf 8855446045267516456984) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8486466146488078221370) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7674521155976508391444) (lf 135805324288167) (lf 135805324288167)) (lf 83571943997464))) (node (node (node (lf 188423) (lf 100061598367755) (lf 188423) (lf 188423)) (node (lf 860197) (lf 9150404810258172526636) (lf 860197) (lf 860197)) (node (lf 5436465227) (lf 1035945568885227606) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 8560289139485441769508) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 1080980467862077524) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 918833285130944564) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215052822) (lf 7674539163777948139528) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309863) (lf 8191291225207982391364) (lf 3309863) (lf 3309863))) (node (node (lf 118209782210711) (lf 7822239225953552613400) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455803985946) (lf 918834385582129206) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (lf 3539297)) (node (node (lf 10671595673) (lf 6862999529118679597084) (lf 10671595673) (lf 10671595673)) (node (lf 98531217785703672605851654) (lf 7822338327135587500096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 7969930269934786052116) (lf 7047274569) (lf 7047274569)) (lf 810733698323546123))) (node (node (node (lf 1138699) (lf 102260621656075) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 954857684640268332) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 9150666047623862812768) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 7969876236634862157862) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 136348502523994) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 954862083089530932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 8191102041038283653128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506491) (lf 8560289168072744091736) (lf 3506491) (lf 3506491))) (node (node (lf 10268893321) (lf 8265006119719660945432) (lf 10268893321) (lf 10268893321)) (node (lf 4094074909) (lf 1008906378532306998) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 8781343810401557757964) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424633)) (node (node (lf 864778000343957648) (lf 8264961085922410414108) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 40136939708425) (lf 1035933474257322048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 8191210135125922136086) (lf 7584194637) (lf 7584194637)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204357) (lf 98965375221812) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 963856088204754972) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 123151745499208) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 7453340374375221149722) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7527046286980976582794) (lf 1080969471201902603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 819754093060210740) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 210014103650366) (lf 7305793455477668479024) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136283283) (lf 702645110793535512) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 7084387493895012302902) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 8191237149027105013768) (lf 123709622509781) (lf 123709622509781)) (lf 3457357)) (node (node (lf 15944730714125) (lf 954846689926742040) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 102260621770810) (lf 1581121) (lf 1581121)) (node (lf 15570862244) (lf 7969849200743446724620) (lf 15570862244) (lf 15570862244)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 1116991671687872523) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 8264952087519248678956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124497688531386380) (lf 9150593979034708475980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 7231916400593078714404) (lf 958515) (lf 958515))) (node (node (lf 1302663) (lf 112156226453515) (lf 1302663) (lf 1302663)) (node (lf 7583703085) (lf 8486340042399976734772) (lf 7583703085) (lf 7583703085)) (node (lf 14564368533) (lf 6051207670890045292552) (lf 14564368533) (lf 14564368533)) (node (lf 3293455) (lf 7969885257028256448574) (lf 3293455) (lf 3293455))) (node (node (lf 47832447000599) (lf 7527082313574408159256) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120705077) (lf 8855301946572114755638) (lf 8120705077) (lf 8120705077)) (node (lf 1558297154224275530) (lf 5534689831825006821388) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391835)) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 7674593213570546450452) (lf 135805189808295) (lf 135805189808295)) (lf 963853892201398296))) (node (node (node (lf 1237127) (lf 1035927976698888203) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 7896044227642150830124) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7674638259462424887334) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 117656804606038) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 1008905279020531764) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 6493992579054663139336) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391789) (lf 8191291226307494019142) (lf 3391789) (lf 3391789))) (node (node (lf 7896026205551489900678) (lf 8486322012608304431128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466155454634) (lf 9150503894947532996662) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376087639) (lf 7010438364923710062604) (lf 6376087639) (lf 6376087639)) (lf 3342703)) (node (node (lf 15100797081) (lf 7822230220953321111580) (lf 15100797081) (lf 15100797081)) (node (lf 118211393151171) (lf 7896161332227578953792) (lf 118211393151171) (lf 118211393151171)) (node (lf 8121032777) (lf 7010501420816051503126) (lf 8121032777) (lf 8121032777)) (lf 864776894657298443))) (node (node (node (lf 614411) (lf 1116994970222805003) (lf 614411) (lf 614411)) (node (lf 90671650296583557193433100) (lf 8486421102795223040044) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 738667312554737676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 8560181054193896308774) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1080987064931844192) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 7010555456314998652936) (lf 53332287348809) (lf 53332287348809)) (lf 3522881)) (node (node (lf 14563877013) (lf 918817891968155672) (lf 14563877013) (lf 14563877013)) (node (lf 4362592311) (lf 8486511180285328752694) (lf 4362592311) (lf 4362592311)) (node (lf 193520556769360) (lf 8560027917512914272268) (lf 193520556769360) (lf 193520556769360)) (lf 3539321)) (node (node (lf 1008911880251703440) (lf 7084387479601361141788) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 57730333745223) (lf 8855446067257749012544) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211047) (lf 7674728322658879438870) (lf 7584211047) (lf 7584211047)) (lf 94567060275244)))) (node (node (node (node (lf 1335431) (lf 963869285364187188) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 1116978477548650524) (lf 12148056197) (lf 12148056197)) (node (lf 13893214411) (lf 1080990361923141704) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488242360368) (lf 8191291202118238208026) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 90119) (lf 116557292929096) (lf 90119) (lf 90119)) (node (lf 11879702699) (lf 819754094268170292) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 7969624018563054534664) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 7969885249331675054128) (lf 3482023) (lf 3482023))) (node (node (lf 117108257235077) (lf 7084324427007554584600) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 837769592289312822) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509721) (lf 8191246156226359771144) (lf 123709622509721) (lf 123709622509721)) (lf 3244369)) (node (node (lf 1279055281468375052) (lf 963853889181499416) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575601) (lf 8265060181606887161914) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365639) (lf 8191246158425383026700) (lf 61029808365639) (lf 61029808365639)) (lf 810731504870522904))) (node (node (node (lf 13221568645) (lf 864791188308672523) (lf 13221568645) (lf 13221568645)) (node (lf 2617548809) (lf 7084369473998944649260) (lf 2617548809) (lf 2617548809)) (node (lf 14027432139) (lf 8486466160781729382484) (lf 14027432139) (lf 14027432139)) (node (lf 811091) (lf 8560081973902582349860) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 1117004865827602443) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 7527136372163099492404) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 7231799291609604079624) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 8191327250706466537534) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279848181766) (lf 8264952076524132401176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532505) (lf 963870381587365942) (lf 532505) (lf 532505)) (node (lf 12765570287405265141786) (lf 6272559594774731063308) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3539291)) (node (node (lf 1564831) (lf 7084324429206577840156) (lf 1564831) (lf 1564831)) (node (lf 14295802051) (lf 918839882200711232) (lf 14295802051) (lf 14295802051)) (node (lf 1108013067185733798) (lf 7674638249566820237332) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 1008889888475185176))) (node (node (node (lf 4899086345) (lf 1116992772206690358) (lf 4899086345) (lf 4899086345)) (node (lf 11745468587) (lf 864785691287486508) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 1035951066443415642) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 8781442903887011250214) (lf 974935) (lf 974935))) (node (node (lf 1712273) (lf 1035945571099918422) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 7822338320538517733428) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 8191093033839028895752) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375413) (lf 8560289158177139441734) (lf 3375413) (lf 3375413))) (node (node (lf 1677910025) (lf 7822257240352062128152) (lf 1677910025) (lf 1677910025)) (node (lf 4362575931) (lf 8486457137089800208438) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340878) (lf 8191029985643268849676) (lf 123160269340878) (lf 123160269340878)) (lf 3457393)) (node (node (lf 15100780697) (lf 8486313007608072929308) (lf 15100780697) (lf 15100780697)) (node (lf 963883583311200390) (lf 8855392024062220468288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081641) (lf 7305658333195195957270) (lf 16712081641) (lf 16712081641)) (lf 954848888546885643))) (node (node (node (lf 1663115) (lf 954868679756480523) (lf 1663115) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 8855392013067104190508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178579089) (lf 936825696159399948) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905708339416) (lf 8560226090190170095654) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 29139004465171) (lf 1117015860944044043) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148048020) (lf 8855401024664405458996) (lf 12148048020) (lf 12148048020)) (node (lf 48934106505241) (lf 7969786148149640167432) (lf 48934106505241) (lf 48934106505241)) (lf 3211591)) (node (node (lf 1269787) (lf 1008889885857742872) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 9150620988537844842550) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321433) (lf 7010528436916257636364) (lf 15101321433) (lf 15101321433)) (lf 3391869)) (node (node (lf 3422904355) (lf 8486340029205837201436) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874309) (lf 9150666030031676768320) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194287) (lf 8191246163922941165590) (lf 16175194287) (lf 16175194287)) (lf 1008900880973791243)))) (node (node (node (node (lf 1597579) (lf 98962086723595) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9150666010240467468316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 7010510435711887654948) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187979) (lf 123151745351691) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 9150404814656219037748) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 6124985639985762959368) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211529) (lf 8191327243009885143088) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 774702704831594520) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 9150422830154240180278) (lf 8120623157) (lf 8120623157)) (node (lf 136903762026649) (lf 7969930263337716285448) (lf 136903762026649) (lf 136903762026649)) (lf 3473749)) (node (node (lf 10537361549) (lf 1008889885857890328) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 7896161328929044070458) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118569510) (lf 8560262104693537964044) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 837753102634795032))) (node (node (node (lf 11074183301) (lf 954863185621057590) (lf 11074183301) (lf 11074183301)) (node (lf 860199) (lf 819749696221659180) (lf 860199) (lf 860199)) (node (lf 14027432133) (lf 9150593983432754987092) (lf 14027432133) (lf 14027432133)) (node (lf 2023603) (lf 7969885242734605287460) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 116554273030155) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 8265006135112823734324) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 8191029983444245594120) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391773) (lf 8191246189211708604484) (lf 3391773) (lf 3391773))) (node (node (lf 100615985504407) (lf 6863008534118911098904) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 1080963973643829302) (lf 1531963) (lf 1531963)) (node (lf 1745101) (lf 7305577262904345001996) (lf 1745101) (lf 1745101)) (lf 3440993)) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 1008911876090298432) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243913) (lf 7969876226739257507860) (lf 62129454243913) (lf 62129454243913)) (lf 1080947482513244184))) (node (node (node (lf 684626317392527492) (lf 102263641669690) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550791339) (lf 8265006130714777223212) (lf 12550791339) (lf 12550791339)) (node (lf 14966972615) (lf 1117019159478976602) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 8560145025396877279270) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1117010363385823243) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8486421107193269551156) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 7231871349203642138632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3424567) (lf 8560262142076933308496) (lf 3424567) (lf 3424567))) (node (node (lf 5972893705) (lf 7527136356769936703512) (lf 5972893705) (lf 5972893705)) (node (lf 4362575925) (lf 8265105215404137693238) (lf 4362575925) (lf 4362575925)) (node (lf 1008928926440472734) (lf 6493947545257412608012) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424627)) (node (node (lf 12953264273) (lf 7084369465202851627036) (lf 12953264273) (lf 12953264273)) (node (lf 8486466157489704943750) (lf 8486466149786613104704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1949866) (lf 8781397859094644441110) (lf 1949866) (lf 1949866)) (lf 1035913685262712860))) (node (node (node (lf 81000834017446539126980612) (lf 105559156588551) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9150548925446248644652) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 792723702222815268) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712007896) (lf 8560289140584953397286) (lf 16712007896) (lf 16712007896))) (node (node (lf 29139004465157) (lf 1117019159478976523) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691307031) (lf 1080962874132348980) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332377) (lf 7305766411889671651336) (lf 53332287332377) (lf 53332287332377)) (lf 3342663)) (node (node (lf 50031738740763) (lf 7822338305145354944536) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 7822284280641524072506) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272273) (lf 8781415867995595816972) (lf 15101272273) (lf 15101272273)) (lf 3506557)) (node (node (lf 11476983971) (lf 864776896402423836) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1117004865827602504) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 8191327228716233981974) (lf 16040911023) (lf 16040911023)) (lf 819754091852234763))))))
set_option maxRecDepth 524288 in
private def p31029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a3a5c7590e951c3e3ac870e8e0b1d64382463b8f0a18ea376c6ed0e9d1a163c086848eef1dfc342475d8eee1a12348c77d0d0918ee3ae863a80131a440044fc181be011c7e0477388a61dca7f8c0511fe13e863318fa09ebb01d47ae441d80ee1072048c07101210236038808c84530144114423180a208c2116c051045908ae028822a845f0144117426380ea098a786c0751e190f6602983d88293013c0a4414f809e053a0a8c04f02a101960268064811701c4045408980e20222047c071011d0536027814c8297013c0a54f0180e63c020c2c07303090626039818887b7014c1ed43dd80a60f721ebc05307ad19de33086769e770e9c79d4ef980a23be27dec1b5009e05847de46d18eb21b42363c04f036a059c36343df80a60f7a2b0c1b90ac129ee2a68a7a9e9f00d47a7405f8066017a80dc0351e4540660da80baa02f04ec0795013818e404a80ac5bf1eb5404e0188714a0230364807c4550175018600b801100c11b1e0a4800f0d8d4036306846e9fe715dc26f4695808a01bc34a83c68ee701447f94413873e104a384c7730e111bd603a829701751bce06a81e888e31bd4238469f80a20a6405d43b38d3e1dcc37983b2a017029c164407f805601fa1e3c447008a0e7c1e35009808a0f1e1f683c6a00f006405d46b1819202ea04ec6b101392c561d185868d4f1a9c04e47398c3e0b2237fc36f16291bae30f82c4830306ac03581808d771bb437f43758c3a0b220c0c37503021bac39c86baa00b00ec13e900383f60862800c0cb05813ff602280bd1ff93ffe05182c09ffb01f402d86a18d421a927fdc4890a9214c27d9c0511f653fe60de829b07113fde3c386e38ef21b8a7fac5d30cf13c8602680331e413fce2d483dc9fa301c4065827f1fa13fc614c82289fdf1a143b287790eed3fb6271816909b1017605180af00b91a6634c87209f670a647d94feb890215a27f4c5311fcf1e1c397c7790e5d1d9e3b487668d5f1abc04e4fe58e561d143c6471b8ef21c6a7f1c11105e53f860e083149fbf195c2a6868c9fbb0b4c1b883449f7303247dc47758eea1a123c1c7850f063e5a363c0cf0d8d3f6e0b380628d93118c2ae46a984a2027435486c89fb300d40314fd783ea166410f46a18ec21a82370c7850dc13f5605b838c9fa71a34787c6851e1e1e0a34dc69b0f061a323bdc77b0d093f4601d80889f9f1dcc36446958dfe027434a86b08d571aac04e46f98ec21be27e6c55d09b11d36019874c9e3700d478d4fcb806a1c5202ec03300b93f2601980628d5b1ab404e46b58ec21ad2356c6ad0d6e04c27e3c2f304313f161da85869f7301c40d08fb89f8706dc1c64fc1835204c27dfc04d00b91aa63b986a880bf058c02f418780e6061a7dec0e102911b1e0b3805e8d271a4c3634fbb854a0c520c5c07301d2062a7dcc03901113ede052838c9f6b01441528fb383f208a27d8c051054a07e411547578c2a1a5e34b87569f5f0a6c06a82c49f5b19343458f059e0a19ca7d5c54b0acd3ea6009802504313e9e01b8f1a9f4b0344162438780e6062a1c2c387016a0e127d1c50708da17247ac4fa18a2219ea7cfc2010c853e76097821d1bb11a6634c876c9f37050c18a4f998c9e170c339419182fa06427cbc64d0d193e560888f909f27196c1e184c29f230b541794f8f85be009a7bcc6850ad63de43bb4f8d8cca19ea7c5cf7b0ad13e2679e80269f0f15a432384850e7e1c7424e4f858cc6146433d4f838cb21a327c0c1111eff0b5c1794f7d8ace3dee38d8f798ef21cf27bbc2d71eeb0464179475f8ebe18ea360c6c10e3b1da438e472d8e5a1e1435e4f7380b213dc65e4f718baa3dbe33086789edb1cd43a286e69ed71c647b4c7850e5919de2ea86769ecf03541604f6589863d8e38c87258f0a1c9236cc7690db13d8615f82b701753d7e32f84f3025e13127aec2a104c53d6e34486130f061e143a84f598ce63d5e2b384818ece1da439f447b88f6029c2404f558c8e13a4242849a9ea7003c01183be9ea307f40fd83549e9f0134068805c9e9714e47a54063809a018a7a6c53b1e9707ac0f481b7073113861d384e09e933d2468f83eb1a293d267a28d2307de344a7a3c0a7016e07a27a2c40107d234623a6c04d019e05b402f46b78e9a1ada7a1c2d705e13d060dc855c9e7f02b405980269e7b07f43214f3b80a611641eb4f398cc6155a79bc0cf036a059c0f34f3588c602ea799c0e709293cc6330867c9e5f008c1d2812905de190a796c54b0ad53cae0b7852c9e530584793c0e1024507c605080af03d907ae0f880a303d53c9605a81ec9e470134790c0d100c11c5602680608deb1bd43b887149e3f0a7430044e180ee116420e44db89c218f426d4f1d837215d40f4443580ee0e8c21a455b80a60e841ec45578ab602dc2ab4f1b809a034c0304f1988aa157221ac43508a2107278bc491092619041788f15842e083c0134f138a5e3c46342872d1e1f1e143ba4f0d83fe098a785c5eb1e1309c4783c6850da21d643be4f058ec63c0e3c287829e0303c40c24eff97ae0d8453b4efd891a123c0134efb8bd20ac430c4ef983fe0a7c1184ef78a9212242974eeb89de119c7754ef58bce10aa779cef309e213d45df4ef39776141c5ee4ef189e213d459d4eef856217a413846738c8a19ca776c46908da30ba775c3c30811) (ReplayFast.packedGroup 6 0xbf46ec48ff890a139c24e48fb84262932476c82706ba0da431f82f10426078c52847e1890a1f82413c1190c7e3f8c07a866303c6209c4f989f113ea238e24284e70a9a3e2c24e48278c7e0bc408c8fe306b6209c10989ba904f0d6c31f82f11fc619943318827042626f2413c35b104e084c4d9482786b60dc446c8213137d14ce330863f0a660d741ad88271fc60bc410989c091b3139c462c54d11473f7c445c56910d31d0c3c6482786b20d741ab8ac103aa275a3f0c4e71fbe12743dec71d0f1114ce33087bd0cc214cc08c8ba28f7b2abc1b3835f13ee07545c347478f7a1d1c5d147bd8cca2c6c2998aaf06ce0d7c4fb8b87063a07544ac45338c7e0bcc2998663174e12143328b1b0c9603d424e87190e363c0c392873d0f7a13147c1812f06de25645c381e30ad22eb23dec663174e153c5d445338c7e1ef44fb8fe312b214cc5d1811d0e8d1ef631f83690c5e294a3a3c42d0a822abc1b389f68a6714142768bb30cc62e9a216c63f05e504ae3329050824b04ac007812484eb228c13a86c300d214cc3f0806b032509d613a88c50c8e10b44518776885b09d4462842d0d0614cc3f0906911fe01ac03484e50e8e23b429085150f7a236407d8485032a1b0424e47478d0614cc3f0806b00d21d1c0c947f986d63f7a3a3c6c50e8e139483488ff0ad215bc2a6888a84eb14cc3f0906911fe01ac03482750d0610b4272851b0a2223b446c854d0ad2064c35f873c84eb228c3bb86d30dce09d2317c21305e109d6451806b00d201b4323862f0c9223141a4882710d20b5c4718207042609d43fc48e385ea1634258842c914714cc82c484f81c60612299c42d11c601ac03784e5109e14cc476488b91b2198c451846d20a223ea427c8e31116139483488ff00d601bc83388ed0a42145428d87bd11b2231432b84850a9e40dc39887350e4e1e34262868d025a04bc1b5836d109e21a433282dd0625419e2729066a1470a841c5508f86ae423a850c3a707b1427e3238690a13b1a4434b8618811b0334046509b807a10f4843c3a3077d414e2eb85889167175c33f442d885a228a217c7210eed10b621688c520d223fc21788ed20a614ec39888b30e3a0ec484d442f80d601bc2179086a1373d5446c90998cc619ea217c8e30e5e1cf4398871d09f641a447f84870a96126c2b383af08da4262216d06911fe01ac037806911c614fc29c88b311da119c83287330e1e10bc21685e7075e426647d90978bae161a84ac54b0ad141f6781907ca1270b5c1aa50918a9e14da83bc4850e36126a834d0770eca1cbc834508f86da0d1a846c21305e9422e16b82f4a113084c17b5087a06e238a83ec5ed0d1141de451864d20ee23b4283907ca10b050c841c66b09c542063358312a0ff122c25a50778c9a228c83b907d8b9e19ca83dcf0704e941e62c4858700860e941df50778a0214e4462507587721632839c66b02860c4a834d06920a623b2838c25d06a9222e0ee888aa0df1c6c2a6906d8e7a159a835c66b0286144c26e5069a0d2141c451506991c6419e035806f0a67152c299903b8e5e40ea832c54b0a65418e035806f206e4186243905f8e62417638e849ca0b70a841c450598fc20d741b4836710d21fe441382131e85076e23585e7085d072e0ed81cb0175415e15882728da31b44372505582020652829c06b00de14e44719037118941462eb8678a09f1b8435e504d84ba177a825c7350a693fbe7f78672a09309741a7504784ba411616b834ea0870aec312504185a20d2281fc06f00d211ac217503d80d601a41b18192a0771cf42b45039875e161a81bc4870a691ac603886b0a06b003c10c5033807a022a818d0311d2e0ff4747503187ce0fc4749502f8062022a098c2fd026140b6068902b806e1c52814c54301190ea61d48642a04f3bbc1df502588a60f62811c397204306dc1c4501f85360b0280ec46107b1406616a82f08e73036439c5009838605227fec29d0c3a0b127ebc04f20313f1e30f847e9e9b0dec05d4103838a040a79ac1230256039417846b38bea02ea352c043077d0c360078fbe860f0c34183864282070aa479a407d80fa040c35986a49e970b441a141338266002635b80089e930e841df4f4585521802797c021001e3cba2adc4610ab53cbe0758fc69deb035c0f44eef874a190a3c2cf0f0d111e063bb877f8e86159a3bec0d708f90c5e0a5866b06210c3e187863f062d1de60208f2e8d2b113434a441380de104a3b8c04b1fad1da60348ffc8ec316ec7a4475f8a863d323aec5411e951126224900880ff01a403f441188063d1202dc04500b5094603682508793012c1e4407d80d201f21e6c06f08210f1602583c48797012c1e6421f80960f2a024c049043d04e602381388267011c0994135808e04d209bc047026d04c60238130810301a4040475988d63bd2176c64905d9127e323849e8947191c25144a18c8e128224ec6470939126e323849a84a701b4129474f86c23bba02fc04f00bd1d263b4875e8e8b1da43a447278ed21c9a381c7690e051b7e3b486de8e1b1de43ae47078ef21c32367c7790d9d1afe3bc86be8d671d8435946a78ee21a9a378c7710e0d1bbe37886ee8dd31bc437446dd8de21b7236ac6f10da91b1637886c48e871d143a147358e8a1cd2395c7450e551c863a287208e231d1438846c38e8a)) (q (ReplayFast.packedGroup 6 0x147c27286790c7e192c3308593221e0f0c47588c30ace1cf438d81d502de23fc3ef82f302022092887c51f09ca225c44e85670e7a1c6c0ea816f11fe1f4417981011015164e05780b30abe014446988d70ace1cec78186890b32164c73f47b380a601440278df705fe39b23cfc77f0d1915b627280b3015e1edc886879b0cf218fc33187af0abe15b41b5910e8adb1edc028804f1cba0dc43cf835102ee15b439e87b30e5e3fea887cf830eff1dfc3c6510d8cca19e2885d0f51ebd1f5613c82c08f231f543c8510990720874450510784261632882d105064e0c6c3cb51058f360cc43fe510380a2013c16a8314a203440419b8331100944063cb832b0f4543fe02980510b8e0f0c73750fd9072212442090f7107d43ee02980510b6d43e602890f90492091470e50f980a2013466d8241199933ee11e8cfaa1ef12147c9856721eb1c9439d50f390e20cac40550f1802208a2877c5db0b6143b616e8350878b0e741f183c4a1d700dc03150e98026006400f80251dfa12d2873cf3f07b143962d48ba8a1c702dc053816903dd10f621e81a98746107209ccf9f045104c60d480df0271036e0d680db02aa04c2409c0e500220b64090416182c2052a3d5c0ed09ae05423c8c7910f5604043cb47d590261f1407e87d4902703ec07c8812803b0144115801d01751cb63968192a1a701ec1b490d2a1c3122c86fc66b0c8543760db88fa88670da421950878b12161c0219086a1b7095c2ef44338bd601ec348870f0865436633584d8a1af0b6c08782f4a1ab152c29750d3832e1b0425050d1807a0242867c39905561852866c07100ea084c14350cb8a3e19ea864c2fd1c3d431e39284c4a18b03ec85450c385563c226aac4690c2535468618d5508423542861c423084a37ba860c3711cbb379c17f8e5c9aaf355c17f8d72a17f11ac3c050bd93a215a285dc515213142e6781868aa16f02a404f81e8a16b17cc31150b38e1a1d94858c64d0ce542be34286c5032942b627f90ab890e1272854c48509da1272853c65f025e13b407d84c51ec61272852c6dd0e4542862eb867ca0d31a4434b8612a0cf1d5c3484f0f9e1e1a2a6dcc07100ea0aec1424d8f9b72063c6c746a18a9614c203fc02b00b61a8403f505d80ee01d42f146998d32127282cc0ad013e11fa7c5c6970d2137c682e877a885f10bc24d4cf9853e07fc1154bb381aa18dc0fc8ff10cd20a6416082c5043217442c3839705aa190c17983130952068c794463785322ea2318c6310c6e130a5d6c2030c852ea60fc822a974f19543454ba381aa2aae0db80ba954b0354545c1b90175294e23083dc949f0a5c13c8a4d83f6098a4fbc9f719f208f472a49f7849608e41248ce88f071e0c3b149f391f602ec039835493e31a5c3b546ed88060fe46f846cb8dda1b2a4ecc03f024d27463a1877691f701d415080ba91db036c06f8d3081df03bc1c347478086009a341c6690c85021615c80850509018605c80a700c208aa340c1bb01d2054231dc45f07b90b2e22c90a085870b2c05282c28b2f0ddc16e834e8a6718fc29982f30b2e0d741ac863b0d02078c0ea89d48d030d641ae83570c7e0bcc4e481d7157d18ee33285330c7e0bcc2cb835706ba0d64331863b15762724546854d06e23f7c3c3878d0e361cbc3a185410a862ae455b88ed157918ee1ae835903aa27444e2854d06e23f7c3c687430ad213bc4e545978d0214cc2cb81e30c7e0bcc556863b0d030d9c2cb866503aa276231dc5970cc214cc3a3863f05e6198c3258aa90a9a07544e3836914461a041cc82bb0c762ac43a885ef104d1a062a6836b1fbe1e343a1856909de2a8a31dc68305560aec55885ef0b8218522cbc5330c7e0bcc33286630b2e0d8c1af89c715522a2c1b7863b155a15347ef87870f1a1c6c39787430a82150c5538aa511da2aaa31dc63f0a660bcc2cb835f06c614f44e345978c7e14cc1798aa10b2e18ec5c2459786ce27bc3328b0f059e198c5c086610e8e192c2a685970d121e1c3c6871b0e5e1d0c47d45978cc62e042a686810c9617b42ee840f0a822dfc5c1848509ce3bdc39887270b2e1d2247dc5410a862dfc5be8b8311db1214273849b1dee10842b3463b8c7e14cc179863b1541209e78186888c770d9c29e89ee8a67209c47688fb01ea1994331853315522a2c550836f06c6271c0898aa70a7a1f84556453391da23ec29980f50cca198c340864b06ce0d7c4f78b0f1702044c1678b7f090a14f45c18b850a9223fc27387191e061c9431d86890b2f165c26148fb83aa23b433288fb06ce276618d89dc91f723b441380f50cc62aa447d8aa711c6078c55649cd8a4219fa47dc82711da147c33f81e30cc62aa4556854d0a7e3ce45528aad0bae2ac4551847b08d613bc76e48ed904e199433186830c960d741ac88ed11f6044c28f89d1138a19fc1b885bb03c627542a68fdf0f0e1cbc29f89d3139a3bdc20785dd0bae17b44ec89bf88d63d6a47dc82711da0d641ae80f50cca198c47d89d1138a273c1b887e103c6275247dc82703aa23b61ac835d06ae03d43328663151a272455d837102262ae43f0853d157d209e332863f1fc60bc441388ed06ae0d741ad8213136d23b647689ef06422772476c36306d2084c52448278c7e0bc408c80f50cc6209c1b4835d11da23ec4df88e3149d26fe31f862e937b) (ReplayFast.packedGroup 6 0x10463df8d23082234a23dfc8850f7d40be7d687c0818f031c8174f058c9a3c14344512386aa0e3288dc5a3203903c607883869983446c11d8cc0a21f033c032510988b61572879c4190bb940a606a81e70a7a07ba7c3c25d05053d8e14c822a9b5332a40ab8da89dcb13b427984f9187d37f66fe88c109e222ea6fec4fd09d6234a6fbc0a1001640a40444dd587c234826ddc4870935369638d873d0add27464e8856e9b4708642c64d1d902e0f0c4124d19892a190a3ddc04f00a61eec26d4cc1846e38c241dc019001614e441d48f987c232ea46dc6410c7e138a463c3ef07f6341a452c8a51d7a101c76048a587fa0ffc76a48a187ce0fcc1f88eca910b0fc41f683f31dbd20ee29d83be905334641f18d108fa30f8c67944259a3a109464a47bf8f7e100c2028ed48f7f3b342038ed08f671d9438d84a28adb193434443b3815e00542a18184863b1ecc18e856d0f7e0ecc442883508da04ac44643b38f7e1ecc1d9856d06561f44424846d0bae21423e8c7b30ada4464410846d025620a23dfc7b307660c742b68321110a11b42eb888c8f670c743d98839064221c23d9d119063a43ca1d9c0af063a02841d9815303dd127e029804f009a33041f58cb88767127c18e8ee5016602c40578051009e44341c5883910e21e9c1b785190abe397218ec31d1dca15b41d9851f0f4e1efc2eb849f8ada19e48879122876715b424f910d0cf21984887912310721ecc1d98051047a093473f43b380a201346fe8ce6805b00b41d9805a893f1f44772831d093e05bc3d3449f8bae174c3e880f5063a3b942b687bf0a3220ec24f88c108da231a24fcee509ca15b4450846d093d20ee772856d0bae0c743df851907f220ea3f7c4851f25127e46988eb090a3e4c7b1849e8fa31f4418e8ee509ca15b43f785d30bae1efc28c88a508da228446348a580a6014402688d311d60f0c6d6823d1949228647788f911b612147c9885f9ec623fa3f7c7d1063a3b9427287a7113a225c28c8f8711311f4677284e51142368c28c81d5047a36ec44e88970fa23694323880b1efe0bdc42f835d0bae084c45287ef0bd242f26ddc56d016602bc029805107da15647364da5912e04043e84da3863a15b46d187a691430c7477288a10f4e225c28c81d50fa2040440591191b4a02cc0578051009a15646734da5a21215b2450c31d0ada22846d1c5d70f7d22867728519107602cc0578051009a157c6738d0f0b0a08d466b483b8ada02cc0578053009a0f842af8d16863b3b9405980af00a6014402788a10cea0c7418a8641107615742714ca380a6328c1f683f91b75328e029804d11af32941f08ca29077054c41d85251dc920ee0278ee500a20c74187836b09ca15b405980af0a22157c41d889d1146226241dcdf7009e01341f683e1197e343c0aa84b119550c76772856d00a6013c6d1831d22420fb41fc815b02ae36942588dea863b3b946d181530ada02bc050805300a2013c026883b19c232c40aa8c9f096207a466f811d07c20c7241dcee51b46144441d8839224a226241dcee51b461444450856d1baa119c23688d7224a14fc41d5125825e449246bc8db0baa235a892cee50a2202cc057804f009a157c65f4dd5864e21226d1c8a10ada44240a9856d00a2013c00c801500164494893815b02ae368c6ea81230a860efa893c3f922414496028804d02a6013c00a800b1962055464f81a3024544861938838914344344504dfd809e013465f8d2d05fe37f2450d1211141448e029804d1c063b5c2028d16a24315b40268679221e37dc701c3ed07d634b26fbc053009e013468b81571bed22860298051009e20e489086790cc2443c4508ddb1bee1654701431d90720c744055121825e226488fc6630cf13f1e07e84a28f7f1edc23687be9dcb3f1c2b6805300a2013c0268ee51a4e37fc73c8ed305fe0fb47c68838a23b121424d51198cca440a7e3c56d00a601440278ee509b6447488c8e6d1f8e376a88ec04f00a6136c026823d1a2e39d41f48898a213174c2eb910921fa11b4428821d11f1446e71082431c9944463319110a233014c028804d07d2100c6705117a22e139c27d8898a22f227427488d2a213174c8845115906a0acc4285113846608dc67b4593816602842c9511180a6013c24584de91af210410e88d6a21f02cc05786630abd43f6424821d11d539d6029804f009a349c65f84bd1a2d15b62b6805300a2013c0268ee509b639d46938cbf19ce345c17f84bd1f1a21027e3c4bd113139d62b68ee50cfe02cc0508051047a092473a8fc71ca53b9605980af2132157a2b6c56d0f7702cc057855c8adb3b942b680b301421eec29f847c8f77013c02687ba9dcb01342b68153009e149433186790f760284059847f08fa187c3af4dfd8b2a21323ddcdfd02ae34822b6c7bb0ada139477285190f6e19542b3873b1e061a242f785d70f7d3b962b687bb015e02cc2af85d70b2202cc05880a100a6014423f86011cea3b3c2cc8ee48f7715b487e85d30f7543f62b680b3015e0284028804d0a32157c2eb847f1a4208f473a45938bae11fa2b6c5930ad91f7e413873a8b27146428f84e5221a3dbc2c990fd1099164e7b7910d015e02cc28c855f09ca02c4028804f0f661f7c1c58e5d221e444432e83c30b2544461b78870a21f0dbc44447df815e02cc28c855f0f66))) (q (q (ReplayFast.packedGroup 6 0x17bc30a529587623d52856c0fd21594a4e1948a90a523010c10c528f8a964a3683690d4a51713ec1d88467093610ac387871ea5130c6c5b6528787624832942c011004a0efa941c633085d1a8624386a0a5030ed42c65229a4522b141b08a34a4f749ec937527f89fa14042828976a4fb0ca419c8a8ca4f713fc2818c14a4f311b41b29250a4ef2dcc27d8b40a30349dc5e948a5914a2b5458384fb15dd229693c88a5230149e6567850115d149de2838bb8a4e32d542808b3aa4ab0c6c92a526f935225f427d8994a3071214217514da4e245348c1926ea4eb0b8c1a74ee5a4e2453492d89951dca30e2938d27724ea49c293bcc35187e13d4601527589d614046055273809e01340ba5271982a13a4628526f987213bc603526d82960c3a935c46b08da2b1a934c4f11595499e513836115694996932892d09e62b2a932c50909de24ca931c54d0a962bc28e2d1c515894986235924e8b97172c2e78ad2a4bf0d441a9807505c54976039807506a5496e28584f10a0e25ca92cd25909f21434605525992ee13d44cc4559814e1562171c2e305ca009a92bc3310636250292ac32b166148be1af922ea47b0c7c91e52538a3e19fa928c2af2139493e2a4906d1ded30462358467182149362a686570f09492e2e98f30a493174c33e52478a9a13c43bf856ca48b15345ed513986ee44e289bd1370c25490e2a78bdca48316dc2d9846107ad48fe2a684f11e0948f619a894c8b93141c2e490b2a2f7121c8bd523b8b76162a413c6550bde15344135239898648de3938730a46b06640c252339d8e3b3c1f38d208ff33c0c3fc523186ca2982917c36514bd48b614c8622a4570d944e1522986be0d9453240898072032c04452278a9e152c62851c7a38e2faa912cac106c228c2911ca2f06c22afa910c4670acd487e16e90e09fdf19147f7521d816e06121f7c40107f60fbc75d521b81ea065290cc5d10b0d485e3338642a32b46547cb521585ba19943214f579eae42c2909c48723bf121462549c987623daa4d8d1df13620d844e4521186be0d9c1b289b6a41f03f424e51eb8d1247ac2b3520d890e10ba905c32b17d5482633186429aaf01ec6ab520789ca469a902c0111fe1480e2a68688a403199418851ff80f6276a8fec21d078639328c0c50715911cae3a1872b0e42195c242854d230147ee16e91f98cd20c528fbc5190cc619f28fac5d7223d428633190a0a3e702d40f3442f8c8e10ba8f8c66b028613728f7c079032d47b61988916a3d711942f68620812300ec04851e9890a12728f3c3ab0c8547962eb8620a3c717448e685b50c4e30647d94da3804a004c6d151e181b20b028efc36906c628928eec2dd06ee0d4283dc07b20f5476e03d87770e2210c26d1c3a31b4547661df858ca3af00ec04551d586662f328e9c33317e1474618c8b4ea39f420c86c81430a5936966d284a2a39b17442c451cb95c60ce455b516f88a245ba8e4c2dd0d0542f62a690bca38f0c645b651c586422a7a8e1c2dd07060d3a8e0c10120c546fe13c8398a37b19842dc51bb8cce16e28dcc6570a9e3f4a8b4c0b7071512062b484810ce54246848916911220c7c41a506d8e5e41b28dbc32b17ed46d67c28af2a36700841c351b18922009a8d7c65906de1a2a8d6c1c7017546ae19c8ac2a353459c24d51a78cce13628d2cf6d206d468e28b84d88b7b17bc2de8faca3430c4c8cfc1bb01d206128cec0d708fd466e3a1856ea3330d9c1af8a00a32f276c1b18ac4a32b0dac0bb8350a30f174c8c351938ba6161a8c8c46d13a1463e2729098a31b174c7b7518b8caa17bc344518981b20b228c3c6610b614616195831b165d3dce0978f72a29713fc8a5518389e2141c60051818936130c1f08566a2ff009c17287618926190a208c76108213dae2438f6b206d45f61948a98a2f743547b5cf6b093545e62a78c4ca2ef038418a51758926051484151739ed21cea8b8c1b3030945be22e8624a0830d64820516d867a24da8b5c2b9051145a6197831910ad459e390876d216145961dd9163842a16328b0ca1f020231128afc6450c8e2bba8aec5ef174d456e021828893eb0d641b389f4a2b3165478251578652249a4e3c9c715420d744e45155a2aa0d9c1af89fca2ab273c1b18ab88f9b1f3440283630f891f361b3835f0f99454e27d84e71595454615d8398a29f038c094514d89f613f42738c0ca29713ec2738972a2930dc47ee8ff70d15451e1ac836706be27ba857c64706ce040485750a78a9a3c12848c805105a0c943fe49c786c60d5c4e348a589f613f456a469581861a520c8c35d0321228645088a497470a6c5d1503f890a429a375c0d90dd51dc62449090889b179c81f4413889a104a3b4c28f0ee100ae0158768a28b05cc88751438a721eea0b0c1b502c145061b78f82a27f0d6489f5111837e03c2786c51122213a1614f8f0c9d073a1474183e719d944fe035806d208144f615180ba8e271b54389513b86be0d943f6513985ba0c4289bc7110eb544d614c822ea26707e41165131861e215a897c64106290f2616b8350873b0e741e4512d819a023a895c463038a1572894c03f0251449e19d832f125138461b383691469363e6c78e1082bb057464d4c198cd216c23dfc5cb0b8230623b0c7bf0ec1449606882c8910b221455a833512b92216197833b1259) (ReplayFast.packedGroup 6 0x14cc07990e30cfe16ec2c2842706562f2c9228c270d122df43c383710dc63d2a351c6790b7616143514eb58b761614213402b833600ac300822b016e416c187813b0a7a07ba700c0e501ce190a015c6690055367658585c1161930ee32692e89793174c33085b68b570e1400a80ed09263bf42d546a3870a190c07584e30a8216ae29e8c3a879b0b8418841cb83a646b2015c2e10d0603b48108312803344dc0c182150426176c12d825700ea00ac6ce8019004e0f3487d4019830644dc03a825704b6176c0158d9d0b0e084c35185ab0cf200640e5832b06664c442b0c5cd1789072e10991c5235500660c1913700ea095c2ed82130056096c6ce85870d4616ac33c91370bb6060c527827d00ea095c12d802b0bfa36742c383a100320ed41d28eb50bda084c35185ab02723bbc1848305076e158484184df0a8e13940e58f051792474c19593149793084c8d58b07260649ac74e45618ac2072c291914d1d723a8476a8ee71dbe3b6c6cf8e010726108c2608bc88d470e842db83cd8cc219a40cd4081879a1a8c0404d9d842a084c2c285d30b4a16842d18d9d2636009a75ac1cb08f536761d6864103360c447f08388805744dc13e8183149e08542ed825b04ae17b40c682650c0208ac05380b708ae118c79f846120b636742c383b5074a0edc38a853d03de054c75a9085221a148c01584111db31efc60b85c5183500ae291914d082234a40158d9e9d6b085405387150a7a27dc75a918506560c6c8ea4eb584264c342e085cd15a1367605b82130b0a0eb42a1863d0c821234248853d062216ec0a88c3b884e0cac5e5924516fa4304613cb2116462c949518b2896fb2dec5c18b7d25462dfa5e5cc2724862f2a0f7c0b7014e07ba213cc3b259a4c2c986926324d6367476c8eb51eb6109c1b78a90a26f178c22e91370b0e0e8c98ec54308394c6e984819aa63317144755305865220d28eac5c116592f2e3248b2b170a2fbc5e5865906e20d642f38fd2a26f44dc141861d260944de2dd853d0bda16148ea9193243217fc2a185e3081e44dc03c8285262f035416451d58bc611748ea86010c3a472a98acbcd17d62f649518bc4a6272f145e6925517b1475614e91cb834a0a1289bd1cb23a60cac988913723a94c461998bf6a3a70cac8e951cb84264c3c8d59137239546ae10991ab16194c3e5838339157d44de23585e7226e076a92ac46724a94c3657f8b0515a62bb49548ae0a6172afc55a8abd156e4aa455c4c8199024272984c04f015e0e2418753078aaa051c27151ab842646aa982c2870506020c93ec29d059147162e591c38b9a2b520cdd0a72389060e2a1819b04ba177c2f1845d083a49f41d183ab0b1a161c10991c30306175c8e24c3b96062b3c5748a9915ba4c145824bfd88da30445fe4c2798ae303c62c8b671876309c982c21d076211a47325255876213ec762418384ba177c2f1845d0a8610741d583a30b0e470c2c68213003249f40cd80770306464c8e241838c023d14052818306a5471692a91c4a6072b141598b0ca4fb066c12e85df0bc6117420e83a3075616342c38213214e470e00c825d05ba470c341834f07023d144f9861d01060a12853c33324f9060e0c1819f01760a74142419b8a86066a4dfc5e7137d066e12e85e30bbe11749818077083a00647a68353030602ec15a819b0509308661390a718413d361bc8f4ca607020c15c8284a6034c045ec4def9bde13ac6f7850512c537be5e784f912c137ae6f78deb0a0613b4606530197c613b44b652ff8a0214344c652fd977213d45e752fb8cce16ca6f7cc39132a13dc6034deb92fa13a44ce4cb79bde32dc1f68deaa013137c80484d8a5f30d9452b52f7958a0cdc49e52f5814a028c1c552f38c7e19ea978c3a107b54bbe14d838aa5db19a42d952eb890e12145ed52afa55e1dd2974c6570cb22d9291bc489246d3fa632b854f09123fa434452e78a4219ea972c487091230e20c0c0dd03014b8e19d8804a5c32bcc27a8acea5bf3f9426246398c7214c28cac4870eca1d8c3978f03232a14c296dc12d061d431e86387628de31bc45e64f9b8cd63e6a8e8c491242d1bc68e88ae28d471bc43514f9d98a22dcc4d48c6525b63e72138c24f04e14b763928762a46f197c91b52db8a0a13b46285237825e48da96cc1d901754b5e1e085b0a46f48dc2984f738a4a264461a8c031ee62d5285cd0b90ea148be288867ca44748bc91152d58a9e1dc47f39140a5a7222c34652d194f60d9493152cf8c6614c23efc7df0ad131262a5854d189129ee2a58a7aa59b195c32c8a94a597152c2a68996a48b152c92252578656495a964c327125548de91b84c4a58f009424a52c589ca1272961c4dd09be117c2ae52c187623b1476184231b254afe234842aa57b0a9c09c5291a522161a95dc4ef15914aae9558c0109e625c2956d2ad181613b44bb52b98a12301a95bc0b708f94ad62818acea567124478a529da53a159a885d10b0acd47ae39e878723d54ac61578614a0cf124432142b18562419a957cf690a614ab6274850313314aae277850913194aa62a592a2a0df13ec8378f54a54f3e04952c6790cfe198c29252a38762119c27d8f7d1b7547ae32b854d23d54a8618d8b5ca53f15348c5529d8e861d6a602c46b08ce301294dc3b1085d428e1aa90a306a14a661568614a52f)) (q (ReplayFast.packedGroup 6 0x42d27ffc0b51ffd40be944902ea4df4c3480f51538c3a1772817c58d0b1218742ee85df07460a5c20e8b8d814e0b02079c1dd0a8203cc0d2854303aa07640e481a31fb214b45c68db905760a1493785bb22a64a842ae847d0176410c0278053073217b49998da906d640ba8a9c0b905464cfa5c6cb8d01e6068c0e481d90a864a449a883991f22454c1c65351a6624a849a25291971a03cc2a1928883fb07f49484b8d83062e329a4c3271ea30cc454f4b8d834607540ce8f7f01e63d440e481d90a8608649a3800d00162e3412f80bb254317d48b785dc971b47742968fd9072e0d4c1a883c92006190431f82e5008605242c392c30b76187c8a68b8d269236a66d4815b02aa32f25c6d2a11719454e05c82a922a54d3e0dd80e902914d2629689a9132a25f492a898aa513293c99885df0c3a421a81ac021206948f61d1802681e7068c17b80f29f3b0e8c7b9d16f083903ce2a181a501e64d0c9a492f681e706949a1854303aa07640ce8065039247749a3858d00ea097c7a981491ee617742708da3083a116c99980f29ee717d488280ba81e716242dd91cd268e33e429685dd09c2368c20e845b09b603cc7b98f9d171b48f48b640f3a5422e34944831b01e54a868588feb0a9a152c9509262a69b0e8c2c652f7a5ee1772528c36506b2294297bd2f72697004401291d8a693368c9a391d9083a004405c8262a68f177c2f185f5268b368c20e534385760a229a0c4730c493d2e1ac8f4aa67f11f48215327862a0c440e0814aa56705a418a4c2f95060d846175271a4e2141c9935287a566437a617cc2f182a30fc62d85eb250d03ce2a580f2a5674c049594f3f8d1a3e0c79f533d83ae4cda8afc32b16150a36324915e83030a340c0533b82863e6c8409339854a08aa99bcba106830ce4199833d125506061a08180a66b117c1ec533389ca136c8a653318bba178c0fd92f6862f3e5416a8316a1bf0b5486f532f86b63f72996c32926550c5e18b830e8b5716ac1b68eb6a6572ca42a58b2a9d2b33d474883e71d294b961f28d148c4f409480e8626a3bf4b948ef8c3ca6174c2c199839ea65317cc2ee5327966a2cec27e8b40a4df18a49378622a6133c5495d9308a35b19a492186428d471a8c8d64b1186da2c42992c3a121cd4c8e1d092baa4b74bdc2ee5259a4b64962990caf9263f0cac5f1531ba1621d9438d93130936121498ac33906662aea989c33306722ae25d2cbd906da2e92988c315261f03b4321530d814a028c1c4530982160bca76bced71c063b8a980c66b0ec14bde2f192e98bee098a533ca6909fa299a965c5e32006162295dc2d905b6009a921c2df24854ae602880b126113e3e8ba8f8f21c14aae5358a8309f629e226ac4d524f713343215137a26e177a937c45708f9490e1708026a3ab33cc2608cb2a3a70a9c11551c5a38a25c42858c02a38b141427e8976a35b2e241b88b30a357119c2b74c4b8a9a312a8c2d27b24de4ae461f518186da0d5c3468ff7068d435e86b82f505b2009a8a9c47d0c493b0e8e9930e9d73152c2a69263065e312a6f7c46708192e5e6f79300810319ac24982e10c85006600c85f3226e096c12b81830102414c2eb8a4f0b0e18a41158b969d6b454c95d8ae49b2712242a78f92973f1a2c8d586888103150400c85f3226e096c12b81830102161c2c4822b173d3086452832f1fc12e7e5278b9d8c522e5e7d383cc971b2b8c5838aef16022b5475a92a2873f3ae45f84081803217d42f991370bb6096c12b824f0306063413285bb0c361874115853d230a069414482130b0a0204086c8a506563f82040c5ed010204349858333073d04365d08b9f1f59020604085ed021a0e7c2f68f050336151c98591ad248a474a086c10d173a0db41ab91810f0e1b8c7a58ae3160e2bbc92a8ad4821b3c148588fad0ec60dac1b68f03021a452c8d5439fa6262fc2086cf05171a04349608c210a962e5a040cd931d8a3a4c76180bf0846111c040839b073e407475e51ad828647c426d849107b1461600c853d226e095c12d85f30c3a060c291852d034a0a241099184973b2e745d251aba35e0db458c854b162d4616115819b2042452a4fbc9f717b146063478ba718be152c6324b9d973a0ec45ca514b82860c3a893c11105ed438e86c866b171f19041884b8d971e153c5c646ff86da1bfa860d27716b53f867f08bc517b213ec5f84fe1a302140427e8bbe9e7f19545bb4eb9884e4c5275acb010a9e2be2613c9350a9e24ca4cfc36d06ae0d0a4ccd2cb133e153c4cc4bcba2964aaa5d5c66d0c852e8697b832b066225b25cfc36d224d2dfe5bf8321066e254a5bfcb31064e25b25becb7f06e22c924fbc32b15dd1a8e1b7836d163d006600c9137034a04122d5cba517562e745d792a31729109e5f5854b17e104365cf854f1741041612b9317051103ce5b68b4f16b62d049518b7280571b7c3c44019a26e096c12b818304260064015918d030644dc12b825b042609f400c802b0a7a293c10a85db0bda180411580a7016e115c231905b03de03cc08681051c02495c7df86630a863ad41e6c9f7049a092c11f8cda83df19941e640f3a26e060c12b8601016e416c230846308ae096c115821304fa0064015853d042a176c03a824f0bda06742a180f30c7a19e42dd85850b5503ce2a1854103de1a8c31f864b0cc6) (ReplayFast.packedGroup 6 0x44c0ba819103e2142c3e087c59a360c72285c4f31b5107c633d88dc8323013c026817503221ebc2858da88323013c026817500a213c46d48d1b03da39d2089c0b3015e157c34c81130322153473a831d233201440f6c23d1cf1064600a800b0226049c0948699097e205c0f6819125c507b618e88dd03230cbc0ea887a822712fc469831d03da205c46e88cf01ea0144027832f063e0cd443d88410f5e0c3c89c811306d6218c3ec8f9703221afc3c341ed91a60c7405980af0abe12fc34c80a100a2013c00a8e7503e2239c3e287c102261f8c0c281ed11de200c25e8e791c320bfc0be8857227221b2401c04f263237fa3e2c4f302ae37fa0f8c3331cea195c18e869900a2013c416881d09e2122473c8dff1cda1ff40f887c5022632fa0f8c81d015e00540c681851c3205f440191dd03e14c6627788a6a5c719ec47a51598d32224418e86630a9a21ea88bc33525c541062ef824f20812306028804f061d22760be8ffa8f6f0b441ac8344897f12fc19988c0897f1a643db8817016602bc2af854d113a1a643db88170a9a02cc057855f118213c4028804f009a12fc67391170f0643fe1b58849061e1ff265fc1570f2d12fe325804f009a43f441286690ffa39b425f8cbf21fe445e1f9880aa1ff1ff44248782a1fb16648ac4e6d90923e5c17f92de91831edc34c88c1105a205c6fec54d0639376e17e8e5891a7234c34c4d1b8a9a1eba460c7b7118123d62a688dc91df153444ec05300a2013444e48c18d3202cc057855f118223ae34c831d11a715342a588ce9183014c028804d11ba229c2a6831b10ae19a447e83c3113b345c11e8e6c90930144027882185fa0bec6ed47b78cd6198c3db882d0636215a3dbc66b06660ca43fe46998d3223d402980511a362124193831b0f6e20847c2889d11a623bc31f86611eea23ac87e88c1078643fc88b86751cd523be34c88f520a223ba68dc69911ea04ac4774699802e346c47593190c9e0ccc19e832910421edc42482d51eea0bcc99d88c101ea234c6fe84850d3219ca9bfc2bb0c45346e199832926fe2082477c8ef1042346c1998bc911e94dfe4248e718cd2440a477cd1b11de2f2447a8e710b420ca488188489ce3346c5e488f500a601442fd832910912f2602980511791346e47780b301621802675c2ab073123be4778051009e33ac47a8333067a0ca441087b710920b547ba830f1f36440c6fe836b0cd216f44754ceb80a6461c18e805300a2013c02688eb0bde346c6758ddf1ce2055c26087b71f0a234a68dc31d0a8e014c028804f009a43f411e8665062a330c68d86410982420c4695199896e37f446484e711e9465e8cc9196a423198c9bf49b1a42226c20b0c0e102c11ab633292e6808f011c3565387806a3e229c2c2b9056a02ea9c1c0411ea6048a9c0c3c300b234529bfc5150cf94df61098288a52b1c6c94a537b80820efa9bcc15126ef0b6c1795375853a2a923c1c78321614dce19e833312614dc62a58f82a2d7020c8b5535d8bbe3a142dc5333a05e0b12972c8a11a1a4b94694530b828a137c99a84dca603051418a52719dce3b4c1f98d26a1f7490c98050c182760c5275cc3b70b0d39169ae8bd89c57121c250493f86da24fa60cd0871c5523160e283888bf719a42db45aba4e2430200cc543034a231400c82130512162417b861d023a09ac2ee42579c724ccc72240198a8200620e5c1b720b50436106858881e7152c5b940198a8600642e880f3033619a487d88c5239a085490c9337077e007c1d08c190bf217ec0e540198a864dc400c80f303364ae446281a5050a01d499b82572542072a00cd37101e64cdc0cd88c50a7a4c2c00c8ec3021a44dc12d82cb210e293c2dd858d075e06a405b845b20b6489c98d85231d7216aa9b8c18311894dbe0208126a44f473c320933a9897489c6258c5aa6db0284059847ca6d712441d6536985ba3e6a833c66b20cd4d9e5748dbb15f5006600c85dca6cb17ac23393638a9a1e02984c21726114d860cc935f879206dc851535d978a13a45f1535b86720ccc55a535986562b8a9abc333156d4d569058b00a6a708649a8c1f91f354d361998abca68f0ce45ed534585aa1a0a97ec5f7205e189297bc5c51781288e1ab8a22a47b4bf42758501177546ce2f985de9d0318d434647618cce1d82715d33125ed35ee8d9826284d71634020826a9adb01dc91e426d838a0d42135d34d23b1099e1338e811b0e09ac71a42679ada099c1368d7a9adb35b41348e2aa67f0db41a253338d0e390a996c4550abd4bee05080b1058116d62da92fb1e752e3605c8b8ca05f0a5c803c29d0bbd30be8e685f31743293c2ef4b9fa10e17724f9c29704c5231607985410a7a068c4628fe1021a3e4419c8321218123168178b9f033a068c079853d0a86150495090b50efa18941cf85f7185e231499993451f224cc45bf8077083a074c0e39006918b3dfc9a3819b1742098416e81d3038e0d4499d89f306d6231446e4b9fa05e068c079853d0a861504950935126664d147c8820f2662193499f90870bda16ec85887631e063c145cf932ca6a33dfc19c930aa05f067407985430a823d9c14b829b06a640ba9a2d2f71f3a1632999d35126654cfe31285df08fa029413152b781464ada999d2a1268a4bda965c1bb02954a462c492cb2513010c2c350b58ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x4de13c86ea80af02dc051847e800f00146444003800e00146448157016a32240018ba90189000e0018007836a34ba001c2931a9216946a585a91a7e113c6448007000606e46a34007991202d411481f90189000e69f84c11a9616440d380a305f204dc35c86bb061a0f2c02b8003000e011c14a828b051e34ec69c91c51a6d0c36260821e8527093464441ad84f20b120b9c1c102a1059e31b80c5848a34ca04ac0d51fad018602883090c863bbc0768efd092900160028d49019e091c7e58d328093031469a4005819e018469f80050526352c69d80491a7240b414e8ffd228a34f46a283e3061a34d417d81670d8e34bc25e81ad02e61ae435d839d078a111404a4167809a0c3c0da81671fb60034007937521c6052a186c5a52805018606780c51a6a4e540304293800a352c0678293009234e2149c2a9072e0dd20b9c4bd02b204da062c0cf018904d6154911b08c2007c05d413181d64c3a062cfcb230901862d4806107b102562c885950c0218746a440739dde1d1a024c049047234d2024c0051a960a9c2d28ba9048234ca002c30d1fe634bc0028d39221e054c11c8d3502e6351422780cf205634f41f183c50df61be435b871700920be417e8d3b054a43c2024c04d026a04dc47681a7035a06bc0398d3b1a8e0a9428580bb1a86116ca0380c4800b0c34227902d1a7a45146a283e3078a1bec37e86f90d6e1a4c38b910f02a6025469a82930b320bfc0248005026902568168d3d019e025417c86ca812b033c09881371a62069c04a81ad035e01cc34f8d3b1a8e0e5c22d845508b235046a18603088d0c3625b91451a8a12f469781b5019e059c186814aa1e343c438a46cba40a1c522f8c28f04a21b2c2f851c5852e0e5c160825d0395461611a8d329fe7033c0b38064970f3fcc27145a18b42190a55bcab71a1a0fb47624ab787c20f9c68f450da30a471493f850d0a0e26424afc2f11f2200fc091433b92be0cec19a832d17990cee55b833b15c52c6ea04835b06c22a82268cb8706de0db458d44cb89a2132c321540d97b228040808ac4a817490c8404141828205d2a04c35f06ca0d64524495f931624bc197895ea80f10a42108d4080ff02f403f476985f21da2a02c0410251111e2108446a80733e431b8286a80317cc2d94e5da26a0a7c8d94e299cba38a41268ccc9cbb09141238ce89043208472e53ff86aa06f41a74a0b9222282c07e89d6927f24fc4a0505f890e417c2974b1186de2c429fed02f27f717dc31153f5a7ea19fa9fcc17d1fd14fd69fa8586a7ef0d841b189b8a7eb15c49fa47bd8f7a36ea9fad3f1095a447c29253f387ee3b329f8c5210a32155a9f7c43b271d3b3e69083f31d9d4fb62459216a7d71214275849ca7d315f431453e79eda14d29f2c63f0b614f8e2bc86288a1f122c28784dea12701d4039909285cf009401182e6a7c30a7c2dc53df821204f42898174a2c70ef48b14f8784ba3e1c9eec2870196022a9edc20d20e94f6667c85dea7af0da438653d58b724f4e79d85dca7a311747a253cf924e251c0808906a79b105c2ee53cb95ee11b456553c98a52078c29153c782d20c4a98fc333263d45f6199917ca78b1404282892ca7870d9c50653c1941a03f44ed53bfa6ea18829dec3d509b54eee80791350c454ee6234909ca76716e49d983050c854ede1528fb5276b08a410082f0a7670a9409c53b186220c540e0931121c2052a71eccd307e238f29d7c2d905e14eb61098588a75711a430c4e9387f23a4a87dd0fb004d4dd62319374a753118c22d85dc84db06fc13653a789164e96335814309bd15b62a5856c9eb319442a48f58a5bf121432b8fdf0a9a139c96f47e78fce1f8c32489db1e2a0bd2046c53d030900ee01d808ca0d7122c8354f65a23a12147b253a386e20b4c1a153a18c8e1924498539f8bde19547ad4b8f8c7a2e3a5c3cb8706e22cb29cec2a504514e6e22983dca7334e641258247047e38729ccd399046a090472a53999c6e08e471452cf8a963c0c7b492cf0d114e5e323870ca72b004c38a5393804605429c8c3f11ca12eb65d68262a71f116c0d4538d975a3d729c5c5cf1259070e0e1814ea7130edc013535180da01ac6ae4dcd85f637326edc2ff1bb54c6649b854d12654b8e190831b157d4b2e4f3821d143144e62e98588853f07fc14f822880bb038402e814888b3034414c82c887bf03a496543a788b20e9c1ef513185aa00fc17950ff8c6e1632867c0e10299403e153822e864b0c94591832f15210c96192831f156d403608c82f69ceb15242b4446f9bfe490c7cd4447888e11ba736c2250431386695d8027020e0bca6ffc3d30b6d37f616a93512675346e08e8f9099d7116c20e4cbf8c8218fc26e48f586d61d4c86748ef8c7e0bc2469c37d0731233e7ae839890db1d2c3c5486386d633aa424c0431ad9200e39e87870ace182434447d9809e497c0748026818b0314806470183f208a2285c0d3009a071480741f1843a167a0c8c71b0e01044e0f88191022602cc057855f097e1a64199854d0fb2139428547d980a2013c87f450b8a9a014c0288fdf0f061e242dd87670b6e20947cc880a83e3064419988168323064447588dc8323044c27280b3015e157c34c8051009e064447a85690e763c0c7ef836b109244c20c8cdfd0d31044e05980af0abe12fc34c804f009a) (ReplayFast.packedGroup 6 0x3c1e7cb8f3e9e0b0b849884ecd8c8a42ca75dc36720a938b61ab933e9bd719ac98344f989f237aa607c2df0d053026604854d181d37c62ee85e308c244f26f6c0c9206536fe32286491601341e01f8f8882cf06fc0b34ab78c7a44ba1e2c3c5156e0fc41f483e31a150f161e28d0707fa0fd46894d079d76100c68343c5878a3af26d4c2a5045d369e2a6879e9af7198c91741f18b8e07c26a5c46d104f15bc413873a9a9304bc6fd4d4782fa1a823a0c7050e81351625b8556888f06e42234d439fd642c2309c5e70c253506112820483e3197c1e181f09a7f191c6f84d3da18e19ca69dc17d255d1d5e1c987568ef70da42f4877a88af115c0624d398a0636fa69bc515214134d628b84da9a67171c10e8e6e878b0f147664d318ba64432697c66709bd342670c81151f2109de1b4807b1e0e09da4aac955048208e470f4c018bd64f5a282c5e30bba0a8c30044f989f213d497f44f99a1213e42828c009a1325c42758972986b4efc3144bcb97964ab4601899109ee30d2354c06d0d5121b681a91288b3717bc8ae886d0b350986130820499130b441ac82ec861b0b741bb830d23b931661898315054a094a62bc2f10c7e4142623d2f305e130a628d867e891f1904246848f1e2a163425582f4982343d42b44bfd8e361cf484a4bb38a9a15a2555c2d5250d27be1bb82dd20e526de0a18fa90b3e490c9a946b39bfa4062357c6b30d5d18e619092c88c631694807459d8cb618c42ce43458f0e1b8c3978639068926d64f789b706ae26d24f7c36106b627ba545c36906ba2952505c0532645274e68584231a11264e6a88dec92ab38b41228cee927f24fc4a1832112b924fe19b832716410f5e1d483d691db004401081228fbf02948f947d594161f5407d810112711f564c980f915d51da6064808e8e8f033c86e471788a21072384c0e723611bf607191708073032401c808a8df70ea41ed42b584260ad42c646f98b7216dc2f685bb1e091bde37f8b268dd7152c3ef452f8ad245cc29746bb8a9640ec29846b997fa304461446b7a7962bca21ec5e3050e117421e46b3847e38a2357ce29047a08d466c46ab804a098c15190f28d4f0974143461388d6184a34ec21721151a562eb928920a51a4e99491b309c243ba340c2bb0c5117c62fb86b28bcb4aec17a45e1a26240622d7c6331be1169e1e985b08b3f00fc01a81748b2b0b547cd456585aa40647c88399062200fc5d9450b8bce4a6a090c02300260482238c0fb01fa274a22dc07708b62a2a22fc33115f1116622c8da702b632ea22cc15502ae329a22acc470a9a315a227cc4918b11126199893a888f3d1c2af44458c7a190418944138786167a1e5c0b504550f1e6938d2b0d0e340a1e2cab707f234521cecaef066226521bad1a926e50c363328f8d062649ec1ef400580a2001215ac3b7077a12cc86b429386d217ac8ed428f86d217ac83d428b8bda177a13dc68106a109461ad8aac83eb09742f141af836635ec7bf816781c648d20aecda902b2057c0ae40c585522aaa024c93f06de0dc44aa401d86ea1802003c001053e09ec74282dd000e19a4189400783fe3d8a002c1f900e5000600080d5035d000e0b4814a8003001c0028c891a720a3c6a48001051634d42d4816680030004001801d1a6e01d4024401d849e0314000828f1a92000c1458d35003a17920d6c297059105fe14b81ac818b0004001807700931a7c02440ad852e1f52000cd3f05260a3c6a480b9018a00041b982c91a96180c0568d350ba2500a056c265088a001464482371a6609e469b81f50be1000602480c505760a3c05c80b3015a352400194030b4a352c0008d4320220c32000c0c5051e35240028c8902fe351c00082511a6d031614780b91a920b140028c89051634d406285d10c6d0a4e15a82931a6a0014644839d052e0b0413c82371a650e761478d49056a0dcc6a582931a6a166469f8591059617821b9c61d24f90ad61498d350b220a3c6a482b50c3a0adc6a585991a7e000c14a845f06190ad61498d350b220a3c6a482b51ffa0b146a582970b3234fc16585e2856b0a4c69a82b50b22001464483731a7e16646a582371a6609e478f837588ba178a1b9c59100060a5422f830d08c2352a186cd47072e1a1c69d429580a602ec00f83d885271644002816719110a3e002829284a73e7c115421f859617720f9c3a12235007615385a5003906c614d83971ecd06be69c80078492001a09bc5af0c8502762f685dc80b7112c14a86aa80970a5c09b400187da113c00081b1035e34ec697829b072e012c2c8805a80970a6c1f6844f0096016e06a8375000640a416481690c06351425c856508e2087a025c5991a6a0c2c89a4001889e0a3c03681f3000216641ce400180da0a3c22781f300960dd43578693013a1aec353869d07da000c224830d043e000469784b700b6059c0a98d350ed2053a0f9c04b06ea027435d86a70d3a0fb4001859108920c3410f80011a5e12dc02d81530296053c17080ed0d0505fe14c82c504ca17b41e0845b078a35041e386f71f9e1c240f985a704a234dc14784130d2a094c19f837302fe34ec69891112765094613c80c483e733e41158d3703e60a3c12843c58b220014644828b073b059c69a428b800a0a2a001c003009334d4024828a86eb030c003428b847a32220d3c0131f7d)) (q (ReplayFast.packedGroup 6 0x2adc86f8e712572127419c8053009e013445387c111ba23f427b83c31a2a055c6fa449d9efe03d40278051061e0dac7388ab721be014c0268f951eee0ce445387e311ba23f44648363078612142748d151cd6147424e45c38b86140427a88ba8b8722642758896897f1e8c1cac3390ffa1e8c1908856865b1ff43d1805300a2013c4029091156e0cb42e18395022612fc26f4395809a013c3fe882d222e1e5c3d18051061e0dac02987eb03ae205c3e684f5257247ec4128d1d1f3234543b786ef04920e522e1c32b0f45147639186ef04760e52196c04f00a21ff4848830f06d61e8c40284e5257247ec16e83150c9619ac25f85c3065a0cbc3e088fd11ba14741e188c9106a207640e87190e4a3efc473481d890a4b122e1c4e5105a209440b85c30f06153c40e48358202075c3f14805914e0cbc40547fd80a2013c3fe8ab7242a4ae23fec7fd06421e8a3fec0b10ffa1e8c05980a100a201342eb8bc90592201442686011069214628d8f0d022520d62f7911519f6395a402c32110a11ff605880af07161e8c0298051009e20143fe88351bd221c41f98ddb1bc521c6028804f009a337417f8cb4906b014c028804f009a456417e82fb19620fcc6eb47fd8f460144026832b0d5e0f343fe821325f5201619088388fd701449b492b88f471e8c402910106660c6c44888350d5a3e1408947a390e2220444680b3016202840298051009e013416493050fd64e1c9c4883506520c9c44887a30a32148443d869908fe0c7423691d5272308e46715389a23239c42ec5387a60a02c444080a1059221c40298051047a092472690f907ce161472547eb8162220405082c910e2014c02887eb047a09249c88e4c8fd74c14058888101420b24438888d00a601349ba858504261fac15787d199e21f4467b5375809a43e411a93598472333a982c88101620284028804d05920f328acc051009e377617e82fb1bb937a6028804f111337a472f4881a2b24c1444080b1015e01440278315061e0b741c44881a2b222044448669260922068ac888110f619ac982488190e245642e18051009e13d49ac830f06d61e0c2a78880a6b34c148acc0b1015e014c028804f112221c48ac90bb10f64d6433086650716222441a83c31bb6378c17d8dd6a6b34144448515991224564828535789d64472121c24319c94d4e25d8de4869b190c1a68baca61f0d6c1ae89c297274c3c5c9933f895a161a987cf7702324cfc7c8930f257a3d740e6838d26a30aa42ef533fa57a4c3c7bb839913e6077c991cffd0bbd4c462a68480a57b04648444f7585520e625cdc63f0c8216dc95e93e497270464939905d02320bdc7ba8641096a010c16d930f27110a8e2ee85e305462eb25c5cb9b171611ac5c94b9b88ce11b45cd530f85b23dd2983c32b145d35562f38d54a5ff07e42c44ea386722ad2308cc4b21920cbc92246098c12184475150c9a4c6432457d52dd8a721252964c5191e614ad603d8000a55f00dc956c0cf0e290f961f293f29dab3b2c76a83e11dbd43ee87d8ab506662f1287dc32b06722b52833c14300c1358e034806f1ac502a6054909307113ade33584df0c8212f2758c2ad05662a2225ed06721f512ee25e84c109763aba25eceb1097a3ada94dd29b06420ca45f1529b96ca0ce4593529986722c92114c2a704514a1e08484b49bf30b541894d5389122f4205fc0bf13be0ca450040bf86420ce44f6407d817e00be017807c9aa30eac9a249939aa2264c6a984291bf149fe89e89daa4fb4d645e6402b80560c0a93dc329165d46268c480b901b148d682a85049e6712ac799522fa25250142c652058cca432a901c441206547ce0fa845d2099476e5838c89175d47161ae835913b546c612d85dea3532cec5b783c316bd46161cc81df018943262a78af29dc30bfc8644a698a0213f45344de985fe37a2305cf7f1f220e1206ecee10c163a6a03ec0dd031e01f2039c64305e6039c03940d981b211fa8b9c4b724b23054279897c9af301b40348d78a2e349644ce8c0d0a12314225cc4b90976378a204c61d0bbd06462748f550322102289ec32b140144c62f38774a02f0b8480b512f84b60812878c5d90b111a3632a854b0d1943be18d8b24a1af43bc86b92b515d143be496893709f624c286bc50909fe2b227b6cf6d20c940a68148764a18f11ac30c50b38cde2292850c0cf1f95126e24d83af0b193a0639b87350dd21e34740507b85520e22094c023002604a282ac5ff0bb93eee05592431f7540ee7a994049f7719ac7dd940aa0531c6c8555023a0464f0407d80f915dd408e4ca8913020224f231ac36d0eea3f4c37086351c593a067408e2ca0234e5c39e846709f615ba7f9c6470c922ae27f5d1b716193f6e7ed8ac3066225aa7edc32b066e24ea378c33926ad0c9684c83250de13f3e85282ec93eb2a642838a8e884727d47e789d480ff108c03f4fcf93ea0d745564fbf8912153c2614f9f86e23e0a7cbc6510912152433992dd0985045e5b6831b160104260848117004d115e2f4929881af035c22b472b89d21caa31cc31b0c713e2632b92028e8f01343a345a78cce169a365c0d10d952c6e1328b1a800706d40014f6385760a0a02ec16300b937fe28993a68dfb0a6c81141a18cce37fa01cc1a1007106660cc86fc837701a49a8418b8376062a79fc04d270d) (ReplayFast.packedGroup 6 0x15247bc48818382138a065c283050e032c164487b91da0bd2438c36706d2289a42bc0cb011d002e0058eb6897b002c25e485180164a1a426c00b230921260058d0680e7002c039410980160422422c00b1f7521060058df0891f002c247483f801626da06bc00b01ad20ee0058d089073002c61a42b580160ad22f2c00b0bc9116e005845a8e13002c384446f801611ba2f8c00b0be104d60058134906b002c42440c580160312416c00b2815209600592d8903b002c8d6480b801645fa402c00b24e91ff600593848ff3002c70c47eb801635b23f1c00b26111f860058aaa8f9b002c7a647c580163e3a3e0c00b25751eee005924285c7002c17147af8016497a3d3c00b21b91bd600586f48f47002c5524797801623ea3c8c00b17451ac600586b08207002c081475d80163d82377c00b1e291a660058f168177002c05d40278016009a2e1c00b1df916561ef83128b274fdc4fd836914ad143e1af92f8893f0ccc567432d8492337a18ec48701fa3f3c90742c7866a0c7c4a141ad86b60d64513418f810e0a1a098c33d12b904766028c028227008496340b3a05e032c16340b181ea3dfa057d17322e10286127828a80a703540d6404f844a4bb2026c0e10295005e098814a802b274c648400b802e002c00a804d05ee311c28d80b2809b013400b8665002a143c882404d802e19ec2bd8015802e005400582f1063a151c3f58c4705ee02bc050816f0a4a15040f44015802e0c742a386ef0225002e00b85950016013c02690bb002901462368458809b013c0058595002e01349528f0d002901360288213002e047418e85470b2a02c405780a100a601342c985d70b0a0b141e281e90eba068c3fe8524823b013c2ca91210f4d01462ca9105009f002c00b8f8d22321994428804f2176170c0288898809f005c88c831d031e044a00ac841064e1eba005c015001602842ca80af009e0cb4026849f02ba047429c81e8893f002c00b851b0b2a150405780a103d10cb625b8595002e0cb43e28698865b14e40054015801612dc29c81128017002c25b849e8017002c00b857b0cf5002e3c88595065a0054005863f0f9a0bca3c8c4b70b2a005c08987970b860144332910480a3005c33c85850cf6002c2ca8015024e1e442bc80508f2f1e9c198880a8ebf0f9c7324595802e143c7c2849f91d6005a24ec61913e219ca1d9cee11b9a373a1cac52902b902ce196801500160774059418f8a8e1272059c1e302450146029804d194637046de83e7194d005e19680a100a601440268395114e1e5c34c8017079a1f041cc80b30f4611b42338901116a189429f85430ebe44ac46485850fc60f14291816f0fd6328c1798101105902ce00b804d00a20f343cb80b3014211fc9b684370c36177200bc7970f76005c9b6861f087e161a00bc395114e014c02887e1002e091411e824d07f20fb47318e210b0a39ba00bc7970d320e5445387e108ce22d429f88c909f6150c3f183b3065a1eec15d8df700a2013400b8ce5198a32340c78f2b193d005e3cb8699072a229c3f08467116a14fc46484fb009e013411a801719aa32bc29182ff103a215a00bc3950f2e1a6445387e108ce22d429f832d0f760aec0298051009a002c00b82190ff2104424f85230a5a0bfc2ca47f98f2e0e54453805300a201342c285d1078a23f4291852d043a16562ca88568fc31eec1ca88a700a6014402687e119c6344c11f8d230c3a478c692859911f91f860298051048a08f412687e08f771e5c34c8395114e02cc050805300a211fc480846d0b9a1eec122823d0fc3388c73b8e6907ce161473247bb872a229c48087970d3211b405880a1058a02cc23f8051009e013465d8ce3046a0bfc66988570426207408947a38f4601440268e4f0f3708f467a4797872a229c029804d107615ec2be83c48b8707741964395867a0cb400a800b072a170c3dd879b06661e5c7c887cd83ba048a3ddc32d03c6170e1ca87bb0b8612dc8cc85230ca212dc34c8051009a044c194927301ea1f3447f87210eda19cc126823f19c91f3641f88c11ce20dac3f045c3872a0cb402887cd0a46170c19488051082092411e88c1072e39423e6c7bb072a1a6419487cd1072173c2d58d430a9621123e6c33300a6014402788c10b2a2adc842836b101622942a385cf0f051eee1ca87f90f5e14b43dd4395904a0e5441a87af0f360ccc3e68796906b20d4089832902323e4442048358a26450a1cac50f104a014c02787af072a1e6a412c5390ff21a642788651096e044c19481191f2220e42e793108ff31a64278865100a2013c3d385cf0f3619cc18787f90ec51f862a687e10f061714461481d816602bc2ae849c846f390c69382371cf1205e122823d1c4d2016026805119ca013c65e832d04720bfc67b8841072e23023fec2f30fd7014c02788da8f9b01440278ab721bd07b60f68d268f370ca442b833d0f351f069ba823d21f11e8e028804d0edf09249c846ef9f0a1274882451d8492393a287c1e3065912ee25d8de6897f021c144449d80a601440278ab721050e56335850e865b1e8c1ca849d065a1ff405780a100a2013c55b90df25723dfc25f8529023a079a25fc7a30ffa0cb4881849d25720ce473888fd114e013c0288ab721be23741e18f7f01ea192c2728f77103a232224ec32d0ffa1e8c028804f097e))) (q (q (ReplayFast.packedGroup 6 0x277c1b48a36961f2c3c1ae89de95571c6c5554df794b20da44fe4de98cce37a43e044ab8c863bbc255937a815302ac0544de987a616e26a9cd53179d1236246811e95630ca46f4460986b60d9455840dd8c120372602cc05246248926f8c5ed25ad37a61998a9c9a7712242a78d3a9bcf0ce493d4de393ae0da451849c7a28e271a2d6c5ad1ec5376e13c90449b9f193c6e7445588aa152c8bc411b85e20bdc08d87c0963707140e084da9447502458d8a23144921ee16c887a81af188c1cc80d70c51375e1998a209b9f19443298b609b9b16b41414dc181920a12531ca6306c20d7c5194a6394c60d945614d6d876e0b6408f4d3f8f82047c17949b9875e162a438c87113720d944e54d359b762bfa692c1df0f9934765cd83d30f81344e1cc8d09839a1d723dfccf90f7d341e7008122981f03b418945b78b6e0e84920430589164174607830499f7050c69a44cf8926133a182c305057b0edc15e43b98772161a537c5e90bce29ba662d05d0b763ae42c39241044a0af265ac01d0bbd171682e87e080c3153c7b24005800a01842e24c17816a028c16247bf84560a641414449867a11222e2c5cf0cde1efc2e28c1680c3018416a8cb50cd21a0c1828eef1e663e4265ac06120ba2e763f090188b970c240ba42bd877a2e8a030c0050666172a002c0050a7200142dd8061021a14ec3bc8b9d0c520af46488215015a0c147a987eb0bc52e762be800480c319bc00c80050b7632d403080250046004c60585890b0e08649fe8cc5173a17ec1604cc583c6048c7c84061998a16ec0304cc58a76001265ad219239a32d41d293451f5132d62dd853b00c132be5e385eb14b1324e67c91d30bbd31662fa81a8986b051462c4c0b8456474c9164aa58456474c86d4383827e0e0c187483ba0420c3a352c37f154919c67008174899f19ac98540618b0e1a942c44005800a32bc26788a700c106f60de907a80c3018400285cf25ee0cbc75145ada3ae0a12030d05d0b76133c75c80610b4f40647c8810f0ddd018600285ad0b4e324c03084cf0ce21de42dd85870b1207f481a90e1029602dc0d492908f8b122c32146718b76328c0ae84b30b0d133e33780190b5a1512030c5a7000a19bc296852b0cd616ec75c905d0ef2018426784d319220c1402187c480c301842c482d503f9169e338883b0b760014648830518161de42d38557186a173c473483b8b7600143bc85a70cde4cfc29145a78d6620ec2d345ad8b5a0014657c33d1925328e7ec90eb0b1d324e2e285cf12f120ee0fe85888b5b417418283b5077600142d6866f0a7e148c00c85bb192220ec649813b004e083497f8c0b0b7610a47b383cc992741743dd8c911812324c08386ee9927302429f85bb10da453c086842904560c3c8389020992316ec2c4483b860a16ec41d8c0b9f4e406c314483b8cde006418283bb20ba0ed441d87790b5a14fc291886d181204fc2dd821925fe0014978914d1816104441c88e7186b09346934c0ba0ba16ec239875d0799302685081749077083c41d4779a0ba16ec31bd37f0d02035c8a84061862a018418945b18c6e0e622d6d05d060a0ed41dd87bb000a16ec2d344bd8f7612f22d3d33b09b34bfc7cd446f88ee11cc05d43058b76161a030d2ff2671001682e85bb0cd248648e68043000a11bc002866f003248648e6806109b20c142dd9079268a4cda26cc0430cd241742dd846f008619a482e85bb250a0efc29183a10b6e42843bc906702e901863378305003207ac90c91cd00860ed482e86690b7600149208225004e19bc1dc8523214238040308174800b19bc00244d7a10e4ca2182d219239a010c334905d0b760014182846f9d7249041128ba2860b11bc90c91cd008619a42dd83bf20f20e842db8683268a0c148a881fc88df48648e680430cd241742dd83b5248208940138e011f22086421f8680800b48648e6804320ba16ec002846f09ae3ae4245881c89af19a41df90790a5a06842d383d30b5a1362237d219239a010c334905d0b7611bc11290a109ae3ae49ef802689af4734334905d2432010c2dd85b1077e41e41e9908510724adc2ae4005a0ba48648e68043076a1eec2dd86690d06020400284d7062930161af922494970d9c0808d3e94930cbc57a49b5936a292c1ae836914910f7e1ef830e8bf3122c27145b18bf20f542d84c0393320cd48644bc98146029c2ae4559814615625d1c5c310392dee83b878695570ebc88e4aa5827e0c3a4dbc381070602ea08fc11f136d165616e859506a1292e1b189b48b5b16b469781470d9117ee06a84790c51135e26b85fa93f7038c0c449f185ba0ddc8d091dc93a7078406242778bd609da4dbc10f004d200e17090c08c0b153432288030c0a1c32307cf05264d18163078605248d264e3dd864292030ce41948b208a1f143c93348fd9efe23ee0718122823b04745fc434586ba0dc49b8854b02fa0d12475c1b71f6e07a2473cc090a96153c60548dd8f0e1b8c7ee45b5853e16d2464cb4106422f12461c5fd0bfe02ea44bcb1116422c441b88b7a835b225c0d68aa29183230455a833112b92306195833712591cb6396853491770ca419e8942916b0c9c5a048a782323e42214c0a51e4910960da814e8843264c0ab8015802a10942108429192522661988327151d225e1ac8365149522461648280911b) (ReplayFast.packedGroup 6 0x32e20f6c557078a239c0f646f5a56e3a6a057c6f5015d23ee10783b71a7d21ee04f80ab058921063af823920f633cc74a83e119e11e6e233846d131101f603e82390f3501f66d78d711c9e01f470246f5a4b23ba2210cce107c6337a0afc41b0175007600e8ce307fa399200ec40307ea337a00dc01b1892450c00dc01b0b12006c0af8421003a18dc2c38c1908764cc200dc15f003a006c37a90191e86210237ac15f003621ec00e82bb0c3a3d0c4f985de8037057c00e801b1f223dfc37a8841873206dc74d92fd07191bd600d8f7f003a18745d0401b82be0074476803f0246006c37a8399036e3a6c31285f323a617c40f2852512e11bd615f803f0246175c2e88e2501c6380452791dd0cd9057e00e815f220a041c0ef81cd0dea41742f846f58bbe01d47b08b9e854334b411e8e7e82bf00740af82f105ee0b6408a905d0ff2077c0f181cd0be243cc2a2415f8bae077c0e693c9230a00fc0af839920ba17c42ef92a10f2d057e30e85df00ea07ec37a815f0ff1007600e82a11d461632150c01d0b120a8400e82f7022a0bc416c82db0bb241742c687eb0bba41542fe81df039a02ea150c01d21b901ce11a8ce6803b0a8400e80730843108429488fb1e1a3dfc01f812301c60f241cb8587270614ec4b84073803a0a8416b909303be07347bf810702c205bc33f820f0b0e01cc87c8ecb0bba097c05d85fd175219b41bb830e88433dfc952853b07574e0c2c343799e76168c2ee401d84260a8400e83790a5213e447d8f0d06f716848d64379803a176410b820f05420b5c84987f90756097c0ef81cd017617f40afc41b0bb900761508f7f0b0a085c109820f0ba6324c00e8379224623ec0918d070046038c33a83db07920dac1bd85a11f723a6c1e284210bb621040acc3c5235a057c0ac8327197632cc661860d167d25c65e591ac88431684221884108422fe45fd84ed235921064bd89190bd225c21bcc2a10ba6007412f8f7f0b0a085c10790930ff205bc0ef81cd0cf602ec31e841b10820eb200ed0450bbe0de400e48cf9a1e375468b42a185424eb410785a1119e3b2e2c385e30876421a2d0c0d526650a8615093c90426083c2ec8ecb0b4213e477a88cf0bbd3bd62d291ac8b430a849e482170426083c82e85d91d9607340f187f9230a453417783ab1d0a46b21d5c5e30bbe0eac2d042a19d960e640db8ef51f1a19ec3308fcf071a3d1415085de9deb3b2c1cc905d041e084c7ae90910bbe178c22e884c9d9703545278e2584264c8a686cecb1d8a101468642438486444c66a823b1c69090e72882431c4938fe66a8e4107da38fa74dc57d1de93a4e7498e9aa20b0bcc31f8679220918de6dc86369ccf399c67251fb847a08d466a51859f224612882cf9103c6148c88251d583c61512733ce6707f239ca8dcd1b919c60fa467051b987e2100c73451ada35a08e411e8cf6a35b33941248e50a2b345646724de5a35a0bfc17d8de4a35b26f472d4e6b99ca39ac1f68e72a343392c1f38e4ca1834284890475f8ebe43028ccd2f10b0d46169bc8174a2ff084c6234e6f9cde33a269dc35d1a7545e67d98fb5073145ce1df847b0742104247dcf910bc223ec8ee51718046004c09151599cce0f9c7355147814a02d40f45143a14205b417b511785ee045417882d9222d416623d90591ec1448e73882d51e4d44863a682f6a23303540f480b50589445e2c683b5222b41743fc510585e605d416d81cd02a1440e0c29122a20319fc2bd92a4a1f3083c41a4e6f849a08f473783ed1ced437e1248245047a387286ec2f702de311a860cce319be0f846704971921225c44b9891912ea0da432391b8a12315ec292507b847a1d7e3af83f907da398a3afc75f1cd141de8ce83dd0789419e67883e119e532ee68f81591975055e0ab8cb71be70fe41f38df29fab010402182f691d723ac1cc4fc988da3efa414c8a110513ba6774850909de2672774c9a909ee3142624cfc91fb20bda06ec0dd1dd23a843068ede90273ecc7f882f110260bda227cc49089d313e2338c32889f313c2a7844e9f9f02e47ea4fbfa53a1862793c2f105e600fc7934e1587ce38527ddc5851ada0bc27dbd10704263a8e75182f6832311a41d881909dfb1eec8704bdf8c9e19445ef45af8b5e3fba30ac65109e23fba1c9c3930c293b8619489010a024a62534cefd14d22a32587c66f0b5527764ee8b0e9c333b8470c4f5986e245722f2d0cd0426179408a9107076a3d622f2c2132502084c86691650bc93e662808fee89d713ac28084f515c913ae56584eb15913e5e809902d0511354e9758d529f1f0d549ff884e9ec33f14377858886bf0d7c1b0891492830ca419e8339128109c67a19045040e09c27acc7c105e13d364d2846b130d29f61568a7c9e6b0f4c799c52d201112fe1578a5a831f12fc029818e9e4b2b3c2348adc9e2f0edc3e04f15836a0522786cfb5053e41126f7c0591bdd3bf61af8361144126ee1b18361137527761b1835713b93b861b1836113653ade32b8fbe9ac713c47cb4a7389e23d62533c3a51e651f9e0358d62887b10f42ef462b8c8a1f9a2d7c62b0b5d257e16a895e8b9319142e447d9a4ba1f62402ca672555123e82e848e856b433415a47e3a4ba201208dc7e3023529a61b28a3694cf299c534850714e53a8e0208f349ce3433c9bb814c9c33)) (q (ReplayFast.packedGroup 6 0x7c1e781cd0ff90ad60918fb70046101c1ec41418282041c10984071e3e0a7487c85dc853b17642c3414188f614b49c183c51169047e2ec811e8273043c03e81370036199c09c82f705e63ecc32082db05b2355c0a085b31736118414e80d5039a417405d414185ee0bcc320801b0cce0b6c16c8d571f66085c109887b1bd2077c7fe413980fa04dc00d8139007e0bbc107821310f61d8209cc01b0cce01f417886410272043c09b8141022a0ad41e9905d0f810ad600d810f0cce0bc43208d4884d3334c11a8ce2828311ec296850d270622d48fd801c823f0bc435782d91fe1043e09b811f0bb2043c17b82f320ba0b6c692410f826e047c2ec807d021e4eb443d814105de35b42c541418bb24eb443d8d2505e1047e03e8b93102604dc08f82f705e60b6c0a082b510f634920a0c2f305ee006c15a821710f637a406a8ffc823f006c08f82ef27d9047e17882d9003605041e9905d023d0506087801b0cce2e4c2458d2c80fb04dc25882f71a4612c417b9179003612c417982f7026e114c7bf82db05b2190431f8d57042e084c82e87c107a634fc2c2936b0122054c23d8de90bb61174420814109ca0624505854700fa1be45cf407d85d201f4134823d0a3905061e981411f99355e00d852d20120f4c10b905d004d12c609b84530962355c08a8d230bb2006c178905d0c8218fc3e0858b074235226abc5d911da08b41e644b188a6006c2588d5705de417434c92169aaf045417882d9222a0bc4320801b0cce0f4c6a4cf2b1f7a137a258c01b0cce114c296850d270641747008d070d3200fc804858b0b5246b2229c1370962114a69fc3d31735114e17982db05ee417422985d91a4b3ae4377445385e60b6c17b801b1726085c377839922f23c5422944b1972642dc69282ef05b218fc0878b93026e006c08f8d3f0bb212c41d0858a89631764087848b201212c42c54d3f8c7e122c1e98d2da01212c42c64d2585e2006c09b93ed1a47176489983cc826f04dc688d1f5003533b617b82f305b61bba505c6fd05e6190431f8fec8dfb3ef479584da8c4f14b479384da86173dfc37e41378a8a2e4c7a381370036122c15f905d056e02ec18582f71efe0bcc527863f0752189c2f146b39faa282a313d1b305950ea60da87a309c50c2e09b82bb056e0afc82e80bb036a006c1d481b30f460f24359830b0c4d1ace2708627895e136a1d4c397026d0c2e99485e307b200944f94137803604dc5c9830b0bc20b54335902724321aca185c137073206dc185838d1f9e0aa43be8624803b0074733430b8732424c9508d24826f006c09b852d06160b54870430ba28e0e640db838d026e14b42578f7e826f0e640db81e9013e451c00d8ced20323e442f082d50cd604dc794830b276104de335831503f2002c38490e5075204dc3134ced873206dc8a38ced071934367de9377029133b61cc8f470efa3d0c31493b70b0a46b445a8ba1918e08e400e437b86f6366a463c8c717420ff42018e90974333d41fa8cf0918f3a4c67b429989624e0a09cc299027122861d0855b07b21884203c0b9014e0b12200ceb307f23aaa1fdc4111e920fde5d083f7080e0fec2008d0a90534b9445088c710510566676815907ce0fe47564ced9d5233f41f68ea699bf083c3b0c76123a2009a65dc2cb203a177265cc1a90a092fee95b8f1884d333d464a826919d92fe61fc83ed1d1d235e46b8ca697430fdc5d083fd07ea348a5d0cd1108063b224c4c3f91c2917e621f862903e61892229c63f1bd20f4c89585f880372fe4229801b05ee07547ec44538036077400d81d508a622ee2a0852488a7006c229867b0c7e068c17946ed9bf61bb465e44538036150c5fd801b08a615044c48cb91742010c0ea84f90a7a45cc7a9814d11752e86229801b0a823d4c0ea84f91972262480c814d03ba3f548b988bb917611ec5d04cb98036114c2c28cb783460bda229c4530b0d2e865d0897c88a7006c0ea845317f73e445fcc1a30035114e45a8453078a26241bc85d8974330345a08b9f1a91114e00d81dd003626242a1847a87ff114c8ce43f79a1a0ffc1fb83f91a510ffe68f83ff1dbd2e7e60d8bff08d630524c4c01b03aa26242eb85410a7a4a924c4c019003517ce2eb80188b6b17cc99485b5236523ee2f9935c8f3725ec4b7846b12ed056667f83e11a01006e00d8b931892056237acfc30731129e4cc8edc86f7100c1f68d9483db1e6c4d38469130905660ac858905ee006c82e8fbb0b19056600d837b0b0e056400d85390a7e2e4c37a84a7172614e429580af243216c40f685a79e76294c2ee44a78bae056600d815906f7010c47d41598b0e161400d8b93094e084c0ac848f0a7214ac057837a891f0a7c31885de82b3129c109801b172639c429f91790ba61da429c8f4708f60f74247867b20ee3ce447385a7228e168430081588b4f24644a1896f1aae2422247c01b094e084c2e9905d041e085c69f848f172614e47a383dd075a103c29f91791ce2139425785a108f621042d3845913122e7c2358327167d2e7e1938b3a93130c9c59945a792f625bc4bb897324c225d2253c01b094e41741db85a6894f006c253858705aa17642478682894f0b547c88f8d0cca129c3214971a7f2304a45ac8bb116a25f247cccb71be623e247dd05d11f522d645d88b48b633ec42d848f991f2) (q (ReplayFast.packedGroup 6 0x28dc03d85eb05261a1420786d50bc6093c147824104e510264f984089a27307c03d8a789a2313d48b393569a1b177c2ee8263017206a2684c33906522c92414c8290c360f12448c3b11ec901d63288d3c80e301d4038809f01562242307c2250c1d341e82e86ef0b1933f6289907e99833304670823319e525064a08b7e99db17ac242928a97f33ac45fb8eb117f1338e20b80ba99bf041c08a802699a73c6c1f24c1d86422d02536ca6d183a17ac53b4a6d8bd2179c5364cb786422dda620c46d24a12fe61578a64973f29142f58b4c973708b489993ae8b4316841cc4b81845a123c97f4b7d878634ca4cbc99726ae263a384c70914e2179c5444b1392960c844b2479b8f3628041ae8b889517146c7c642b18bd20ac253ace9514172fe483349bb84ba3e3a360c6c1218923ae41c858c916b484c25047c18f820eec2c648a19872310c1e18c06910302dc0c3487b838a02e465c479b86c60d5c4fc47098bd617a461944dd804e1c2407084dc83db07b43cd48399dde34621d2d05d02360bc41d183a50c7e0a8a1efc3df06a1204e2f885de8f8b05a418747b38bf2009a231c8c521011006231850487d71004532840107d50ac61b082b082cf09b40b390a289333a1c24c8db48f470d3c9ff838a8e9f0b2c2ad85dc846302e4118437b86f6325a37eca532736188237bc2cb1976009492d42d98dfa1bdc16c46fd9d4e33f41f88eaa8df30ef478b46f787fa0f8c67f46b3817245a2355c49124111a6631e83ac8c4f19041d645f98d5604da2f0c0a5014e1802202c6f706e21bfc5c043ef9d9e10147018d1687d70d8c4e143e587ca0fbc2f08ec907d23b021f2ced507ca3b141f58ebc8bc30fd41f18ed08b8b1a8c25888970a3a19342d9c7b30ce5162e9ee82828acb05f4706451d8d461404258cb7d06da0dbc58944779dda2e7a239c9bb1bed116e6208a750e9e2f52200c36906c228020aac15511ad0ffe0aa804887b33acc68183ed1d5d0eae2008d02857f0b5c3e086ab057d0ea697982f286171fac92d42d99a060f9c75742c58b4a177a15fc1370f810ade5278cb4838b098c65a41418c7e19040e28880827310541d6401ba182006a03ece9d047239da00dc07d0036068c7c8401b80fa077403e801b042632da00dc07d003604e48fa80188273417403e811b0026008c00d86990a8204e47c082d723a2190c33181408273417403e811b004a006c09c911f0ba616841cc8f5d1f9e0ad67a285de8273417403e811b0026008c00d86990a82075409c81418a5a22d42ec90591ec20fea09cc0230cce3cd209ac55b082101f603e81390732078c00d81350cd60b542f08f912032050418a81f926724fb4683414183c60b5429c8f268273006c09a866b20320e5c1098564826b01f400d81390282078c1cc81e503a234349f4857d0af615d4312813509b5050603e8139003641740f181d10eba34342a9857b277a136c1e78cba827304e4109813900fa006c85d905d02820e640f282b51efe0bcc8bc8fcf018a085c6f485d907990ad603e81e320ba04e400d90bb05de00fc29d8cdf0bb214e41d541418272035e06a817f01ad04e6178863f0c820bdc03e801b20ba3ef40a08b8681af401c162407d803601f47c286631f42035c7c885e11a0d035e03e8d1100fa006c7c28fa11f6e417434c86630c860b5c06b41378832178a06bd11911d5022682e876080fb006c03e85e11f224064044866b05aa37f43e28d06811301f416a85e12032006c82e8cde80fb01f415f808920ba04e42fc8137059609a41cc81b701ae04d431290f3204909a623b80c90885047e9878a8b13f1022615f813900fa417408f82cb01120bdc1798fd10d660adc2214089823e0afc15d807d0272022413482b5056f187c7e29024856b0b2c2218585114109a609c905d04d1047e15f905d056e04e408f801b0cce0f543ae81b5056a0bcc18586411a2614b43d184dc856b0afc82e801b0cce0ad400d866705760adc7a182f10c822eb48d942bf827201f482e813707fe0afc17986b305390afe15f803f0596417416c83a107b2083c3fc8f4685b3110c1098fb8857f176482e82f10d66161a09bd05d0272006c1e98ced0272006c09b826985e20506359858c8273047c03e801b027209a40a0839884d301f408f905d0272006c15b82bf04d23f4416c82f30c8218fc16d8f33075211cc505845b1072114e2c2844287530adc1d4875c85b3047c09c807d20ba09a416c801b04d200fc10787f9076a4dac20a8d0885b30bbc00d82bf1e3a189a15ac2ef0d32190a134c01b05ee0bc4320863f1a9105060db82691efe0bcc320863f05b63ccc0a08a0a84d31bf489593411e8104e682e81390bb201f415a826905e50ad608f905d02720ad489985d900fa3d8410981070a5a22d420883cd01b3101c06c42b5a0ba04e42ec807d05e209a616d8f6082833f3c2ae41398036047c03e813902820bcc09bc03f041e04da0a0c07d023e04e400d86670c820b6c5cd8f330b0a1bbc9b58415003607342ae8a0a8273006c33382f10c820b6c88b8f32826f0bbc3849216823f14fc03ec07d2032171400d410f84d2091411e8e2280fb01f400d8fa10a8901f603e81370272043c17b8f7f05e60b6c527829d21f2178a087c07d027204dc087811f007e050416582b5020e0b642038f1f0bb90b6600d820b21ce) (ReplayFast.packedGroup 6 0x42fa31ac3570c6916b615d85ac8b8b1bc493e45558cae369a275c2af04ed09860fa91f30839096e12e904d27fe230c65a4071876237ba01ec5ef1aa900e6046803d239a040c038858d0072096c01c808d02060bd4378866f26b64cdc2c683af19224c4c280931b2162050c3b2876d1f2e1c6c3a184a301ea05d428b91ab1d85096e1db825b0579040e17a808d007200f408188090cde4cdc130858d077a0edc15e87bb171e2072130c039011a00f408182f510120b742c682610579040e04682f50cde4cdc046803d09d6473417a8c910b1a2f7c1d793130de211c408190b103ae298c353922289d7023417a89b1007a473401c8c910b1216341d7931308e213ac23889b10aaa2b5c7664555a0ba171467d93a90aaa4e3c91a81e101752f7e0eb8ad689d713ac081403d8cde00f400c90f0892719ac0a284932585032e06587be9493355437c92be807b023417a866f007a4cda240c333158100f617a808d007a00e44128bdf14923244197866f1d861844240432f9de60cbc6a4480986720ccc4044bdf8a7200f25cfd05d132e1632428c48b0a26214256dc5e318b2177a4dac3331585040e322870d0eca4a0c339403d8cde43c42c683af020600f482e808d00720bd4648866f26964cdc3a789b50283324c99d914b261a050482d8812807b00f42c64a498ca2193c5248bde95af19bc61049b589d64c6a081c66f011a0bd499b8adb136a16341d7808d00720bd4648874f250a41746498ad70cd6050c7cd864105ba420c9c6930d0206177a56bc66f15ad2c3e1998a2495b726d42c683af011a0bd4648866f2696324c56b914b00712b5e8a6931a936b26d404682f5068126d604685890b1a19bc2ec905d1a7a26d24cbc3bd076e3bf2412d06b1bfe4cd41db858c8eb3347c1228e408ca706d418745b985be3502254c2df04550c7e24585130cd6050c9614237828605d49d280372649023601c831f0b1a0edc82e83bd0f764384046823705ea129e1998d48878f00642ec4237846e00e42c6831f076e41741de84a9103908de18f8df705ea023401c85890cde163418f85d9076e41741de87bb21c20f1c816861d27b20ccc2ab90c9046d0f1e2c685890cde0c7c2ec8f9d0bc633e49508039076e41741de87bb21c202341e390eb0a56090a1e3c1cd078d0c7e3378759063e02340ea850c86eb165c8ee8cf9233e0c3a110c22119690c7e046858d075e41742c4803905ea3244337831f1f2e194c2ec86690eb245ac4cb902f0b8a07240ea81a3104a230c29693a90b72129c18483750c85129e23d815d277a07b42534997a2d6163482e8289213617740e488c2863f00e42c4866f05ea1d6400c85d90cd216341d78c91063e0b7432181d506eb120c1ba43c78efa077c1e34759811a1512329c0190eb1023629c808d05ea078c9b984fd86664f12238c33309f9023629c808c878f17c43124257a6e642c43b2871b1b76128c2388996811b02342c6853d15ae0ae42c4902d0eb219bc2ec839720ba07442bd85751186095c12283c6811b00e4337808d0ca6163418f8588811b16342c4934b01192b5e6f682888eb333f42c6465386ee168218fc5d9250a34342fe85ff0352098c2f1408d9ea602342048f9d24b502368ee81b3011900e601c8541063e2b6c5878c9105ea2b6c2c683af063e19bc01c801906662a7456b90b0863f00e42a08c9105ea2b6c337803900320c7c6cd858d075e194c3ac867295b714f401c4ad795221a9c54c4a2995b62e7a43dd28510f51d663b2871b26ce2b5c3538d3515d909461288a2e8d4f1dac34b87650e0e1d6227eca29146617ac570403985ea00e419484fd06662a4a27ec4fd06521a9c17a8c910b1a33f41998a91138a2a3c510850106d217ac7664d9b85ea42ca67ecded268513f617a8ab106660bd435380390b1a1624194848f15262a4419e892703c62a6427e846b08f6043c7cb8dd495b717a42f38a3a93670d9c1b289b295af2b5c6dd8ada8073366c35382f5192237cc4fa917d1bf647349a191511bda00e406481b703d233f46e784810666498a6fdc2f51b3637cc23d858d077a162c14f832906662a745488daf1f2e043a6fbc4ad0b1937ce6cd82f51be627d6199832913e937ce1998dd585ea37541948a209bab0bd46488dd5065227141b48ecc9bab17ac9494db5875e3baa6d7c46924d62b3a514c5e70bd228a26cdc6a705ea0ca419e833303c6249a6b8c1e50be135b619e892e9aaf355c4ea49039ada0d9c1b289029adb24541b489049aaf0da41b38a2e9a934b8428392688d4f0bd4853443d84ba10f2275d23d065e13aa12dc25b2362178c2fe841c807b3e1c01e86a69a7b073c0f085f09a5b40bc7b34d2582ea348e0da81508eb31d6430986f9881e0272065ccf90442032a2e2c5a309c2177217ac2f5219a0bc416a858d0df2348c2e283b50f81348e00d8ee08b8b0bc416a82f5219a163437c801b075e0b5c64882f701ea09ac2ee85ed0cde17147d6451d8a3a225a1d2c29b05910bd67a182f484c3089413042f58b1a0e9417a4b8f844a35048fc8b8f027e416a68cccf91969345e5c68624936b17742d98625171a06a217ad01905e91b5630e93d88b67186c21a85dc85eb3d0c00d866f20ba1b542c683af0bf21f0483a8c911a12240417a864d0a0203d42d946d5803619144da858d075e02fc19483391646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0444e8a5491b3176477188178a7e11ea3abc1130b9a180c29f87090a1e28d4580893d055e152c2848fc88a1f19244c6443b8ca2193c626425398063d5a0abc46d0875044e089815704a604ac60b42539a62055c089850f04a623b440b832b144e2b442f485c10ead205e52b8bc10bd217042f78a3082af044c40b815702563a8a0abc113102e055c129812b1a622eb47c28a6111b20cac7548a5f16112eb60898157102e094c0958d3117e62f5c53d8f8517c129ee27d8a5f8a9a304462748178226205c69882531d3a191c9118a5f260e17a438685cd06560e4c5814a5f97da297c2e68a5b8bde17a4518cf8b2561205e0ab8f85102d288e2a5887a902f094c23681131a62298440b85e914b60cac5118a3094c313ec2778ea6902f205c23685cd06560acc8648fbe902f3fcc40b4a5b94b2296c530854d21ed288e53d887a91db191c3248ac890f7159c434918a902f11b443d85bf180a205a43dc87b180a4b449cf487b9cce205e22a87808cfb17bc80a44a98e4e1cfc5d94253a40a055e089866502ae3e847fa86db080e094a162c5e91881094e0958fdb118211b455f85e90cca0b1412989650cfa152c2dd84a8858b2afc16e8a23058a3f6c460846d0bd21e043e2c54b12c9094e3328ebd09aa0c541528d1882af055c2a0825289530abc7df41f983f2324a21dc5bf1ccd101e46090d7065623b2162c64712c1094e0f581139a62044a0d8ce850589044e095811303623e343328e870b6207bc959837d05be07120d8c113061a16841be8a4d1969044e095811303aa044c18684a90a8621ec2c6411384a607340898407036207bc0ef869e8227094c7c6816907320df43328e8721963e143328cb502262adc5d6425384a60df41868f4708751806157929688771634282843b0c0112a64c9858c84a712a41cc41ef8f8a3e32039c1ef102e01ca089c22b0226094a75ec66509aa0c4a759c3b507761eea4c9cf8d094b19941de84a5076e264a15bd02f056d3a9611c8ea49d63262c19b8bcc9d5f2a0c53f88e314f13aae5328337124938363348e0c9d0317c43104d3b86da152c6a3817d1d01335e0be8fe9113a17b439b86e92081332e1958a6486eb0ddc1ba866913e12b9e708922a954f29e408089c2819f2c1c580854b1566276c7a381e9030e05f42ae80cf1c16092466548fb8cd246cc74294008b2f19a447d459585ba16542cb83770cd233e41ef49af961a0cc44d749cf95aa26a6198897c931f2c1c19889a8931b0cc44d7927912490c76168831c92c3335c198832b12c1255e4ab898f06622b9a4abc9570662273c5538d3b15c9255e4ab890b1a7626324b2ceab06620cac4b24eab957a0cdc49a469b8d361c626fcc67b02ca37be16a8def1bf10e4627383909d532f841958af69d4f2b941958bce9d472fbc1958b049d3b2ba41958bd291b32bb41958bd6872342f41c888d899b743d42624cd795720cdc4984c8992d20cdc49c495d92660cdc55d46d7a4ca0cc419586d712b9269e4d38331160925a64b483311581305e569832b1785052e9938fb117520c4c05a814a957f2afc19b832b12292afe8f68a2491db142427d89608db71b6c19b832b126d1b6e55f833112cd1b5e2778962879723b4026c04d267245dc993404d86260c441e5804c8ca71994010822b1e0912a633291471e8e1bcc0d88095182e0c4c1878f71095107be40b8cd680071994001822b0ca607ba001c02105be000a266c4cd21be4d6466644cd848208d41228cda832f133418340798dae32241038289050601e41278197209e3d2a36bc6d70db61b843618f4b032e093c03c828493330b8498048f9828e06e4222908291cf312c6e441578a4a3e320aac8e7133223e40ab81548c0318042ee841d004a071274ac6550dd53a4e2ab8c4b08f611dc057852b1db907be0f7926c8007000c1894e9188ee3b7a1c9c7530f0e0e4a22bd0b908ad3a3e9e18aee9d0f0b741bb93c693f34714559836713f139de73b8a3506b62aca73bc36506b22952738c46d0aa92dee5bd8f888eaf19542f786910eae3c3a733c5ef20d1390627d8655078615347b243938bde0e4a671c46720dd313e27d84850a9a3e4a1c9c39322b911de23b8c67189e306a12fc8130be2097c67185dc9aaf355c7664e25867a24d2711c333067a245270ad0c9232938368fc80e1264d381616f8e03844a3e6a03ac0051fbe15341b592db00e923ee9948f3b11f537f62ef85e308ba03126fdc33d066624e210dc4c704364b6a6fbc66b099e4b0c24880269be74abc0ba4481867212024afd06b03720c7a073c66905aa257c79380e723f20c4c2d285a92765234e05d87fd11a537be7d88314909b42ac9f593468d9317b42d186c9240e3eb2249c1c9092516561bb85948bfb04dc87982790bfa2132231c14508c645d26ead05d11864f526e7cc030aae3b4c87e8e789b730e0c09f883a880310042ee4da78aba1b249e6456f88da15ba2b6c56d0df243523e6c25d209247cc04287cc8bff097482685ff0f45283e2a68a0e9b370ca419c8b229aab07446b84d4185ae0974838826127fe34d6011818499fb36e48218cfba2a217d40f280c498b3103c12785e2984340a48584bdf866624b256bc3332525298e1bf882c94a30ccc581480986660cf48ab425194a20942267c023099d181632b86048c23184476146a78bce) (ReplayFast.packedGroup 6 0x193c34986730eba1d948e7871b156e07e42c683af06664d9a0a0c009009e129c12880ff03fe29440ff843b000a19cc3b1872506662bcc6c98afa82070ccc8b640ff86662c12027c0ff009e0024283800521621d9438d81030281086e19c8b0e8283044c00493370cd6050416e9369243e41cc32182a52626036c24185d11752126a0a0c143057a1bdc0a08011004a2114810882c820703fc089801906ea013c07f81130012141c10d82bd0dee0a8c0818fa90d2630642c293310a5a3f6438b83c4857b174447d42a3800a42c43b18f030eca1cbc37b875d239e120c320856d054641cc7cd836b19f20a2c7d642a38666389210dc66b09162e7c4cb8f3d05463ea42c384090a7e3dca07fc00904a203fc10cc339136903fe1288009009e11244f78219039a03fc28380050c8a42c40d8876508e21c3210cc609066628ca0d8c143000a14fc06d81b11f362adc8a582df06d63d7436485de81ff0944004804f0892044c2ec84a901b503de23885890daa161a06dc5892522161c36a9086809f00242838005009e07fc32686730ed61d8c3a58f030e4a036c98a84811fbe0f0c2a6836b0436167206dc04f0012141c06d8009000a013c0ff8113003203dc291850701fe0ccc089801906ea155c29190c9082d03fe2ab850704ae300c12983e10b4e3b4a07bc0090a0e013c29f80db83fe00240818fa907b6044c00c8375104a07e42958dcf1bf5013e12880090a0e113c0028d428013044c027825118ce002406d8113243217448e6804303fa086426c898e81b7044c62d801914362a0c5838ec306ea263c10484a9187e21b408090ab214a476a004c04f0226094463381ff009e044c6288c5b0912312c1288c670032195c50d8b070c922a0c47b88f318ca0f0c761837504122ebc168817d0a621cc439b86d90e4e1d2437491db099216042c187b701ee03fc00480da83ff19a490c85d1239a16dc0218e6c809f044c24a8019073e28d458089db0a96013c57788a5090e4a8c57182bd084e4cdc56288391a762acc0ff852e884f044c5808aef090e229400c8426857b2294580854b146a155c29186a5158a0ab46968e9e809f00644ed83691602152c027895f266e24f41ba85090ad22acc39e817d0d7e064c03d853f15c5013e5808af909de195c16286eb161617b490c85d1009e0af2352cb0115f21224277842793b60dd4559817d0d750e7e24a811300320cac384859710da1a9499b920b227a109ca068bd9073e172c82f8839171207fe20782dd26d2178c0ff933a90db1394286883f02864734424c4cf0b1a20169178df28d4b1254089801906ea1c242cb8331100a1a94349c693104a21249a5858d271e496a424c8250dee4d2c91346a582261254384859700320cc41ba880500321d740a1883906ea17e465d86a5239d20e690c86d5239920164d189951226172c4ad475d8372369a36ac3bb1d66161426c82188d4b19042228ab726760dfc0ff81df1025165e19581130032312c2ab8523229a165c3ab940d041237244368e428b2f1a942cb8669243217448e68f5303fa20e22cbc6a5022600642ab8523229a1d541ba8c4b0b2e209472146a5822600642ab8523229a1d541ba8c4b082d165e2ab8c4b0482091411a8e9f1a4e39e481690fe882f165c36a81f926621a9473c841704721d7474f46d58b12390c12082351d3e1b5473c4755a04604944734709892a044c00c870912be14fc57383310c92205c4d1898b0a962012384c4950226006457386490e121d5c98f87550a7e1712402c5eb08ce3de2384c495022600641ba853f0e121a4e33485d10d251c2624a81131896155c384853f100a20967d4933103f2107435280b9014e293440948058b1a0ef456d8cf9255a01ca384c01915ce0cc43248817133a1d5429f898a8b9704042e544958226094458689af18c246dc2a58709188a13ec9518c33092a27bc5da8543188a287c8b085cba0c2351a24ac251022631842a589af161a46dc3848c4509f62a24104855718aa148c3958a7b1c861e346348fa9206a3e2433484951e7e17b434188490b964f52384c1cd161a2a241b28649063e3154277853f0e111d9e2f590108eab13bc9b2470988ee1c249b144a98a2620fc41243ef87de3b5a162c4a91b25094608985cd058a0ccc3aa8ec322da2bec51785e90ece2ba44528ecd2162094416e89ef1c291d9e51785e9039a0c7c6a481d51aad1d56162850708da0ccc2e688050bd20abc30c87550ece42c2402ca2d0a963d5a287c98b06622b8a162c5cd02260b14146850f160e2a0c1048365055e17a4784870d049e1d4c14592b08a1f044c162850f08da23642f48a79100a2a043ab84870a964a340e6887b081e2a1c2ee81df11852366236828d0b9a180c46c8bf92452427246cc46d051a173446c82af1882186473b83650eb627bc57c872b15dd236651a8a79100a2a042438a4b03aa270a287c46d0b9a180c28688170bd20abc7df850f0a962c0240bca3506622492162c5cd058a044c583864915060abc1b28a830bd2180c84e853f08ed0b162e68603022611b416282c317f248a43ab85e9102e32023abcccb14690b163ab81cd063e044c2e6846d0c061d5c0e68c4b0aae236433481d513e2061c73b82c50c9236fc63e8ab302fa276a162c46d0b9a23b427782c514fd23b62b387810e7a17a439789c314fe)) (q (ReplayFast.packedGroup 6 0x30242c6402d80fe19a469880030002148c01680630142083416f88ea8143000403f80031a62148c016806322ca009c1da85fd0b19018e334813b0ce242847cb858c805b34c4291914d000245943348063005a1eec30780a0805b040c092841f07363f142dd855700f2095c3aa8dc91a4e094c1fc815b018600b2050cd310a4645340009165103a009c07684450aae01e41b58755000a1e0a046c397088d01fe0468003000209940508013082a453429185d91f8a161c2c49087214211ec2ec815307f637b476c8d9f1a523b7c03f8eda882b000c20a8544892b16c43df44158cca000405083b50b1a16c40468f8d02d20c5421d84150b4e189a245c54b141d0286046800300020284245431f8bb20c7a245c5d9021a148c8a6847102761624113848b267205b41cb91ac891716c41874471821a009c18fc2150b11089e60485888143023400185450002459433280010f76028422f81cf804e04ec40193390625028688685850cca23ac0e7837d0ca502360018525063e3e3400985d900c646641138103011a153405042579dca149c2ab8755000a095a18fc1250a4a2f2c1ed8f8d0bb2328c11390231b96370c65483f31db1089e7c685d902060014027841100ae3a6a001c0010006089c8b184711bfe0c7c0a183d314c511c6113916309162074113848b0a7e0edc1e9936b0cd60f441cb88f90de50f461cc84470bb64eca113cfa10289057e33587bb186a009a0a2c5d9021a3ae48b18027028a0a8c422822a8273233c1f683f91d7d04861e88138800700040019163024207340ef86691baa230c11282270bba057c5d1445f841a1632224d1630b8510ee0e681df11a5000e0018001024217640868eb902120dd40e681870b1208542e19017004d048600180010aae01e421d86690a5602bc6628ee7024241d401c8e928243458c2c2820d17460484874443b800601e421d85570bb202bc29f8ee7000a3a4a081c103131d111e6e08dcc8877000c29544278732105e1b592d282ab193432b808c80f3300c625400380021994865859502aa108c7c68d31228a451c7a38003233a0f741b5837f0f221ac41448993175221045c88a03159e25dc07c807882ab000433290cb1f1a13946989145228e3d1c001919d07ba0dac1bf87910d620a244c98ba9095e005c0aa8841114625cc1988aca873f152c7be90aa86f7185491f84f10c0e3d5a19ac33521290d0614689d0866b3dec85542a38cd62662128c3b12305086e32a859a83ff13bc16241cf981e190a004c46d10f5000600480010cde073c0ff8517028620fc01c83050a7e133c878858d003220120ffc0010cde094400c81ff00020a8c4d8821b0de217ac98a80050cde43ec27a8ecc84a3073c00481d704a10b4619c934c84a307fc4d8800104324c5433790fb09ea086c2f480051d9907fe12881cf80020d0400481dd00020a8c0ff8e23000a073c3268fef066617ac6b641ff867a240a0e7c001001213f429c93728003073c000800903fe42ec99e41ff839e00240eb8001266e2afc3328679025616ec2e98fdb054a07fc15e854f12c90af64ae83310656258a0ffc5ef0bd2462c3c586972561073e00089b100120af4356875724fe073c0ff8517107e473487d82c317f23fac18282d10b890c160a1858d0b120eec7598f9b044a16a400541ff839e07fc0008009057a1ab493f875713620b0c5fc8feb0546171487d82d180f617a423482d1225a31c413b93b90866081c2dd89b885a3361464090d1012248ea0e7c00900020af40e78517028620fc2548848839f00242be800900020af435682d103c2073c990927f0eae14ec3b485c500f60c145c6901f0d3e0c3c0b48f3721f60f741bd853909d227da182c6ad24fe01ec990862521f6294c29c89f707620c1424290d2860b503408082ad15f22c2c1e18d8285a31d5c7f58bf9058649fc87d85d90a761da42e2807b0b9a362215ec9b1266e2afc3328679151604ac2dd85d312c23f6c2f493970ea61804152c96906563222000c00903ba0002151c53b001109460f18008800300240f180090a7204941289023102e079429d8769011e000419891ff15c5094600481b18af63e320d6c33115c105062748a4a82273adc07fcfe52315023e047892481ef16fc01e408f93160494811808f256a244a06dc24f1e1102862938ee5024a408c2238dc8811b117c4ce40098012044c87d80a101b6001424f833d17be27bc046801912be21b485887650e5e0ccc4e58ac91546351c566408d8226002487d80db067a2f7c0e680a113de023423881b10bb203da046c0db0012044c87d80a1067a2f7c4f781ad000a3b34272883f011a14fc19988a481b7044c00490fb0142305456a89cf13de2e5406d895f003221b46038a050b96304a06dc113001202844e78a6b15aa0d941048649183617a415786911e121a5c12785df0bda4ac42dd8ed9060a036a050c009014203fc24f8651000a13c498840ff86662b2a050c009022629ac56a80ff0b2e305400c8a0506ca08243248c0d0a7e2ffc2f5924d01420a3a07fc009022629ac56a8365041219246068c1518360abc2f4870d1e121e1c12785df0bda3e22027c64d015e19cc3b18f03009e0cd45698acb253e2b42027c97312f64a7c4bc400984a2002402780ff02263b0c08180190282257c43689ef0286001415e86f714a2) (ReplayFast.packedGroup 6 0x1e4065808d009e117c99c812b0cca074c95981a5020a0e94142410585ba071c82d40cb8002000c095804f0b0a06940828286811b000c1e380790002000c04686650cf605a41878cf921fe472a046c12b00f2013c0008585019607ba03cc04f266e19947fa807880ff0ee42924079809e0a9499b812b1fb6000c2a0808c809f000c0ea800300fe000400c804f0cd202142a1847b0a4607240ec8065002e01e42c48587042a3d4c9b783fb027f0574081cbdf12f901e6001807f010a150c00c85bb0206453403c8d431d2502162a08002809f000c03f80010a8207548a6852300320c7c2ec81031946150c23d83fb1db2013c748407f8006075445d8f8c8007000c03f812b266e021409f85d112be135c09f808500fe00048e6820d065e486209fc00300fe04ac99b8085028619ac000895f027e117c2c6933b05c244a40cb8c08827f000c03f812b1d8643ec042933712be08dc27d81090caa050c09f8011004a20b4113836b0a964b4a09fc1430cd64cec0aa82dd03d20e6a042c00300fe04ac06e8ec30456021411b813f0cd248642e883af0a9a195c5bd8df11ec904fe03f812b010a000c11590fb01ba042411b8a5f1d85021603f8001010a473490c820d042a057a042c00300fe04ac084822b21f63b0c000813f041a4f6c042413f800601fc0958ec301ba1534084865b21f60f0c11580010a7e171423392210f3e1cfc1b58727098e04b4552830e81bb4c5499040859922171401c93210a9a488439f87031b6a163203fc07f05be00040868003010a037499b8e030bb1037633582df021a08342e980cb040a0c54188825904aa051c1c44085800201fc16f820d0042000c0428669044a16e499383150622096412a813f0711021603f8001021a1764332867b000201fc08685d908be02142529284810b000403f810d05be083401093db0bb21994475407f81ba19a40428003000201fc0a1834124923b0c1bc847b12be171487d82d1073740ec6f9437982860c1429f8c09025210521a0c00300fe021428c83790b8a3b0c10c90fb08da144c14684e5028603743348001068216342c38215075a12441cd43ad9016009c3dd88450546439423143418bce0a341a0858920f208541df839b87a6472484289c70a8e1a9a1a0c5850072465c1a0437981ba000403f832f082a12441e9841907590cbe0009165076a12f2168d255046f4c4c4fb422785a24d520e7c3b5004e04ec7008df280ff089c06e8669046e4924001822b21f63b0c04283790b8a11ec03f8013039e16ec2c490a107f5073e10c85e708da0cbc0e783b122a90de600180dd0cd208dc9248227010a00041bc85891f8a4284238813b0ce10de6761821921f611b411585bb065e0ebc2c683790aae18447698edd07ce3c6c693432fa6364c8483789f6846f089c06e8d310a45089e06e80850006000422492051d8643ec10c846d044e14fc2e2847b0bce08ac64291c9138e4642115d0fb1d860cbc2779320844f000c042920521f6000406e808522c6057c2c385bb09ca000c9028ec3043211b429f85c50bce073c8cb86111ead073e10c846d0b924c842a693631f921924981415f876e2e8a084c48122be2fd206ec0850006000408480dd0cd6050c99d864105c20b7491789c7039e3b0c87d85d9051a08642c48587044e11b410a815509ca057c2e283a10bce42142a38780839f4cec17086410286146411b806281bb000400180850212073c87d85d9229a148c8cc839b0456086487d85d923320e6c1f2912501ba334c2c640dda0563e9c2f080dc843308647f543e5a1f60e6c2088db9265a1844938439b814a02e423f83e5205610421bbc989198d0af623690f684d333e411590ff014a373212bccf926720d3a0f4c42902d208ac41d41cf9f1a02143328003032d04e609c9232832f10a40b4822b062a0c3c16e902082ab0ed475983bb039d042690285d922c63ae4013810902764cfc11340cfa61a0c3a042c085000634c499b408580061b6c04280af880e3f6c460846d054a1f1443d408d8db6101c460846d104e0af2042c003054a3f6c46086db08da4cdc7d082bd0dae209a001c001000618dc15d85d1010a083422f8f631f2e33e426640858002000c8a886370ba20aec0959339010a02349508747087602bc286852d235902be00080030c6e45441bf837d010a0aec95086b1268608541bb877d208617b4095843b02060dac2e8877908920c1c0578df709ca3eb40aa8331019d05564d68e95134502be08180af02aa01e421340858c6e45441bf837d08de410c04281df0be102167a381e90d6202149a185db0b0a09a2016c52d0a1a19ac0008f53014208542c29027004e41e41e981a10612137a001c02d00061512090c401239d00b601680030002065c69882571c0a065c1cd81971a62105424883d30242473c0e6855c882b45943dd808887374594759808884af00048b2852d04ae083416f8225225d095e0408761004e190475983d3024234bc8d381470ab9065e0cb8f8522ca17640868fc50f764cea0cbc1970bb214b47e284cf08e1065e3358f8d04a6083416f845f08820a24a019201032e0c52129d165092a0a8c01383b508324dac1e78504805b000c0168544814311ec01c8f97014101fe03f8e01245d01fe23d800100fe08542c68039006e028623b875880ff009c1df813b00c7))) (q (q (ReplayFast.packedGroup 6 0x22846898c7504ed01e603c84090c8e21045e2806317fd03760658001002e085c005804d004e01d400d80af009e041c1078585210e0374605830b070617742fd85f081bb421c00d82c319260f3438a80a70a09032e03a80af0a89013e048917109f214a47ec8eab07b6013c75840af8002002c29c801b023207aa03ac53b0002005c107800b009a009c10b853f019602bc083801b0c9a001407a82d5229a19cc3b287630e363c0c3d98257109a0ce45e98bcf1aa601d2065c001004e002c00b820f0a7e006c07a804d015e041c66f8f610bb214ec7578523229a032c06e82ad21e6155c625861d1d3d03765e28bf117ea2f8c42f8c4e819714ec8a68c07188630e461f82c5187902be00d853b03d5013e027833712fa26744d68913078601ec6ca404f809e25b45fa938117c5028619c923c810b191c04280a109d2018e502806314d50286509806314fd021661284e917fd02069cd83dd14a6345a03ccbd9141a307c5d28a791a260ab413b8c7324de31c2031c2ad04ed013e0988bc4809b084c80c40278002002c332802705aa0f2c6fc9018804f199416a88a71f2201341079018802f4064000400b9f220002001c01b0003000c00581d7004e013c00080030016005c03180810ba2002c00180270a2e000400b86ad009e018c0a180810a720e6c11b85bb0b8a089c87d821900f2465c2c68501184203d460440818286145c29c839b0b0d01e62f3800300161ab400b85bb0a720a3411b87770e1a0ec438887531491018e0a185170cd214fc8b28305041a302409484dd10162114462882c804f000c02780270ba214ec29c84d6804f000c00586ad002e037487d804f0432009c11b848509d2018c03c85c520f2142c8e489c680f3000c00586ad002e00042c383af0cae19a47e28eb308e204ec11383130a9e36ec1b5869a80c7000c00586ad002e037487d8219004e08dc24284e90b76018c2e283b10a164c6c8cb40638a76000a027c0030016013c28b81430a72133c91780619be6018a027c00300161ab400b90fb01ba009c11b81090cb60f0c274853b0b8a089c1d88060805b16fc274804e804f14e400140178006078c005c003002e0004013802d0b12085408684bd07a606842bd800b06120222016c017000642ec99b81dd004e000c00b90bb0ba24cdc000866906ea14e429d802d08be163410a84bd09220f4c9b58deb0af643642a987fd07a100b614685bb075e161401c89af0a1e408c4fc85e70eee1c3438887210ea60e7425084871492304a00bc003002e443499b81dd0006005c88680270cd200042c385b70b12085499b8ca30a7214a4092853b204e0c240ae81d11d360fec0814017804e000c2e9933703ba009c2e99337000616542e886690a7213e429481250a7600b400b808106fe19a40f28dd4802f16347ec86690b524cdc0e88e9b002e0f1409f402d851a0ebc2c28039135e143c8ef89f90bce10bc4ab40278006000401690bb266e01e40868637092a0c7c15180270b0e12441d081dd0cd602141838b86810b0e6415c8f1d0af6438a03cd0bb00f100b60008003005a043488693370c6e165424a8539194602142c4408d872e0f32042d10d09f214a415b91ac81030c3c0e88016805b0004001802d266e01e62ec81e503a2234c23a8cfc809f17bc1e1865b223a1c7c382874b081608f4209402d8362000e03c8003005a075487d8541046e150c2e28ec32552089a016c0010102043403c93370c6e013c00180850b0e02344cb802c811b0ee47e2852d092611c2042c0810002043403c93370c6e013c18f81450a5a161c2c484cf106a009c24883a1024102060008079009e000c00c85d9011a117c2c682151fb2150c23d80a1010a14b428680811a3e049c0138dc707a6056c1e28102814307b419e8476811b01e400180190bb2013c2a18997250a00b203cc04f0cd619e40278f850ba6013c7d0812b00f202bc36d40798002023422f85d30006013c7d0812b031a3e3418681c9092a094c15183870b1a0854013849100f20284082897681430a8c4ec8fd908f6032c050830708b226144c883b1028d01e6027800108be1254151830d0b1a085401384911f4227647ec820702563e34129847b09ca01e408e8155060e11644bd8975144625e20aac2b7073104760f68b8b0d7204740aa8359063905569358ad280f3013c000845f092a0a8c001830d0b1a085401384911f4227647ec81c9070e04ac7c6825308f619ac0c6807901420df41838155079e076414a415589224dac88484e2828f342c11e8e6481430e3c17c830f0732134c13c81591d0602841bb818120f6235a050cdbd0302384a046c04f00063e8400085850a86174c94287bf1f1a139487583af02560284065808c820b0cc456740cb83da0cc479289a681431efc04686b900f204745fe8dba811b11ec087407983da11b423381ac809f023400080a10b0e0ebc2c48215021a013c06580dd1d8619a403c800321f604142e2854119c608da082c53f0a46073a050c04f01963b0c04680030ba243ec05081050b8a11ec2a082370a464952082c5430005028602780cb011a174411580010006161408280a10a82148a082c5850ba2063a065cd31011b013c001808d0196150c08480dd233243ec1e180191d8643ec2e28467043211ec2df8ed081974434046c003078e199433d80010006) (ReplayFast.packedGroup 6 0x2cea10cc00106362cd2101c11d04060004195831b1641080e55a800106422a3a08ec0010406088459d893f03b22c844808b41043228e408e85e90b76170459e924b2592147c0e38b35044b191c1c8421980022cec0ec91070bca084c7cb847b166644e45cd8218823b0004101822116762c840ec82b3127e24045a08a3905860d842f4811d167a492c2e984e50a32320c85e81c6823b17a41b080010bde195408e42218002080c59081d9056624fc4808b410a424b9c33f863f0c9619842dd8fe3167a45fc2c985ef147217a408ec45707260dac08e8b1084070c8410142059c9208f46774203800224fc4808bc503b2080c5df820514ae441c2f28213176e11ec89c8b9b1f2e0866235810e840b00044808bc5127e086428c81c70cbe08148c68bc0843300044808bc50cb2492c5e082058bde170415785e904ca000449f81ef0ea61d443678f030d160dac44b8f810b2609c2101c00112022f1449f8521231a19fc33d8bc10b7618fc2f78fe322fe295c2c981ef0bd21d4c9cb8539177107be2f492b0811316242c38043041e34740444137a2ca097482681f5026e1f8c17193d120e21f349ff85ff1e0220720f6c665061a3a1c7c641d980022cfc0ec8bc300360c6c56941e9887a16320ecc1d906322b4a0ecc01b178600041908b3e83a7084c17a41cf8bce1e120e4c5df053e4f520e3c1c71596000418d8b36838f000400d8bbb06422cda0e2d3d3230d06c697a83a4835b38fc71e840307d233420d3c927064224aa0cbcc8b191e08cc646415982b2051c2eb818f86660576000818e82b3051c2eb812995aa0ca4079c001151d023e0008077828e175c00c85d1059616ec03b815d011e081c2c280f302523ea438b8ceb083a02e405380b71f96204c1278a4d06a2190431f8197034e1d7c0ac82fb1bad069e51c831b144d065e165819710e2191487d8ad7073217ac86141978c8a1d7c1e281390336202456b84e50bd6078c0b48ecd051e4b2c27192d08253051c2eb812882bf187413c85de81e7051c2eb80f3014e10746d18129a2a2066a079c147011e16142eb85d105963f2c0af8fa90e2e33ac0c7875f02b20f1409c812905f615ec079418f96820c6c56a415f828e175c0cd81470bae00642d682bb0bb645bc312857d0ef9023e0a385d7003216340d480a72066023c9a1819a811f16340a385d700322b6c1278039011e04c40108203269612cc0af416396e60c6c583415f83520e8c1d7840f0a7245bc15589f902be058c0c0807b0bd610c4389827283032b8c18d8b4e82c72a045238a83068a29520afc62b13b6270c50482091e15023e2c681470bae00640d480a72056117405b80b9086a0e8c9c7803902ba174416587af001e01041de83510c8218fc047862523aa0b02047c149011e138c1ca415d8bae00642e882cb233e05742c681a9271e0e8c56d80b9016e057c0c28f011ea60d3433684ad09b505760ae815f004606140c480a323ae0586826825d0c3a0a120afc41d04c222020aecfa9206a487420e415b8002066a0aac23f049a33720a5ca991526046c54a41478286188422e81a90b0d051652786228287161c22881a8827f04fc2c68fa7205a189209fcf1b20361892064c0c923ad04ee000894082634ba4686412b800219b2094cc5f043a2db2093c0190bae049c2a1853d0a82161c34a83bf254e3ea2093c1fb04c6293c9fd41218662254a08ec6cf04e1046e273810d8a9a222c7c4410b8b9a4eaa084c7650ec61cbc781856c8207168c52940e799f2088464940cf819e245c15982ad1245037606e82b3055e296206eca77055a2f5a067c2af055a25aa065c4b9097502d667f83e91a01005e00b84bf17c102be0cc935e814302e480540858a76009a03cd1350c62189203ac7a305364112027c0b5262d009e8f3841c802f0acc53e400b87ba0f6c05381a6800b0d9c2454001a0ba0002001c53923b100060008b9d000a19a400082d5002e002c0018683009e337c77780270b0d013e16a820f1e862e3a013c001000a002c00b82d519be3544013816123f1009e2d285dc802f001400082d50016005c3418a670b0d005e00082d5000a002c70685a5044a1a0c24680e7023635442ee400580020b5400b8f9520323e44085814b0cca00640278001002e3e5480c82d51f22042c0a586651a36000c08d800506722e5a002c2d51f2a346c7c890190216052c3258665009a001401380f5040e07e403a83df06d60e0465a824f0ce61d9438d86cf109a29b47f7845b0b7a3bfa03ad01903f2083c0268f910216071405a83171eba4d42027c001002e3e5480c82d51f22042c0a586650032000400b8f9520320b547c8810b0296199468d84f90002005c7ca901905aa3e44085814b0cca000c0268d1b17f20b0c2948fd90bb20a7467b8ea125e23b641f98e96804f17647e240178002013403a800b01ea006c0578017000a193405080270ce61d9438d884c804f11cc19c8caf1d99005e05780010036013400b80750122081c01380dd053a02040278e45010a29e41568102809f00040268027003601d405780cb002e037414e800b009e161c10781f900f2033c1c1884f0792041406a901e820b1d348d640cf881246b40b180cf1f9501e60fc804d003602042c3820f19be0244103817102ca15e46f7830f0d32106c03c81e1136d040e60f8a0d14f2)) (q (ReplayFast.packedGroup 6 0x4ec33f8c290cf2198427283270002068c19b8b27164a277c59690c507861c643928eb71651068e000893e83372a542a78a96820b00040d340e38002202449e831b12a5037e10e8a9c8187121c08440ad80022ac2023c53b008e016a03fd3bb0799016e00088091279011e2eb86790cfe198c03f40318062029472d80e3008e08d480d8e38808b00c405280450e9a46b47de8de50346016c08a80ad00a60b0c060c5e50426162a056c8b3166240bc0e98f6680b71d3405291ad034604ec3ef867f0bae4c5a023ce5b04723a2a022c0a5020a3c8419b80ad006202940718049020e3ef40888189008a016c672824d008e39ea02dc23f047a34a4023c7390afa10a2022c0d5008a08d411f823d19aa33246948fd106e6011c64b404581aa0c8419b8e7319ca381c6ec80c3008a093403581ab1f8239ec35a837300b639f2023c1ab00d60c8419b8291047a34ac65e8d1f0896037c060804681c7396c11e8d02815b00c48228f431efe0f24071819b015a09e405182c3024e06120dbc01f1191066e05281051efd00c605292f5070a00c47a180351f9646b201ac0ad00e900c60cd92f50d661d1c0db838b05361c5401880350502099c134832b04a509a6512831b146d066e052819b053646b20cdc1b707150296052819b04d23ecc9d78ff084d30a7c052819b04d2411416282cb04820b1c38082a70bbd0b1e0cd82c71c710b2e14f819b04d2411467b8e8b21420b1e17a86a2858b0924126848f1d41029616380a5049209141628e34858f492c89a40a5858e492c116822f0022029438a42c799ee090466a82c5a49644ca134c3851f6a3d0a0d3d257034d0966000825904d22d5212cc25917a509a600d831b15d109661908b5484a700041908a20846f18fc973423385de44a2114d2ff045108568798218841b000468441f38dde0bd20f2c4e90fdd0786236924e835f060c09b412380324df48199106818b048c0628bf4826b097465a412380362c2c000831b16ed03263de9370818b000465b40b58002252414e83210036258a057c015001a006c0578f8d016a0e1444b867f0cf64264162863f038e0bcc7de80ca816b006c06440af802a006c00680c5178a000460e400d818a005400691cd224202bc09a858e815f175c2c681f305e2010e00d82d705aa0e1435183d904b202d2006c0150036031429c853b2142085c106800d07f6161430e80431052040c3f080af05de0b5c30581ae815f0fec414911b00461874006882908c214f400d82f3024602bc4e981af8d462e841d540c5802a14e429d8039018a4284006821707f6074c00d85851052040c27087e10bee178c99881af05ae4d7a064c2d7015e3dfa062c0c5002901d616b8074818b006c00f40438b4a0a9c5d4401f8002240200ac01f002a417469e8d551109007e29d80150072428429c801f008616141fd401f802a19bc00f81e103ca4cda00fc53b0a7a005401c90a10a7200341fb88290206138400f84610c3a19bc0628399046d007e1fb882908c2187401c80c90cde1404960801f018a0e640008324803f07840f2833a801b003400f83fb077e446c414401591660052106c677041a156c2c28410841b0fdc1628828824327b40808b5a802b08cc29e85390a7604844ed8b0115c62bbc56a84870762094c8698a35042a083485083fb0c3a16142e88269118e111c414801d04764014270801484a714e429e88311a7a408a090c5390a7a14ec16581212046094c0808a0907622812129c8cd1a79048629c82c70242094c4548d3c824314ec29c82cb059e08cc29e83b1117228241b381210e4642ac2818d3d13150b3e61e8c2b0762304a165c2330a7a14e416782cb187a285c609810102421c8c25184a1116a140c24189a323e2078c8e342cfa32e3a3c12a836703c61a044898a05024a408c2c28d38859714e4119853d0596408c0f1832b28190b2e09087231c560b1e000831b16b5048610386dd05da0004167815b03c60482065c0cb26a50b1684c81028467414c29d8539269647348e9853d0b1218740ae858d1bda40ec2ad92af051206b4162823313b628d41218cc100f60fa41f88c94846706b41218cc1041246e41f48aa7046636da162cae3041229c215cc1e302b50ade0e8815a854b13dc7c942a38a9a1dfc7c4429d86360c9c499429586662a52146c31b06522be2143c00b25e20f6c9cd8023029a1bb2131c4ed09ce24da130cddd1111096620183f11d59095e8dc8e6a84ab2b9c70889da8443007c69f87608433177c2ee84e127c1080e101801b0432063c110425380020b1c4d442218432080c00d812884334634101801b0002088444c892d0432078c56742198406006c1108001043222644968f85038e2a3c2dd81d900362b4440785ef253e1e2c34b81ef0c26289c5638543139604dc56683451545088611081c71f0a089a110d18d044108ae000831b167508860ec8219063616ec0008b3d04421e1c3c5869704562cec29e85390a76278459a8b3306ce179c9cb422b8bde184c599811b0a7e2cd2110d18b0a9e2ce210cc2210432089e00083310636250a110c2190406006c0008a8f064e24b210cc2030cf2198c0e3867f09ca3dbc00d81d924a6273410c8ad115922b3c2f7903916f508664e692530cf2198c0e3867f09ca3dbc00081d90b0e0ebc10c911d0e323c0c18d8b3d253e) (q (ReplayFast.packedGroup 6 0x10c00d8769003e2ffc5358a05178a01ec1568c7100c500e600d82e900722f1403cc321011101de021800d0082175c00190b500321da40ac85e319f2400c01c8bff14d62b54502807b0412065c6b4823b1ad5010e00680410bae000c02184790c36048c0ac85dc8087000c82e862519f6010402182130bae43ea021c0030c4a17b429e8015038e175c01c81e9140a25c45ca400d8af6000c2be8575001a1892020d3e90007010403b8015010a0aec6d180790bae174430e93d90006177c008800f13e6000496e808f06962eaa001c07700820aec6d1804300050216020809100f1010e30e85df02be400a020c077002a417403c85d70c3e187400d8f3b027e0214008800f002607cc68380410d3a102484693ef03520b5405b8fcf02a21a8c2bd80430196071a042c0790c3a177c00a80770036175c2e8808b04ba0b5c5c6812b0109022e03c861d0bbe01dc527858d074614e41df407980ee14e48434077a05e41742ee85f500ee035405d40778bba18742c485e304f240bc051929100360b0200ac0af020e005403b85dd03ea18749484077802a000408380af20ba138403b80a7016e11d48f985f523c63a0403c808f072e2e3203bc41d0352368c58a815f0b190056083853d015e4a8400a8077083a004c6d18b150116058203bd0b5002a4a8400080af08f218a403c8077083a4bd467e8da2802b177482e80150be202bc69b82b6802b02bc23c80150bb9041e0008106802b15ec2ba8014820f34dc057815b0262163408381f90b0e02bc0b3847508f2186c2ef85dd043e01dc3cb85791635059e97e81d10262163408381f9015e41741c680771ae21772098c53915b6059c9a58131015e34dc0c482bb02b5062656d8167269604c42c480af1a6e00642d992fd0512480c00080a3071a45440ad41678b0a05142fa93fd020e1d3c82e8adb149e18a49f184790ae63f5c26d40af82ce428469b80af02ce084c82e87e1020e07e4998801b0dee051c2c2820f081209dc29c8385235a147416c81b682cf34dc00d8277031216342c485b302cd06262c680af05aa19ac87084ab15b64d2c844813082cf02bc083858d0e9e006c69b80390a720bc456d934b02623e5c02188c8815f006c7a182d720ba1f849af818902ce085c29c853d233e06fc26d84e10bba186c05742778a2e04ea0c4c20f20ba0b5c10b87610fc214f46a0858703121d3c1e490a325ea407c9f18b1a82cf417416b87e10036059c7bf41bf8a2e23f20c4c01b0a7a467c6a085390b0e3d4c3a781851ffe06fc9f184da828b05142ef4107985e42d2048c5d702b50226000828112a62a7c1488a4701120b5c7a18f7f1eee3f8c10380f516b627b4323801b16620ab413b8b4f16da14ec5b9927706690226000829110b6022417982f11fc6045408c8107040e083c3778b5b0c8e216c4f68b1f148e1ecc5a784eb16f2496c1d1801b16822db40c486a3070a0ec42b240898036000458f829110b62cc43518385011217e416d86ef0f8102260008291148e0ab45a7808916b6150480689ed040e024403d8c7304ed02260008291148e2d3c2f5863f059a19041ad885b0c8e427c3ba86971e061b844cf824f0bbe17b47878ba70d1e30ec0628547011217442d191a30b762de423b8efa8523000495e93ad0bca441c1098b5b169e3f547cb82f11e86449c00d92851ea6191c2c582cd163e277435183850fd6093c14f834312aa1774370861d22622de2140c1530276006c1484251818e002c12883210036259a128c327018d07ae19b8b2a8287000419b8b24818f050c00d80c700164a9499f867e818f0a44063414382861504880813a8287002c0f541058002495a063c1050002031c0a183b91289050e00080c70cfe250c272800b129a35ec4a4854d0286119c91082a30e7a17b438385870bba0ebc207842a8287031c00081051af625240828001018e002c4a6894309de0ee44a284670bce0a8c4a885ed23ca050c2ee40c7a2020412005c00100160a040638953242219fc61486790cc225244a184e5128e192c4a783c320723d942a7894a818f002c29e8281018e244c33c8587075e24243308911242224341e1864b1852242c33f84e51eca153c48740c78016031c12892110cfe30a433c866109ca192c29d8987130240e4005896f078625fc7b2854f1305031e06382518016041609d801b01c5031e06386790cc219fc908800b275a16240828fd9233218dc2bc857104060fbc18d8c26818f0a0400580c7124a484433f8c290cf2198448e891909ca246c325892107860ec47b2854f123d031e1b480c7040e17ac005831b058a484433f8c290cf202d427288ef1262094449642c58502002c09d801b1279031e03d841f058a14f400080c7058e215c63d8c6f047e09347d98f4f18d50b1e638809118fd031e125824918f6031c63642c580f6107c29e82770496092416280c701223362162cd6f21423262140c66f0276006c33780e30017002c90882810523000440493488503002c908801b0275094e0008ff1273a0e620d3ca211522024495a400b864e002c00081a710123d420d3c01b034d002e0d3853d0002006c193800b06622712005c0011852069c00d832704ce3dbc129853d024a0cc454d8a950b8e0f0c02c8dc5001632b2134c00106622882133c0fb01f22a4a129c01b0357000444c41a78a7a) (ReplayFast.packedGroup 6 0xbda00bc017055e04bc51b428f851e0c9c19b8b2e851f2544190896a85130a2411c823d19650a2665882491ba50a0e6ef823d1985050e0a18946842b0a0c10a8cf0850708e41964281800209de18d8b4a84c70cc44a642518c921504929924b13ce175c5b783670a7e2dc45a480f71f16179c29f8b4884870d8c1b38b2b172604820afc35d02be180c2a6824306e20004101846d045613bc2b3873d0e5e22745b4918d16d9090e301823b8476155423682028477180c119c4ef040508b6119918d045908ce1ae815f0c06158c5ff847709de15541b88001169d057e2a6815f06f508b6301820308da08ac277855506e200045a5422b89de352a114c12108d6089c2448afc844f13cc885421fa176087c463867b0cc24e6c81887d0843f158c29082510a4242ec33a821f044e08a47178e3307ce38c43b984cc845308a453a8001045608f4727422b8b5244ca114d0bb000208f4107918d045a4e6c8d042278a4219d410f857f19e9087e85d8a0b043e333c2e9800100361bec1ee82ef05b60b5c3598ca1029a33bc1ff8cb2843f00041fc8e2f0ba644cc10ac23d1c950826000829516c904ee2eb813a83f30ebc8c941f78566056206ec3b10346006c113805a80c70004877403b97722f5c01d846d08d2096429d8bc68077037416181f70ba62f540fc803b1c9e08740008b2480772f5c52c85e901ba2ee42e681f70ba607e45ea8217041e0b0c43c8f1b00762f1c15f853b04b218643a88f0303e6018c1e18bcf0fc2198c3558b25101612c49b88bd083e7169c3558cba80c7018c679403b8b0a037452c82c3083e00ec0f9847a83ef08345ec41f39e362ee429e89fd00f6323c6c083fd0af2361a0f4c5090a0609620e8c40505b2071a0e4c01b00b506fe81c8f6480f30cac03c418f85d2063a0dbc3b119c506be0008d9a82ab0d840aa41a98002379a0cbc001253502fe00080be81cb0394119418980022dfa056c0ad1619059e2728ba082bf13c430240718a1201c20acc5e7218d05562f49056828f0554682823d1cbd051617480010406000c199831b02ba089c11585d70cfe47dc92984e5038e2cd48f58aab0b0d04ee0a2858882632efc5be8bdc8243048406cc0ff007a2c1406c85d70c6d00f6098813b1532196406c8121007a1e2c399904d04ba07d42f6840f0d161a241b5854720920d4c0bb8afb219240dc7c28259269e144465f413182762a6432c813116060484330803d0f161b9404783710d1617b42ef85dd042a0724127829f23764e8c1ea931d084504ee0988b031a620482098c00102562c1c54c8327126e3e14579821d0b222e0401e8729159e169c1e181310a7e096486481e48263180c56e847b1b5e39a201ec03d024304ac583403d807a04842a18afb0262463458141318c06275406c8823035e023c211817d11ba3d6201ecadd159e173456785e70d2e1c3c52483af232600f458140e782fa4f9c84740d9959e03642c481310276051c073848e828f03640ac813b0b1a1d3c5178131160a0abc581812b160e051c000824515320c9c49b8f8515e60f0c726902d19c1051e06c823502b103660988b0502762c0c2e08fa9197607e40af80d92036051c0b0c75f0b0a39ba0afc13b1f5232ec5178131160a0abc581812b160e000454c821d1c9a0c9c1e191b5126d05660988b0502762c0c2e08a2f055e057c71b81590002123a0afc0010262036409d913502be40b42c6415f82762c0c2c6874f0002043c54c821d1c420fb46664159945e04c458282af02762c0c70e8147843a048209fc32700b504ee095918d160d04c60008a9902562c1c1938f71126e2c0c7c28af3159e0f0c2eb93bb233234ca095c00122f9048e1478c59052504860008a98820f08a42db40ff80024b8c595832b1531038e1ab86850dd218d4716908f0aa207dc35440cb8c920d942f487768177000418d8b78815f17a464040919f963d0a047c091011e2e12048c00106422c62047c00100362ab418d8b188117495c19b83271519016e006804780b63e84045805b008e24ec496846d0a7224da045c93300b6011c49d8539231a24dc49c9265104d016e006808f00b624bc023893b011624b202dc05b0a760242042c0ff1b25016e02d80852176435a042c92d00b624c49d0804712761e6405781af122a17a449a80850a86240a057c931008e24ec4948543120a14ec49b846d126a351c2a5906c810b48341d791930b0e24e42dd8a5a808f011c00680030bae4a92023c047125e02bc04280bb24c90216496841f08ce021449e85d71af624cc15185ed028e177205dc92d0176463c49e40bb8a0e02be001893681230244498893304c64c6449b892d0a4a1cac3b680af127a4e2c85840af8e561e347c485ed0cee24e487b846523c90246498893304c6195c98c8937127624b42368fa310f624f4047d18d1271022e23485e70caa19f404590bb184d022e49b854b12690216337800c80ef0a7c7da828280c708f472640439956130464d4041a1523f1c1d881c680730ba40ad4037a512162200fc121153d005609d801b001b0a0407140038a76003400a86950006085c00992a120ba10742ee8d5502b5005600686950022000c85a801520ba16346498037077a007c3128d3d09f214a4121401f8b1a16cc2c4400da55a01042eb800d00ee00e403b8041040e000c2eb800d0a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x14e4092812281f3426492592f100463e345b183c316e2046c27781ad048a3452016c31b1f1a4264002802301f200b492592f1021a051433f858521d614e40ee82e9024a048c198894882470f0c65282451b55043601680231f1a04340a2822b04c5043684c80231f1a071c4a48b5f0a1200242a58b5c805b03e41d786490046001433f90991f1a0c6c0f181d5028a04341b3802d0a7e094411581570bce2d12016c02d16be2d4423684fb1b4900b60168294821b279411589e681f3180c1018023063619247c680f90456048c0a080230bde19fc2dd867b0c963e3409a810c82830d944d981dd148104d630185e9145214ec52041239f1a180c925858d0246436c8178f74824704d465a8a4f0de90436787870d11e903e618d864921323e3419880b503c62d7c07c836703aa279207cd0991f1a19fc01180050b7611b473385e7168a14fc5a88b5d09f60e7a065c4e923d102e68ac842107fa0fc4731402587b60f74012823080e71d3425a4023a4963e3401180b902463e3433f924b0046175c06580730219032e7c6924b00460c6c59e40739f1a4264925802301f211b47c6924b004601cc2a6813f09de0a8c2b3836b0bda1d0c065831b148616348df85de827f13bc738412386362dba08dc43f08f501ce33f92af1f1a492c05380b9213216142ab845500e502e629c80b90046492c33f8f8d0bae043618d8b748173008c9258f8d0172179c29d827681730774011924b21323e3405c831b16ad02e605c80f986362d8205cc485063627a40a08b3c8047006c05c8023249614e457540b9817219fc2dd924b003603642a680f915be175c5688b0909de119c73885e710c63efa07cc01b2496008c29f8aea8173008c92590991f1a2d8457a8c3717260c9c4cd4023a4964264011801b15e9008e00d80050046238c06c40239f1a492c54d802303c6275c54d805b207e153c57e4023890a00140ee80d90a9a23fc38c872503aa3d7c02d40058cf618fc92580f505e6001405c813f023622cc584802303ba075406c805b0a9a08a42a18ade804702e433d863f01ea0bcc925811b15a202e433d863f01ea0bcc925802302362bac09f84e913ae1f544598b0903c60364086815f1ce217b4557836b209a1682011c67f0bae02e492580f50cf618f429c909908aa155c25a853f0a8204fc002863f05e619fc2dd864b0046036456f89d71612057c23585e704522abc7ad805b197247cc2f68de30bba073c21a8c86804703d433d863d096a0ebc05c924b0a72426422a853f0a8204fc00286490046048c07c89a1135626944c383451e9a25642198cb923e62482091ca19140e285450e891108d6122411340238c9219ec31e80f5096a14fc2a080b92496048c5038a1d0bce008c1b28533197247cc4e0412386ce192407a867b0c7a12d41d780b9249614e429f8005039e30c46318c5d068a2ec465c91f302462a120e7c67b0c7a03d425a853f0a7204fc05c924b004629bc2f38cb923e630b41168b98804702e492580f50cf618f429c909908aa12d429f80050cfe16ec3258f8d1fa60dac1b88399055640b484e8d2502ea008400780230fb22e64235808e827f02e433d863f01ea0bcc925909915ea192409f8c370a8214e429f8a11189a308c22a83671166314c23582c0827f19ec31f80f505e6426492580b915ea040407e8a1103aa266a05cc8b32132492c07a867b0c7a3e3433f863f05e6001405c813f039e12d497885390a7e11ec0e38585014e4abc0d6823504ad073e18d8ae4827f19ec31f80f505e6001405c813f0cfe0c6c193805b03c609642eb8aed0456080a09fcf8d249619ec07a80a70a7242642ab80050c7e0bcc10e831b01b2432473c88b30465029e6d480a68173001433d863f01ea0bcc05c811b03c604fa05cc67f0bae02e408d867b0c7e03d4179814ba1322bdc06c84970d6e3ad4931887a817302e408dc31b000902e633d863f01ea0bcc06c854d09ce1214002867b0c96492c7c680b91822131205cc12d25a60dac18089bd014f44d41cc4005a1323e34459814b014e02e4002810113ca27ac0e7811b13cd073e7c680b90296001408080fd03c6241a002c0b9000a3e3415b89e28173029c00288b321323e340ee80b916a22d6414982588173077445981d5014e052c84c8f8d01fa252415f894c814f00140a5924b1f1a2d5c08080fd13d207544a7400582961924459924b21323e342a085390a7e00145b089e916962dd45b78b6906ce179c235888c800b19ec31e80f51f1a14fc29c84b50a82052c32488b30c9618fc925867f213200145af8b6716e22d2413189e70486153c2f781ce800b0ebc324800516c627ac42a8b4d16d632e466b80b9014e2c7412d8a4502470bac09140058b7600145a2822b028900162f786490bce11ac73380051eb5052e459867b0c7e03d4179867f0b76192c92590991f1a2a6c54e85ef029614e429f80d9152243244df414b81ea0adc0a542c58456078c09042c18bce3de215fc0fd1f1a046c0ea8950823717bc08d414b8cf618fc179924b0cfe42647c689c5153607742eb8a9d0bde052a15bc67b0c7e03d4179924b21323e3413382b700b62a4c54a8a9b03c603642a684e70ad21cfc3938c4f151d0ade7c6867b0c7e03d417982670cfe492c84c810116a22d5c4a381e3052b09642eb8b59052708ac59a42918b0a) (ReplayFast.packedGroup 6 0x2666b28d670d0e358204bc097010601a43438d990982356204bc0691b22362c6a784c111aa152c46840938372060c03391091e721f9c07791110c85021e0ce87e6810721f41b6886480cf019c89b827d20a501ce035806f00da221c470808f04b246948474067833e021c1328093012e026404d806b00de01b406c806700e6221c45888e1011e179c84780e30dce18b4825407380d601bc034806d00e21c2c0ed807310e9019e0cf808300ce09746fe835281b301ac03788f1111e239406590650a961cd43c6914110a60b74876835506d609f4346913904e901ce4308073115d032e035806f00da223c43588e500e73db4847407180d601b437080711106423c43340719ed201ac0379064804f062c270866311b6138c01380b701e101466b98da10b32365a020c85d064220ca003c00703ba001c02880050036148427280710082016c3e380fb20c6207a020c0050a2a1484272853b00e601043c991c10f690106035806901fa418c02087dd0e461b1475d407380d601a43e987a9115a1b0475d4071800e014400285210a36006c01187ac80a301c43fd80070a7622dc2f580510fca0da4035806f0a7223a446590370c8e3c42038c051000e14e446580710dce01cc437853b0fca01ac037806911d240dc39b86c51d763504417407380a21f94035806900da0cfc1ae913f068e0d24417836b05a6216480c8f9113f60e647e882791ab901c6035806f0e6a40dc47440518a7a001e039800700a221bc065806f00d623a403888cb206e1cd43c680590f86036446f89ef10b24dc41b580dd105e3e0416b904507923dfc14f919f109e09b441040dd80de01ac039800711d201c4465903700b21f0c39b86c500d23aec0ea87e481b301cc003806f00d623a403888cb206e1cbc39e84e71ce90146037806b00e6001c4748071119640dc39b86e9227e0142065c073000e152c474407180e6001c02c87c3172620bc000831b10b1001e00d800500d6001c065807101b2008c3d685110f623fec39b86e9227e1e840f6831b0f39036600284e500d601bc02d88150a22206440684890a923fec3988727054a09d47b881e1105501c600284e520c601c402d80fb0f8e03642a1881081b30014272806f00d63dac1d8880c80e301bc03590370e621c7400284e51ed6418c85681010f26150c03840cb800e008c3da40078196207c002851f117e226c7c288d100d201b42ab81b70a9a1cac45786e70f1a44fc7ef886706d607b42a1839902de211c3ee8169104204040038db281973e14002851f01161cbc39e84e52129025604587310e4e206440688150a9207948c68274811701ac03790371dee22f2039c8f711c2022c46a848900d601bc00d853501b21cdc374913f00e6023a045c00509ca006c2888f8501160362039c00509ca07b400d884b01b201cc46a85111f0a022e12c87b901fa418a039c659000a1394035806f0912153c3b892370e621ee438e87270a3e130c44f825907863d540fc827480e303743d440598036008a028c01b105d010e00087c8807b1c74065402382a6443c0d58073004607740a9800d000a22ec0008331064e054c0068073000a1444549802303ba048427280c70b7600f454891ab0e8201c201ec543004706ac01e8153064e0cc40068073000a000402c80511e8e048404585110046010c8ce8a9d08da329a021c15300020c9c0068073000a00f419880c700b201447a3808b0a22008c8a385d5045e010c64f82bb04723282028c1530a2a146c2bb8023033632aa021c059064e000419889c504d20da401e8153018e0034039800500a2145428d85770afe109454a8a930046431464f80430e4608d465286c5193a3cec8f78453034d014602c803d00020cc4193880102a6031c0068073000a451c7a3808b0a22008c64f823919420254028408b82a60c9c063800d00021094028c5d7066204841938001233a014454e403d82a60034039803d000901ce0008153011500f60a984af0249004e009915b10a100b63f18d3506a50096284856e80474f3c13389e301fa2712002c67f0bae006c0168025004642647c68005152a2a3c115803d00e6462c3c4872703ca14e45494073804a42647c6819a800b0094002805b005a008c33f85bb0cf6192c31f90990bde01cc0e380df155203e41b5835103c60e640bb80d90d6e0aac30b8751259e2bc207cc81b0bde16ec345878b0d2e03dc56c81ef0a8604dc51540dfa13201cc0e38025000a016c01680231eb21e2c34b80f715b214fc57281e3029501ce101802d0046009400282c500b500160118005249642647c6815304060a740a9812f01bd00b600d8073005a00940118005249642647c68a9d00b604bc0ec80df878613dc1438df5219e370a039c02d004a008c002867b0c7e492c33f8f8d003607cc5c0807303b2037c2c283c3017205b46d64073988e0094011867b0c7e492c7c681f3170216340ec80df255e078c08d8256805b009484c801b15ed009618d810d03c600940168f8d11662d6484c8b63000a238c5b84025916603e4016867b0c7a492c84c8f8d03b214e42ab844f0a7e01cc23d8139004a0074091823d1a4d048e09183fd07ea3482091cec70806343a086cf8d116600b418d833112a103e633f85d7005a0ba40118005249619fc84c8f8d06362d8c2c281d925e24abc07c81dd03c6)) (q (ReplayFast.packedGroup 6 0x34ca04acbbd0b8e08745ed8be9058617bc03791fd1cae040c72a409380020cdc1938b28811f0004589408b800249142a6832116b9020e1508e7f20363a9203dc00117ce0c845b44073813e02ac164406f855e0acc52e406d89de0572035c001022d01a60008b1f06362aca033c0010301014605d80ac809b0ca418d8d9c80870a3410440418ba62b02016c6592291003e0c38185001e00b2006c00d00360622013cae313b601ec51a402595de36ec5804007804a0ce40034025804a006c0038329000e000419987fe804b001c0008329106d001e035806f00d2001c021802700e61fb41b48025111e000c44381930d7a3da4028402580e6001c026887700821e9403386d30e8621cc0128539110d019e0038073004e010c3f6836900d201b42f482af04e501360398007004e010c3f6836900d601a402087a501f6065435e806f1ed20132020c04100e6001c4038083063620da020c073000e020c41b80430fda01ac03780410d7a3da4370932f10ba3ddc43b804da06e220a020c027000e010c03987ed06d201ac0348067110e486c026804080cf001c0398041010620dc01380430fda0da4035806900da065407a8f7f10ba019c9d186e90f1e3f7c04a4083804e001c02180730fda0da4035806903261af47b4800700e60104356888700d601bc0284073808601cc19080010fd101ce000804100d201b4041820700e60554190905310a5020e156802706c601a4036826f00e7009c36986c32079009e0038027011e1f3a038c5491dee122432d83c309de48e2026c23705e5010e0218041000e01ac0378083009a221c470807104b201cc35e8f690ee22354331800110960c8c86587b880e7010c0268083000e40f4443407191c2001c443836300d601bc0348497206e01cc39b86c51d7606540588120809b020c0208027000e01ac03780690006022c441888f012640dc39b87350d8a1e3475d8807009a14ec0388d41106e09d47ac885c8127000c003888f1106010403588770126146c7f4924b0bde09d2045c0830136026404580410a7242ec45e408b81360d8c0018027000e01ac037806900da191c81b84870e6e3da407386c50dd23aec0ca853b01ea025c898808b1a8220aa04dc3630006009c035806900da239429c88bf0c8e14ec45791310bce1b84857908f103e3504433409980d601bc244806906c61cb204bc06b00d214ec04b88611d763dfc40840978a7614e445540938082001c43b8fa110f9020e04987350002020a049c041004e1f74035806f206e1dc43eb8fa10fb5020e01387c9000e1f3c373878d010646bc043c25d0515010e0138007010e1f3c3ee80930085021e0138007012e0d741b1836710ba220c40382d7208e26ec1b58f91010e20da04bc09700d601bc04c903d0d7a3da4832881f0632000442340998082001c035806f00d2201c44190650e661cdc38786c50dd23aec89f887710ba097429f8875089a223c56d9096812f001c035806f00d2025c44190650e6e1b140ca80f51f223dfc41b834510b9025e035806f207a1af47b49065009a0c8442340959f0a21f2047c00106421f22045c06b00da21ac847888e8107009c003806b00da1f2c84787ce80e3084c89c4041800e0102013c007004e010603c8892804f001c29e8001008201c40458083213200040208071004e01bc047809314d21fa43ff88430a9619242448f130bd6150c41e409386de021a047c06b00de212c96a88d481071504041408b908e0c6440f408780d601bc8328fe726e1020e2728001008201c4013806f0106021c28c8543011e022c3fa88bf11a2226c67688ae811701ac037808b012a1cd4324913b0eee024c2f587f313921fc2049c3191079023e035806f11c2096444f89c91161021e035806f0f2a0d7c3da93a10f5a40dc2a187350f5217ac3bb408380460106000804105ae0bcc02082d726c101c64418001106e221c013804100d601bc03480711f021e94832854b0e661cd4387878d0a823e0c43b836b09fe417c82280f52116150c093887503b6223a038c31b100d01060008041004e01ac0378069070a01c4043883306de020a043c027008201c41c2806b00de01a41b680839c1e067c6c6407180d601bc3f6885d110e20dc1ad8fdd0dce1cd4028d06511050106013806b00a2151c00080410fda217441b835b1fba3fdc7cf4041800201442a3806b00de01b4020908f23021b9c31986590e6a14dc423406786de0dc442e4051833a019c2ed802700d601a40388d651c36020c0288e17010e02cc705860d019501c603380271d0a01c4047829723c1023e035806900a2356c11c8d5e80a3114402840878c4a4bf48004083804e020a038c02700e2020e09d808280e301c4065862525fa3d9a038c08700e2152c44140878a961fd2038c06900da055403886cc810701ac034806d110e023c3fb88f1211e1b440aa4067834a06ea028c439019a11f2013c067010e024c0c1806700a2025c0dd806900da06f46bb854300da01a40dd818b1a9a35f427080271af21304041409780ce06ec0c180971ff20a1204bc06900ce01b46bf80931afa1a1c6bb40518126060c03380690bb6026c33186650cc20e1413a83a71df20264028818b012d026e0c185db0136416c04c80ef01e2190a04cc09300ce01ac03480988137024c0c185db00ce01ac03481cb0366) (ReplayFast.packedGroup 6 0x152c0098a470c6e45442e8836b0ad621a4783401386ce19242f58f78802301ac02680050002001c019804303c6020c028808910b600440ae80130a7e007a009c0050112000452383650c92001c5a784670bd6152c3c04011800a00048a882bb00ee077c8d687152026026c008801280d7078c035405183c60144035c00113ea01ea028c203000e013400280330086078c0418001011201442e6846d00da01ac4f685410b56026a035c46d0c920d9c035406d800214fc2d5809280d72d3c2f390691cce17b40628667043100ce0f1804d000a001c000808300660ccc09485cf1ac629cc04783e11a222a4a019c007009a0014041854900d600040ae80891a8a01b40198d270492091411e8e9f1c863ecc73c403381a61c547e580331c860bac6e4406d8a9200140008edd08da119c5bc8b4f00da349c80980710c521b2c03740718a9212dc2e880c5078601c4769840f25e2110a036c001049a092411e8ee71d3e39e42e8913480d7001400081e31de201b40b1404d80d614840268f8509ca001c2eb8203012a0c6c090809d15ee43248c6800915e9027618d918d0912152432f809d161211b42b3873f0e4e131417e813e813b152424480711f26103c394874b013a07c204ac04d00d6175c101918d0a42147c7c284e5000e000404a8a9302422a5454e8a9b0a920af204ac203231a3e140038001012a46a45af8b7116de01e40894095a31a000404a8b6316c201e40044095a31a15242448001012a11b42b3873f0e4e3e4c5ab92a9073e0a04080854313d102560008b5914f62dd2035c04d09ca001c000806b06360ccc0c781e3010602ac02185230912152404a8b790ba203147c9853f0e4e2d3c39f9220812b1224236809481571394289809b863600041998b5b031e4aa45a7801f00a211b4049401f80022d6c00c801f066901ae0f1806a8133197c090879f0ace0bf466d406b800e01342dd8129024201ac0218523011e139404bc53f000e12240338467012b0a8c37c928e811f0004047406b809a04842898007000201ac1948a93090e16ec2728109216101ae27281210a26001c0448aef090e01ac028808b88da19642a5928f0ace103c39d907d0bb901ae003851315de20c404484e5009a04842e880c500d60ec4571801913b60d1455981df039a097a035caef0112001c01287191e061974090854b22f61be4344404d89ca001c000806b0a32144c28b807b02ba058c026831b16b6022c5bc846d01264aa45a7409380022d6c2a1801f073d022e81c863722f6103c948404d80d61464272851700f60574000804d0b8e173406285b501590136003806b0a32144c28b84e500f600dc577800102c605740268587077616d41d786370112139400080c52776087404581fd09aa3774064408b9c523c8c9cc404d8002058c056903908da001c012871b0e7a3eaa01bc0890002058c0ae806708ce161c2c48037210e0efc94292910bc607d417391d10c6e2a94527804d08f601f203dc12b065200041998a8f0b9e001c2a58d4280d7001c000806b011601ec1998a8f0b9e078c02180010a4604ac047c53f14e6119c56b407b811601ec035804302ba078c00084e516e6148c2ab853f00de2d3c14f846705160a8a045c07b00d6010c272800106360ca456a81e30a46058c29f806708ce155c03782a3053e0a2a041c001010501ee035807a810704ac5b9407b8086153c003406b800e000429093f100d601bc864831b00f3152c2a78b5e80df01bc11f82350106391a037ce7f048e09341258e2719ce406c729406b9ede000405340078002001c014831b064e0ca40e4806f00d600147c2918d0a422b3457e821d0b8e01e49f890c9170239fa03cc029063601bc0038327065207240358f8515e22b348c68afd000a148409085d704562bfa037c01b000d016616b8f431f1e07ec3b04029800201bc5b68029000e01e402c894a80f300048c68b69000a2dac7c2852116ba080c1158b6680df0004037800680530004003802916da01be199801b152d00a60008f7116d2175c0018679018e494c5b3866316a6161c5ae8b39075e3902003c001000e2ca41958a97067201e4049808f005219847b8924b0ba64eb497390cb16d6146451f8b6716a617a41128b5c8053001c0008b2906562a5c19c80790126023c03d8029042644cc51f806f16d6175c001867f23ee2d9c9f8808b1672171c041406f8002001c59482ad06c20cac54b86550b8217bc2f4845707260dac1b686cf04e22c5a014c00700022ca41958a97067201e4049808f1e862c5c1b68c5716d6170408e8655000245742f7878b08ae1a5c51f80f70bca2d1a003c0070126023c190831b06522fac43f8abd0cb201bc7a19127170627fc169837106ba2ef404a8be90b9a463403d821d1eb2086c2f787870f121e2c2c18581005a1b8c36f87450d2e05e40bd83430606104c0f7824f0266297401480c0812b0c84037831b157a23bc04c406f86422ef4049808f06520c845f5809725ce0c6c55e90cb17a22f9427d809917d217341098a5d00de17a404a8fc92496146492240958642025c04c8be906362af4049808f06522fac9738be521962f44109806f058613ec000913300f6087404a85191ca10266194832120a22faa04bc32106362af41948beb000218fc331866117b644cc03d862f177a0f0c04a85d70dfa))) (q (q (ReplayFast.packedGroup 6 0x241748017002a022419c85cf0c9a009c0eb801b0002277400181d3035228dc29c85e91f320832013c2e90112005400d800105ae3dfc7c08f7701ea0834001862f0a0206a451b8e190bd216ba00bc0170062443a00bc0090062009c00b853b05ee163429e8298802f00a400480310066031c00d90bb006e161410982070a9e000c85d801b00020b0c00b821f038608e41248ce6802f006c000828f21760b0c10f82890566005c0674033a31a00e2013c0090a72002433d863f003642ec01880370002009c0314031801242ec00d800125ce1484026866100962d845ab803309d2029402884d10061012e00490c125ce18fc3308521139a42ec00d800100960f041e1803900a20e140e8858505e101468608521139a006c0008f7f1e86014402292f507c600d42c282148097002486092e70c7e3f8c330801b000200cc01c82f30096014497a86b30f4e3e3a028d2e70c7e0bcc0cc83508097000400490bb164e4b9c33083850dfe169c67f823d1cb100e60008b9a8067002486092e70cc200045cd800925ce198431f85212176006c00080330c764bc49cd82f3000e01142a781228067002429089cd0066091411e8e210b0a02e2019c009009a148400d80011a2a33842748239046a33cc668803301aa00d2019c385096233fa013c4e9008a0bca00fc0011ee2175c33f93bb27e201ba004c027003e00240008033018e175c1474037800202d419b8b268067001c00f8009000200cc5b88f710bae19e48fb93bb1e7201e40374033803e46340008027001200dc5978033000e007c0268b5925522d342f28a45055a0b0c27d854b16ea07fc5b18519170201148d68e9f05ee2f247e54037800e152c00f80011ee2175c33c93bb1e7201ba019c027003e19bc0128009000203fc54e80011ee22a6c32a8023008e175c8fb867f152a139428f854d078606fc5494027803e19bc012801b0046004c023401f802a007c00d8010803f007c04485cf00020ce43228009165e056c595801903a6141c05f8a3721621d9460081af0a7e08340618028803f0ccc00f40098012009c00d80110029009e00485cd000200e40ad80890672074c3268b2b146e11b428385e9055e1272004c0010cde009402880270012147c026924b01fe2a6c1158fa1152900260288001018e00dc2e98033066e1424596932b001100ce0288037018e174c0138001129e08ac7d080b4804f01440008027018e00dc2e9846d0096019c4a7803310f5019e0288027000200dc025846d018e174c19b8b2d265621ea031c0010285012e0f4804a804f000401384e500c613ec274909916bd018e01384e500020964277909916a1009e02880670cde00942e68001004e01ac12c8b25168611b4031406b8c0619bc01285cd004e11ec028800100da2d24591846d056601ac1d79107058628a451d8361190101ae000806b20de2d12036c6030cde00942e6802708f6014400084690bce0ec4035806d0566018c0858b5f252a1d4a036cb2b20de2c9a035c0010a3247dc02282911d89019e028866f004a17340008a8d01fe2a4c23684fb004e2a44031c1f723361d6a028c66f004a1734000918d0036001454d802309ca016c7c2801d152a2a4c1e1802703222a42026d0cb023210b2025c4fb128d00de00081eb1299009e29f8f85231a00040138a9516a22d8400d85e50c8e17bc59382b11479009e000802704b208ac5ab4027804e000454d8b6f00361794236872b165a290c3ad8efa804f191c00080270242006c2f285ef16560ac4520402788da43dc2a48028804b007c01282e90026009c18d85d7018d009e8c6820300160cc4000831b004e2544012800509ca253c00480338a9600a2013c02505d2004a012c00b00020c6c1958105004a47dc593854d004e2cbc7b893bb27ea01ba013cb27164208ac5968661038a041c2c3402580020c6c1958b21020a175c2e98b2f165a08ac7c28b2680170cac000800b06360ba407f90bb164e001c2a7810525ce198459685210cfe2c842eb8b2f23161e243c587270d2e079407b80630a7e2c8a005c31b06620ba400080070026253418d83310002001429090bb1292153c4a1800b09ca175c8c68951010a253a00fc001063600e4198895305d2004200ec51f0009004e0038001009a0014008831b065204a400980430912007457784e903c604842a480990aae1194236872b015a1e347c48f830bda0bec3128e5d1cf100760f1804d00220c6c1948013000a010c090812909de025a009c04d000a004418d81290652000400989db0a8207745778121114a150c03380370762119c2dd80250e3e123c3828697081a0154124823d235a0564739861f0159004e009853f03c601340028011063622940908013031a001c00f8027000a0c6c4528121065219642a583451566105c00e4027a33e16342cf914f181100760c68005063604a4000835306a20a7c172858d0b0e44a48509005235a363c02582fb0039007e18d832915de001c1d783bb076a009438c8f69068a03243508ab306d605dc3d7401383c60044194804d000a019c18d81290242119c003818d0a960d145598013146a009c3b482550bd6007c63b8bfb18f1007e2a58f788027119c009878d0e863cb2009c54b0cb2021c3444011809a0014003800103c6020c028806b02ba022400885ab0a7e15045a789ed08ce) (ReplayFast.packedGroup 6 0xc840008015051e4d3c0a4814d0792013c85d804912ce028c001820300ca015c236876f1d11005600c800300020054027802f02a1005600a802a805f00ac0b29099005100ae0029089005500b666e82491c9100ae00182c3000a005417b800500060b0c00a802905e618fc97380290032000c161800f0ba616147c28003040600040a880a3016e015c7e583dd108100560018029001e080c2e98005009a0064004800100ba04540b28111008a13340728585041e00540b390e70d564e6a014c00f0052000c2ec402980120ca40028003064200a400d8bf68053001400d80090652003c002802706422f643238003001a0064000802900ba044401582f1040e084c532801717f20fac2f480db208900ae0048321065200340888a01022a000402e889500060b5c1778b890f36133402781511bd217b4003817d005900a600282f7042600147bf80010d8e005a013c53900120ca40068b931eee16ec001832117e2080c23692bd0a7e150408f82c314ca2fe423d80ae800b009c31f863d003204b4007800300120c8400580010052198c13d80048053000c00085d9242e348a013c009064e002c02d801300160024007832906422b14012c5d300120c84005832700b60094090800304062b0c1948ac5158208ac7c28aba804b4b9c15c401981c203a407680eb025a003c1a882f30c860024193800b00b6000c19080050026056a002c64b0cea19840028ac315822a8410e8f5905a60dc4015401780060b0c004832900021a8c5fc8204801f000c004800f047e08e411a82fb002e0064012814720363a32012c003001e08fc11a800905f6005c00c82ff0472000401283cd1bc20174797800f047e00240128003046a0bec00b8019079a3f2c012800f047e0f34069807d013e08e400482ff1bc20704001823505f6005c00c821d065200040a4817302d647dc1018ea1018a0fa433381a11d321eac79f40258006005c7d74019a7321abc71d829b1f49005e004800f05fe08d411f8001002e1abc3638dd0802f002400782ff047208fc000801704f20f343638de0802f002400782ff05f6087419383210016004400b805b02b62b048fb89cd1e622aec090851f25be2ae200bc0110012003c17f8239047e000400c80170c160f3402e8de080330044004800f05f608e411f8003028e3a348039124801f000c00483270016000400c8055049a38a41e6802504c203540da8fbd02fe36c4013826504fe35d405e802f1c12067400740278032000c02a83cd01ae38a2012c025003201540464025803201541e680030002013c977801900aa38a41e68003058609e40278073049a002419483270642002c0008261028e009c014802500b5009e56280750d45009600c8055028e00241268261079a000c050804f058601cc71483270642002c8fb89cd00522aec2af81210a9a39fa00cc009064e0c8400580190022009402d815b23ee273455d81210a9a155c73f4025803233a400086c7002200646748009000209841c292f50121007e00483270016004c02d401980060024194800b003e00640138019003600241948003064215845fb401980060024190800b003200c400c8247001200040128f4327320e1406883b300be0bda012c019000600241908fd923ee27341018fcb0b9a15645f08bef0a9a01ba00fc0091c520f3400f814705fa32c4012801920ba000c00483270642002c161804f005200c656185cd156900a613c80010416084403a804923ee4e4c3fc4025803e051c1e68e290006002419483210016000401282c3158a376c35140258036000c00483290016009a00fc00300120ca4005801f004a009e8e180ac804b0f34000800b00120c841948e29003e006c00b8ac4803f0f34001800103620066001800b1ede080c00d85c70b9a2c2200bc38525ea00d200ac0b905f60b62001c00906520c840058001002200540018ac51ee2175c8fb8ac127762aec8cc8b7d1569000e00a800100064af410993ad220e17948e68b9b05ee3e5c13591530999000e004832900220c8400b8003112a2fc400a800114ca00642dd85f30ba22f141f580c5043a007c10b820f0b0a44cc01282d71efe3ddc3fc8bd91fc21d9c0228bcd0a4605c42658161086e4daa012c00906420ca45008b8900470d14003401f8012087419480011e860e14351848f0b1a387c122824119ba40b472440198b1200241908017065200445328895002a0004107801f00460314899821d00321bbc66f813d1efe0e143518261028e092c80d8e488033000c5f88eb91f8a161c5ec8bcd00322f141d7864708ce10cc5004023841e085c00082210ff1007e107821700120c8400b8329002222540018bf1002a065c3fc8eb91f8a2f645e681b71789005e00a80110006002419080011ee2175c8fb93bb275a007c040924502622fb200ac01100060024194832706420004006863912ce3dc42eb867927764eb4331858712c643ac2a6807f171a3ffc0a792ef0abe2082008c009064e002c0e4801b00250026005801501120ce400480011642006c0084015802e002400080150405005e00880090036068a00ac0030bae2cec8fb81c70a9a007a008c00901e6002e19980248013000400485630022002c00b90bb152a008c02392e70cc22a6c1e192cd033614ec29c8a91152613a44484011802e0054008815a802f)) (q (ReplayFast.packedGroup 4 0x41c28f431efe00fc07a82d725ea02a4007800300120ca41908f771f020064154825b0ba6005c01d4019802a004400280a900020e147a18f7f007e3e0416b86b3003219848de805907ad006600a8011000a02a400083851e863dfc01f8f811eee03d416b800906520c845ec80179402191c00483290642000c5fb82030426083c53287610ef600f40cb401180220056001800500021acc97a87a705690046005800906420ca456285d3001d0016007800906520c840058011002e2b14020800f00220094013874d002a03541b980090642002c00b80031586001400c40258016004400b800906520c84562800f0cea0092013c0090016005c193805b000a018200bc017004e0ea4013874d00561d3400a80d5000600440278028804f00440019145002a013c06a802702de00a601481e6804f00440019145002a4224161401780120ca40088321001e000c5fb802717b200340028001002e3794015874d255e3dfc88386a305862fe424c402b80220014001801502ea0b0c0298111022a030200bc00906520034008816f228a3dfc84480168053002431c8c490a7a000c1618001051e002431c8203064e0c844b3918908da084c0874019843a17bc14182fd1cc10056002800905120bfc17e802c800b001400d8029000a00640018009064e) (q (ReplayFast.packedGroup 3 0x4c00880090652002c007815b001a0484193805b000601a40ea802313b5000e00280011fe20804005800f000602b40068121000e0a7c1a793ed06d608ec021401380220024005800f02b60c9c02d8001000a0a7c12983990042080411181cd03aa440a008c00f02b600040538004801f002c0068121000e0024193805b000a0c84000801d0a3e029484c8abb09de2ad2006c539000f007c0008005053e001c80785de800f002c001800906422b0c1018ab9000e121c1948ac5064e016c33092e7024213ec045400580120c9c005800d00b6004c002400d8036001600780090652005400285d30019001600a8011000a) (ReplayFast.packedGroup 0 0x600141538001053e177a001c003000a000438093b48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31029 : (runProg 6 (evenMask 217) (s31029,get4 s31029 0) p31029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h63 h64 h80 h84 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s31029 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4256,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4989,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R Z5663 u100 100),Z1835,Z1835⟩,⟨(R Z2876 u127 127),Z7288,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z271,(R Z4438 u109 109),Z271,Z271⟩,⟨(R Z1123 u94 94),(R Z5290 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u100 100),Z6513,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z3190 62),Z7639,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z459,Z4722,Z459,Z459⟩,⟨Z1358,(R Z5395 u109 109),Z1358,Z1358⟩,⟨Z2256,Z6851,Z2256,Z2256⟩,Z3653⟩,⟨⟨Z620,Z4850,Z620,Z620⟩,⟨Z1590,Z5512,Z1590,Z1590⟩,⟨(R u57 Z2521 57),Z6984,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z5193,Z954,Z954⟩,⟨Z1925,(R Z5717 u109 109),Z1925,Z1925⟩,⟨(R (R Z2925 u118 118) u128 128),Z7494,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4494 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5327,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),Z6737,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,Z7728,Z3353,Z3353⟩⟩,⟨⟨Z487,Z4779,Z487,Z487⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5431 u100 100),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2287,Z6875,Z2287,Z2287⟩,Z3713⟩,⟨⟨(R u80 Z689 80),(R Z4878 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1689 65),(R Z5543 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,Z7035,Z2644,Z2644⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5215,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u110 Z1968 110),Z5780,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2963 121),Z7557,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4562,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z5347,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z6762,Z2207,Z2207⟩,⟨Z3454,Z7801,Z3454,Z3454⟩⟩,⟨⟨Z526,Z4800,Z526,Z526⟩,⟨Z1461,(R Z5452 u100 100),Z1461,Z1461⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6895,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3761⟩,⟨⟨(R u71 Z748 71),Z4932,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5593 u100 100),Z1765,Z1765⟩,⟨(R u20 Z2673 20),Z7153,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4379,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1067 117),Z5242,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2022 71),(R Z5835 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z7604,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4623 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5370,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z6811,Z2240,Z2240⟩,⟨Z3589,Z7845,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z573 80),Z4828,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u62 Z1515 62),Z5476,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6923,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3854⟩,⟨⟨(R u80 Z802 80),(R Z4954 u100 100),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1819,Z5622,Z1819,Z1819⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7246,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z875 20),Z5010,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1839,(R (R Z5672 u100 100) u109 109),Z1839,Z1839⟩,⟨Z2884,Z7330,Z2884,Z2884⟩⟩,⟨⟨Z294,Z4450,Z294,Z294⟩,⟨(R (R Z1128 u94 94) u118 118),Z5310,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7700,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z470,(R Z4739 u100 100),Z470,Z470⟩,⟨Z1381,Z5409,Z1381,Z1381⟩,⟨Z2260,Z6857,Z2260,Z2260⟩,Z3663⟩,⟨⟨(R Z650 u109 109),Z4856,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1603 u127 127),Z5519,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6990,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3883⟩⟩,⟨⟨⟨Z35,Z4302,Z35,Z35⟩,⟨(R Z964 u84 84),Z5197,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z5729 u109 109),Z1937,Z1937⟩,⟨(R (R Z2930 u118 118) u128 128),Z7499,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4508 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5331,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z2167 110),Z6744,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3384,Z7771,Z3384,Z3384⟩⟩,⟨⟨Z491,Z4785,Z491,Z491⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5435 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R Z2292 u100 100),Z6879,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3721⟩,⟨⟨(R u7 Z716 7),Z4887,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5561 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7049,Z2649,Z2649⟩,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4342,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5222,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u7 Z1984 7),(R Z5793 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7579,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4582,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1233 u84 84),(R Z5353 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2215,Z6775,Z2215,Z2215⟩,⟨Z3519,Z7810,Z3519,Z3519⟩⟩,⟨⟨Z540,Z4804,Z540,Z540⟩,⟨(R Z1472 u61 61),Z5457,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2402,Z6899,Z2402,Z2402⟩,Z3787⟩,⟨⟨(R u80 Z787 80),Z4939,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1789,Z5599,Z1789,Z1789⟩,⟨Z2683,Z7167,Z2683,Z2683⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4403,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5251 u100 100),Z1079,Z1079⟩,⟨Z2042,Z5866,Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z7613,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4643 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨Z2244,Z6816,Z2244,Z2244⟩,⟨Z3596,Z7851,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z579 80),Z4833,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 Z1520 62),(R Z5483 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6946,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3861⟩,⟨⟨(R u80 Z806 80),Z4961,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1823,(R Z5629 u109 109),Z1823,Z1823⟩,⟨(R u62 Z2787 62),Z7263,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4271,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5024,Z907,Z907⟩,⟨(R Z1894 u53 53),(R (R Z5684 u100 100) u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2897,Z7366,Z2897,Z2897⟩⟩,⟨⟨Z298,Z4462,Z298,Z298⟩,⟨(R u7 Z1146 7),Z5316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z6723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7707,Z3323,Z3323⟩⟩,⟨⟨Z478,Z4746,Z478,Z478⟩,⟨(R Z1389 u92 92),(R Z5419 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,Z6861,Z2271,Z2271⟩,Z3677⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4861,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u28 Z1607 28),(R Z5525 u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2613,Z7006,Z2613,Z2613⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5203,Z969,Z969⟩,⟨(R Z1949 u46 46),Z5744,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2939 57),Z7515,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4527,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z5337,Z1197,Z1197⟩,⟨Z2177,Z6751,Z2177,Z2177⟩,⟨Z3390,Z7779,Z3390,Z3390⟩⟩,⟨⟨Z514,Z4789,Z514,Z514⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5441,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6885,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),Z4921,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5578,Z1723,Z1723⟩,⟨(R Z2660 u113 113),Z7105,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4358,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z5228,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z5800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4591 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5358 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z6799,Z2223,Z2223⟩,⟨Z3531,Z7825,Z3531,Z3531⟩⟩,⟨⟨Z545,Z4810,Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),Z5464,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u63 Z2415 63),Z6909,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3826⟩,⟨⟨(R u80 Z794 80),Z4943,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1803,(R Z5609 u109 109),Z1803,Z1803⟩,⟨(R u114 Z2693 114),Z7213,(R u114 Z2693 114),(R u114 Z2693 114)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z5266,Z1098,Z1098⟩,⟨Z2055,Z6057,Z2055,Z2055⟩,⟨(R u28 Z3091 28),Z7617,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z431 65),Z4663,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5382 u109 109),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2248,Z6831,Z2248,Z2248⟩,Z3620⟩,⟨⟨Z587,(R Z4839 u100 100),Z587,Z587⟩,⟨(R u63 Z1566 63),Z5491,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u110 Z2481 110),Z6966,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3866⟩,⟨⟨(R u80 Z810 80),Z4969,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1827,Z5636,Z1827,Z1827⟩,⟨(R Z2848 u53 53),Z7268,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4279,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z5037,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u117 Z1903 117),(R Z5700 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2904 u64 64),Z7392,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4478 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5320,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z6729,Z2151,Z2151⟩,⟨Z3337,Z7716,Z3337,Z3337⟩⟩,⟨⟨Z482,(R Z4772 u100 100),Z482,Z482⟩,⟨(R u28 Z1395 28),Z5424,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2278,Z6867,Z2278,Z2278⟩,Z3707⟩,⟨⟨(R u80 Z679 80),Z4869,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5537,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z7021,Z2632,Z2632⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z5210 u100 100),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1954,Z5759,Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7535,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨Z2194,Z6757,Z2194,Z2194⟩,⟨Z3430,Z7792,Z3430,Z3430⟩⟩,⟨⟨Z519,Z4794,Z519,Z519⟩,⟨(R u28 (R u20 Z1412 20) 28),(R (R Z5446 u100 100) u109 109),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6890,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4925 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u114 Z1755 114),(R Z5588 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2665 u113 113),Z7141,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z4023⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4363,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1054,Z5237,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z5820 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7598,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4603,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z5364,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z6804,Z2236,Z2236⟩,⟨Z3566,Z7834,Z3566,Z3566⟩⟩,⟨⟨(R u28 Z556 28),Z4821,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1507 62),Z5470,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2449 u109 109),Z6916,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3830⟩,⟨⟨(R u80 Z798 80),Z4949,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1814 u100 100),Z5615,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7223,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4086⟩⟩,⟨⟨⟨Z247,Z4432,Z247,Z247⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨Z2076,Z6089,Z2076,Z2076⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7627,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z452,Z4698,Z452,Z452⟩,⟨Z1341,Z5388,Z1341,Z1341⟩,⟨Z2252,Z6837,Z2252,Z2252⟩,Z3645⟩,⟨⟨Z602,(R Z4844 u100 100),Z602,Z602⟩,⟨Z1581,Z5506,Z1581,Z1581⟩,⟨(R u110 Z2491 110),Z6975,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3875⟩,⟨⟨(R u65 Z840 65),Z4977,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z5653 u100 100),Z1831,Z1831⟩,⟨Z2857,Z7278,Z2857,Z2857⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4258,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4995 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z5665 u100 100),Z1836,Z1836⟩,⟨Z2878,Z7290,Z2878,Z2878⟩⟩,⟨⟨Z287,(R Z4439 u109 109),Z287,Z287⟩,⟨(R (R Z1124 u94 94) u118 118),Z5296,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,Z6525,Z2083,Z2083⟩,⟨(R u62 Z3192 62),Z7662,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z461,Z4734,Z461,Z461⟩,⟨Z1367,Z5398,Z1367,Z1367⟩,⟨Z2257,Z6852,Z2257,Z2257⟩,Z3654⟩,⟨⟨Z628,(R Z4851 u109 109),Z628,Z628⟩,⟨Z1591,(R Z5513 u109 109),Z1591,Z1591⟩,⟨(R u57 Z2522 57),Z6985,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z5194,Z956,Z956⟩,⟨Z1928,Z5720,Z1928,Z1928⟩,⟨(R (R Z2926 u118 118) u128 128),Z7496,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4495 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5328 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u46 46),Z6740,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3372,Z7729,Z3372,Z3372⟩⟩,⟨⟨Z488,Z4781,Z488,Z488⟩,⟨(R u28 Z1400 28),Z5432,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2289 u100 100),Z6876,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3715⟩,⟨⟨(R u110 (R u80 Z691 80) 110),(R Z4881 u109 109),(R u110 (R u80 Z691 80) 110),(R u110 (R u80 Z691 80) 110)⟩,⟨(R u65 Z1692 65),Z5546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7040,Z2645,Z2645⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4335,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z982 20),Z5217,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1973 u118 118),Z5781,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7561,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4570,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),Z5349,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2210,Z6763,Z2210,Z2210⟩,⟨Z3456,Z7804,Z3456,Z3456⟩⟩,⟨⟨Z529,(R Z4801 u100 100),Z529,Z529⟩,⟨(R Z1469 u61 61),Z5454,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6896,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3762⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5595 u100 100),Z1773,Z1773⟩,⟨Z2674,Z7154,Z2674,Z2674⟩,Z4043⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4386,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1070,Z5244,Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z5844,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),Z7605,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4631 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5371,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6813,Z2241,Z2241⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩,⟨⟨Z574,Z4829,Z574,Z574⟩,⟨(R u62 Z1516 62),Z5478,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3858⟩,⟨⟨(R u80 Z803 80),Z4956,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1820,Z5623,Z1820,Z1820⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7258,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,Z5016,Z895,Z895⟩,⟨Z1842,(R Z5673 u100 100),Z1842,Z1842⟩,⟨Z2885,Z7350,Z2885,Z2885⟩⟩,⟨⟨Z295,Z4451,Z295,Z295⟩,⟨(R u7 Z1139 7),Z5313,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6717,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7701,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,Z4741,Z472,Z472⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2261,Z6858,Z2261,Z2261⟩,Z3671⟩,⟨⟨(R Z651 u109 109),Z4857,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1604 u127 127),(R Z5521 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7002,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4303,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z5199,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u46 46),(R Z5730 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2933 57),Z7508,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4515,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5332 u109 109),Z1182,Z1182⟩,⟨Z2171,Z6745,Z2171,Z2171⟩,⟨Z3385,Z7772,Z3385,Z3385⟩⟩,⟨⟨Z492,Z4786,Z492,Z492⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5436,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R Z2293 u100 100),Z6880,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3722⟩,⟨⟨(R u7 Z719 7),Z4895,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5564 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7088,Z2657,Z2657⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4343,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5223 u100 100),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u7 Z1987 7),(R Z5794 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z7580,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4583,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1234 u84 84),(R Z5354 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2217,Z6776,Z2217,Z2217⟩,⟨Z3525,Z7813,Z3525,Z3525⟩⟩,⟨⟨Z541,(R Z4805 u109 109),Z541,Z541⟩,⟨Z1484,Z5459,Z1484,Z1484⟩,⟨(R u63 Z2404 63),Z6900,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3789⟩,⟨⟨(R u80 Z788 80),(R Z4940 u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1790,Z5601,Z1790,Z1790⟩,⟨(R u20 Z2684 20),Z7168,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4411,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5256 u100 100),Z1082,Z1082⟩,⟨Z2044,Z5977,Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z7614,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),Z5377,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z6817,Z2245,Z2245⟩,Z3611⟩,⟨⟨Z581,Z4835,Z581,Z581⟩,⟨Z1553,(R Z5485 u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6948,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3862⟩,⟨⟨(R u80 Z807 80),Z4963,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1824,(R Z5630 u109 109),Z1824,Z1824⟩,⟨(R u62 Z2792 62),Z7265,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4274,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z908 114),Z5027,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1897 u53 53),(R (R Z5685 u100 100) u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2899 u64 64),Z7372,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4463,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5317,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩,⟨⟨Z479,Z4749,Z479,Z479⟩,⟨(R Z1390 u92 92),Z5421,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2272,Z6864,Z2272,Z2272⟩,Z3679⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4863,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u28 Z1611 28),(R Z5529 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2619,Z7012,Z2619,Z2619⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4315,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z971 20),Z5205,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1950 u46 46),Z5750,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2940 57),Z7517,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4535,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1200 20),Z5338,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u110 Z2180 110),Z6753,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3415,Z7787,Z3415,Z3415⟩⟩,⟨⟨Z515,Z4790,Z515,Z515⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5443 u100 100),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6887,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3738⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4922,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1735 u50 50),Z5579,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2661 u113 113),Z7115,(R Z2661 u113 113),(R Z2661 u113 113)⟩,(R Z4018 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4359,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u53 53),Z5230,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2010 71),Z5808,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7585,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4594,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5360 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6801,Z2224,Z2224⟩,⟨Z3533,Z7827,Z3533,Z3533⟩⟩,⟨⟨Z546,Z4811,Z546,Z546⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5465 u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2432,Z6911,Z2432,Z2432⟩,Z3827⟩,⟨⟨(R u80 Z795 80),(R Z4944 u109 109),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1805,Z5610,Z1805,Z1805⟩,⟨(R u114 Z2694 114),Z7216,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4423 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,Z5270,Z1100,Z1100⟩,⟨Z2059,Z6065,Z2059,Z2059⟩,⟨(R Z3092 u64 64),Z7623,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z436,Z4665,Z436,Z436⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5383,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2249,Z6832,Z2249,Z2249⟩,Z3633⟩,⟨⟨(R u80 Z590 80),(R Z4840 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u63 Z1569 63),Z5492,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u110 Z2482 110),Z6968,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3868⟩,⟨⟨Z811,Z4970,Z811,Z811⟩,⟨Z1828,Z5644,Z1828,Z1828⟩,⟨(R u117 Z2852 117),Z7273,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5040,Z917,Z917⟩,⟨(R u117 Z1909 117),(R Z5705 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2910,Z7396,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4483 u100 100) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5322,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u46 46),Z6731,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z7723,Z3341,Z3341⟩⟩,⟨⟨Z483,Z4774,Z483,Z483⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5426,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2280,Z6868,Z2280,Z2280⟩,Z3708⟩,⟨⟨(R u80 Z680 80),Z4871,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,Z5539,Z1659,Z1659⟩,⟨Z2635,Z7027,Z2635,Z2635⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z976 20),Z5211,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u110 Z1955 110),(R Z5761 u109 109),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7537,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4554,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1223,Z5343,Z1223,Z1223⟩,⟨Z2196,Z6759,Z2196,Z2196⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨Z522,Z4796,Z522,Z522⟩,⟨(R u28 Z1413 28),(R Z5447 u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6892,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3758⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1757 114),(R Z5589 u100 100),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2666,Z7145,Z2666,Z2666⟩,Z4030⟩⟩,⟨⟨⟨Z163,Z4364,Z163,Z163⟩,⟨(R u117 Z1056 117),Z5238,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),(R Z5821 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7601,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4610,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5365 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6807,Z2237,Z2237⟩,⟨Z3569,Z7838,Z3569,Z3569⟩⟩,⟨⟨(R u28 Z560 28),Z4824,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1509 62),Z5471,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6919,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3831⟩,⟨⟨(R u80 Z799 80),Z4950,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1815 u100 100),(R Z5617 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2761 117),Z7224,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4087⟩⟩,⟨⟨⟨Z267,Z4434,Z267,Z267⟩,⟨Z1105,(R Z5277 u109 109),Z1105,Z1105⟩,⟨(R Z2077 u100 100),Z6093,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7628,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z453,Z4699,Z453,Z453⟩,⟨(R u28 Z1346 28),(R Z5390 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2253,Z6838,Z2253,Z2253⟩,Z3647⟩,⟨⟨Z605,(R Z4846 u100 100),Z605,Z605⟩,⟨Z1582,(R Z5509 u100 100),Z1582,Z1582⟩,⟨(R u110 (R u80 Z2493 80) 110),Z6978,(R u110 (R u80 Z2493 80) 110),(R u110 (R u80 Z2493 80) 110)⟩,Z3876⟩,⟨⟨(R u65 Z843 65),(R Z4979 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R Z5654 u100 100),Z1832,Z1832⟩,⟨Z2858,Z7283,Z2858,Z2858⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4262,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z859 u113 113),(R Z5000 u100 100),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1837,(R Z5669 u100 100),Z1837,Z1837⟩,⟨Z2879,Z7327,Z2879,Z2879⟩⟩,⟨⟨Z289,Z4442,Z289,Z289⟩,⟨(R (R Z1126 u94 94) u118 118),Z5304,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6673,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7668,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z467,Z4735,Z467,Z467⟩,⟨Z1378,Z5400,Z1378,Z1378⟩,⟨Z2258,Z6854,Z2258,Z2258⟩,Z3656⟩,⟨⟨(R Z647 u109 109),Z4852,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1601 u127 127),Z5514,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u114 Z2602 114),Z6987,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4294,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5195,Z958,Z958⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R (R Z2928 u118 118) u128 128),Z7497,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4502 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5329,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨Z3375,Z7730,Z3375,Z3375⟩⟩,⟨⟨Z489,Z4782,Z489,Z489⟩,⟨(R u28 Z1401 28),Z5433,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2290 u100 100),Z6877,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3716⟩,⟨⟨(R u110 (R u80 Z693 80) 110),Z4884,(R u110 (R u80 Z693 80) 110),(R u110 (R u80 Z693 80) 110)⟩,⟨(R u65 Z1694 65),Z5549,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z7046,Z2646,Z2646⟩,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4338 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5219,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7563,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4571,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),Z5350,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2212,Z6766,Z2212,Z2212⟩,⟨Z3458,Z7808,Z3458,Z3458⟩⟩,⟨⟨Z535,Z4802,Z535,Z535⟩,⟨(R Z1470 u61 61),Z5455,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u110 (R Z2396 u109 109) 110),Z6897,(R u110 (R Z2396 u109 109) 110),(R u110 (R Z2396 u109 109) 110)⟩,Z3763⟩,⟨⟨(R u71 Z751 71),Z4937,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5596 u100 100),Z1787,Z1787⟩,⟨(R u20 Z2675 20),Z7156,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4058⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4387,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z7607,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4639 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3594,Z7847,Z3594,Z3594⟩⟩,⟨⟨Z576,(R Z4830 u109 109),Z576,Z576⟩,⟨(R u62 Z1518 62),Z5479,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2459,Z6929,Z2459,Z2459⟩,Z3859⟩,⟨⟨(R u80 Z804 80),Z4957,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1821,(R Z5625 u109 109),Z1821,Z1821⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7261,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4267 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z897 114),Z5019,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1844,(R Z5678 u100 100),Z1844,Z1844⟩,⟨Z2888,Z7362,Z2888,Z2888⟩⟩,⟨⟨Z296,Z4458,Z296,Z296⟩,⟨(R u7 Z1143 7),Z5314,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7703,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z4742,Z473,Z473⟩,⟨Z1386,Z5415,Z1386,Z1386⟩,⟨Z2262,Z6859,Z2262,Z2262⟩,Z3672⟩,⟨⟨Z652,Z4859,Z652,Z652⟩,⟨(R Z1605 u127 127),(R Z5523 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7003,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5200 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1946 u46 46),Z5733,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2936 57),Z7513,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4519,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),Z5333,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u110 Z2173 110),Z6746,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3386,Z7777,Z3386,Z3386⟩⟩,⟨⟨Z493,(R Z4787 u100 100),Z493,Z493⟩,⟨(R u28 Z1406 28),Z5438,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2294 u100 100),Z6881,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3733⟩,⟨⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u113 113),Z5567,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2658,Z7100,Z2658,Z2658⟩,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4350,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5225,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u7 Z1990 7),Z5797,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7581,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4584,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5355 u100 100) u109 109),Z1235,Z1235⟩,⟨Z2219,Z6793,Z2219,Z2219⟩,⟨Z3527,Z7823,Z3527,Z3527⟩⟩,⟨⟨Z543,Z4806,Z543,Z543⟩,⟨Z1490,Z5461,Z1490,Z1490⟩,⟨(R u63 Z2407 63),Z6905,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3823⟩,⟨⟨(R u80 Z790 80),Z4941,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨(R u20 Z2685 20),Z7202,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4070⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4414,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5258,Z1088,Z1088⟩,⟨Z2047,Z6021,Z2047,Z2047⟩,⟨(R Z3069 u127 127),Z7615,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5379,Z1313,Z1313⟩,⟨Z2246,Z6824,Z2246,Z2246⟩,Z3613⟩,⟨⟨(R u80 Z583 80),Z4836,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u63 Z1557 63),(R Z5486 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6955,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3863⟩,⟨⟨(R u80 Z808 80),Z4964,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨Z2825,Z7266,Z2825,Z2825⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4275,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z909 114),(R Z5031 u109 109),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1898,(R Z5691 u100 100),Z1898,Z1898⟩,⟨(R Z2900 u64 64),Z7378,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4464,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u109 109),Z6726,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3328,Z7713,Z3328,Z3328⟩⟩,⟨⟨Z480,Z4768,Z480,Z480⟩,⟨(R Z1391 u92 92),Z5422,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2274,Z6865,Z2274,Z2274⟩,Z3689⟩,⟨⟨(R Z677 u46 46),Z4866,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5530 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2623,Z7018,Z2623,Z2623⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5206,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z7518,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4546,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5340 u100 100),Z1210,Z1210⟩,⟨(R Z2186 u122 122),Z6755,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3425,Z7788,Z3425,Z3425⟩⟩,⟨⟨Z517,(R Z4791 u109 109),Z517,Z517⟩,⟨(R u28 Z1410 28),(R Z5444 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6888,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3739⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4923,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u114 Z1744 114),Z5584,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2662 u113 113),Z7119,(R Z2662 u113 113),(R Z2662 u113 113)⟩,(R Z4019 u109 109)⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨Z1050,Z5233,Z1050,Z1050⟩,⟨(R u71 Z2012 71),Z5814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7586,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4595,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5361 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,Z6802,Z2225,Z2225⟩,⟨Z3534,Z7828,Z3534,Z3534⟩⟩,⟨⟨(R u28 Z549 28),Z4813,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5466,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2434,Z6912,Z2434,Z2434⟩,Z3828⟩,⟨⟨(R u80 Z796 80),Z4945,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1808,Z5612,Z1808,Z1808⟩,⟨Z2697,Z7219,Z2697,Z2697⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4427,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,Z5272,Z1101,Z1101⟩,⟨Z2064,Z6073,Z2064,Z2064⟩,⟨Z3105,Z7624,Z3105,Z3105⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R (R Z1339 u94 94) u122 122),Z5385,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2250,Z6834,Z2250,Z2250⟩,Z3642⟩,⟨⟨(R Z596 u92 92),(R (R Z4841 u100 100) u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1574,Z5500,Z1574,Z1574⟩,⟨(R u110 (R u80 Z2484 80) 110),Z6969,(R u110 (R u80 Z2484 80) 110),(R u110 (R u80 Z2484 80) 110)⟩,Z3873⟩,⟨⟨(R u1 Z823 1),Z4972,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5645,Z1829,Z1829⟩,⟨(R u117 Z2854 117),Z7274,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4282 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z5048,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1919 u109 109),Z5714,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2911,Z7490,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z317 7),(R Z4486 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5324,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u46 46),Z6734,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z7725,Z3351,Z3351⟩⟩,⟨⟨Z485,Z4775,Z485,Z485⟩,⟨(R u28 Z1397 28),Z5428,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,Z6869,Z2281,Z2281⟩,Z3710⟩,⟨⟨(R u110 (R u80 Z682 80) 110),Z4874,(R u110 (R u80 Z682 80) 110),(R u110 (R u80 Z682 80) 110)⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7028,Z2637,Z2637⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5213,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1957,(R Z5766 u109 109),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7547,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4555,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,(R Z5344 u109 109),Z1224,Z1224⟩,⟨Z2198,Z6760,Z2198,Z2198⟩,⟨Z3451,Z7799,Z3451,Z3451⟩⟩,⟨⟨Z523,Z4797,Z523,Z523⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5449 u100 100),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6893,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3759⟩,⟨⟨(R u71 Z745 71),Z4928,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1758 114),(R (R Z5590 u100 100) u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2671,Z7147,Z2671,Z2671⟩,Z4031⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4371,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u117 Z1058 117),(R Z5239 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),(R Z5829 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7602,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5366,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z6809,Z2238,Z2238⟩,⟨Z3570,Z7843,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z562 28),(R Z4826 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1510 62),(R Z5473 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6920,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3833⟩,⟨⟨(R u80 Z800 80),Z4952,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1816 u100 100),Z5618,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7225,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨Z268,Z4435,Z268,Z268⟩,⟨Z1108,Z5282,Z1108,Z1108⟩,⟨(R Z2078 u100 100),Z6281,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7629,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z456,Z4702,Z456,Z456⟩,⟨(R u28 Z1347 28),(R Z5392 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2254,Z6848,Z2254,Z2254⟩,Z3649⟩,⟨⟨Z609,(R Z4847 u100 100),Z609,Z609⟩,⟨Z1584,Z5510,Z1584,Z1584⟩,⟨(R u110 (R u80 Z2495 80) 110),Z6979,(R u110 (R u80 Z2495 80) 110),(R u110 (R u80 Z2495 80) 110)⟩,Z3877⟩,⟨⟨(R u65 Z845 65),Z4981,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R (R Z5655 u100 100) u109 109),Z1833,Z1833⟩,⟨(R u117 Z2863 117),Z7284,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4263,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5007,Z864,Z864⟩,⟨Z1838,(R Z5670 u100 100),Z1838,Z1838⟩,⟨Z2881,Z7328,Z2881,Z2881⟩⟩,⟨⟨Z293,Z4443,Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),Z5305,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6677,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3231 63),Z7697,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z469,Z4736,Z469,Z469⟩,⟨Z1379,Z5401,Z1379,Z1379⟩,⟨Z2259,Z6856,Z2259,Z2259⟩,Z3661⟩,⟨⟨(R Z649 u109 109),Z4854,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1602 u127 127),Z5516,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6988,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4295,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R Z5196 u100 100),Z961,Z961⟩,⟨Z1934,(R Z5725 u109 109),Z1934,Z1934⟩,⟨(R Z2929 u128 128),Z7498,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4506 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5330,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z6743,Z2166,Z2166⟩,⟨Z3382,Z7769,Z3382,Z3382⟩⟩,⟨⟨Z490,Z4784,Z490,Z490⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5434,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2291,Z6878,Z2291,Z2291⟩,Z3719⟩,⟨⟨Z705,Z4886,Z705,Z705⟩,⟨(R u65 Z1698 65),Z5554,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z7048,Z2648,Z2648⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4339 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5220,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1981 7),(R Z5791 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7564,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4578,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,(R Z5352 u100 100),Z1232,Z1232⟩,⟨Z2214,Z6774,Z2214,Z2214⟩,⟨Z3505,Z7809,Z3505,Z3505⟩⟩,⟨⟨Z538,Z4803,Z538,Z538⟩,⟨(R Z1471 u61 61),(R Z5456 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,Z3764⟩,⟨⟨(R u80 Z785 80),Z4938,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1788,Z5598,Z1788,Z1788⟩,⟨(R u20 Z2676 20),Z7163,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4059⟩⟩,⟨⟨⟨Z194,(R Z4391 u109 109),Z194,Z194⟩,⟨Z1077,(R Z5248 u100 100),Z1077,Z1077⟩,⟨Z2041,Z5850,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z7608,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4642 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,(R Z5374 u109 109),Z1282,Z1282⟩,⟨Z2243,Z6815,Z2243,Z2243⟩,⟨Z3595,Z7849,Z3595,Z3595⟩⟩,⟨⟨(R u80 Z577 80),Z4831,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u62 Z1519 62),(R Z5481 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6931,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3860⟩,⟨⟨(R u80 Z805 80),Z4959,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1822,(R Z5627 u109 109),Z1822,Z1822⟩,⟨(R u62 Z2786 62),Z7262,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4268 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z899 114),(R Z5021 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1871,(R (R Z5680 u100 100) u109 109),Z1871,Z1871⟩,⟨Z2890,Z7364,Z2890,Z2890⟩⟩,⟨⟨Z297,Z4459,Z297,Z297⟩,⟨(R u7 Z1145 7),(R Z5315 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7705,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R Z4743 u109 109),Z476,Z476⟩,⟨(R Z1388 u92 92),Z5418,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z6860,Z2269,Z2269⟩,Z3675⟩,⟨⟨Z657,(R Z4860 u109 109),Z657,Z657⟩,⟨Z1606,(R (R Z5524 u100 100) u109 109),Z1606,Z1606⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7005,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4307,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z5201,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1948 u46 46),Z5736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2937 57),Z7514,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4523 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1195 20),Z5335,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u110 Z2175 110),Z6750,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3388,Z7778,Z3388,Z3388⟩⟩,⟨⟨Z503,Z4788,Z503,Z503⟩,⟨(R u28 Z1407 28),Z5440,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6884,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3735⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨Z2659,Z7102,Z2659,Z2659⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5226,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7583,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4590 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1239 57),(R Z5356 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z6795,Z2222,Z2222⟩,⟨Z3528,Z7824,Z3528,Z3528⟩⟩,⟨⟨Z544,Z4808,Z544,Z544⟩,⟨(R (R Z1495 u94 94) u125 125),Z5462,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z6908,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3825⟩,⟨⟨(R u80 Z791 80),Z4942,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1802,Z5608,Z1802,Z1802⟩,⟨(R u20 Z2686 20),Z7206,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4415,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1097,Z5263,Z1097,Z1097⟩,⟨Z2053,Z6045,Z2053,Z2053⟩,⟨Z3071,Z7616,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4662,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨Z2247,Z6830,Z2247,Z2247⟩,Z3619⟩,⟨⟨(R u80 Z585 80),(R Z4838 u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u63 Z1560 63),Z5489,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6957,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3864⟩,⟨⟨(R u80 Z809 80),Z4966,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1826,Z5635,Z1826,Z1826⟩,⟨(R u63 Z2830 63),Z7267,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4278,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z910 114),(R Z5034 u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u117 Z1900 117),(R Z5699 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2903 u64 64),Z7389,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4474 u100 100),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1158 71),(R Z5319 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6727,Z2136,Z2136⟩,⟨Z3335,Z7714,Z3335,Z3335⟩⟩,⟨⟨Z481,Z4771,Z481,Z481⟩,⟨(R Z1392 u92 92),(R Z5423 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2275,Z6866,Z2275,Z2275⟩,Z3691⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4868 u109 109),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u80 Z1640 80),Z5535,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2625,Z7019,Z2625,Z2625⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),Z5209,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u110 Z1952 110),Z5756,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2945 57),Z7520,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4547,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,Z5341,Z1217,Z1217⟩,⟨Z2189,Z6756,Z2189,Z2189⟩,⟨Z3427,Z7791,Z3427,Z3427⟩⟩,⟨⟨Z518,Z4792,Z518,Z518⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z5445 u100 100),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R Z2321 u61 61),Z6889,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3741⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4924,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u114 Z1746 114),(R Z5587 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2663 u113 113),Z7123,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z4022⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4362,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u117 Z1053 117),(R Z5235 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),(R Z5818 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7587,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4602,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1268 121),Z5363,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨Z3563,Z7830,Z3563,Z3563⟩⟩,⟨⟨(R u28 Z554 28),Z4816,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1504 62),Z5468,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6914,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3829⟩,⟨⟨(R u80 Z797 80),Z4947,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1813 u100 100),Z5614,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u114 Z2703 114),Z7220,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4431,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,Z5274,Z1102,Z1102⟩,⟨Z2072,Z6081,Z2072,Z2072⟩,⟨(R (R Z3118 u122 122) u128 128),Z7625,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z446,Z4667,Z446,Z446⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5387,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2251,Z6835,Z2251,Z2251⟩,Z3644⟩,⟨⟨Z599,(R Z4842 u100 100),Z599,Z599⟩,⟨Z1580,Z5501,Z1580,Z1580⟩,⟨(R u80 Z2487 80),Z6973,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3874⟩,⟨⟨(R u1 Z828 1),Z4974,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1830,Z5650,Z1830,Z1830⟩,⟨(R u117 Z2855 117),Z7275,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4283 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5054,Z943,Z943⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2923,Z7492,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z318 71),(R Z4487 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5325,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,Z6735,Z2160,Z2160⟩,⟨Z3352,Z7727,Z3352,Z3352⟩⟩,⟨⟨Z486,(R Z4776 u109 109),Z486,Z486⟩,⟨(R u28 Z1398 28),Z5429,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2284,Z6874,Z2284,Z2284⟩,Z3712⟩,⟨⟨(R u110 Z687 110),(R Z4876 u109 109),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1672 1),Z5542,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2638,Z7032,Z2638,Z2638⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4330,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5214 u109 109),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u110 Z1961 110),Z5772,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2957 121),Z7548,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4559 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,Z5345,Z1228,Z1228⟩,⟨Z2204,Z6761,Z2204,Z2204⟩,⟨Z3452,Z7800,Z3452,Z3452⟩⟩,⟨⟨Z525,Z4799,Z525,Z525⟩,⟨Z1447,(R Z5451 u100 100),Z1447,Z1447⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6894,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3760⟩,⟨⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),(R Z5591 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2672,Z7148,Z2672,Z2672⟩,Z4038⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4374 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u117 Z1064 117),Z5240,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2021 71),(R Z5830 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z7603,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4615,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5368,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z6810,Z2239,Z2239⟩,⟨Z3575,Z7844,Z3575,Z3575⟩⟩,⟨⟨(R u28 Z566 28),Z4827,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1513 62),Z5474,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2452 u127 127),Z6921,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3837⟩,⟨⟨(R u80 Z801 80),Z4953,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1817,Z5620,Z1817,Z1817⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7226,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z4102⟩⟩,⟨⟨⟨Z270,(R Z4437 u109 109),Z270,Z270⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z6357,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7630,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z457,Z4703,Z457,Z457⟩,⟨(R u28 Z1349 28),(R Z5394 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2255,Z6849,Z2255,Z2255⟩,Z3651⟩,⟨⟨Z615,Z4849,Z615,Z615⟩,⟨Z1585,Z5511,Z1585,Z1585⟩,⟨(R u80 Z2498 80),Z6981,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3878⟩,⟨⟨(R u65 Z849 65),(R Z4983 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5661 u100 100),Z1834,Z1834⟩,⟨(R u117 Z2864 117),Z7287,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31029 ok31029)
