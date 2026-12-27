import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s11617 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 401441) (lf 3522875) (lf 972874286870429722)) (node (lf 14027071633) (lf 123709085573325) (lf 119858848161882) (lf 14027071633)) (node (lf 4228112411) (lf 69825498701855) (lf 15436316700) (lf 4228112411)) (node (lf 4228243499) (lf 132507191877809) (lf 119861129461846) (lf 4228243499))) (node (node (lf 319495) (lf 14228750533) (lf 3391835) (lf 972888580924456992)) (node (lf 117110136316053) (lf 14295916691) (lf 12483387450) (lf 117110136316053)) (node (lf 12013838499) (lf 193520556818512) (lf 15436447788) (lf 12013838499)) (node (lf 132503030849705) (lf 17114783927) (lf 17047617662) (lf 132503030849705))) (node (node (lf 1269899) (lf 129206509478091) (lf 3375485) (lf 7674737351848366751806)) (node (lf 84122774184073) (lf 122610110881943) (lf 1884299) (lf 84122774184073)) (node (lf 127005875314855) (lf 135805726941383) (lf 981901279079645268) (lf 127005875314855)) (node (lf 12148056213) (lf 140204243140798) (lf 7010528436916257636364) (lf 12148056213))) (node (node (lf 1695919) (lf 114362968211596) (lf 954848892238331932) (lf 1695919)) (node (lf 120409073885339) (lf 123159866687700) (lf 139650191786110) (lf 120409073885339)) (node (lf 1417261) (lf 132507192090855) (lf 12483739706) (lf 1417261)) (node (lf 1532061) (lf 3326231) (lf 972867689532129302) (lf 1532061)))) (node (node (node (lf 1597579) (lf 13356277955) (lf 3547567) (lf 972888580521803802)) (node (lf 1812127763) (lf 132506252353681) (lf 15436513415) (lf 1812127763)) (node (lf 6375858207) (lf 105785658228184424395685918) (lf 16107602088) (lf 6375858207)) (node (lf 12819243183) (lf 132507124760752) (lf 1144046261109768278) (lf 12819243183))) (node (node (lf 1368199) (lf 127008023044291) (lf 3277151) (lf 999917875538673700)) (node (lf 1237015) (lf 14698569923) (lf 954875280517398604) (lf 1237015)) (node (lf 15235080355) (lf 123710025113761) (lf 123157517598816) (lf 15235080355)) (node (lf 1080961229026328720) (lf 1040507) (lf 972865489569316872) (lf 1080961229026328720))) (node (node (lf 80999653353768227677749252) (lf 8634004080183119200394) (lf 3473789) (lf 999917877820375110)) (node (lf 119307280507017) (lf 122609976533143) (lf 139653412905086) (lf 119307280507017)) (node (lf 97318121824393) (lf 1108016365720846534) (lf 131955623886932) (lf 97318121824393)) (node (lf 855784546461073558) (lf 3178761) (lf 999917873928060940) (lf 855784546461073558))) (node (node (lf 3288473613) (lf 7449731147) (lf 1053928084040663068) (lf 3288473613)) (node (lf 18143888236557) (lf 52232909840411) (lf 1008926173499752538) (lf 18143888236557)) (node (lf 1351106279510409228) (lf 132507192058031) (lf 14362787926) (lf 1351106279510409228)) (node (lf 1564735) (lf 3522845) (lf 972881983183503382) (lf 1564735)))) (node (node (node (lf 873787397950750854) (lf 13624729795) (lf 3490125) (lf 972868789714862112)) (node (lf 14161191059) (lf 1080987069898653840) (lf 119858982379610) (lf 14161191059)) (node (lf 123705863938201) (lf 140202833862871) (lf 1884328) (lf 123705863938201)) (node (lf 16040452267) (lf 2023635) (lf 1144046261378203738) (lf 16040452267))) (node (node (lf 83572548509830) (lf 1035945575865442438) (lf 3490145) (lf 972888581595545642)) (node (lf 10256777031044682629126) (lf 118761551708356) (lf 1144026464867303500) (lf 10256777031044682629126)) (node (lf 1315075282931302404) (lf 123709555343520) (lf 139650192015486) (lf 1315075282931302404)) (node (lf 12148170915) (lf 3113082) (lf 999917873659625480) (lf 12148170915))) (node (node (lf 81605370723245044590002182) (lf 44535388921869) (lf 3383707) (lf 81605370723245044590002182)) (node (lf 720660063086346376) (lf 9076798002144061571222) (lf 12215287960) (lf 720660063086346376)) (node (lf 58827831877675) (lf 1108016365720617126) (lf 1053962171652587610) (lf 58827831877675)) (node (lf 1107989974220062870) (lf 3162383) (lf 972865490374623252) (lf 1107989974220062870))) (node (node (lf 5436219409) (lf 16040730831) (lf 981879286095626284) (lf 5436219409)) (node (lf 1279039888305635340) (lf 122060489244826) (lf 1966232) (lf 1279039888305635340)) (node (lf 11879686309) (lf 131407411994831) (lf 1966262) (lf 11879686309)) (node (lf 140200551866551) (lf 3195173) (lf 6125039693076896153626) (lf 140200551866551)))) (node (node (node (lf 2483200005) (lf 1613893) (lf 3539285) (lf 7231979448788838760480)) (node (lf 1220629) (lf 6107619411) (lf 128655075401834) (lf 1220629)) (node (lf 123156108116112) (lf 1144037465621479638) (lf 12081004588) (lf 123156108116112)) (node (lf 1450033) (lf 1728691) (lf 15705358442) (lf 1450033))) (node (node (lf 221195) (lf 1663051) (lf 3252619) (lf 999917876343980080)) (node (lf 819738705199775878) (lf 1761367) (lf 14630871130) (lf 819738705199775878)) (node (lf 161631296610310) (lf 15772442819) (lf 954875283268862028) (lf 161631296610310)) (node (lf 12282388627) (lf 1720444884831944766) (lf 6272613637970259607564) (lf 12282388627))) (node (node (lf 1695889) (lf 114912724082829) (lf 1245323) (lf 1695889)) (node (lf 972865490711117960) (lf 123709622509781) (lf 1474712) (lf 972865490711117960)) (node (lf 129204361715875) (lf 130857655943338) (lf 15704948842) (lf 129204361715875)) (node (lf 11585104751532957909018) (lf 3211543) (lf 7010456384819777716246) (lf 11585104751532957909018))) (node (node (lf 14026940557) (lf 16040714439) (lf 12215287815) (lf 14026940557)) (node (lf 10805813389) (lf 53332690034775) (lf 12080873500) (lf 10805813389)) (node (lf 1433647) (lf 9372026984762366017710) (lf 15436709964) (lf 1433647)) (node (lf 139650796044462) (lf 3457325) (lf 972865490777276442) (lf 139650796044462))))) (node (node (node (node (lf 1204359) (lf 175926021586976) (lf 3350935) (lf 7231979445490303877146)) (node (lf 14027202705) (lf 132506252353743) (lf 123157383045216) (lf 14027202705)) (node (lf 6375596059) (lf 69825364451415) (lf 12215287976) (lf 6375596059)) (node (lf 4228243495) (lf 16175186128) (lf 1080983771698380886) (lf 4228243495))) (node (node (lf 581639) (lf 1630279) (lf 3490139) (lf 1071975469308297248)) (node (lf 810733705035423890) (lf 14698602707) (lf 126456320581690) (lf 810733705035423890)) (node (lf 15235063971) (lf 193520556818464) (lf 102266796671034) (lf 15235063971)) (node (lf 132503030833297) (lf 16577781975) (lf 972859992011096072) (lf 132503030833297))) (node (node (lf 1400971) (lf 129206375243971) (lf 3391869) (lf 972888582937722942)) (node (lf 119307280507029) (lf 135804250415303) (lf 15704612970) (lf 119307280507029)) (node (lf 127005875298467) (lf 135805726941351) (lf 1008922876843917396) (lf 127005875298467)) (node (lf 99517749035156) (lf 3162371) (lf 972874285930905612) (lf 99517749035156))) (node (node (lf 927837190414745734) (lf 7449747535) (lf 963856091493089308) (lf 927837190414745734)) (node (lf 120409073868947) (lf 119311374647448) (lf 981902376712224854) (lf 120409073868947)) (node (lf 1351106279510458404) (lf 140203907735787) (lf 126456320933946) (lf 1351106279510458404)) (node (lf 1482925) (lf 3195163) (lf 972870988067061782) (lf 1482925)))) (node (node (node (lf 1335443) (lf 13624713411) (lf 3342663) (lf 972891879056736282)) (node (lf 10134659219) (lf 1080987069898670284) (lf 102266796335162) (lf 10134659219)) (node (lf 1318945) (lf 123710025195735) (lf 139650057699454) (lf 1318945)) (node (lf 16040468655) (lf 16174940336) (lf 1080987070501748826) (lf 16040468655))) (node (node (lf 1630343) (lf 127008023109831) (lf 3342687) (lf 972888581327110182)) (node (lf 1252017190627065862) (lf 14698569875) (lf 963882479772155980) (lf 1252017190627065862)) (node (lf 12013887651) (lf 123709958062288) (lf 1491124) (lf 12013887651)) (node (lf 1080961229026295952) (lf 1007723) (lf 972874285662470152) (lf 1080961229026295952))) (node (node (lf 774704907479523466) (lf 8634058124478226456714) (lf 3506557) (lf 1071978771601277022)) (node (lf 88520954912905) (lf 135804653068439) (lf 1144042957541720170) (lf 88520954912905)) (node (lf 792726454291169416) (lf 1108016365720846502) (lf 1144030865665278036) (lf 792726454291169416)) (node (lf 1107989974220161190) (lf 3227913) (lf 972859992816402452) (lf 1107989974220161190))) (node (node (lf 5435957261) (lf 14027448523) (lf 1144000076588236828) (lf 5435957261)) (node (lf 15944730714125) (lf 12765696389844703002698) (lf 1144034162321113178) (lf 15944730714125)) (node (lf 11879686315) (lf 140203907735759) (lf 15033876576) (lf 11879686315)) (node (lf 4228341807) (lf 3211553) (lf 8191210135125922136086) (lf 4228341807)))) (node (node (node (lf 872488965) (lf 14161600707) (lf 3391829) (lf 7453250305681208459296)) (node (lf 10403111059) (lf 1728595) (lf 123157517262944) (lf 10403111059)) (node (lf 123705863905425) (lf 140202833862863) (lf 1966248) (lf 123705863905425)) (node (lf 12819226791) (lf 2023603) (lf 15436873824) (lf 12819226791))) (node (node (lf 92368641532038) (lf 581701) (lf 3514795) (lf 999917875941326890)) (node (lf 100615582834835) (lf 118761551708308) (lf 1008922874092453972) (lf 100615582834835)) (node (lf 99517145063587) (lf 15772475619) (lf 1008908583192756282) (lf 99517145063587)) (node (lf 12148170899) (lf 2089087) (lf 972859992279531532) (lf 12148170899))) (node (node (lf 1187979) (lf 1495239061920104460) (lf 3408255) (lf 1187979)) (node (lf 972865490711134356) (lf 9076770979996205891734) (lf 102266662223930) (lf 972865490711134356)) (node (lf 90067113590792198824411146) (lf 61030076604459) (lf 15033860192) (lf 90067113590792198824411146)) (node (lf 9076653868811560468630) (lf 3244303) (lf 972881983049285652) (lf 9076653868811560468630))) (node (node (lf 9731940489) (lf 13893198023) (lf 1008900883859898412) (lf 9731940489)) (node (lf 1279038238836817932) (lf 122060489179290) (lf 100067639001116) (lf 1279038238836817932)) (node (lf 11879686285) (lf 131407411994799) (lf 17047142526) (lf 11879686285)) (node (lf 140200551833775) (lf 3260711) (lf 6493974574551758274586) (lf 140200551833775)))) (node (node (node (lf 4630814725) (lf 5704884293) (lf 3359063) (lf 972881983854592032)) (node (lf 46731190509573) (lf 14430150867) (lf 139650191679614) (lf 46731190509573)) (node (lf 2885984291) (lf 1144037465621479630) (lf 1053941280394788908) (lf 2885984291)) (node (lf 1369121227842879504) (lf 135255098540210) (lf 1966310) (lf 1369121227842879504))) (node (node (lf 352267) (lf 58829979639883) (lf 3449251) (lf 7305793463174249873470)) (node (lf 963870386017198214) (lf 1540282755446358086) (lf 1053962168901124186) (lf 963870386017198214)) (node (lf 127004935774371) (lf 131407143526599) (lf 1008918478797406284) (lf 127004935774371)) (node (lf 6863008549520194945170) (lf 140203773386943) (lf 972865489837752332) (lf 6863008549520194945170))) (node (node (lf 1433739) (lf 114912724033677) (lf 774704907143184412) (lf 1433739)) (node (lf 1269787) (lf 119311441764505) (lf 128654941290602) (lf 1269787)) (node (lf 6862972516324592599178) (lf 129207784521898) (lf 1966260) (lf 6862972516324592599178)) (node (lf 11585104751532957843482) (lf 3227927) (lf 972862191973908502) (lf 11585104751532957843482))) (node (node (lf 10805715081) (lf 16040845519) (lf 12215287943) (lf 10805715081)) (node (lf 2214846491) (lf 69825498701915) (lf 1053941279321047068) (lf 2214846491)) (node (lf 3288719403) (lf 8855513644349823500462) (lf 16107798604) (lf 3288719403)) (node (lf 516145) (lf 3178801) (lf 8191075029336124031002) (lf 516145))))) (node (node (node (node (lf 1597575) (lf 5033730115) (lf 3408193) (lf 972881983451938842)) (node (lf 1204243) (lf 132506252353741) (lf 1474695) (lf 1204243)) (node (lf 4228112407) (lf 69825364451407) (lf 1474728) (lf 4228112407)) (node (lf 11879702699) (lf 16175186096) (lf 1080987070233313366) (lf 11879702699))) (node (node (lf 1122439) (lf 12027664488512300269574) (lf 3211615) (lf 7231979450987862016036)) (node (lf 954848893111279762) (lf 14430134467) (lf 1053944576715079738) (lf 954848893111279762)) (node (lf 11476983971) (lf 193520556703776) (lf 116560447832148) (lf 11476983971)) (node (lf 132503030800529) (lf 16577781943) (lf 5903651732698609958920) (lf 132503030800529))) (node (node (lf 1663115) (lf 129207314784459) (lf 3416479) (lf 999917877283504190)) (node (lf 88520954929289) (lf 119311441649815) (lf 1966219) (lf 88520954929289)) (node (lf 127005875364007) (lf 131407143297191) (lf 14228553812) (lf 127005875364007)) (node (lf 105015642841239) (lf 3260675) (lf 7231979437793722482700) (lf 105015642841239))) (node (node (lf 1140957193) (lf 5302214727) (lf 981870490002604060) (lf 1140957193)) (node (lf 837755303000948874) (lf 123159866687640) (lf 1008923974476496982) (lf 837755303000948874)) (node (lf 1351106279510458380) (lf 140203907735783) (lf 13691699276) (lf 1351106279510458380)) (node (lf 1482909) (lf 3391773) (lf 972874286601994262) (lf 1482909)))) (node (node (node (lf 1597587) (lf 14161584323) (lf 3195211) (lf 999917874867585050)) (node (lf 10403094675) (lf 1080978823360118928) (lf 112162400985164) (lf 10403094675)) (node (lf 6509830173) (lf 140202833862875) (lf 1491112) (lf 6509830173)) (node (lf 11745452199) (lf 679987) (lf 15436824666) (lf 11745452199))) (node (node (lf 1188959098322862084) (lf 963883583311200390) (lf 3375457) (lf 972881984525680682)) (node (lf 10256777031044682629126) (lf 186922681647172) (lf 981896878281670732) (lf 10256777031044682629126)) (node (lf 15235113123) (lf 123709958062240) (lf 15436529844) (lf 15235113123)) (node (lf 12282405043) (lf 1007707) (lf 7231979435594699227144) (lf 12282405043))) (node (node (lf 918820095555379338) (lf 8634058124478159274122) (lf 3539325) (lf 918820095555379338)) (node (lf 119307817394325) (lf 9076798002144061571270) (lf 12080971928) (lf 119307817394325)) (node (lf 96768366002312) (lf 1071983720075411622) (lf 14362771542) (lf 96768366002312)) (node (lf 1107989974220161174) (lf 3195149) (lf 5903651739295679725588) (lf 1107989974220161174))) (node (node (lf 2214731785) (lf 14027448519) (lf 1376395) (lf 2214731785)) (node (lf 18143888187405) (lf 12765696389844703002650) (lf 1144037460855996512) (lf 18143888187405)) (node (lf 11611234469) (lf 140203907735727) (lf 1884342) (lf 11611234469)) (node (lf 4228341791) (lf 3244321) (lf 972888580253368342) (lf 4228341791)))) (node (node (node (lf 1409392645) (lf 15235342531) (lf 3424597) (lf 972870988738150432)) (node (lf 14161207443) (lf 5839167571) (lf 1491079) (lf 14161207443)) (node (lf 88521156264080) (lf 140202699612375) (lf 17047027838) (lf 88521156264080)) (node (lf 16040452263) (lf 1859795) (lf 128657893703776) (lf 16040452263))) (node (node (lf 1138699) (lf 663623) (lf 3285391) (lf 972881984928333872)) (node (lf 118207768879251) (lf 117112082825364) (lf 126458065412180) (lf 118207768879251)) (node (lf 94569275629730) (lf 15504007363) (lf 12483723322) (lf 94569275629730)) (node (lf 12550856883) (lf 1720444884832075870) (lf 5903651734897633214476) (lf 12550856883))) (node (node (lf 1187975) (lf 1495237412451287052) (lf 3506559) (lf 1187975)) (node (lf 972861642219094152) (lf 9076798002144061472918) (lf 119858848268378) (lf 972861642219094152)) (node (lf 90068884532267570048622602) (lf 130857656139978) (lf 1144037462735044704) (lf 90068884532267570048622602)) (node (lf 34638576050203) (lf 3260687) (lf 999917874464931860) (lf 34638576050203))) (node (node (lf 10805715085) (lf 16040714443) (lf 11543863340) (lf 10805715085)) (node (lf 1279039888305586188) (lf 120410617757850) (lf 837768497206870044) (lf 1279039888305586188)) (node (lf 11611185293) (lf 140203773452495) (lf 9371927876426256826426) (lf 11611185293)) (node (lf 105015844192430) (lf 3309863) (lf 7010483408616565243930) (lf 105015844192430)))) (node (node (node (lf 73735) (lf 13691822274) (lf 3490135) (lf 972885282389524512)) (node (lf 99516071190675) (lf 14698586323) (lf 918836587893719098) (lf 99516071190675)) (node (lf 2886000675) (lf 1144037465621446862) (lf 12215222316) (lf 2886000675)) (node (lf 97318524526761) (lf 17114783975) (lf 17047535742) (lf 97318524526761))) (node (node (lf 614411) (lf 99739700883462732043010058) (lf 3187075) (lf 7674728344649111994430)) (node (lf 963870385950048390) (lf 1540282755446358038) (lf 15033524320) (lf 963870385950048390)) (node (lf 100617059377319) (lf 131407143526567) (lf 13691682892) (lf 100617059377319)) (node (lf 12148170917) (lf 140204243271902) (lf 972868788372684812) (lf 12148170917))) (node (node (lf 1695883) (lf 114362968260748) (lf 100066028249116) (lf 1695883)) (node (lf 50031738724379) (lf 123709622509721) (lf 102266796441658) (lf 50031738724379)) (node (lf 8633913991695816810634) (lf 1071985919098699946) (lf 17047126142) (lf 8633913991695816810634)) (node (lf 1532085) (lf 3277079) (lf 8191048005539336503318) (lf 1532085))) (node (node (lf 14026940553) (lf 1712209) (lf 12215287947) (lf 14026940553)) (node (lf 2214846487) (lf 53332690034719) (lf 1144013271868620828) (lf 2214846487)) (node (lf 7449485359) (lf 9372026984762097385646) (lf 15436775508) (lf 7449485359)) (node (lf 516129) (lf 3359035) (lf 972867689800564762) (lf 516129))))) (node (node (node (node (lf 1204363) (lf 5033746499) (lf 3522881) (lf 8191210137324945391642)) (node (lf 1812111379) (lf 123709085556881) (lf 1474699) (lf 1812111379)) (node (lf 6375596055) (lf 105784551419033653416149022) (lf 15436513448) (lf 6375596055)) (node (lf 11879702695) (lf 132507124760752) (lf 15436791894) (lf 11879702695))) (node (node (lf 1237127) (lf 118211393151171) (lf 3244383) (lf 972888581192892452)) (node (lf 954862087519248530) (lf 14430134419) (lf 1144016569262653498) (lf 954862087519248530)) (node (lf 12013854883) (lf 123710025179345) (lf 119858982715482) (lf 12013854883)) (node (lf 797232803100295312) (lf 16577650871) (lf 972862191034384392) (lf 797232803100295312))) (node (node (lf 42334217805837) (lf 8043708269824413548682) (lf 3441021) (lf 999917877686157380)) (node (lf 119307817394327) (lf 135804653068487) (lf 17046790270) (lf 119307817394327)) (node (lf 8486322024707295297670) (lf 135805189808295) (lf 126458065748052) (lf 8486322024707295297670)) (node (lf 135801968320663) (lf 3318163) (lf 972881982512414732) (lf 135801968320663))) (node (node (lf 2214731789) (lf 6375989323) (lf 10470121500) (lf 2214731789)) (node (lf 981886983818403978) (lf 123159866671256) (lf 1144031963297857622) (lf 981886983818403978)) (node (lf 1351104630041640972) (lf 132507192058063) (lf 14228570196) (lf 1351104630041640972)) (node (lf 1417373) (lf 3490077) (lf 7231979443291280621590) (lf 1417373)))) (node (node (node (lf 1597603) (lf 15235326147) (lf 3457357) (lf 972867690203217952)) (node (lf 12013707411) (lf 1080987069898670224) (lf 116560447496276) (lf 12013707411)) (node (lf 10625756950164884652048) (lf 123710025162959) (lf 15033761888) (lf 10625756950164884652048)) (node (lf 12819226795) (lf 2023651) (lf 16107913306) (lf 12819226795))) (node (node (lf 92919001391241) (lf 1035941177349128326) (lf 3408225) (lf 7674737340853250474026)) (node (lf 1252047977422446598) (lf 186922681647124) (lf 1053954472319729740) (lf 1252047977422446598)) (node (lf 1351717) (lf 123709957996704) (lf 16107618484) (lf 1351717)) (node (lf 12550840499) (lf 1007675) (lf 972881982243979272) (lf 12550840499))) (node (node (lf 918828892453707914) (lf 1679437) (lf 3359103) (lf 918828892453707914)) (node (lf 119307280490633) (lf 8191327264458147414166) (lf 1376408) (lf 119307280490633)) (node (lf 96768365985928) (lf 1108012517094375590) (lf 14631207002) (lf 96768365985928)) (node (lf 1107986125593821334) (lf 3244301) (lf 972862191839690772) (lf 1107986125593821334))) (node (node (lf 3288473609) (lf 14966989007) (lf 837764098019508268) (lf 3288473609)) (node (lf 1279039888305635348) (lf 122060489244874) (lf 1884312) (lf 1279039888305635348)) (node (lf 11611234445) (lf 140203773485287) (lf 15704965226) (lf 11611234445)) (node (lf 8523341883) (lf 3178789) (lf 999917874599149590) (lf 8523341883)))) (node (node (node (lf 2483134469) (lf 14161633475) (lf 3490133) (lf 972874287273082912)) (node (lf 12013756563) (lf 6107603027) (lf 1491083) (lf 12013756563)) (node (lf 123156108116120) (lf 140202699579599) (lf 1008905284121002028) (lf 123156108116120)) (node (lf 16040583343) (lf 1859763) (lf 1144046261780856928) (lf 16040583343))) (node (node (lf 106507) (lf 663621) (lf 3482023) (lf 972888581998198832)) (node (lf 118209782161559) (lf 118761551593620) (lf 14362435670) (lf 118209782161559)) (node (lf 1324083581831888902) (lf 15504007331) (lf 1144016572014116922) (lf 1324083581831888902)) (node (lf 12282388643) (lf 1720444884832075838) (lf 972862191302819852) (lf 12282388643))) (node (node (lf 1433745) (lf 114912724082885) (lf 12214951943) (lf 1433745)) (node (lf 972865490711134344) (lf 9076798001593970114710) (lf 123157383151712) (lf 972865490711134344)) (node (lf 129204361732267) (lf 130857656139946) (lf 1884340) (lf 129204361732267)) (node (lf 11585104751532957909034) (lf 3162391) (lf 5903651740395191353366) (lf 11585104751532957909034))) (node (node (lf 11879456909) (lf 14966972615) (lf 1144008872681259052) (lf 11879456909)) (node (lf 88521223397525) (lf 1826911) (lf 1008905283047260188) (lf 88521223397525)) (node (lf 792728653582860428) (lf 9372026984762366017742) (lf 15436562490) (lf 792728653582860428)) (node (lf 139650796044470) (lf 3195179) (lf 7453205266386399789082) (lf 139650796044470)))) (node (node (node (lf 188423) (lf 14228693186) (lf 3359067) (lf 972886381901168672)) (node (lf 117108257235091) (lf 14295916739) (lf 981886982677020730) (lf 117108257235091)) (node (lf 11476967587) (lf 1843297) (lf 112161729380396) (lf 11476967587)) (node (lf 132503030849709) (lf 17114783959) (lf 139653681234026) (lf 132503030849709))) (node (node (lf 1155211) (lf 120410416455883) (lf 3219847) (lf 972885284402790462)) (node (lf 88520954929301) (lf 122610110881991) (lf 126458870718560) (lf 88520954929301)) (node (lf 127005338443943) (lf 127008828350631) (lf 1053954475071193164) (lf 127005338443943)) (node (lf 12148170901) (lf 140204243271870) (lf 6494019602851450667020) (lf 12148170901))) (node (node (lf 1433735) (lf 112713499443340) (lf 837755301926486044) (lf 1433735)) (node (lf 85232590831888008332066826) (lf 123709622493337) (lf 1491096) (lf 85232590831888008332066826)) (node (lf 8633913990596238000266) (lf 1957999) (lf 1144042960293183594) (lf 8633913990596238000266)) (node (lf 1532077) (lf 3293463) (lf 972865490508840982) (lf 1532077))) (node (node (lf 11879587985) (lf 6510223437) (lf 102266662117434) (lf 11879587985)) (node (lf 2080595991) (lf 69825498701911) (lf 12215091228) (lf 2080595991)) (node (lf 3154468903) (lf 9372022478413690945710) (lf 16107864148) (lf 3154468903)) (node (lf 4228259873) (lf 3391803) (lf 972868789312208922) (lf 4228259873))))))
set_option maxRecDepth 524288 in
private def p11617 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb060228041061a0bca0fac297055d07b60228041053a0bd20f5c29b05b60aca0ebc2f7078103b622783b681930b7435740b9808a010c226409b875e075a01ac6b30916001c05c80bd00b603b416e80c7093607d401a804108ba124c06e810d0be900d624d8007017203b406380c9018602f416d82dd05821acc2458045007e00d4020849308ba115c24780dd021a07ac0f685cd0b6a17dc2fd85a50136099c1e4449b800e02f435a849081db001c05e86b501da124223ec5d301d6171a076c007017a11f4359848b00b601040fa845d01ba03b4332849b03de1812076c0530232117406e803f0082173c2fc80ed0b6d11f6003847d01711ade147825c88fb1adc050847c8d6f001c05e86b509220fcc04c86b309160ebc22e848f01ba0a5c22483e7084603bc176810d05ee0cb424946b5808a010433f46b383ca11f2358c69305591abe188832c83af05440eb412b825604b41cd4207884210bc1914139840e04e2301c61901d2180a356c07f00c51aae13c8230823f047c0ad4345804e0d1233ac67505d90d1601582ce857f0afc10a83bd067608ba0a3c345028d10ae2158448831f010c0c780628d530c440fb46a584e61a921dcc2ff07721a9e191842b08a9100615182f0811b023407243e587ca10ba0edc3b10802076a352c211045d1a8e1d484088d430e9c16b469f874e073234ec29b05651a6e0d681c28d330a141984697874e02dc0e64695855e1a4e20b84488d230f9c2244607874e02dc16d82d0833f067c0d145eb85120cba1b6c36d00c5042e085832e8bbb00e401b85d9821a03c2137c26f0512018a1e6c03f00ea018a126c24b049a082c1304101820203fc1e641018202176408386068203041408081090bb911160408444879b040c08085ea86f70ccc1aa427183160e04138837a8127024c072404980920f34087468f812e06bc072468d85460c2c17740f7811a03dc072434186760d041cd468b86220caa109c21504260e6a344c26d045d1a1e14d82b08d0b0dac1de467b84f208ba332c39f06220f02329c1e7034d11361b183588897009c031444586520462221c18902fd10fe199835a8117022c05e43eb804e1a0a1e6c3cd07d50fee106821e83af0fec0eb443d832e1992055c0ab086f0f7401043d187a2043a21ac27704590006091800087f70fec2204135801e0872090c121026910c621881f4886707dc0fa839f0863065c1de4407832e018a1e7c39f07790f2e20383b0841f01241e583ce841b083c106839a87970f2c01641d1873e0c441de41c983920e4c0e841538076054a175c3a90ca508f6015867a805b00740164225875a0baa06fc03901bd012601b80488273008c1124021804204e2056c01f015902be00f80ae807b00f411e43b587520ed20ebc3af03ad0bb61d682ec83b70ebc0ed41d9875e07621dbc3a9076d055601d81548813111422143e5888a0f921e1c43d0785101e20484068803102420043e988120fa2215c4330861108e2198422882f10cc20b4411886610421f3c43307cd103e21b840e8807100c2154429886a10a21f8c43f07e10ec622683b08893112c1d8444388860ec2220c4410761111e22483b0878b111c1d84001878a00021e1c3c300010476010811c8157022400f80aa87730ea41dc416d808605b232bc02b0cad091e0228246809f00fc0274249808a09220a3c029028d056e021815a82bb010c0ae4125808604920afc04302bd08be015822e8173009c05c40bb804e02ea05ec0270179013601f804c81cb01040724231805608c2116c02b0459199e108866681f303e40254683832e10e21f9c027017e0fca1fcc43707f11a0618d831d0cff0a8c17a467d81020a32019c02500650f56046801080a30f54028467b810609b4031417f810609bc031411d82fe0472206c43f0819092e022824a8347068c031424d808a0932058c0890161102e201840a8cf3062c1c1415383aa054a33bc18903f1061e0c381a687ff11141ff467588a610862228420883b1074219845488a305040e543b985fe0ee221cc27100c50ff6039804a87a30fb41e5c439079502c600f805107a202c21fdc45107f90f3621f83cc83370fec0cd4653883e113e1d88653089d0fde21f83f6809700fc025467380260f2603283c887eb01141edc26b00c50f4e21c83da87a30f6c21c83d2879300b402883d1079102ae07f80aa8063009401843e3887e0f8a073c04101cd0fce04580b887bb0f7421a83f287af0f5c21e83c8826f010c09b41318236006600c8130878f0f1c1fa46718326073a09bc18f02b9047608e813687f701441fd83d1887a0f42094c365077d049e0938129073519be05b81ce8cdb0374077443b82420042209c32108261114217441f87520ee220ac43b0829106e228841e8523114420d428b85160164148416d823e05b40ad42d584220b52335c04504e6084412646698116028a091c43507b9048609081230735199e0158273045901ee03d80c50229199613d80628cc70e3c1ca82d080ab015408c42d5808a09cc12342cf85aa0e44167466185a20b3c1d1865e84af011410582568cbf09b40158209045d1976012807d0065196e012826d045d1966012807d0061095e12b826b048d195e136822c8cab0ec420f865388a21102092c12502b519461cc83910282073a327c451089d193614f82a10021) (ReplayFast.packedGroup 6 0xdea010c1830041091e17882468cc30cac040832c82b30dcc0ac83568c9f04ac0ad4095812a02f2324c00d0439185e007800d037608322ecc083029200ca1a4c365069117361cc839305a10f6e199834a851f0984147824104bd0576020808107b504b60ae815b025a0d5212cc07904b20132244c36307090eee1dd848883af07a40eb45a5814e03522cac05f0052009c0d681dd0392073c1d081f8877700ac01480270775146e1d4851a816300e40584583869a0d2c19a822c8b0305f4094436d85be0aca1b5c36b06d915d60c586ac8abf00fc022825e8ab3010402282f48aa3010402286810b4914fe32382330c9114ee05981ce82230e940a0811089b7136c31a82010c350e3e1cb838f03990d0e1a1839a89bb07bc26e452d874a0d3a0b1c15102c5100618584008a370eb41d785748a330d841ab405980b20e1a216c3a30859145e092851689ef011427b424b8722092a28bc34d08ae199a27dc2a30d3901660308058830b06140c5835680b301640d344f784160042275c06102b513a61d281b70735139e02b81f889cb06c40d98010836f06dc0dc8010854f0e9c15381b90735138e05b81c889b707ec0fe861684ab0954274830309c9121627582f909cd024604780910735094e14b825288af0e8c1a540318062053210bc453042d115618886b284a7094c2204281850e0a04031442387460e6c20dc3350d710af620e82bc88230e3417643d5826600420cdc3a70cdd05f61b286b3070a110c1c1407180e205f40cd43b180a210a4183437f85320c0c33a841e86471a9c20f432185f60bfc2c1425585f60bfc271425388360bb2126c21b0d61092e15181108493110432783b483e30a5c17641d3816e074a0f0c3f30cc106d601f804500a6017435b4111869e0d2c13c822c82170eb41d840f9821a0c8a002c0050ab103c617d858081c701dc025400584a60784078800501c60eac2a7855d09f2154c17d80f3821a126a071c1e103be092c19781f101f1028e14e80a281c30e8c1cd40a38562082c10e400581e2038427c81df01e2038414e82f101c600140518553050a0cac16f84d881470eac22483e7053a0bc406d80e3008a03bc04c82b5090a14ac0da810b0aad001606d83ab0472001422483e7082203cc08885d8800b07c4124800f000a028c16f83d483e30164135832f0d6a0caa079c5170a76011c12a80f30432026415a41118a7a011c28c410b874a1aea078c54504a607c4085824d01e2092c27d832f0222136a126c10b01e208e42cf85510b2a157c17d84230842115421783b508ae0c82085c0f106fe092c0ef810a849709ac125410b865e042c07cc0f904990ec614b86b086ff07c4078823906fe153c1d585cd03c213da1bfc1e109f9092e142824a83e307c42ac42258a360dfa0f8c3ab01e208e40f884410836153c2ae82970abe08942a98303050a153419582dd09b107c61d5823903be0ec2078c0f10d6607c4296451b8cf20e2a0c0c1b5074a073a078c51b030203c215fc3a7016e0b420c0c1810a5508fe142832a834306940d0806283030afc0da823f0301114614283828303155c1d28485008a14fc142832f071614140c084508a7f15742a9810d09360bfc26c85050a9a155c05b8141074e073a28dc1e109f103c612980f088af09f41af838284a707c429540f18a8a078427c81df01e208e415f853f04a6146a1d8c53d0a32094e02384490822086c12a421788ae0e0a078c1df075608e429e8519008e0ec422483e90822094c13e80f101b60bc410b8249021709d41c140f18bb203c408585528d8b0664361c27d07151b0602384490822095235ec27d04a5038e15580e305e107c60f883a10781195617f849a86ff09d41bf45cf873e0e6a051c0450022028c35e43d5808a0ac4159820b07a9160617f858081ef03dc19642cd872a0e3c16645cd8caa157a0d5c0830355157e14b85ce885b0a9c1cd43e5883610b2045c08b01ad0f2e1e5820287a3087c1304325821a10aa077c10d01dd0b0e086832507ca03ba15fc3a90756157a036c06d07a1071616182be8093019c024418183121ab20a9c18102a506561cf81c4828f06540a3418d875e1732092c18d02491af610582b481c3038435e40f980ea03e21ddc3a5039e0e5c1a740bb8732073a045c0bb0116036218dc27b07760c6a35fc315080111f623e8604841f0e9c16481ce8027004c10743dd87ba02ba039c07300991af614e82f08d770e6c10686b9866e0042107c065041d194e19c824306a90de603f86530229071e1a68349038e0e8c05e437786ee01841bc42ad852e0ab2215c42b06491ad616f811483a70e9c0e943d187a200b21a8c30708060f821a6c351071e0d32209c39d08251abe0f7841e816303fc05844a5852a0ab2249c02b004e0a6c1694413805600a41b2835087af104c15643bf87ae02ba1a9c04500860d7c1a984a509460cee199835c81bf021c07580de815b0e841df408981fe022405641c58622074433282d907921abc249832b07e6071414d82cd0562197c19d839a8d670d941ce83bc8d3b0e9c1cd45fb816e0e9c2e9c2a305de1a9416b45cf85f6089221fc045008610fa2e6c3a90756129c05c84a482530e7409445a5808a0104179449b88560c8a249c29b06220e7c168448f85ee0baa22bc35f076d0f2616c869c861b011401f828504b9)) (q (ReplayFast.packedGroup 6 0xa6c18f82b901ee0b1c32f8127004204540e4820700b607e2010c08907be0f4c1e383ed00ce184401080ab0c3604e60bc81f8824f049c0cc8141037503de16e868703c20ca40ca829b063e0ae416c82630726045404483e107a6102c1f680670c42187c07b8138822b07dc2f481fd0bbd03de13282690c3e188c1a0865e81e707ec30040e583c61362038c3ad0d25015e33081150659011e0f381df00e21004049830b0546078c02b82dd09a20e9c023405783be01c40f3840101260c2c34682a305a203dc195832d068a0b3c1d1815d0422015c32d80d480e303cc1d383a303be079c0e281e302c214c41d4819f08121124202845307ce039417583b7060209cc08685dd064a080c23c807084e7078c0f384f881cb078c0ef80e50a61067e0f180f3074e14a2079c1df03ce0a8c0f1819f05e20bdc07981c50aaa13f429b810d075e126a079c3a90546067c17882f703be079c0e281e301e6113c18640f38546067c17882f703be079c0f18679075203cc27a419f83be079c0e281e3033e0bdc13983a9081210bc2298679061a03e427a427383ce077c0e281e30a6e077c0f381c5075e1024217819f05ee078c2aa80f909f9067e151819f03ce077c04980478ba60b5c0238316833f0a8c17781e703be024c16b8273005615640f180470ba60d040cf852e82d304140b441c5862a0e7c0e282b2833f067c1c2425b850a0e2a0e2c2a3062a096c35f8313066e0bbc13a8093038a1a8219bc2a3062a1afc1cf809305a10c5e0cc81ce86270a8c35f80470b9d0c3629986af0aa903d607a857281ef100418580f68613027c008406781f6019a028c0810d0500ee01d805082fb0e540be410f821e04a2060c0c10cd1056619b815884c70b6c33a424b873e0c5a026c079009901c6131807082fb0aa4125410f882605f2033c067021d02ee1c880ba85f308cc15d41e185be078217ac665080e07420f0c60707920a6c0f082b082430a740904037806e007433942ab848a09ec15580a485e70d6c1aa819106f901be037838a83c30cac0f0832c83b3107c22983ff084210440ec422d842608b2005c00b0149015e02b811480db03f403642b388620f0214fc0a105660e6414f82a107aa070a176c1b705b619d414d819903350b06348866c840f0e8c0a0866f016e0e641cb82d3045213a20afc2fb040e0bb2007c00f02b6057c0c88652855f09440a28293835a1a5c129c1dd03f109460d6819a84170be42c441ff8b160c842c841ed87220e640e641db875a094a0eac37706fa09d41ad41a78012018a0c5c0830315066619f83470735063619e83428317062c21c416987ba00820b3c437015d0596106801082c70ecc184412f80fa053a07ac1ef0ac103960f7856281c3137427040b9836e1a7a04bc3130d0901761ec83f702a5014e1b083da808f025c0724043843e082c12e404185360382004c48708da131422c80090086125c0ee84a103c611d41d681ad03ca119c06e804101720e8426181cb02a207a40ed404382d2125a020c4a100b607e4263869703de0dfc25b4009801207b425c4009890e078c24381dd098a0634004805303ca010c0cc80410a3e11bc22d81ff081204642398405021a0c9410184cb04a20752020c05300b6121c00484c503ca010c0d3819902ce07740c68409088e114c1fc844d02ca010402380f480830774022804108c2117c234816308ba04bc34d80990cfe0174231416583ba011402084a9095e12740b1812f091a1a6c04c867f00ba12aa07ac1dd031a1024229844d088e0fe402d80450082059407a82c103f20bd41c8839905e6072c0b4c141098103d622383f902d204bc0b2844907ce0f1420a81dd008a0104179869b01320bd407a8293021a0abc25942f3893205442454167890e00240ee84c5031a07940218199095a11940238409088e114c1fc844d09760592021c48703ba0114020830d03fe010c232845f0582059c23541ff808a0104238846f058211dc0b3c2f303de123a021c4c5061a002424381dd031a016c02280410812111c229840f089a059c16081f905e60bdc1eb80470086129c17583b503de0d7c1a986bd070d010e01f80430b8216fc0ff834887af127433c84b0869300fc02185b9088a0e2a0b3c4c5090e07740c6844907ce111c1fc8009095a011c1a480f5013212ec0b38491025e1a6a1a4c48703ba131401f80430aa212ec10085be861b121c26281dd031a12f4233810d0d8610aa02ec2950d29002626284b90082011417982f705ea0a8c14981ed007e0024186805d04ba195c1eb839507220d221ebc4b507ae12fa226c0450086113428c835909920d7c25183b68aa307740c680450086113428c835909920d7c07684a383de128a24fc3ad075e127a02ec05d0aa10f5e022803f04ba157c13e821907ad075602280430082184c0ea85f6899700fc02180410b6a07542dc433b808a010c19d414d82820532253c4a702a2132a25dc49f02a212ea340c04500860d6a16cc29b05b20b4a087c0e9021d0f3e0a0834f072e072a12dc315079d013612d804c8cf307bc17544ed86d6074218bc3170d0901be0378382890b044c198425584aa1214276422b84560b3a2bac33306de0d5a13dc08d05e901be13d857480a30074037817b00a119d614d83a7016e0b4a15ec2bd083d181e14d86068a330ccc28c418386c2) (ReplayFast.packedGroup 6 0x540108118802b077c0f38047003e039c05b809903c6034400a83a70bea138c1e081fb0a1605242f94015803e02dc0ef81e7008e039c2eb82b9002a07e40bc819302ce17c200ac01f016e02640688025074e00541de81f3005e018c1b583750b3500a600e8001008e079c0ef811701ce0b9c2fc402383e20f9407c402183c6000400d801d075e020403a80210a86008c29c804304c1008e13f83248043078c03882ad0432086c130853c802b078c28485810a0d001e2a581ef002a001a00fc1e30a55007604c81e303d6136200dc1e303be14d200cc2fb000d00562a182fb0a81004e1b9837a800f03740ec400183be039416e80010d16001c00980b7074e00a4015805f05a607e41cc81d28027039416e800106560cc4345830f0226001c00c8013016e0e9c06a801b002a0b4c0f681930175005605b8015045200cc09e819d0392065c1c4859a802b02dc00a401b8226069a00cc0b7074e044c16e86870926098c10481a7002b016c0db809e8027077c0f381e3002607e40c9819b0372029a009c0b703ce078c1c782a7014d001e02381e703c6077c29380070a460374279400781ca0b740ef8013008e079c0738605000e05c4079400781ca0b740ef804703ce039c0098605000e16dc0b980f2800f039416e81df0026011c0f380e70c0a17f40f180010c16149c19582f706620ae4035801703b614941e480cb017e169c2ed802d020a0efa000c1df008e079c07280e703c60084000800705ba0064222801508661994302853103de148a00cc2dd019217e433b8066802b02dc22285cd0cc6066c15385d90b49001e00081df008e079c07280e705ba0c7c15c8601000e02dc2ed81fb040218142fc8113088a0d1430682cf0b9a198c083819b002a02bc0c9860907c207e4133840302c5001e07282dd0002077c02381e701ce001c30040138d5210ca003c1fb040218142fc84450865000607282dd008e079c0f180010cc20cb41a280130046199400380b7018a006c00e86390c6a18dc2d5810904b20fd429385310b8605e400c401b81ca0b740008007016e004c02381e3003a006c31c401d81ca0b740008007016e077c01a80b5068a19840c5801d059a007c2258283038e166a00fc1e301ed00760f180f70479001e011801301ca0b7400083450cc20c7c02382b902c20b3c3318015003a05ac0b98171007605e40ce801f0cba001a00fc0370c85001e06d8101007200fc08d801f011217bc2d985a300ca001a00fc3d907c20fdc2018153003e191201dc2dd059e09b41a281a68047004c07282dd00020d14330831f008e0ae40ef803b08660b3c33182bf04da00540c7835b003a19dc0c481d104e20e0432881aa803b18e431b80230bc9004e07282dd00020d141968661063e011c15c81df002600ec1678663003a09b400a85ed031e022431883df078e00f40fc8193023a18aa01ec26d00120bd201dc0b7006a0fac0e881f6803b0d1402382b903c61734167826d031e00e401e85ef02060ba4133801f084a10a41f1803b0b46032c2e5801d01be066c2d98193079900f615c8345059e09b40c7803902f6198c11c835b008e079c0f1816101fe02241ec83e102460fdc1f88403003e00f402480b1007601a42d885c9019605d42ea8131007d0126134823b0c96055402880dd08d100f601e82690c961204028403d81120f64206812301fe05ec058803b00d216c42e48073009a093c3238205007900e631985e30047040c01c401381ca0b74000832d063e0ae40f3801304b205bc0fd8022807f18a42f0803985d2099c1a88088806f18c431385ed0236017404440238c8a190c316810305d2099c183842708520f4c01d80890b5e01ec2f4401381ca0b740008345065a198406d831f008e0ae40b081fb0c8a040c00985e9059e198c044801507c2190c201801f85d2099c18340138b8e02dc1f980c508fa004c2d7401d8bde006e174852680330c1401b401587ea0844335815706ae0dcc344400780720ba413383b1016200742d140018042039416e83110652001c0008015003208042e1401983be19dc055401581ca0b740108329061e0c440f381e303be00fc0b98079002a0094031801b014e034c05b80188037003405a80d3011e027c00cc1f709b5000601c82b903ce078c0b085bb04b205bc0ba804d0c421854307861d0236006c10280150032029c06080850bbe007c0008088803300e406985d10592021c00c861f07de008c1e1401581ae036405a80a6800f0ca418783110042039416e831f03ce078c00a80d301ae009403e80a7000e00340478063013e077c0fb81e30092140a04fc3a70ce202e200ac1e3008e077c28d8161016e07dc01a85250a06149c14b8015013e03ac34a409f804e058400985a900fa018c024c19d09b5005614b80e901f6012400a86948043039416e804703ce078c0ef829b07920784343809f009a008401380b7059600d430b8309087604ac0bb817f01ef0674281402185ba1a1c0f083290792023404f819505360ae406b865d0042176c2fc80fd01ee0b1c32f81270bfe05a4302813902cd03de13181f700cf07f4302402185ba1a1c1e481e1032a0ca406b865d009a027c14d80210b7616cc033826303ee02ae0fe85c680cf0ae4163865f024e16f40b480ab0272171a010c2dd0d0e19741e4802504ae0784194809f032a))) (q (q (ReplayFast.packedGroup 6 0x15a2000c0030ae2007400185710002006403580030ad215cc2b38295000e15ac01681dd01e900b620486b100ca086c2b24001800615c4000801d8012043a000c001003900ae10d857a8047000c286401d803a007e00184de803b000c2b98003003207740fb800301ea15c4001851d0ace15bc2b0801d0ad60b7401882210aca086c31f401d8752000c04d838d005a079408684fe8033000c295400581220292001c00509de001400c801f0012000c011857c800700140018069005616641d580370b0e00641d0809704620a542ab81ad03c607742908577003a0544358821b046608dc2bc82850c5d00de001801900d20e8404b801f0012010c02e82890715000e001800509dd000e0018019003e0014004802380b6155a001c023000a01a400c801f0b0e01bc2be82950b3a0ea42ab81e3000609342bc4023804600140374023800a0064034859d0a0215f41d4855703c6148401185790436042c36080630b19008e01882dd09dd000e12d82850006008c0d2824300960f42011c451050a08940014019800a01bc0028593003200142804019803201a401583a1000a16642ab81dd004615da015c0090055008e08683ab064a1b14011402b86c600aa016c42b046e1ac200cc005003215dc0ee8556803300142ce859309de07bc2ab81e50a02043400c83230772163417b85fb0b0d008e1d7849b03ae0f2a00fc0050a21006e0968358802b0a7413d400787520bfc22084490522105c14a82f90949001600283a500d200240038015006e007c02a80a103c61a6c0ee8121021e006c28a851b00ae0d7c124401f806e001c034802306ca0d9c18e8005000e00dc00a81ad004601a41b28369074a0d9c016805500720634170800903ba007c10682a900ae14fa00fc14300ce07e400f4039835a0e9412981ca806f008c01b8069000a0bdc1af83650a2a0ed43518452806f00540d683a500d2002401b805501420b7c1b682b700620a8409a8048806f0054003803705c6008c034836906ce0d7c00286b30a2a0ea40d683a5001200e40e681e901d900e60638038804700540038069000a006e1d2801b004500de03480090cc200dc1b38369006900de0348007074a008c0a2803680af1454078850e807317ac01a40378012198419582830069008e1a6834b066a008a003c005000e00e400a81ad006e133c34b819b06360cf427d4055800a133a01cc00500d21acc00a803706d20a4c2674037802a001403480370037078c00d4037802a001412884ce802b00142824007800a001c16e84ce800f01a422a8005000e0abc267400780d2001c1b48367000a133400a8069001200e42428034802b017c034400780d2005400383270705001e01b8069002a0014003814505ba078c02a828300b10156004803505120e1c1bc832e800f001c00a4037802a0b7400284cc800f0e941a68007058a073a00ac069001200540388036802b01a422a8015055e079402b401580d20014266801500aa01c60a2834d000e083a02fc36906ce0024330803480ab002401bc0390705005605b8009002a0cac1158145051200d2018c00900a900160348005006e136401b8141035a00c41b286b3041e0d3202ac285047e017c34c4037828202dc0cd84e30302001c1b2836903f100160348079000a1364018c141074a00c2002c06900f201dc002807b05060e0a002c06900f201542ae854d028201cc2a7836906ce01d41d2814100a600240be800500e200da002c2ef000a07e203dc141074a160a03cc141074a0d94359834b069a0cd421a407782820e9403b803109b101de034807500aa07a42ae854d0aa60bfc1754031835a07740e584e70cee00c203ac141074a00240e583cf000e09e41b4803500e30174017814c80ab05041d28071001206b402a407385320e940398303072e0e94296834b04460d7c15d841d076901ce18182990396073c0f480a9057901c60dc853a80df07942ab406b87520eac2cf40698012144c2cd83a50282156c27881ad04a2073c059805580aa14b4109811080cf02cc0084051854a014202dc2df00b50196142821680c708e4346402786e20dcc01a4021804e008202fc02700dd017601381a080b7009c14f4055804e106a028c0270845013601383f48093009c0b24047804e062a021c02709d900fe01384f6807b009c272403b804e0a0201cc02704dd00de013843c806b009c0314011804e0042019c0270c9900b60d6822c805712241c18027074202b422183bc805304640454027892a16541dd847a804b0d541ad81910c9d008e32b83828043193415a401f874a06b40e6401d824a04dc0e5401b87060e140418186802b198c22b4003850a0e2c12e80770005001e1c983970695000e025825c800309cc000804703c600540ef800309a6135426b83af0035000e1398001008e078c0f3801503be000c003849f090611fc240801b821a0b02001c003004a009c02a80d101ae0b6c05340078036007c010804703c6153c00081e304e6011c00a80dd004607d42a18007058609f42a4801d0a8d008e0f1841907d203bc2a940218536098c30382db04ee0ac410482ed045d0056139800103c600540868552803b0d94094824b071207cc0d14015808e078c00d801501ba153a00ac04703c6153c00e81e30a8a00040f1855300520a5c004800103ce008c0af82f705fa) (ReplayFast.packedGroup 5 0x1041468047025d002e0ee81e306660e641c980250016199c1a7400b87260794347840105aa0d3a004c01b03ba0014199843f03c60794005800f043e002404e801102b204ec01e814b07fa00ec130400986660054004813f007a053a004c015008a0022005c1e503ba001400d80f5063e07dc0f182210016013c01585c50c7e189400b80cd0186033c30c85e70b5a01b404686028017006c11081e503ba03d40df81f7001600ac01b801d85c618fa00dc005087e016c27840138666004c08f835a801300f400a814a800b0004002801b0b3606f409981dd03c600dc199801d048a002200dc00103c600141458133038207740fb8021003e00a407a805d0036015c19c8022805300cc15a401f843a192401f8339003d00860de8133038207740fb843f006e0ccc07a80550042192401f835b002605b2002c00103c600e40da80050086070a00ac3fd0cb20982002c59b007207740f181e5000a005400082e101ea0ccc016802907fa00bc147800f043d00a61708029011601fc0a7402d83ee0aac024401583ba07dc0f280a105ca03d40248015048a0002002c1bf0072078c0f2802d00020e8c1fd8333000a00dc0ac813b007a052c1fe802f04c2013412f403d81c606a40418260805b06fc01680008073000401c81c3036606c41cb8393073207740fb81e3004a00f407a804b00ab0b8402c4045830a052a01ec1dd03c600e40e1839707260e6401281b303620a2c0fb803d00ae012c07a805c807b07740f1828b0072070c1cc81b103660e5c1c9802501ea012c11081dd03c60e5c1c98399004a01140fb803d04520102025c03f056900e6000803903ba07dc02582e101ea0162025c1dd03ca0284172805500950176110804080af1a9400d8215044e0bca01cc59b037e02640ee83a3066600b41cd82a30a3600e2020c0570c7608dc320400f801e010200fc2f300c2007a014c2e100510166110802b0c7d00761ad801d06a900e61e284150071002628d84090012114c07a841f0b4100ce1ca86810065015e11a82330c7901560518014808706bc01e800f0085006e117867b0d4a018400d40518a320ccc0c183610a2d012e0fb82e501c2012618c82550c89008e11884eb0045010e1cb80410079009e013834c803f056c00f404184860d6a01cc57f03ea163a015c02b0afd00de21f8031866610b40288010805b0ccc02040238cce1aac1ae401f83aa0d5a00ec19102b5002600485850b2e0c0c0ff40098642082c0ff40018002001e001856c8003000c2b8800103ca0062000c0010032001c00f800900b6008a003c0190012043c00f80030002028403584ff0ad615cc086865503d6)) (q (ReplayFast.packedGroup 2 0x240e08133037a004c018866701ea002c0078241043e01041438027027e00d2005c0f50cce07dc110804104d60a3433e807d0016034406c8093017a0254193800d048d002e11081f700560072004c43f03c600240e1804303ba078c00481c30362006c00281f7044203d40058333087e04941ab8371028e) (q (ReplayFast.packedGroup 1 0x5040294009800600040ee80050b360e741b78333069604942ba40058ada07740f1800500a20002002c59b000200140ee81f703c6079421f83330036) (ReplayFast.packedGroup 0 0x64001850d03c60024003800106c20cec0878005074a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11617 : (runProg 5 (evenMask 217) (s11617,get4 s11617 0) p11617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h60 h64 h66 h79 h94 h96 h100 h114 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u52 (R u36 Z2674 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2680 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2683 36) 52) 60)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u60 (R u52 (R u28 Z3080 28) 52) 60)
  have u44 := (R u60 (R u52 (R u28 Z3091 28) 52) 60)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s11617 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u32 (R u28 Z1623 28) 32),Z3596,(R Z7349 u44 44)⟩,⟨(R u71 Z369 71),Z2058,(R Z4284 u26 26),(R u71 Z369 71)⟩,⟨(R u7 Z719 7),Z2411,(R (R (R Z5042 u50 50) u51 51) u114 114),(R u7 Z719 7)⟩,⟨(R u7 Z1143 7),Z2914,(R (R Z5790 u50 50) u114 114),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1764 u66 66) u100 100) u114 114),Z3735,(R Z7475 u44 44)⟩,⟨Z482,(R u121 Z2119 121),(R (R Z4400 u50 50) u114 114),Z482⟩,⟨(R u65 Z845 65),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z5298 u50 50) u51 51) u114 114),(R u65 Z845 65)⟩,⟨Z1215,(R u121 Z3057 121),(R (R (R Z5861 u50 50) u56 56) u114 114),Z1215⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1900,Z3873,Z7777⟩,⟨Z574,Z2222,(R (R (R Z4676 u50 50) u51 51) u114 114),Z574⟩,⟨Z952,Z2656,(R Z5374 u26 26),Z952⟩,⟨(R u94 Z1331 94),(R (R Z3260 u125 125) u128 128),Z6973,(R u94 Z1331 94)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1976 u110 110) u118 118),Z4084,(R u71 Z332 71)⟩,⟨Z635,(R (R Z2289 u100 100) u124 124),(R (R Z4812 u12 12) u27 27),Z635⟩,⟨Z1076,Z2852,(R (R (R Z5425 u27 27) u50 50) u114 114),Z1076⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3430,(R Z7211 u44 44),(R u126 (R u94 Z1536 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u65 Z1689 65),Z3620,(R Z7384 u44 44)⟩,⟨(R u1 Z398 1),Z2076,(R (R Z4294 u26 26) u51 51),(R u1 Z398 1)⟩,⟨(R u7 Z725 7),Z2426,(R (R (R Z5085 u20 20) u26 26) u56 56),(R u7 Z725 7)⟩,⟨(R u71 Z1163 71),(R (R Z2928 u118 118) u128 128),(R Z5815 u56 56),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1805,Z3754,(R Z7561 u44 44)⟩,⟨Z493,(R u121 Z2126 121),Z4516,Z493⟩,⟨(R u65 Z853 65),Z2489,(R (R Z5320 u26 26) u27 27),(R u65 Z853 65)⟩,⟨(R Z1232 u96 96),(R u62 (R u57 Z3125 57) 62),(R Z6789 u44 44),(R Z1232 u96 96)⟩⟩,⟨⟨Z268,Z1920,Z3877,(R Z7827 u44 44)⟩,⟨Z581,Z2233,(R Z4708 u51 51),Z581⟩,⟨Z1002,(R Z2660 u116 116),(R (R Z5379 u26 26) u56 56),Z1002⟩,⟨(R Z1388 u92 92),Z3351,(R Z7031 u44 44),(R Z1388 u92 92)⟩⟩,⟨⟨(R u7 Z337 7),(R u7 Z1993 7),Z4108,(R u7 Z337 7)⟩,⟨Z654,Z2310,(R Z4876 u12 12),Z654⟩,⟨(R (R Z1102 u30 30) u54 54),Z2858,(R (R (R Z5475 u27 27) u50 50) u114 114),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1553,Z3458,(R Z7261 u44 44),Z1553⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u65 Z1698 65),Z3677,(R Z7419 u44 44)⟩,⟨(R u65 Z422 65),(R Z2082 u100 100),(R Z4340 u27 27),(R u65 Z422 65)⟩,⟨Z797,Z2433,(R (R (R (R Z5178 u20 20) u50 50) u51 51) u114 114),Z797⟩,⟨(R u71 Z1171 71),(R u121 Z2956 121),(R Z5836 u56 56),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R Z1816 u100 100),Z3762,(R Z7674 u44 44)⟩,⟨(R Z519 u27 27),(R (R Z2183 u110 110) u122 122),Z4552,(R Z519 u27 27)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z2506 u110 110) u128 128),(R (R Z5326 u26 26) u27 27),(R (R Z885 u20 20) u26 26)⟩,⟨(R u121 Z1270 121),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z6878 u44 44),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z317 7),Z1928,Z3881,(R u7 Z317 7)⟩,⟨(R Z593 u92 92),Z2238,(R (R (R Z4784 u12 12) u26 26) u27 27),(R Z593 u92 92)⟩,⟨Z1032,(R Z2664 u116 116),(R Z5393 u26 26),Z1032⟩,⟨(R Z1392 u92 92),Z3382,(R Z7078 u44 44),(R Z1392 u92 92)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z2013 71),Z4224,(R u7 Z344 7)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z2344 u110 110) u125 125),(R (R (R (R Z4891 u12 12) u50 50) u56 56) u114 114),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1113 94),Z2863,(R (R (R (R Z5496 u27 27) u50 50) u56 56) u114 114),(R u94 Z1113 94)⟩,⟨Z1592,Z3489,Z7294,Z1592⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1712,Z3715,Z7453⟩,⟨Z440,(R u57 Z2095 57),(R Z4356 u27 27),Z440⟩,⟨(R (R Z808 u79 79) u96 96),(R Z2450 u79 79),(R (R (R Z5202 u26 26) u50 50) u114 114),(R (R Z808 u79 79) u96 96)⟩,⟨Z1182,(R u121 Z2963 121),(R (R (R Z5853 u50 50) u51 51) u114 114),Z1182⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1871,Z3854,(R Z7727 u44 44)⟩,⟨(R Z540 u79 79),Z2189,(R (R Z4628 u50 50) u114 114),(R Z540 u79 79)⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),(R u121 Z2550 121),(R Z5363 u26 26),(R (R (R Z942 u20 20) u27 27) u51 51)⟩,⟨(R u121 Z1277 121),(R (R Z3234 u59 59) u64 64),Z6934,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1954,(R (R (R Z4028 u12 12) u50 50) u114 114),(R u71 Z322 71)⟩,⟨(R Z598 u92 92),Z2269,(R (R (R (R Z4793 u12 12) u26 26) u50 50) u114 114),(R Z598 u92 92)⟩,⟨Z1062,(R (R Z2769 u118 118) u125 125),(R (R (R Z5404 u26 26) u50 50) u114 114),Z1062⟩,⟨(R Z1470 u30 30),Z3424,Z7179,(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z2022 71),(R (R Z4253 u26 26) u27 27),(R u71 Z364 71)⟩,⟨(R u94 Z692 94),Z2402,(R (R (R Z4946 u26 26) u50 50) u114 114),(R u94 Z692 94)⟩,⟨Z1129,Z2873,(R (R (R Z5738 u50 50) u51 51) u114 114),Z1129⟩,⟨(R (R Z1603 u79 79) u96 96),Z3531,(R Z7303 u44 44),(R (R Z1603 u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3613,Z7362⟩,⟨(R u71 Z370 71),Z2064,(R Z4288 u26 26),(R u71 Z370 71)⟩,⟨(R u7 Z720 7),Z2413,(R (R (R Z5073 u20 20) u26 26) u27 27),(R u7 Z720 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5793 u56 56),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1765,Z3739,(R Z7485 u44 44)⟩,⟨(R Z487 u66 66),(R u121 Z2121 121),(R Z4404 u51 51),(R Z487 u66 66)⟩,⟨(R u65 Z847 65),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5313 u26 26) u27 27),(R u65 Z847 65)⟩,⟨Z1224,(R u121 Z3058 121),(R Z6760 u44 44),Z1224⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1903,Z3874,(R Z7783 u44 44)⟩,⟨Z576,Z2223,(R (R Z4680 u50 50) u114 114),Z576⟩,⟨Z958,Z2657,(R Z5375 u26 26),Z958⟩,⟨(R (R Z1338 u92 92) u122 122),Z3317,(R Z6988 u44 44),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R u7 Z1987 7),Z4088,(R (R u71 Z333 71) u79 79)⟩,⟨Z644,(R (R Z2292 u100 100) u124 124),(R Z4868 u12 12),Z644⟩,⟨(R (R Z1098 u30 30) u54 54),Z2853,(R (R Z5426 u27 27) u51 51),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3443,(R Z7234 u44 44),(R u126 (R u94 Z1544 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1692 65),Z3651,(R Z7388 u44 44)⟩,⟨(R u65 Z415 65),(R Z2077 u100 100),(R Z4316 u27 27),(R u65 Z415 65)⟩,⟨Z758,Z2428,(R (R Z5087 u20 20) u26 26),Z758⟩,⟨(R u71 Z1165 71),(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5820 u56 56),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1808,Z3757,(R Z7619 u44 44)⟩,⟨(R (R Z514 u12 12) u27 27),(R u121 Z2128 121),Z4520,(R (R Z514 u12 12) u27 27)⟩,⟨(R u65 Z854 65),(R (R Z2501 u110 110) u128 128),(R (R (R (R Z5321 u26 26) u27 27) u50 50) u114 114),(R u65 Z854 65)⟩,⟨(R Z1233 u96 96),(R u62 (R u57 Z3129 57) 62),(R Z6835 u44 44),(R Z1233 u96 96)⟩⟩,⟨⟨(R Z294 u66 66),Z1921,Z3878,(R Z7850 u44 44)⟩,⟨Z583,Z2234,Z4720,Z583⟩,⟨(R Z1017 u92 92),(R Z2661 u116 116),(R Z5381 u26 26),(R Z1017 u92 92)⟩,⟨(R Z1389 u92 92),Z3353,(R Z7049 u44 44),(R Z1389 u92 92)⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z2007 71),Z4120,(R u7 Z338 7)⟩,⟨Z657,(R Z2316 u46 46),(R Z4882 u12 12),Z657⟩,⟨(R u94 Z1104 94),Z2859,(R (R (R Z5488 u27 27) u50 50) u114 114),(R u94 Z1104 94)⟩,⟨(R u32 Z1555 32),Z3470,Z7262,(R u32 Z1555 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u65 Z1700 65),Z3708,Z7428⟩,⟨(R u65 Z424 65),Z2083,(R Z4344 u27 27),(R u65 Z424 65)⟩,⟨Z802,Z2435,(R (R (R (R Z5180 u20 20) u50 50) u56 56) u114 114),Z802⟩,⟨(R u71 Z1172 71),(R u121 Z2957 121),(R (R (R Z5838 u50 50) u51 51) u114 114),(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u52 (R u36 Z1821 36) 52),Z3763,(R Z7682 u44 44)⟩,⟨Z522,(R (R Z2185 u110 110) u122 122),Z4564,Z522⟩,⟨Z892,(R u121 Z2544 121),(R Z5333 u26 26),Z892⟩,⟨(R u121 Z1271 121),Z3211,(R Z6913 u44 44),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z1948 u46 46) u54 54),Z3882,(R u71 Z318 71)⟩,⟨(R Z595 u92 92),Z2239,(R (R Z4785 u12 12) u26 26),(R Z595 u92 92)⟩,⟨Z1044,Z2735,(R (R (R Z5397 u26 26) u50 50) u114 114),Z1044⟩,⟨Z1393,Z3385,(R Z7141 u44 44),Z1393⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z2016 71),Z4228,(R u71 Z361 71)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z2345 u110 110) u125 125),(R (R Z4937 u26 26) u27 27),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1116 94),Z2864,(R (R (R Z5498 u27 27) u50 50) u114 114),(R u94 Z1116 94)⟩,⟨Z1597,Z3503,Z7296,Z1597⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1723 36),Z3716,(R Z7457 u44 44)⟩,⟨Z458,(R u121 Z2112 121),(R Z4368 u27 27),Z458⟩,⟨(R u1 Z817 1),(R Z2451 u79 79),(R Z5204 u26 26),(R u1 Z817 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5854 u50 50) u51 51) u56 56) u114 114),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1885,Z3861,Z7769⟩,⟨(R Z544 u79 79),(R (R Z2210 u44 44) u59 59),Z4636,(R Z544 u79 79)⟩,⟨Z947,Z2651,(R Z5366 u26 26),Z947⟩,⟨Z1282,Z3257,(R Z6942 u44 44),Z1282⟩⟩,⟨⟨(R u71 Z325 71),Z1963,Z4056,(R u71 Z325 71)⟩,⟨Z599,Z2272,(R (R Z4795 u12 12) u26 26),Z599⟩,⟨Z1070,(R (R Z2770 u118 118) u125 125),(R (R (R (R Z5405 u26 26) u50 50) u56 56) u114 114),Z1070⟩,⟨(R Z1471 u30 30),Z3425,(R Z7184 u44 44),(R Z1471 u30 30)⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z2023 71),(R (R Z4254 u26 26) u27 27),(R u71 Z365 71)⟩,⟨(R u7 Z707 7),Z2404,(R Z4948 u26 26),(R u7 Z707 7)⟩,⟨(R u7 Z1132 7),Z2874,(R (R (R Z5740 u50 50) u56 56) u114 114),(R u7 Z1132 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3545,Z7304,(R u32 (R u28 Z1611 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u1 Z1666 1),Z3615,(R Z7366 u44 44)⟩,⟨Z387,Z2070,(R (R (R Z4290 u26 26) u50 50) u114 114),Z387⟩,⟨(R u7 Z722 7),Z2415,(R (R (R (R Z5082 u20 20) u26 26) u50 50) u114 114),(R u7 Z722 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5799 u56 56),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1791 u51 51),Z3752,Z7531⟩,⟨(R Z488 u66 66),(R u121 Z2123 121),Z4408,(R Z488 u66 66)⟩,⟨(R u65 Z849 65),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5317 u26 26) u27 27),(R u65 Z849 65)⟩,⟨Z1227,(R u121 Z3059 121),Z6764,Z1227⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1905,Z3875,(R Z7791 u44 44)⟩,⟨Z577,Z2224,(R (R (R Z4684 u50 50) u56 56) u114 114),Z577⟩,⟨Z961,Z2658,(R (R (R Z5376 u26 26) u50 50) u114 114),Z961⟩,⟨Z1379,Z3323,Z7001,Z1379⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1990 7),Z4092,(R u7 Z335 7)⟩,⟨(R Z646 u79 79),(R (R Z2293 u100 100) u124 124),(R Z4869 u12 12),(R Z646 u79 79)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2856,(R (R (R Z5458 u27 27) u50 50) u114 114),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3452,(R Z7244 u44 44),(R u126 (R u94 Z1545 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1694 65),Z3663,(R Z7392 u44 44)⟩,⟨(R u65 Z418 65),(R Z2079 u100 100),(R Z4328 u27 27),(R u65 Z418 65)⟩,⟨(R u32 Z774 32),Z2430,(R (R (R (R Z5096 u20 20) u27 27) u50 50) u114 114),(R u32 Z774 32)⟩,⟨(R u71 Z1167 71),(R u57 Z2947 57),(R (R (R Z5823 u50 50) u51 51) u114 114),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z1813 u100 100),Z3758,(R Z7656 u44 44)⟩,⟨(R Z515 u12 12),(R (R (R Z2157 u44 44) u46 46) u58 58),Z4524,(R Z515 u12 12)⟩,⟨(R u65 Z856 65),(R (R Z2503 u110 110) u128 128),(R (R (R Z5322 u26 26) u27 27) u51 51),(R u65 Z856 65)⟩,⟨(R u121 Z1265 121),(R u62 (R u57 Z3130 57) 62),Z6848,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z295 u66 66),Z1923,Z3879,(R Z295 u66 66)⟩,⟨Z585,Z2236,(R (R (R Z4752 u12 12) u20 20) u26 26),Z585⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2662 u116 116),(R (R (R Z5384 u26 26) u50 50) u114 114),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1390 u92 92),Z3373,Z7053,(R Z1390 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2010 71),(R (R (R Z4168 u20 20) u50 50) u114 114),(R u7 Z339 7)⟩,⟨Z663,(R Z2318 u46 46),(R Z4888 u12 12),Z663⟩,⟨(R u94 Z1107 94),Z2860,(R (R (R (R Z5494 u27 27) u50 50) u51 51) u114 114),(R u94 Z1107 94)⟩,⟨(R u32 Z1556 32),Z3471,(R Z7279 u44 44),(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u65 Z1701 65),Z3710,(R Z7430 u44 44)⟩,⟨(R u65 Z428 65),(R u57 Z2086 57),(R (R (R Z4346 u27 27) u50 50) u114 114),(R u65 Z428 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z2439,(R (R (R Z5182 u20 20) u50 50) u114 114),(R (R Z805 u79 79) u96 96)⟩,⟨(R u71 Z1174 71),(R u121 Z2961 121),(R (R Z5839 u50 50) u114 114),(R u71 Z1174 71)⟩⟩,⟨⟨Z194,(R u52 (R u36 Z1824 36) 52),Z3823,(R Z7701 u44 44)⟩,⟨Z523,(R (R Z2187 u110 110) u122 122),(R Z4572 u51 51),Z523⟩,⟨(R (R Z913 u66 66) u114 114),(R u121 Z2547 121),(R (R (R Z5334 u26 26) u50 50) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u121 Z1274 121),(R (R Z3232 u59 59) u64 64),Z6917,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1949 u46 46) u54 54),Z3885,(R u71 Z319 71)⟩,⟨(R Z596 u92 92),Z2240,(R (R Z4791 u12 12) u26 26),(R Z596 u92 92)⟩,⟨Z1047,(R (R Z2766 u118 118) u125 125),(R Z5402 u26 26),Z1047⟩,⟨Z1461,Z3386,(R Z7167 u44 44),Z1461⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z2019 71),(R (R Z4232 u50 50) u114 114),(R u71 Z362 71)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z2346 u110 110) u125 125),(R Z4938 u26 26),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1119 94),Z2868,Z5565,(R u94 Z1119 94)⟩,⟨(R (R Z1600 u79 79) u96 96),Z3505,Z7298,(R (R Z1600 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1761 u66 66) u100 100) u114 114),Z3722,(R Z7464 u44 44)⟩,⟨Z469,(R u121 Z2115 121),Z4380,Z469⟩,⟨(R u1 Z823 1),(R Z2452 u79 79),(R (R (R Z5216 u27 27) u50 50) u114 114),(R u1 Z823 1)⟩,⟨Z1209,(R u121 Z3055 121),(R (R (R Z5856 u50 50) u51 51) u114 114),Z1209⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1893,Z3866,Z7771⟩,⟨(R Z545 u79 79),(R (R Z2212 u44 44) u59 59),(R (R Z4652 u50 50) u114 114),(R Z545 u79 79)⟩,⟨Z948,Z2652,(R (R (R Z5367 u26 26) u50 50) u114 114),Z948⟩,⟨(R u94 Z1319 94),(R (R Z3258 u125 125) u128 128),(R Z6967 u44 44),(R u94 Z1319 94)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z1974 u110 110) u118 118),(R Z4064 u27 27),(R u71 Z326 71)⟩,⟨Z609,Z2275,(R (R Z4799 u12 12) u27 27),Z609⟩,⟨Z1073,(R Z2771 u125 125),(R (R (R Z5407 u26 26) u50 50) u114 114),Z1073⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3427,Z7185,(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z2030,(R (R Z4256 u26 26) u27 27),(R u71 Z367 71)⟩,⟨(R u7 Z710 7),Z2405,(R Z4951 u26 26),(R u7 Z710 7)⟩,⟨(R u7 Z1139 7),Z2876,(R (R (R Z5774 u50 50) u51 51) u114 114),(R u7 Z1139 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3589,(R Z7316 u44 44),(R u32 (R u28 Z1612 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u1 Z1672 1),Z3619,Z7367⟩,⟨(R u1 Z392 1),Z2071,(R (R (R Z4292 u26 26) u50 50) u114 114),(R u1 Z392 1)⟩,⟨(R u7 Z723 7),Z2423,(R (R (R Z5083 u20 20) u26 26) u51 51),(R u7 Z723 7)⟩,⟨(R u71 Z1161 71),(R (R Z2927 u116 116) u118 118),(R (R (R Z5802 u50 50) u51 51) u114 114),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1802,Z3753,(R Z7553 u44 44)⟩,⟨(R Z491 u66 66),(R u121 Z2125 121),Z4420,(R Z491 u66 66)⟩,⟨(R u65 Z851 65),Z2485,(R (R Z5319 u26 26) u27 27),(R u65 Z851 65)⟩,⟨(R Z1229 u96 96),(R u121 Z3060 121),(R Z6775 u44 44),(R Z1229 u96 96)⟩⟩,⟨⟨Z267,Z1919,Z3876,(R Z7812 u44 44)⟩,⟨Z579,Z2232,(R (R Z4692 u50 50) u114 114),Z579⟩,⟨Z969,Z2659,(R (R Z5377 u26 26) u51 51),Z969⟩,⟨Z1387,Z3326,(R Z7005 u44 44),Z1387⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1992 7),(R (R Z4100 u50 50) u114 114),(R u7 Z336 7)⟩,⟨(R Z649 u79 79),(R (R Z2294 u100 100) u124 124),(R Z4875 u12 12),(R Z649 u79 79)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2857,(R (R (R Z5467 u27 27) u50 50) u114 114),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3456,Z7257,(R u126 (R u94 Z1546 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1695 65),Z3675,(R Z7407 u44 44)⟩,⟨(R u65 Z421 65),(R Z2081 u100 100),(R Z4332 u27 27),(R u65 Z421 65)⟩,⟨(R Z780 u12 12),Z2432,(R (R (R Z5172 u20 20) u50 50) u114 114),(R Z780 u12 12)⟩,⟨(R u71 Z1169 71),(R u121 Z2955 121),(R (R (R Z5825 u50 50) u56 56) u114 114),(R u71 Z1169 71)⟩⟩,⟨⟨Z184,(R Z1814 u100 100),Z3759,Z7668⟩,⟨(R (R Z518 u12 12) u27 27),(R (R (R Z2159 u44 44) u46 46) u58 58),Z4540,(R (R Z518 u12 12) u27 27)⟩,⟨Z864,(R (R Z2504 u110 110) u128 128),(R (R (R Z5324 u26 26) u27 27) u56 56),Z864⟩,⟨(R u121 Z1268 121),(R u62 (R u57 Z3131 57) 62),(R Z6852 u44 44),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z298 u66 66),Z1924,Z3880,(R Z298 u66 66)⟩,⟨Z587,Z2237,(R (R (R (R Z4762 u12 12) u20 20) u50 50) u114 114),Z587⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z2663 u116 116),(R (R (R Z5391 u26 26) u50 50) u114 114),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1391 u92 92),Z3375,(R Z7064 u44 44),(R Z1391 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2012 71),Z4200,(R u7 Z340 7)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z2342 u110 110) u125 125),(R (R (R (R Z4889 u12 12) u50 50) u51 51) u114 114),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1110 94),Z2862,(R (R (R Z5495 u27 27) u50 50) u114 114),(R u94 Z1110 94)⟩,⟨(R u32 Z1557 32),Z3488,(R Z7287 u44 44),(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u65 Z1703 65),Z3713,(R Z7440 u44 44)⟩,⟨(R u65 Z430 65),(R u57 Z2089 57),(R (R (R Z4348 u27 27) u50 50) u114 114),(R u65 Z430 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z2444,(R Z5201 u26 26),(R (R Z807 u79 79) u96 96)⟩,⟨(R u71 Z1175 71),(R u121 Z2962 121),(R Z5851 u56 56),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u52 (R u36 Z1830 36) 52),Z3830,(R Z7719 u44 44)⟩,⟨Z529,(R (R Z2188 u110 110) u122 122),(R (R Z4600 u50 50) u114 114),Z529⟩,⟨(R (R Z938 u20 20) u27 27),(R u121 Z2548 121),(R Z5339 u26 26),(R (R Z938 u20 20) u27 27)⟩,⟨(R u121 Z1276 121),(R (R Z3233 u59 59) u64 64),(R Z6928 u44 44),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1951,(R Z3914 u27 27),(R u71 Z321 71)⟩,⟨(R Z597 u92 92),Z2241,(R (R Z4792 u12 12) u26 26),(R Z597 u92 92)⟩,⟨Z1053,(R (R Z2767 u118 118) u125 125),(R (R (R (R Z5403 u26 26) u50 50) u51 51) u114 114),Z1053⟩,⟨(R Z1469 u30 30),Z3422,Z7173,(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2021 71),Z4252,(R u71 Z363 71)⟩,⟨Z679,Z2401,(R Z4945 u26 26),Z679⟩,⟨(R Z1125 u118 118),Z2872,(R (R (R Z5572 u50 50) u51 51) u114 114),(R Z1125 u118 118)⟩,⟨(R (R Z1602 u79 79) u96 96),Z3519,Z7301,(R (R Z1602 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1762 u66 66) u100 100) u114 114),Z3733,(R Z7470 u44 44)⟩,⟨Z470,(R u121 Z2117 121),Z4392,Z470⟩,⟨(R u65 Z843 65),Z2454,(R (R Z5262 u50 50) u114 114),(R u65 Z843 65)⟩,⟨Z1212,(R u121 Z3056 121),(R (R Z5859 u50 50) u114 114),Z1212⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1899,Z3868,(R Z7772 u44 44)⟩,⟨Z573,Z2220,(R Z4656 u51 51),Z573⟩,⟨Z950,Z2655,(R Z5369 u26 26),Z950⟩,⟨(R u94 Z1320 94),(R (R Z3259 u125 125) u128 128),Z6971,(R u94 Z1320 94)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1975 u110 110) u118 118),Z4068,(R u71 Z328 71)⟩,⟨Z621,Z2281,(R (R (R (R Z4807 u12 12) u27 27) u50 50) u114 114),Z621⟩,⟨Z1074,Z2825,(R Z5414 u26 26),Z1074⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3428,(R Z7198 u44 44),(R u126 (R u94 Z1535 94) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R u36 Z2041 36),(R Z4260 u26 26),(R u71 Z368 71)⟩,⟨(R u7 Z716 7),Z2407,(R (R (R Z4960 u27 27) u50 50) u114 114),(R u7 Z716 7)⟩,⟨(R u7 Z1141 7),Z2877,(R (R (R Z5776 u50 50) u56 56) u114 114),(R u7 Z1141 7)⟩,⟨(R u32 Z1614 32),Z3591,(R Z7328 u44 44),(R u32 Z1614 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11617 ok11617)
