import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36769 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963869285364187188) (lf 6272640659568023879692) (lf 155653)) (node (lf 88859811120685952352403462) (lf 7114276904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 7114276922) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056403) (lf 134700241305622) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 117656200593419) (lf 8781623039076013375510) (lf 352267)) (node (lf 11879702699) (lf 8412670155297269645356) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 8265105225299742343240) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 1130496976098770982) (lf 3178761) (lf 3178761))) (node (node (lf 1466515) (lf 7896026204447548293148) (lf 882796791127900198) (lf 1466515)) (node (lf 12953510069) (lf 8486457135990288580660) (lf 12953510069) (lf 12953510069)) (node (lf 14832738461) (lf 1035945568885227606) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 1130522266879852612) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 1035926877187244072) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8486457137089800208438) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 8456634474) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539307) (lf 1071931485487104008) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 1116992772475125814) (lf 8781559983183671934988) (lf 1335431)) (node (lf 58826892337187) (lf 126451354222632) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 7517061178) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 1130511268944838682) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552868493) (lf 1035953267681312868) (lf 1071946878649925664) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 1008900881645305900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 109958679838792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 1103512761730449446) (lf 3227927) (lf 3227927))) (node (node (lf 116560313335940) (lf 864776898818342940) (lf 882802288686039088) (lf 116560313335940)) (node (lf 69823350956087) (lf 8486529193584326639668) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269340830) (lf 1035945569556414550) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 1130525565817438282) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 1116992771199516712) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1008906379203444790) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 1103486371437723656) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 7231889363602151653384) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 1026926277485690944) (lf 6272631657866327261206) (lf 9463472261)) (node (lf 24741897609229) (lf 810742498443296812) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 963875880890449984) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056413) (lf 134703328296992) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 8456585227) (lf 972891874627551264) (lf 1187975)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 1035940071998275660) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 1103486374122078256) (lf 3195173) (lf 3195173))) (node (node (lf 2214780937) (lf 1035913684658733084) (lf 8781650082664010203198) (lf 2214780937)) (node (lf 4362592289) (lf 100061598400566) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095056) (lf 126452293746778) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424597) (lf 7231754255613330292744) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 105561572507688) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 1116992771602710582) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324327) (lf 1130485979237498892) (lf 69826438324327) (lf 69826438324327)) (node (lf 98965106622504) (lf 7453367386077380771848) (lf 98965106622504) (lf 98965106622504)))) (node (node (node (lf 1237127) (lf 963882476215304203) (lf 7674701301061115166742) (lf 1237127)) (node (lf 792728653582860428) (lf 1116987273641410604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 105560633327680) (lf 6107586579) (lf 6107586579)) (node (lf 991297) (lf 1103478676735262756) (lf 991297) (lf 991297))) (node (node (lf 5435957257) (lf 1026906483658653724) (lf 8781532974780047196196) (lf 5435957257)) (node (lf 30239992635415) (lf 864790092018352180) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026697) (lf 9150593983432754987092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440941) (lf 1130511271360757822) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 864791191127326774) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 123153758945376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 7969669054559328321544) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 1117004865827602472) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 109959619084346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1130517865075179532) (lf 974947) (lf 974947)) (node (lf 810742499986800684) (lf 8781623031379431981064) (lf 810742499986800684) (lf 810742499986800684))))) (node (node (node (node (lf 286731) (lf 1035926879402246196) (lf 7453250294686092181516) (lf 286731)) (node (lf 1035927981061849222) (lf 1026943867054456872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 1026943867054456890) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 1130517865746268182) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 7516930059) (lf 6272631660065350516762) (lf 1400971)) (node (lf 11745452199) (lf 8265105209906579554348) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1008916274136957000) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 1103489671985922086) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 819740902544556060) (lf 7969930279830390702118) (lf 14161207443)) (node (lf 12886393012) (lf 8265105214304626065460) (lf 12886393012) (lf 12886393012)) (node (lf 69825498701915) (lf 117656200626262) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 138002265882694) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 98964502642728) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 8412679167994082541622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 1103464381204840456) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 7231862342004387381256) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 116553870163979) (lf 6051225692985136201750) (lf 1597579)) (node (lf 58827831861283) (lf 8456585256) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 8456634426) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 1130522264061280282) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 125352782102539) (lf 972874282441244704) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 1026915280557473836) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1117002667207360584) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 1130507971483648042) (lf 3490073) (lf 3490073))) (node (node (lf 3691241495) (lf 9150503880653881835548) (lf 7969930285327948841008) (lf 3691241495)) (node (lf 96114251527134608856825886) (lf 1035926877858742324) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338137) (lf 117656200757334) (lf 6510338137) (lf 6510338137)) (node (lf 3342663) (lf 1130525566220091472) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919820304) (lf 126450682773544) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 8486529194683838267446) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 134699301781512) (lf 15906676941) (lf 15906676941)) (node (lf 774704900767711243) (lf 7010555456314998652936) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1155205) (lf 105560632983563) (lf 7969732112650693017622) (lf 1155205)) (node (lf 1351104630041640972) (lf 7084369473998944649260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085524113) (lf 105560633196608) (lf 123709085524113) (lf 123709085524113)) (node (lf 137455329968348) (lf 138002265882656) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1433739) (lf 136348770959472) (lf 747687702794911780) (lf 1433739)) (node (lf 1482805) (lf 819754095744565300) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 112158642667596) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 134701986136112) (lf 3260711) (lf 3260711))) (node (node (lf 153937533730838) (lf 1116978477548830748) (lf 7969903274725300846660) (lf 153937533730838)) (node (lf 1597507) (lf 100062672142390) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8456634458) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7969624018563054534664) (lf 3359063) (lf 3359063))) (node (node (lf 29140078338083) (lf 1008916274136809512) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495625) (lf 963875879145439290) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 1103473177566429196) (lf 69826438291535) (lf 69826438291535)) (node (lf 112155286634507) (lf 8781532959386884407304) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 2751602697) (lf 112158642372619) (lf 7453367393773962166294) (lf 2751602697)) (node (lf 1062946280693858444) (lf 8486367059599694495788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 1116998269160849472) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 1103489671851704356) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 6641602571436743295004) (lf 7969930278730879074340) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 8265042163909842763828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 1026937271729553492) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178801) (lf 1103496270666399806) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 94565516541992) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 8265042165009354391606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789637) (lf 1035953267077333092) (lf 15369789637) (lf 15369789637)) (node (lf 3457381) (lf 6272586614173472079880) (lf 3457381) (lf 3457381))) (node (node (lf 810742502000967812) (lf 1035944469373550632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112163810721930) (lf 112157702848570) (lf 112163810721930) (lf 112163810721930)) (node (lf 811059) (lf 1130488178931875862) (lf 811059) (lf 811059)) (node (lf 963864887317676076) (lf 7010438364923710062604) (lf 963864887317676076) (lf 963864887317676076))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964502642699) (lf 8781442889593360089100) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 1035953265466703930) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 1103512760656707606) (lf 2007253) (lf 2007253))) (node (node (lf 42333143932933) (lf 9329164378) (lf 7969903251635556663322) (lf 42333143932933)) (node (lf 16040452263) (lf 963864885774172204) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1008916275210747976) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 1103492970520854566) (lf 3260685) (lf 3260685))) (node (node (lf 14295670931) (lf 85767947239452) (lf 7969786166841337839658) (lf 14295670931)) (node (lf 16644571316) (lf 9150548929844295155764) (lf 16644571316) (lf 16644571316)) (node (lf 69825364451407) (lf 1008923971792142422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 138003205521478) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 918834384642424872) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 9150548930943806783542) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711983305) (lf 137997836353544) (lf 16711983305) (lf 16711983305)) (node (lf 3252619) (lf 7010510420318724866056) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 9328869434) (lf 747680004065984534) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 6715425585324827770924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 900825487046672448) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 137999715434528) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980775231620) (lf 126451354222603) (lf 107756837699616) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 1035922479812231212) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401685) (lf 8486466156383682871372) (lf 5973401685) (lf 5973401685)) (node (lf 3277083) (lf 138000118366250) (lf 3277083) (lf 3277083))) (node (node (lf 100615985488019) (lf 8486466129995403804700) (lf 7969876249829001691198) (lf 100615985488019)) (node (lf 106115691372703) (lf 1116991671688364084) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338081) (lf 1026943867054456922) (lf 6510338081) (lf 6510338081)) (node (lf 3375437) (lf 1130534362850115672) (lf 3375437) (lf 3375437))) (node (node (lf 2886000675) (lf 8456192040) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1035927976967716918) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1103496267042521096) (lf 1957999) (lf 1957999)) (node (lf 918820090991050763) (lf 8191147077034557440008) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1613957) (lf 963880280480464968) (lf 7969741119849947774998) (lf 1613957)) (node (lf 130304007577771) (lf 819749697698054188) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329734800) (lf 1008911877164236864) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523604031) (lf 138003205521440) (lf 8523604031) (lf 8523604031))) (node (node (lf 783713206245867654) (lf 136347898544135) (lf 7969759141945038684196) (lf 783713206245867654)) (node (lf 169328347856932) (lf 98962086772788) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709622509781) (lf 8486466160781729382484) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408169) (lf 1103496269726875696) (lf 3408169) (lf 3408169))) (node (node (lf 50029859676187) (lf 819749693805658152) (lf 999913472794427462) (lf 50029859676187)) (node (lf 5570617411) (lf 7379562420672666271798) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 9150612004428334268512) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 6051207670890045292552) (lf 3359067) (lf 3359067))) (node (node (lf 55528357437477) (lf 109959619084328) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270217) (lf 1035933474257109050) (lf 14564270217) (lf 14564270217)) (node (lf 16040902830) (lf 1130500272888872972) (lf 16040902830) (lf 16040902830)) (node (lf 125351036780555) (lf 999873890375745544) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 79174032212100) (lf 117656804606038) (lf 8781532967083465801750) (lf 79174032212100)) (node (lf 4228259887) (lf 7896107278036934131756) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 9150503904843137646664) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 1103492970386636836) (lf 3227907) (lf 3227907))) (node (node (lf 14026940553) (lf 774704903854850076) (lf 8781623046772594769956) (lf 14026940553)) (node (lf 12282388647) (lf 900818889976905780) (lf 12282388647) (lf 12282388647)) (node (lf 1558297154224275482) (lf 1035944470984310868) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375413) (lf 1130534361105285182) (lf 3375413) (lf 3375413))) (node (node (lf 10537361549) (lf 864790088797028392) (lf 10537361549) (lf 10537361549)) (node (lf 125907571876035) (lf 900819989488533558) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676901) (lf 125352782200932) (lf 15906676901) (lf 15906676901)) (node (lf 3408231) (lf 747672307484590088) (lf 3408231) (lf 3408231))) (node (node (lf 8412526040113556504708) (lf 116556688949288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1117009263874179130) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 1130493676490096662) (lf 2056437) (lf 2056437)) (node (lf 94565113888779) (lf 7969669056758351577100) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1335429) (lf 1026920779659116598) (lf 8781532961585907662860) (lf 1335429)) (node (lf 1333088032240467976) (lf 125351842578472) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854107422429315212) (lf 126450951569466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 1130494776270176282) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017446539126980612) (lf 1117015861950873696) (lf 882795691481792544) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 94565114265644) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 1026930674659786824) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 1103500667102363686) (lf 3244303) (lf 3244303))) (node (node (lf 14295670917) (lf 85770363158556) (lf 7453340386469849055280) (lf 14295670917)) (node (lf 1414162721943142426) (lf 8412724202890844700724) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 1026938370301657174) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 138004682096710) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 1026920777309929512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687883331) (lf 1116992771199811638) (lf 56630687883331) (lf 56630687883331)) (node (lf 136354878750920) (lf 1130494775062216712) (lf 136354878750920) (lf 136354878750920)) (node (lf 3506553) (lf 7969741112153366380552) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 7516667915) (lf 972859988789952534) (lf 4630585349)) (node (lf 95668988559498) (lf 7896017206044386557996) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192777) (lf 918839885556187200) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307161176) (lf 134701985955872) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647199) (lf 7517061131) (lf 1071964470836232224) (lf 647199)) (node (lf 3959857203) (lf 94566456573996) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 8486511192379956658252) (lf 5973401673) (lf 5973401673)) (node (lf 3178785) (lf 1130522265135022122) (lf 3178785) (lf 3178785))) (node (node (lf 963857191810515078) (lf 1008892086894460956) (lf 7969930293024530235454) (lf 963857191810515078)) (node (lf 105015575691422) (lf 900819985864540214) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025179345) (lf 125352782102618) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244369) (lf 6051162634893771505672) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 1026926274868150312) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1116992771199942710) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929839) (lf 1103503963624030216) (lf 62129856929839) (lf 62129856929839)) (node (lf 94560953106439) (lf 7969849198544423469064) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 188423) (lf 109960491778120) (lf 792716002487304214) (lf 188423)) (node (lf 97318390243469) (lf 900814488306401324) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1026926276613275712) (lf 6107603027) (lf 6107603027)) (node (lf 1040481) (lf 138004682096672) (lf 1040481) (lf 1040481))) (node (node (lf 3288473613) (lf 774704900767809564) (lf 8781442902787499622436) (lf 3288473613)) (node (lf 12148170917) (lf 98964502691892) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930391) (lf 116555749474388) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244331) (lf 1130525564072607792) (lf 3244331) (lf 3244331))) (node (node (lf 50031738707987) (lf 918828887084204072) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 864791190053584950) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1035951068054077536) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 7010438362724686807048) (lf 3490139) (lf 3490139))) (node (node (lf 88253503491431971867082756) (lf 1026932871938015272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 918844280247222330) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211025) (lf 134699570216972) (lf 7584211025) (lf 7584211025)) (node (lf 7516520459) (lf 7969930263337716285448) (lf 7516520459) (lf 7516520459)))) (node (node (node (lf 109960827576454) (lf 1035945571368353878) (lf 7674755344256643710998) (lf 109960827576454)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 14564368595) (lf 954873079682203720) (lf 14564368595) (lf 14564368595)) (node (lf 3318163) (lf 1103503965503078436) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 8412526031313100505116) (lf 7453277330577507614758) (lf 3422773267)) (node (lf 12282290327) (lf 918833288486420532) (lf 12282290327) (lf 12282290327)) (node (lf 15101305037) (lf 1117009263874408532) (lf 15101305037) (lf 15101305037)) (node (lf 3506485) (lf 1130514570298343492) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 963869282075574312) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 918834386655871030) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1117019159479058534) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 74771488571400) (lf 3391851) (lf 3391851))) (node (node (lf 88858040197222780681601030) (lf 117656200593448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1117010363385823290) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 1130500273559961622) (lf 2056439) (lf 2056439)) (node (lf 819754097288069172) (lf 972854491231813644) (lf 819754097288069172) (lf 819754097288069172)))))) (node (node (node (node (node (lf 286725) (lf 963869282075574283) (lf 7453232280287582666764) (lf 286725)) (node (lf 127005875298467) (lf 7516930088) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 7516930106) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 137998776188950) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 123151745499147) (lf 8781650060673777647638) (lf 614411)) (node (lf 11879702695) (lf 954857686519414828) (lf 11879702695) (lf 11879702695)) (node (lf 14564368581) (lf 963880278936961096) (lf 14564368581) (lf 14564368581)) (node (lf 3211529) (lf 1103478676869480486) (lf 3211529) (lf 3211529))) (node (node (lf 1728659) (lf 8486322014807327686684) (lf 7969876236634862157862) (lf 1728659)) (node (lf 16711606453) (lf 954862084565925940) (lf 16711606453) (lf 16711606453)) (node (lf 1826911) (lf 117654858448982) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 1130525565414785092) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 98963160465448) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 954863184077553718) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 136347898544234) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 6125057697579801018376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 105557411708935) (lf 7969930265536739541004) (lf 1597575)) (node (lf 58827831877675) (lf 126452293746728) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 136347495776314) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 137999044624410) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293049477) (lf 125351439925259) (lf 792724797103849504) (lf 95118293049477)) (node (lf 91882494582086001678942224) (lf 1008900882047959084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004270019068054) (lf 109959619362888) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277079) (lf 1130534359494672422) (lf 3277079) (lf 3277079))) (node (node (lf 116560313417860) (lf 900805693421453340) (lf 7969876242132420296752) (lf 116560313417860)) (node (lf 34638576148527) (lf 1026919678603984948) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967029918) (lf 9150621006130030886998) (lf 14967029918) (lf 14967029918)) (node (lf 3211591) (lf 1103512764146368586) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 100064014286888) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 1008906379606097974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1130507969201946632) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 765686708141637640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122437) (lf 105562176831552) (lf 6493992586751244533782) (lf 1122437)) (node (lf 26941055082509) (lf 9150395803058917769260) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 963875881829974080) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 138001863180320) (lf 2007277) (lf 2007277))) (node (node (lf 1302673) (lf 9329164394) (lf 999917870841004064) (lf 1302673)) (node (lf 12282388643) (lf 7896026217641687826484) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 9150621000632472748108) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309861) (lf 1130507971886301232) (lf 3309861) (lf 3309861))) (node (node (lf 5972959255) (lf 85769424027676) (lf 936856480001867844) (lf 5972959255)) (node (lf 4362477601) (lf 1008906378532044854) (lf 4362477601) (lf 4362477601)) (node (lf 123709958062288) (lf 7517061210) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473749) (lf 630578719320277000) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 918844280247222312) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 900825483422728250) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833871) (lf 1130488178260787212) (lf 61030076833871) (lf 61030076833871)) (node (lf 98959536488459) (lf 7674728314962298044424) (lf 98959536488459) (lf 98959536488459)))) (node (node (node (lf 1368199) (lf 1026932871938015243) (lf 7969849206241004863510) (lf 1368199)) (node (lf 1062946280693907620) (lf 94566456180780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 105561572851776) (lf 14430150867) (lf 14430150867)) (node (lf 925793) (lf 1130500274499485732) (lf 925793) (lf 925793))) (node (node (lf 3288604689) (lf 85769423487004) (lf 936838887815823396) (lf 3288604689)) (node (lf 34638307581975) (lf 864790092957876276) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 1008922873220038740) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457325) (lf 134702925660222) (lf 3457325) (lf 3457325))) (node (node (lf 86871888846986) (lf 1026915279751708712) (lf 86871888846986) (lf 86871888846986)) (node (lf 55530505183301) (lf 864791191529979958) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 1117015861346893920) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 8191029983444245594120) (lf 3375461) (lf 3375461))) (node (node (lf 125906229502117) (lf 963886874261880872) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 112156226453562) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1130525561656688652) (lf 974931) (lf 974931)) (node (lf 810742500255236140) (lf 6051207673089068548108) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 286739) (lf 1035926879670681652) (lf 7969759128750899150860) (lf 286739)) (node (lf 1035927981531652230) (lf 1035951066443415592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 123152416636986) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 1103500666028621846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 9329049690) (lf 7010501423015074758682) (lf 1663115)) (node (lf 12819226795) (lf 8412679162496524402732) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 109959619231816) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 1130511269750145062) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 864776894657544220) (lf 8191327237512327004198) (lf 14161240211)) (node (lf 136352328237236) (lf 8412679166894570913844) (lf 136352328237236) (lf 136352328237236)) (node (lf 69825498701911) (lf 8412724221582542372950) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 134704133701702) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 100059450884136) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 8486466144289054965814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 1130485978969063432) (lf 16711999717) (lf 16711999717)) (node (lf 3391859) (lf 738665110377365512) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 117653516009483) (lf 7010456384819777716246) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 136347495825448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 136347898544186) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 1130525562596212762) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 125353654730852) (lf 936853181466918944) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 954875278705459276) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522841) (lf 1103489672254357546) (lf 3522841) (lf 3522841))) (node (node (lf 5838725143) (lf 918820094346887196) (lf 8191327243009885143088) (lf 5838725143)) (node (lf 96114251527134608588390430) (lf 1035926878798266420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018337) (lf 1117010363386036310) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 1103512764549021776) (lf 3408201) (lf 3408201))) (node (node (lf 1335331) (lf 7114014760) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1026920777712959542) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 137997836664840) (lf 15906676909) (lf 15906676909)) (node (lf 85765799510027) (lf 7231916385199915925512) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 11074117765) (lf 105562176995392) (lf 8191093041535610290198) (lf 11074117765)) (node (lf 1351106279510409228) (lf 7896026213243641315372) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123159329734856) (lf 105561572720704) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523800671) (lf 134704133701664) (lf 8523800671) (lf 8523800671))) (node (node (lf 1302663) (lf 9060728944) (lf 7969741127546529169444) (lf 1302663)) (node (lf 169328347856932) (lf 819754096684089396) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288969) (lf 1117004866230616140) (lf 6510288969) (lf 6510288969)) (node (lf 3309863) (lf 138000521019440) (lf 3309863) (lf 3309863))) (node (node (lf 153937533648904) (lf 85770363600924) (lf 7969930296323065118788) (lf 153937533648904)) (node (lf 4765294659) (lf 100063074795574) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 136347898544218) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 8190984947447971807240) (lf 3408215) (lf 3408215))) (node (node (lf 55528357404707) (lf 1026930672914726952) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335817) (lf 105559156588602) (lf 14564335817) (lf 14564335817)) (node (lf 110621361578709332567638062) (lf 1130494775330652172) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 117656804573224) (lf 909801896486158344) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 4899086345) (lf 963886877550231636) (lf 7674728322658879438870) (lf 4899086345)) (node (lf 1433647) (lf 864785693971841068) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7822338331533634011208) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 1130511269615927332) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 774704901707366428) (lf 8191291207615796346916) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8412616116499787612212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1035944469642133588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 1130517868430622782) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 1116987273641295912) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 8486403093894271664182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789605) (lf 125351842627684) (lf 15369789605) (lf 15369789605)) (node (lf 3506533) (lf 7010456377123196321800) (lf 3506533) (lf 3506533))) (node (node (lf 1026919682631049378) (lf 116555346772008) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13691871370) (lf 1117004865827602490) (lf 13691871370) (lf 13691871370)) (node (lf 679987) (lf 134700240994326) (lf 679987) (lf 679987)) (node (lf 963864884028997643) (lf 7231799293808627335180) (lf 963864884028997643) (lf 963864884028997643))))) (node (node (node (node (lf 1106053) (lf 98965375664180) (lf 7969849200743446724620) (lf 1106053)) (node (lf 26940786663433) (lf 123153758814248) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 125351842578490) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 1130534358420930582) (lf 2007221) (lf 2007221))) (node (node (lf 42334217805837) (lf 1035951068658057312) (lf 747687700647411744) (lf 42334217805837)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 9150593976835685220424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 1130514568285077542) (lf 3293453) (lf 3293453))) (node (node (lf 12147990661) (lf 85769020981276) (lf 7969849217236121141290) (lf 12147990661)) (node (lf 34638576050203) (lf 963869284760207412) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 9150593984532266614870) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277119) (lf 134705073340486) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 954863182198259752) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 963870384271835190) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354878750920) (lf 1103472077786349576) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375481) (lf 7231871349203642138632) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 126452897726522) (lf 855766396733489174) (lf 1089541)) (node (lf 783720904639398026) (lf 810742494819418156) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 134701314785312) (lf 16577650871) (lf 16577650871))) (node (node (lf 253969) (lf 1117019160485757030) (lf 936856480001851424) (lf 253969)) (node (lf 105564995960976) (lf 9150620983040286703660) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 963882477960216652) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 1103492970789290026) (lf 3293467) (lf 3293467))) (node (node (lf 118209782145171) (lf 9150548916650155622428) (lf 972881979022819390) (lf 118209782145171)) (node (lf 105565935550638) (lf 98964503134260) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332287299617) (lf 1035951066443415642) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490125) (lf 1130534363252768862) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 900825483422728232) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 1035927977370370102) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 1130517864806744072) (lf 62129856929895) (lf 62129856929895)) (node (lf 85767946993675) (lf 8781442887394336833544) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 13221798021) (lf 109960491647048) (lf 6494019608349008805910) (lf 13221798021)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329702032) (lf 1008911878103760960) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826438225983) (lf 134705073340448) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 136348502573176) (lf 7010555471708161441828) (lf 1187857)) (node (lf 20669964324) (lf 1035926877187293236) (lf 20669964324) (lf 20669964324)) (node (lf 119311441764553) (lf 963886876006727764) (lf 119311441764553) (lf 119311441764553)) (node (lf 3457321) (lf 1130517867491098672) (lf 3457321) (lf 3457321))) (node (node (lf 50029725442067) (lf 94561892663336) (lf 999917870841004102) (lf 50029725442067)) (node (lf 6644359235) (lf 7527136373262611120182) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 1026943868799320160) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 6124994647185017716744) (lf 3391835) (lf 3391835))) (node (node (lf 55528894308389) (lf 954875276826345512) (lf 55528894308389) (lf 55528894308389)) (node (lf 972891882211803272) (lf 105560230330426) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1958062) (lf 1103486371706159116) (lf 1958062) (lf 1958062)) (node (lf 126452897726504) (lf 7674755336560062316552) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 900799099506311300) (lf 1008923973335646294) (lf 936831191234428950) (lf 900799099506311300)) (node (lf 7449485359) (lf 900814490990870572) (lf 7449485359) (lf 7449485359)) (node (lf 186922882998354) (lf 918844283602698312) (lf 186922882998354) (lf 186922882998354)) (node (lf 3252619) (lf 1130514568150859812) (lf 3252619) (lf 3252619))) (node (node (lf 14027202705) (lf 8412490002516081475612) (lf 8781650068370359042084) (lf 14027202705)) (node (lf 12282388631) (lf 7822338320538517733428) (lf 12282388631) (lf 12282388631)) (node (lf 1558297154224209946) (lf 116555749605460) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391797) (lf 134703328313412) (lf 3391797) (lf 3391797))) (node (node (lf 14832345229) (lf 900818886352863272) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 1117018060370149476) (lf 15369543845) (lf 15369543845)) (node (lf 3424615) (lf 792708304429383688) (lf 3424615) (lf 3424615))) (node (node (lf 1026919682631049348) (lf 1008923970718318632) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921925) (lf 116556688949306) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1130494776001740822) (lf 2007267) (lf 2007267)) (node (lf 94565516541963) (lf 8781325796003048243212) (lf 94565516541963) (lf 94565516541963))))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 909804095509413900) (lf 1597573)) (node (lf 1333091880732508168) (lf 1117018059967332392) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898083468) (lf 126451354222650) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 1130496975293464602) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017453136398098442) (lf 1117015860944044043) (lf 90164651393056) (lf 81000834017453136398098442)) (node (lf 62125695672361) (lf 94565516918828) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 1035937872572366920) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260687) (lf 1130522264866586662) (lf 3260687) (lf 3260687))) (node (node (lf 98966516678788) (lf 7379562406379015110684) (lf 7969849220534656024624) (lf 98966516678788)) (node (lf 1564735) (lf 1008905280094470196) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 9150611998930776129622) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178821) (lf 1103496271471706186) (lf 3178821) (lf 3178821))) (node (node (lf 2214846493) (lf 1035927976698888232) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 100064014581814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644882632) (lf 1130496974085505032) (lf 16644882632) (lf 16644882632)) (node (lf 3539321) (lf 8191102041038283653128) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 999881586956828694) (lf 2483134469)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 954868681635692608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 138000520839200) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 136348770959466) (lf 114354578571296) (lf 647215)) (node (lf 3959873587) (lf 1116987273641852972) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 1008918474234003532) (lf 8120901719) (lf 8120901719)) (node (lf 3277089) (lf 1103503965905731626) (lf 3277089) (lf 3277089))) (node (node (lf 963870385950048390) (lf 1035913683316555804) (lf 8191291221909447508030) (lf 963870385950048390)) (node (lf 1581121) (lf 918834384642457654) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 126450951569498) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342673) (lf 6124949611188743929864) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 1035933474257109032) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 100064014712886) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574823) (lf 1130525561388253192) (lf 69826572574823) (lf 69826572574823)) (node (lf 94567060045864) (lf 8191210127429340741640) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 319495) (lf 109960223391816) (lf 7969786155846221561878) (lf 319495)) (node (lf 130304007577765) (lf 94564040261676) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933395) (lf 1035933474525855808) (lf 5704933395) (lf 5704933395)) (node (lf 1040449) (lf 1103473179177041956) (lf 1040449) (lf 1040449))) (node (node (lf 5435957261) (lf 810733698323644444) (lf 7969849213937586257956) (lf 5435957261)) (node (lf 1482917) (lf 8265006135112823734324) (lf 1482917) (lf 1482917)) (node (lf 136903762043081) (lf 1117009263874228308) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309867) (lf 1103512762401538096) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 954857684640038952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 8265006136212335362102) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 123152819372128) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 7231799291609604079624) (lf 3539291) (lf 3539291))) (node (node (lf 88255274378863047984037892) (lf 1035940071326973992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 109957203165242) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210993) (lf 137998105100300) (lf 7584210993) (lf 7584210993)) (node (lf 136348502523944) (lf 8191291192222633558024) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 109960827576452) (lf 117655261069319) (lf 7969903249436533407766) (lf 109960827576452)) (node (lf 4228243495) (lf 918828889500385324) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 9150539933640156676168) (lf 121510330785989) (lf 121510330785989)) (node (lf 3350935) (lf 1130525563267301412) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 819740897981153308) (lf 7969786164642314584102) (lf 5570256915)) (node (lf 16577388711) (lf 7896161325630509187124) (lf 16577388711) (lf 16577388711)) (node (lf 15101304989) (lf 116556689178708) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 1103496271069052996) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 98962086723624) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 918834387058524214) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 126452293828710) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 936823494652723208) (lf 3441003) (lf 3441003))) (node (node (lf 88859811084653856798556166) (lf 123151745499176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 117656200593466) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 1103486372377247766) (lf 2023651) (lf 2023651)) (node (lf 98965375107124) (lf 7010501415318493364236) (lf 98965375107124) (lf 98965375107124)))))) (node (node (node (node (node (lf 548869) (lf 963869285632622644) (lf 7969741114352389636108) (lf 548869)) (node (lf 819750800901554310) (lf 136347495645224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 136347495645242) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1130514567211335702) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 126452897726554) (lf 792718200034033690) (lf 1155211)) (node (lf 12819243183) (lf 954857687458938924) (lf 12819243183) (lf 12819243183)) (node (lf 14832804037) (lf 9150548940839411433544) (lf 14832804037) (lf 14832804037)) (node (lf 3227913) (lf 1130500274633703462) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 819740901605031964) (lf 936839987327451174) (lf 10403111059)) (node (lf 16711688375) (lf 9150539922645040398388) (lf 16711688375) (lf 16711688375)) (node (lf 53332690034775) (lf 117655261102166) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 1103512763743715396) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 98963563118632) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 954863185017077814) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 136347898544240) (lf 16040911015) (lf 16040911015)) (node (lf 3309935) (lf 6272631650169745866760) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204363) (lf 105557411708939) (lf 8191327223218675843084) (lf 1204363)) (node (lf 32438747488291) (lf 7517061160) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302214727) (lf 8456585274) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1130514567479771162) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 125351842578443) (lf 972868784883023904) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 8486529189186280128556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568621101206) (lf 1117002666804641864) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293463) (lf 1103478677137915946) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 9150485866255372320796) (lf 972874282441424944) (lf 1237015)) (node (lf 69823216705591) (lf 9150611980239078457396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1035945570495938646) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1130534361910591562) (lf 3227975) (lf 3227975))) (node (node (lf 6509830161) (lf 105557411708968) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1103489669972656136) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94567060045835) (lf 7969759126551875895304) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 11074084997) (lf 105562445267008) (lf 7231862349700968775702) (lf 11074084997)) (node (lf 1351106279510458404) (lf 810742499382820908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724066449) (lf 1008911876090445888) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 16442245152) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 136348502524016) (lf 1071975465952673824) (lf 1433745)) (node (lf 12282388627) (lf 8412535051706494795828) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1035940072937799756) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 1103489672657010736) (lf 3162407) (lf 3162407))) (node (node (lf 5972877321) (lf 1116978477548781596) (lf 972885277557702724) (lf 5972877321)) (node (lf 12953575601) (lf 1026920777309962294) (lf 12953575601) (lf 12953575601)) (node (lf 123709823844560) (lf 8456585306) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490133) (lf 7453115184498247565320) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 954873077803057192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 918839882200645690) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 137998104789004) (lf 69826438324303) (lf 69826438324303)) (node (lf 100064618266664) (lf 7969876220142187741192) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1122313) (lf 112157300195339) (lf 8191210135125922136086) (lf 1122313)) (node (lf 1062946280693907596) (lf 864785692495446060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 1116998268758130752) (lf 14295916739) (lf 14295916739)) (node (lf 925761) (lf 1103486373316771876) (lf 925761) (lf 925761))) (node (node (lf 5436088337) (lf 1116978477548240924) (lf 972867685371658276) (lf 5436088337)) (node (lf 65425170161703) (lf 7527172400960118521908) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117012018962530504) (lf 1026937270790029396) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3506477) (lf 138001460543550) (lf 3506477) (lf 3506477))) (node (node (lf 85772310036618) (lf 1035922479140667432) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042054213) (lf 864791192469504054) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 1035953265735155812) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 8781325793804024987656) (lf 3391845) (lf 3391845))) (node (node (lf 125905692565637) (lf 1008922871206674472) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1035940071326974010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1103512759985618956) (lf 974899) (lf 974899)) (node (lf 900814492802809900) (lf 6272568601973985820684) (lf 900814492802809900) (lf 900814492802809900))))) (node (node (node (node (lf 548883) (lf 98963563118603) (lf 7010555458514021908492) (lf 548883)) (node (lf 8486322024707295297670) (lf 123152416636968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 123152819290170) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 1130522263792844822) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 136348770959450) (lf 6272640667264605274138) (lf 1155085)) (node (lf 16040452267) (lf 8486466138791496826924) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 8486511190180933402696) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 134701315047462) (lf 3195149) (lf 3195149))) (node (node (lf 12147990675) (lf 900805692213379100) (lf 8781623047872106397734) (lf 12147990675)) (node (lf 16644489396) (lf 8486466143189543338036) (lf 16644489396) (lf 16644489396)) (node (lf 52232909938767) (lf 8486511197877514797142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522875) (lf 138002668585030) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 864791188308672552) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 963870382929657910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 1130488177992351752) (lf 15504023753) (lf 15504023753)) (node (lf 3424627) (lf 7969732104954111623176) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 9060433978) (lf 7969687076654419230742) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8456634408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8265042170506912530496) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1130534358689366042) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 126452897759334) (lf 972881979022753824) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 1026915281496997932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 9150539935839179931724) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 1130511270018580522) (lf 3162395) (lf 3162395))) (node (node (lf 5838921751) (lf 9150539909450900865052) (lf 8781623053369664536624) (lf 5838921751)) (node (lf 96114251522628260181950494) (lf 98963563561012) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338129) (lf 117656200806486) (lf 6510338129) (lf 6510338129)) (node (lf 3195211) (lf 1130534362313244752) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 7516667944) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1026920778115612726) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 1103492968507588616) (lf 15906480301) (lf 15906480301)) (node (lf 864776894657298439) (lf 792708305905909768) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 13221601413) (lf 105561572507659) (lf 8781388851895389683734) (lf 13221601413)) (node (lf 97318390292645) (lf 8412535047308448284716) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 8412724209487914467392) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735135) (lf 138002668584992) (lf 8523735135) (lf 8523735135))) (node (node (lf 1433735) (lf 8456634379) (lf 7010528450110397169700) (lf 1433735)) (node (lf 20669964338) (lf 864790088797077556) (lf 20669964338) (lf 20669964338)) (node (lf 8120967257) (lf 8265105231896812109908) (lf 8120967257) (lf 8120967257)) (node (lf 3326247) (lf 1103492971191943216) (lf 3326247) (lf 3326247))) (node (node (lf 153937533730824) (lf 1116978477951549468) (lf 8191327254005001420868) (lf 153937533730824)) (node (lf 5033730115) (lf 1116992771199549494) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8486529217773582450784) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 5682272789415183171592) (lf 3424599) (lf 3424599))) (node (node (lf 55528894275619) (lf 109958679560232) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311039013001) (lf 1008911876090232890) (lf 119311039013001) (lf 119311039013001)) (node (lf 110621361578709332299202606) (lf 1130496974353940492) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 123154362794024) (lf 936823494653034504) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 4899282953) (lf 116555749425163) (lf 7969876227838769135638) (lf 4899282953)) (node (lf 3288719403) (lf 864785694911365164) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 8265060189303468556360) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195139) (lf 134701180829732) (lf 3195139) (lf 3195139))) (node (node (lf 14026940557) (lf 7379472334386467536924) (lf 8781587017975575740452) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8486403092794760036404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1035944470044786772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260721) (lf 1130522266477199422) (lf 3260721) (lf 3260721))) (node (node (lf 156132798865434) (lf 94566456066088) (lf 156132798865434) (lf 156132798865434)) (node (lf 97926681115941660810297348) (lf 900819988549009462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909316706469) (lf 125352782151780) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539301) (lf 7969687068957837836296) (lf 3539301) (lf 3539301))) (node (node (lf 1026915284114751620) (lf 116555749425192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112163810721930) (lf 112158642372666) (lf 112163810721930) (lf 112163810721930)) (node (lf 1666396739890462770) (lf 137998775877654) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94564040146951) (lf 7453160222693544607756) (lf 94564040146951) (lf 94564040146951))))) (node (node (node (node (lf 1138821) (lf 100059450884107) (lf 8781505939988143390732) (lf 1138821)) (node (lf 26940786647049) (lf 1035953265466703912) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 1117018059967332410) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 137999044313114) (lf 8523817079) (lf 8523817079))) (node (node (lf 80999653353768227677749252) (lf 123154362925152) (lf 792723697592205344) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 963864886713696300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110882003) (lf 1008916276150272072) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162383) (lf 1103496269055787046) (lf 3162383) (lf 3162383))) (node (node (lf 14295474309) (lf 85769423634460) (lf 8781505956480817807402) (lf 14295474309)) (node (lf 1414164371814629418) (lf 1008905279020679220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 8486529212276024311894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309887) (lf 138003608223814) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 100061598367784) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 1035927976699183158) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644882660) (lf 1130493675550572552) (lf 16644882660) (lf 16644882660)) (node (lf 3408249) (lf 747672309632122888) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 9060565050) (lf 882787994900365334) (lf 872488965)) (node (lf 95669055742090) (lf 7084360466799689891884) (lf 95669055742090) (lf 95669055742090)) (node (lf 62127843418185) (lf 8412634137495366893632) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117028512710705334) (lf 137999849668640) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 385041) (lf 126452897923174) (lf 972885277557686304) (lf 385041)) (node (lf 105564995944592) (lf 1035922480751755308) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288983) (lf 9150548943038434689100) (lf 6510288983) (lf 6510288983)) (node (lf 3440925) (lf 1130514568553513002) (lf 3440925) (lf 3440925))) (node (node (lf 118209782210711) (lf 1116978477548650524) (lf 999903577189695550) (lf 118209782210711)) (node (lf 105565935550622) (lf 1116991672091082804) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212121) (lf 123152819290202) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178833) (lf 5534653800828964536328) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 105559156588584) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 9150620988537844842550) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 1103500665089097736) (lf 69826572574827) (lf 69826572574827)) (node (lf 85771235835932) (lf 7231979435594699227144) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1105927) (lf 1008916276754251848) (lf 7969759134248457289750) (lf 1105927)) (node (lf 130303739125925) (lf 819749698637578284) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 1040505) (lf 138003608223776) (lf 1040505) (lf 1040505))) (node (node (lf 1140957193) (lf 136347898544139) (lf 792723699068698660) (lf 1140957193)) (node (lf 12148170917) (lf 98963160514612) (lf 12148170917) (lf 12148170917)) (node (lf 136903762043093) (lf 9150548947436481200212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522857) (lf 1103500667773452336) (lf 3522857) (lf 3522857))) (node (node (lf 50031738724379) (lf 864785690750451752) (lf 8781623070961850581072) (lf 50031738724379)) (node (lf 13624713411) (lf 7822284278442500816950) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1035951066711900256) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 6272568599774962565128) (lf 3440987) (lf 3440987))) (node (node (lf 55528894341157) (lf 112156226453544) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 105560632983610) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 1130507969470382092) (lf 16040902830) (lf 16040902830)) (node (lf 126450682626059) (lf 7969903241739952013320) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 900799099506311300) (lf 1008923970718318603) (lf 972859988790263830) (lf 900799099506311300)) (node (lf 3154468903) (lf 900814491930394668) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647172) (lf 7896161336625625464904) (lf 186922681647172) (lf 186922681647172)) (node (lf 3285391) (lf 1103496268921569316) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 774704905331245084) (lf 7010528451209908797478) (lf 1204243)) (node (lf 12819292327) (lf 8412634130898297126964) (lf 12819292327) (lf 12819292327)) (node (lf 1558295504352788506) (lf 1117009263874359380) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424565) (lf 138001863196740) (lf 3424565) (lf 3424565))) (node (node (lf 120956816408716) (lf 918833285130780712) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311491) (lf 8412634131997808754742) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 126451354255462) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457383) (lf 855758700152094728) (lf 3457383) (lf 3457383))) (node (node (lf 1368103) (lf 117655261069352) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1026938369496236090) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1130496975025029142) (lf 2007251) (lf 2007251)) (node (lf 1116987274916986924) (lf 6051225687487578062860) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1138823) (lf 100064618692662) (lf 972854491232124940) (lf 1138823)) (node (lf 1333091880732491784) (lf 125352782102568) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 1117019159478976570) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1130500273828397082) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293082253) (lf 1117015862219309152) (lf 972867685371379744) (lf 95118293082253)) (node (lf 62126769446957) (lf 1116987273641672748) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621101266) (lf 1035937872975020104) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293455) (lf 1103503965637296166) (lf 3293455) (lf 3293455))) (node (node (lf 116558702723204) (lf 864776896402423836) (lf 8191210149419573297200) (lf 116558702723204)) (node (lf 35738356244535) (lf 9150593965840568942644) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212566) (lf 1026938371241181270) (lf 15034212566) (lf 15034212566)) (node (lf 3195205) (lf 1130517869235929162) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 100062672109608) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 8412724203990356328502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644866248) (lf 1103478674856214536) (lf 16644866248) (lf 16644866248)) (node (lf 3187075) (lf 8781397851398063046664) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 9060728890) (lf 1071939182068498454) (lf 4630618117)) (node (lf 26941055131685) (lf 8412526040109193527340) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 954868682575216704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040025) (lf 134702925594656) (lf 2040025) (lf 2040025))) (node (node (lf 81605370723245044590002182) (lf 8456585223) (lf 118753161953312) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 94566456623148) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 9150593979034708475980) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293473) (lf 1130525563669954602) (lf 3293473) (lf 3293473))) (node (node (lf 963870386419851398) (lf 1035913683719208988) (lf 8191327250706466537534) (lf 963870386419851398)) (node (lf 35738356162593) (lf 954863182198292534) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 126451354222682) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375445) (lf 6272523563778688778248) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 105560230330408) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 1116992771199991862) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826572574799) (lf 1103512759717183496) (lf 69826572574799) (lf 69826572574799)) (node (lf 94560953106443) (lf 8781505937789120135176) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 581639) (lf 109958679560203) (lf 7231979443291280621590) (lf 581639)) (node (lf 130304007577741) (lf 1026915279751823404) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1035933474928508992) (lf 6107619411) (lf 6107619411)) (node (lf 991345) (lf 1130494776941264932) (lf 991345) (lf 991345))) (node (node (lf 2214731785) (lf 864776894657396764) (lf 8781505953182282924068) (lf 2214731785)) (node (lf 1499191) (lf 8412580087702768582708) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 8412724220483030745172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375405) (lf 1130534360165761072) (lf 3375405) (lf 3375405))) (node (node (lf 85232590831888008332066826) (lf 963864884028997672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1017928978064244931) (lf 8412580088802280210486) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 195719848542276) (lf 123153758896224) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277151) (lf 675614715594063880) (lf 3277151) (lf 3277151))) (node (node (lf 99517413499043) (lf 112157300195368) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 109958276907066) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 1130514566540247052) (lf 62129856716849) (lf 62129856716849)) (node (lf 136348770959400) (lf 8781587002582412951560) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 106507) (lf 117655261069323) (lf 7969930271034297679894) (lf 106507)) (node (lf 7449468967) (lf 9150503889449974857772) (lf 7449468967) (lf 7449468967)) (node (lf 14832804051) (lf 954873080621727816) (lf 14832804051) (lf 14832804051)) (node (lf 3416479) (lf 1103512761596231716) (lf 3416479) (lf 3416479))) (node (node (lf 1237139) (lf 7084369465202851627036) (lf 7969849215037097885734) (lf 1237139)) (node (lf 105015642742935) (lf 8265096207105371308084) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1117009264277127252) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 1130517868833275972) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 1008905279020367912) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 9150503894947532996662) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 1117019159881777254) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 972852292208558088) (lf 3457387) (lf 3457387))) (node (node (lf 88859811120682653817520134) (lf 125351037190184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 123151745499194) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 1130507970141470742) (lf 2023635) (lf 2023635)) (node (lf 864790093830291508) (lf 7969732107153134878732) (lf 864790093830291508) (lf 864790093830291508)))))) (node (node (node (node (node (lf 548871) (lf 98962086723595) (lf 7010528436916257636364) (lf 548871)) (node (lf 1035923583015338118) (lf 8456454184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 8456454202) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 1103496267982045206) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 9329000538) (lf 855768595756744730) (lf 1269899)) (node (lf 16040468655) (lf 963864884297777196) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 963880279876485192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 1130507971215212582) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 9150404801462079504412) (lf 972868784883286054) (lf 12013723795)) (node (lf 16711688373) (lf 963869282344288308) (lf 16711688373) (lf 16711688373)) (node (lf 53332690034767) (lf 1117010363385856086) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 1130534361507938372) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 1116991671687872552) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 8265105215404137693238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1130480481410842632) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 6493992579054663139336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 109960491499578) (lf 8781650055176219508748) (lf 1335435)) (node (lf 58827831894059) (lf 136347495776296) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 136347495825466) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 1130517866014703642) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 1117018061242564708) (lf 1071947978161569824) (lf 112711552966797)) (node (lf 91882494649641645491159056) (lf 1026915280154820652) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108007568553951382) (lf 109959619412040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408153) (lf 1130500274902138922) (lf 3408153) (lf 3408153))) (node (node (lf 3691175955) (lf 918820093004709916) (lf 1071953475719970864) (lf 3691175955)) (node (lf 96111964126363120197550110) (lf 1026919679543509044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 1117010363385987158) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293511) (lf 1103500669920936016) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 6040272936) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 1008906380545622070) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 1130511267736879112) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 126452897726475) (lf 8191120055436793167880) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 13221568645) (lf 105562176880704) (lf 738672806958759958) (lf 13221568645)) (node (lf 1351106279510458380) (lf 819749694074175532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085556881) (lf 105560230543424) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941725) (lf 16844898336) (lf 1941725) (lf 1941725))) (node (node (lf 1302667) (lf 136347495825419) (lf 1071978764487606304) (lf 1302667)) (node (lf 819754100241744018) (lf 819754095341912116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901717) (lf 1117004865827897420) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 1130511270421233712) (lf 3227943) (lf 3227943))) (node (node (lf 5972959241) (lf 85770363551772) (lf 999906875724578884) (lf 5972959241)) (node (lf 12953567408) (lf 1035927976698921014) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 136347495825498) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 7674476113383164837896) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 963880277192015912) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 954868679756480570) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 1130493675819008012) (lf 69826438324271) (lf 69826438324271)) (node (lf 109960491499560) (lf 8191237149027105013768) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 40134925950981) (lf 112157702848523) (lf 882787995034877974) (lf 40134925950981)) (node (lf 1062944631225090188) (lf 8412580083304722071596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 105561572900928) (lf 14295916691) (lf 14295916691)) (node (lf 794689) (lf 1130507971080994852) (lf 794689) (lf 794689))) (node (node (lf 5436219409) (lf 85770363011100) (lf 1071946878650204196) (lf 5436219409)) (node (lf 65424633159703) (lf 7822320306140008218676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 9150611997831264501844) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3522861) (lf 1130514569895690302) (lf 3522861) (lf 3522861))) (node (node (lf 86871821664394) (lf 94565113888808) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 7527172402059630149686) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676963) (lf 1035953266137808996) (lf 15906676963) (lf 15906676963)) (node (lf 3424613) (lf 6051225685288554807304) (lf 3424613) (lf 3424613))) (node (node (lf 125906229436549) (lf 1026937269984591912) (lf 125906229436549) (lf 125906229436549)) (node (lf 13691871426) (lf 112157300195386) (lf 13691871426) (lf 13691871426)) (node (lf 811091) (lf 1130534357749841932) (lf 811091) (lf 811091)) (node (lf 918828887084204043) (lf 6493929530858903093260) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 7969786150348663422988) (lf 548899)) (node (lf 26940786663461) (lf 123152819290152) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 123153758814266) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 1130525562327777302) (lf 2007269) (lf 2007269))) (node (node (lf 42333143965709) (lf 9060728922) (lf 7010555466210603302938) (lf 42333143965709)) (node (lf 12819226791) (lf 963864885371519020) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1008916274808094792) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 137999849930790) (lf 3244301) (lf 3244301))) (node (node (lf 14295474323) (lf 918820090991296540) (lf 7010555475006696325162) (lf 14295474323)) (node (lf 16644571318) (lf 963869283820683316) (lf 16644571318) (lf 16644571318)) (node (lf 69825364451415) (lf 1008923971389489238) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 134704670638150) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 900819985864507432) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 963870383332311094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999689) (lf 134699301470216) (lf 16711999689) (lf 16711999689)) (node (lf 3506547) (lf 6272640657369000624136) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 6040272907) (lf 738672804677025814) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 136347898544168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 900825486107148352) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 134701180551200) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046286980976582794) (lf 126452897808486) (lf 999903577189629984) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 1035922479409578028) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882133) (lf 8265105227498765598796) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 134701583482922) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 8412679153700431380508) (lf 882809985267433534) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 98964503085108) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 1117010363788755030) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260747) (lf 1103512765085892696) (lf 3260747) (lf 3260747))) (node (node (lf 2885984291) (lf 136347495383080) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1026920779055136822) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307430383788) (lf 1130514566271811592) (lf 130307430383788) (lf 130307430383788)) (node (lf 900805696709787676) (lf 7969786148149640167432) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1351813) (lf 918844284475113544) (lf 6494001593950499291158) (lf 1351813)) (node (lf 97318390292621) (lf 819749697295401004) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912656949392) (lf 1008911876761583680) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523735103) (lf 134704670638112) (lf 8523735103) (lf 8523735103))) (node (node (lf 1433759) (lf 9329164400) (lf 7674611236765148987428) (lf 1433759)) (node (lf 169328347856932) (lf 918833285130829876) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901705) (lf 8412679184486756958292) (lf 8120901705) (lf 8120901705)) (node (lf 3375401) (lf 1130514568956166192) (lf 3375401) (lf 3375401))) (node (node (lf 1269787) (lf 810742494416699432) (lf 972891874627551302) (lf 1269787)) (node (lf 5033746499) (lf 100064014319670) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1026943867859796064) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 675614713043927048) (lf 3490135) (lf 3490135))) (node (node (lf 29140078370853) (lf 1117002666804314152) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 1026926274868150330) (lf 14027399305) (lf 14027399305)) (node (lf 1958118) (lf 1103478675124649996) (lf 1958118) (lf 1958118)) (node (lf 125353386082344) (lf 972852292208869384) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 79791760605864921497911300) (lf 116556688949259) (lf 8191237156723686408214) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 7822320301741961707564) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 918844282663174216) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 137999715713060) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 7895981168451274506268) (lf 8191327236412815376420) (lf 11879456905)) (node (lf 12819292339) (lf 900818889037381684) (lf 12819292339) (lf 12819292339)) (node (lf 1558297154224275530) (lf 9150621005030519259220) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309873) (lf 1130525565012131902) (lf 3309873) (lf 3309873))) (node (node (lf 156132597514252) (lf 819754091852234792) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111478853827) (lf 9150485880549023481910) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676933) (lf 1117018059967430756) (lf 15906676933) (lf 15906676933)) (node (lf 3359079) (lf 738665108095631368) (lf 3359079) (lf 3359079))) (node (node (lf 1026919682161262724) (lf 1117009263874179112) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13624688778) (lf 116555749425210) (lf 13624688778) (lf 13624688778)) (node (lf 2023669) (lf 1103472078725873686) (lf 2023669) (lf 2023669)) (node (lf 1026915279751708683) (lf 7674521151578461880332) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1204357) (lf 864791188308672523) (lf 7969876222341210996748) (lf 1204357)) (node (lf 1333091880732508196) (lf 125351439925288) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854109071898132620) (lf 125352782102586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 1130493676758532122) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000833945388945089052676) (lf 123152819290123) (lf 855774093314916384) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1035922479141044268) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 1026930673720262728) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211535) (lf 1130517866820010022) (lf 3211535) (lf 3211535))) (node (node (lf 14295670941) (lf 1116978477548388380) (lf 7969876238833885413418) (lf 14295670941)) (node (lf 1414164371814629402) (lf 98964502954036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 1026938369899003990) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 134706147213382) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1008906378532012072) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 100062672404534) (lf 56630687899719) (lf 56630687899719)) (node (lf 15436906696) (lf 1103473177297993736) (lf 15436906696) (lf 15436906696)) (node (lf 3449251) (lf 7674593206973476683784) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 9329000506) (lf 936831191234117654) (lf 2483101701)) (node (lf 94569476931722) (lf 7379508371979579588652) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 918839884616663104) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 138000118136864) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 126452293746699) (lf 999906875724562464) (lf 385055)) (node (lf 3691421747) (lf 94565517049900) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 963882478899740748) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 1130517867088445482) (lf 3490077) (lf 3490077))) (node (node (lf 819742003734659206) (lf 85770363420700) (lf 7969903271426765963326) (lf 819742003734659206)) (node (lf 105565935485086) (lf 864791188308705334) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212113) (lf 125351842578522) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211601) (lf 630578716770140168) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 1008911876090232872) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1035927978309894198) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 1130522262853320712) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116978478823964700) (lf 855758700689211400) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 73735) (lf 1008916277022687304) (lf 8781415873493153955862) (lf 73735)) (node (lf 130303739125901) (lf 864785690750566444) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1026926275673751616) (lf 5839167571) (lf 5839167571)) (node (lf 1040497) (lf 134706147213344) (lf 1040497) (lf 1040497))) (node (node (lf 2214731789) (lf 136348771008632) (lf 7969786163542802956324) (lf 2214731789)) (node (lf 1482931) (lf 98963563167796) (lf 1482931) (lf 1482931)) (node (lf 123709622509769) (lf 963886876946251860) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195179) (lf 1130522265537675312) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 900814488306286632) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 7896071254737473241142) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1035951067114553440) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 6493929528659879837704) (lf 3473755) (lf 3473755))) (node (node (lf 55528894275589) (lf 1008918473160097832) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 105561572507706) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 1130511268005314572) (lf 16040902830) (lf 16040902830)) (node (lf 9060614184) (lf 8191264170624869285896) (lf 9060614184) (lf 9060614184)))) (node (node (node (lf 109960357789828) (lf 1026938371845161046) (lf 999881586957139990) (lf 109960357789828)) (node (lf 4228243499) (lf 7896125292435443646508) (lf 4228243499) (lf 4228243499)) (node (lf 186922882998340) (lf 8265096218100487585864) (lf 186922882998340) (lf 186922882998340)) (node (lf 3293443) (lf 1103500666968145956) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 792724798580326438) (lf 1812127763)) (node (lf 12819292311) (lf 8486421107193269551156) (lf 12819292311) (lf 12819292311)) (node (lf 15101305045) (lf 116556689129556) (lf 15101305045) (lf 15101305045)) (node (lf 3473717) (lf 1103492972534120516) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 954862082686615592) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 8486421108292781178934) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1117019159479009382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359083) (lf 882780298318970888) (lf 3359083) (lf 3359083))) (node (node (lf 56628540153895) (lf 1117010363385823272) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 117654858416186) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 1103478675795738646) (lf 2007219) (lf 2007219)) (node (lf 94566456066059) (lf 6272586616372495335436) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 1204359) (lf 100064618741814) (lf 1071933684510670860) (lf 1204359)) (node (lf 1400875) (lf 126450951569448) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 126452293746746) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 1130507970409906202) (lf 8523800663) (lf 8523800663))) (node (node (lf 112710479126669) (lf 123154363039840) (lf 999889283538255904) (lf 112710479126669)) (node (lf 62126769446953) (lf 8412724198492798189612) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917878962176150) (lf 1035937873914544200) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326223) (lf 1130525563401519142) (lf 3326223) (lf 3326223))) (node (node (lf 116560313417874) (lf 864776897476165660) (lf 8781505959779352690736) (lf 116560313417874)) (node (lf 69823350956091) (lf 1008905281033994292) (lf 69823350956091) (lf 69823350956091)) (node (lf 15034212510) (lf 1035945569153761366) (lf 15034212510) (lf 15034212510)) (node (lf 3227973) (lf 1130522267282505802) (lf 3227973) (lf 3227973))) (node (node (lf 6509830173) (lf 100063074762792) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 8486511180285328752694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1130500272620437512) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 6494019600652427411464) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 9329164346) (lf 6125057705276382412822) (lf 4630814725)) (node (lf 26941055131661) (lf 8486313016404165951532) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 8265105220901695832128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056429) (lf 138001460477984) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 9060728938) (lf 122052099489824) (lf 1187979)) (node (lf 12148170915) (lf 1116987274044571692) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1026932873683042380) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 1130534359763107882) (lf 3178789) (lf 3178789))) (node (node (lf 7896026205551422750854) (lf 9150620974244193681436) (lf 8781623061066245931070) (lf 7896026205551422750854)) (node (lf 4362592305) (lf 963870381587251254) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095064) (lf 1117019159478976602) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391829) (lf 6493884492663606050824) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 105560632983592) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 100064014762038) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826572574767) (lf 1130534357481406472) (lf 69826572574767) (lf 69826572574767)) (node (lf 94567328481320) (lf 882780298453483528) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1122439) (lf 109960223506504) (lf 855766397270605846) (lf 1122439)) (node (lf 130303739076749) (lf 94565114003500) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 1035933475868033088) (lf 6107586627) (lf 6107586627)) (node (lf 991329) (lf 1130496975964553252) (lf 991329) (lf 991329))) (node (node (lf 3288473609) (lf 1008892084880736284) (lf 7969876235535350530084) (lf 3288473609)) (node (lf 34638307680295) (lf 864790091615698996) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1008922872280514644) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391789) (lf 1103489673596534846) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897477251082) (lf 94564040146984) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 1117015860944175200) (lf 195719848542244) (lf 195719848542244)) (node (lf 3318163) (lf 7674521149379438624776) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 112157702848552) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 109958679560250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7583965233) (lf 1103496267310956556) (lf 7583965233) (lf 7583965233)) (node (lf 8456044555) (lf 8191327221019652587528) (lf 8456044555) (lf 8456044555)))) (node (node (node (lf 221195) (lf 117656804900950) (lf 8191327228716233981974) (lf 221195)) (node (lf 7449600047) (lf 7896161321232462676012) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 963880277460566088) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 1130534359360454692) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 7527091322972686172188) (lf 8191210143922015158310) (lf 1269907)) (node (lf 9076653868811560468630) (lf 8412670159695316156468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1026938369496268886) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 1103500669115629636) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 1026919677798285352) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 918834387998048310) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 136347495825514) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506539) (lf 999873890375434248) (lf 3506539) (lf 3506539))) (node (node (lf 88859811120685952419553286) (lf 126450683035688) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 126450683035706) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 1130511268676403222) (lf 2056419) (lf 2056419)) (node (lf 954862082686615563) (lf 8781388846397831544844) (lf 954862082686615563) (lf 954862082686615563)))))))
set_option maxRecDepth 524288 in
private def p36769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c75f8edd010209b48eb80cb02ee065c0c98f331c2639648f5805901c602f434c86730d8e48a47518a8723ee476c915c33b05ba0cca543c213150d48a68eb80cf0196485e0d9921585ea08123ddc7bb0d89475e72c9217019a475c9148dbea3af485c066921523ad48a68fd804b23e201c28cbc2a1232e07e2911c79d0d89485e8fd804b23e2485c8c58dbea3f747ec0639228a3f71bb490f8e590c7e47ec13392290326384c0a09222a4531bb490f9227850a48961a28336a44736fc910c04f234547ee6f386ed243e396406b91fb050a01f411d824d047239fc015802f00764834716816b012a1a2c33586ad24420cdc0cb819307de3ccc7098f2501ee13ac0ae52218dda0d1490fc63f04ca09a4044828b243547c6376863f017e030c0628337055647c4132921d84d2486e0da8238a3e31bb406180c5066e0aac76e833b23ce02fc11d80a101da03a41f58f2d1cb236fc79291fb05ea015c0418ea304de084c8f8517d87e210142018f191e0e3cb402e841f06960e9c3978f330a3e148c292848922f948663ce87208e5f107c02e8185017a1a5434c866b0ce61cd4392843b0a0a0e6a33ac79f0d2d001e0ae86af0d6219bc33a86970e5e02f400383dea3e71ac43c1872ea3df02f48f986b882c7021c0b14a95a3de05ac0428de68ddb1bb402f80cd1b7e485c72c46ed952a1bb476e8345066e030c15646ed83e63afc376823d1cfe08fc6f38a951cb248446df9217a42e064c90952178672485617b92138282384a908c04b241f03a4038520d831e473a54ac6ed03e63afc06280cf050a3b7411e823f1cfe379c0258a951cb22a1c8ebc1411c2646ce07e8136952b03140f98ebf0dda0a1476e823d1cfe08fc6f382f71c26012c72c8141150f01c46df47e18d461e0c36447bb8f3a1a02376c7bb150e1bb418091e9152a0ce2376ca87068a3b743dd86ed23ae46cc0f58e7f03a6083c3f08ea3152a482e17a8338952b1bb4062920a950f1eec90683368f772a1c3dd8a94a41b1bb406280cd24170a3c1428ea31dba084c1078dbf1cfe01140384a878c0217e40cb81931e66384c78c84a709222a1a904c7a30f112a5630085f9032e064c7998e131e32129c2488a9483e702240f9520788060faa477c6790d951eee32086010bf2030c06381970326063c7998e2d1cb2143c28484eb23de3c941f584a711de2a240ba84030a811bb630085f912da257c3dd86ed032e3ccc28784a712b91bb64b686ed0cb62552902c04100e11de63d087788f7303fc0b346ed8676259c4a987bf03e63afc11387b90f7a257c8fe83451cb23b748f880e31e5a47dc8f583db0dda3ccc792851f088e0faa3ddc7bb2407064c07e920185ee04da8ffc6cb017a19e434e41f3851608d20f5c1eb003207ca8fece5923f705dc0bc817b1c5a384c8fcc08723f1476e0d881f8a3af475c8f491daa3f304140b351f7854247d605e86e923e71e7434a51f181ce0a84374866b0d2a02f420f8f188ddb038c15086e90dda19ac33a86950d7602f48f58f330a3e14940d4816923de058c71651ef82d205ac6f391ed809202a28f5c42b1e3147a606580cd0671476e8ed91d723ce47ac14782851d463b748f4896b0caa25b28f4c21323d236fa8f5d1d723ce0ce40c98e131cb247a40a08dbea3d3476403851e78186031419c51e580c6478e14791df836608128edd1db23b2477c6df51e1832604da8efc63d1e62051c72c51db8b22475c19991df0c7a0c1c1a28f3103d23b7472c80210366476c03b8ea3042636fa8efc3331cfe18f41a28f311dba39648ed82151b7e477602f8076a3b71eec03b81471b7d475e8e8863d23ad476631f85ff0be201140238576a3af3cc417b8e13028639628eac01b005e07a28e8d1cd23a1474e02383c2a3a32afc32b8abaa39f021c0b351cd8caa0cd632e8abc86670cd40678332a38318441bc84fd090d06fe8e08702837b06f40df860a813f027c20d51cb82aa05b28e4c7950de71e8437951c7836e00c28e2c29f15511bf63d186fca38707dc88451c18f461bc28dfc45908e50bae09682ea8f1b1e342f647418d6a1aa63cb87408cff19fc35451bd80da12e47b0470b8eb21d8438551bb8e7a1d463d18750a37313ec0ba47498f461d228dbc6b50deb1e5c37a51b58cae2ab28d9caad0cae2aa28d8c02b005a15628d7c627096a46b60968492a35717fc2f9916884630a2c11851a9851208ca8d3c4ad08ae11c28d2c017005a0e228d1c05f01de01c28d0c05f233f0f4403b519d85b2040408d519b81fa046a8ccc11b005607ba8cbc6c50f3a1ba2387c79d0e1d06de0db81b90c15465604583eea3270b6c08d5191879a01ca8c7c10308d9463627c8416a317017c038518981fa04728c3c4f90835461602f9183879e01d28c0c5ad0c9145fe02f83c900e945f61cd843b22f71c843ce8734a2f30a1c2ea43e981160fa2252c5f909422fda24fc4a50bfa127a8bbc5370c9145d6061851ea2e736bc2758dbaa2e3022c1aa91708787017c07883c300e545c61ff83e8a2df079c0f08030a2db16b48b5c6010bea45a62808648a2cf0a3411a51658f2a1d963d08764a2c718042fa85ad22c313e4324515f87b213d28aec44901a145062328467006116e62db85b9017943fe8a091350af643fa8adc1bb051208328acc50508ba13ba8abc1f7042d32f621a84391979) (ReplayFast.packedGroup 6 0x17fc2fc858923ae468404583ef07d6006c1aa920f083546867028f1d252a1774510820f028639cc78f80452341475e02f80f1079e01e255ac6010bf2108c217842d1e2a3c340cb85230a3e14e425148f1885a108c94f92148cdf490c376919f25524b04337842d1b5519be376919f2552490c96080e300b609cc00391d71b36020405e92bd0d2e1a6433786730dae1b1c91588f1053617fc2fc8dab0b1215ec55a48f18bfe17e46d5857b0b1223c2915c1b10102016c139823b243e08b42cf8daf1b56481c2bd9245245608028ebc089051608d411c823b243e094c01581ab256248348eb807f1b194b0607182132582022414582350472487c010802b005e483496192bb00fe4b260a08de8a587108c214842f07de3c7479080ed032e0342960d2c325824b1e21692c58282380a961c081257d4b0610980e3257a4afe0a08df4a57b016c13980bd0d3219cc36386950cd61ba40d8926123b6475c2bc82dd245e0ccc514833b0b760a9a921d19f00b61bb413980070bfe17e4921929d1b22084c2c48e47085a15ec3ea8a1f14464aec2da8e37245e0a8a95dc089051608d411c823b0356475a95cc3eb253e0fc401a8096a56f06c42bd8200a56b016c8ed81ff0af63ac2959c7910d8d4ac610782131b294abe121823f1cbd490e02f805b04e6010c03880c3018a03a40788337243e3714726833b03e601f4921823f1c6d4ab63c88684a55701848d9519fa33e4aa60309202a33f001c6f98e350282050c6cc8e9b00be010c8cf52a78b3e3a4a952c42d1d1d492602c80bd249204ba951c2cb037e0c5a950c7a30e052a1e06f80d9150e481c6c3529f81160fac6ed84031e194a7607180df1b214a6e62d924d0b76318a94cc17b0302385294bc23d1b8d4a56749857b1e1148de91b8098a3eb1e7c34642a3a3ea0a8a949ce97240e372a948c2dd23b54a3e70c928d8af6388a945c65518454a262af92098bda48243b152878c9a3512942c5bb0b663512941c0ed2503012c054527f8f3e1b5a923d2470d8d496602d9260956b49646ba4aaf8b6a3502478caaf156a16d4478527d82f205ac05e809724f71a543ce868aa4f3021402080a8a4ef307c2da8c18a4eb0184939c04300e54856214842d1e1119ee39480bd0cf61a7a33cc6c50d9619ac33c86810e4e4852938c67324df1a6405e526d817a1a5434c866b0ce61a043929215a42a01ba935c0bd073a1a64934c7910e49499e365875f0e4d499602d805d1d1d498e0d58238a4c306c40fd525f9d9649762bd925b869e0e8a903c085240d49661118c1aa4af15ec1ce5255851608e2929c42d1d952ade2cf834f09d60f92478cab1156e170455e4007800e23c4376525181ea03dc9068e1aa49f289411189aca30b01148c2524381ce108c9215241a48202f2922d245084636ca91fc095054248de34692178f3e1baa8fdc04300e123c690f81f3051e018c32082f50666479c19c82050676031c0bb8197031e006401781ab036605d41f7921723f638ec70e8dd11cc63a9c76c8ecf02d613ac12088f0a3f7016491b91fb247a08f411f8dc6a3f70164739923f23f548de32081751b9a397c70d8e371d6a3af4121816b09d623c290bc193018e07cc91b8df4800f0a3c0319217000d49366338c610b823172925c9bd138216d44df52498d42491e3c88698a48b09cc5438db3248702f42ee92418d3a0a94377c6790ddd48e60388d8ca42b00141ce51f380fe020470d4a8781ce037c6d94007800e0f8a33ec491025d0f8e14780632429001e31f828f010a48d413186ed003200ac017920d0cfa48ec0618177032e02b405483ef07e205a40038193150d001e015920d0356006431f828f246a098c031808104f248e402c8007247e387476c8ecf01ee10bc275859f07c647cc0ae46b18f061ac291fc215047a48f40388daea47b09e404084290b3e2a6411686d70cde1a5c05e80e31c2a13ac72a40079cc6385c7188e7b1ce603dc0718006a4770a3c90552398c7e0a3c91a8263241648de015920d005e065c0c983ef1bf237c46f48e051c1e08f42cf84eb15312a1e5438df48cfb1bb417a867ca45f088c4d885c113511fb64b3896d0b82259233ec02b241a00bc00c863f051e021491a826303ea0c6c19991e706720cec05680a902ee065c0c983f102d20fbc33e8df91bea37b47078df11bd23814139808101c610bc275823d0fda47da33ec63f04c6016454391fb0b3e19f44ce51fb84f202047678e731c923c8411e80e3085e47da33ec59f12ce26ac5008a290576188417486ff0cfa1c1418b84eb1cf608f476c4a879c6e3a9c70d8ebd1d6a038c139807f01ee001e21784eb000d1bb631f86ed23f6021454391f1051e48bc1319235837608e2918c04100e948be8fe91f0a453074c68551fd868a0bd419951f1950e39fc8fd91f11d4647f4108922ea3fb47f4914519785ba0cec8cb52299d4648a476e82852462489437691fb049e3afc13a808100b6065c79991eb017a1a6433986c723b60b74919c345066548c68fd8e5923e20374917cdbf0082462a914ca871cfe3a8c0d691fb010a1bb411d863f052e098c145823900564834716807f2452475c0718e58a45b127409c5229851647ec0428239004247c48f580d1032e3cca8ebc26f00b602f48fb8699067619cc19986c705ba07e2543d1fb23e21bb411d825304b2)) (q (ReplayFast.packedGroup 6 0x443af8676903b4b7456346d385060812286c6f7094b1e1c36943239086129440e92f325f60c6c41a808725ba4b6c07f8165239e05a4067817703222d84191850d028239545278bbb0ca6478c72c4a4f8bf21804192812d094e34a2286d2f325f60c6c1a3863f1b0e14341718d9909b648d46ca8d9b04ce0904527450d9b764bcc97d831b1776194c8f18dbe864717e43008dc11bda383c6c5807d01ae015c19184a7171a0c946944323a5e60c8c5dd850f172d0c8e19183251a8a141428691efa3de06a2945c7830d35491691c8ded028e362a91cc14502863642728ce0d1ca205046db48bf891a14ac687481d917e0c9440e483590864bcc97d831b106a37a49018d8d00be010c03880ef068d480e0a08e14a3d318f41864b618186032c8fd48359086018407e81370276033c0618177032a38ac41a88bd0ba638b245ece15091201844c1864104fe194c21788c1117a3574297819f034a389c4a380bd02ea1a647118049240e1e449078e250e4a36341a7806d073520d6715884325e64bec18d89830c8214fc8f184d71c5a01e43298d8d00da328a252c84325e64bec18d8c25106a12945b08de901fa04dc0ca8e2b0ca638b48f1c34717ef0a1c2e94b61a5ba1294612884301fe473c0678ac78322383c32988458ba6384a252c843184a4bcc97d84a5060e4a2a26dc28323bd12965a4812d17ee210c41a92f325f60c6c4c184a5061a38541a38143028238a46c684db01de01e2252cb49025a2fdc09288351802309430080ff239e030c0c884a5061a136c26c8bdd00f2302c03685091b75210e4218845158e26f470f81251802309430080ff239e0644777850f0a122fdc2528c0b09b20c3256ac20f1ccd2b1e421884515aa20d441b89830c7e4b349198e1d158e385c0e7820f0fda3864131828f24692b1e96692331c3a479c8f1804f1c32084c91c4845908620d441b930c90874bdc4218845259a2d841a289831c2a2b1c1499245233d2b1e8f38b97177620742fc8601259e0ce46f481971c56143c2848b8d1742128426b807925d521164218703108a2b1a381c2b9062e1c0c3d18adf8de20b32421d2f70576210c0e391e905b64a8c56f51e99306480c1a291e906720a4c8cf92cd248b38741098d8d248a19aa8f4d20323d2479c0c781931c2a4c2c6f45203937a387c71f91a10196030c0a091fb1b45210e97b8983260e210c42292cd23d20d1490192991c2e3874107866b1c320a4c2c2820a908b387c04380ff239e032c98648438666211442193091c3d1d4e3d08752a60f4c1c31082bb1306195498783170e061c1c3d187970de21c0416582e903a607dc98886571afd4c4632b8d750b1635aa987d307165b195c5965307a60e4ba69748d82a61b4c2470f91e724063854985c14123f63632984c0ff259a05948e789bd0226030c71f80710282368a983c2bb25ee318c18b87030f461bc418382cd165d4bde97b833b066626f40928e1f0bf2180418793070a0604b432d8d29094213643338d5ca60f021c777930583221ee296cc69d017926f670f92dd1bf9260e4d58a2913060c7c19289bd133a0c1496c5203a4064c069668de8930728a432d89828e7f1e8439f4983930626f296cc655144d260e4d592d90e064c043d18a270de20c1c4c1930385720b32980c65514514bfe6d192fd81de47ea96cc9ab14524b6418b899d05720c044c152f984723aa2979c33b25f24bcc61252fba5f22f4a527ca4f14bd2ae670c8e1f0c0617e46f482ff05c64be45a44a4f95720c9452752f9a5f20c741928c62a5f32eec18f8b60a5ef196c5dd52f58cca3602979c32116914bc611786d90f221b1c977d26125db15e42e752eb82823632974c65d1b014b9e15c82caa5cb4a7c77352e39dce10a477852df810e4b7a970c18f06714b7e11b82350056033c8e752dd831a47e296dc08701fe05c40b252d985760c9418b52d79c36167c7125173a2e63632289c1570a2638aa96ac5850ba14b4e24892d181ee4922928c26d04de3a0233ec0591d7a3ac492881890cf91fb63f682972582467a967c19305ee0ce2966c0ff241947b606180c723d94806030819324014b2e95f8e36a5870b6c0f447ed8fda4b0614985d2a55f468492147ed9cd61fb4922817723414a5e724817b1c09491602f8177248a005c9009242a48b017c92182f723ce01c254cc2b925451fb673581770fda2a644b38a5f0426055c6c691a181fe473a3f6ce6b0dda07cc91e87ed2486021c8d05243a53237a40bc8dec8fdb1bb4735817703ea17fc2fc91f9248605e43f68d90a48707d42ff85f90fda363291ec1771c6e05e40bd8e1b23f237d28d0c1f50bfe17e42cf91a10fdb084c2c487eca34305dc6c58daf03020fbc6c6802d239d39ae14b866a956b016c34d86c9017a17241004673845a19be05e86750dad19ae376919f2552016c13980070bfe17e492180e30cde2ad48d08083017a1a54335868b0b1219cc0198041008a011c90f81f324561fb41078dc71cd60fdc04c522ba55e4a5c6e64673800e17e42ff92430cde1bb48cf92a9156a468402d80e304e6020c05e85890d3219cc363805f0c7e18042f8807100ee030c06291e701d20cdc16e921f060a0c040f983d10b2a0f2425185770a4607a401581ab241a08042bd8eb11bb608fc91e51a18cde490c954805f233e001c37686410c7e) (q (ReplayFast.packedGroup 6 0x205c8f5533984fe3afa99bc59f18154cd619e82a6a4c74c1c4128e5ea3bf05047244825819e032c8ef420d8b86053c2838191031e4b740bb80571be637b46fe8e0f260e03749948df5010209dc05e86990f221c9441282dd041a38142cf9262841b033c06580c700ae0fbc701802f06920d541068dff0af24cb61d5839ca64f15e41034825a5ba06447079329031e37f42e18df3260e37d413b8ded01ba05dc02b8081017a1a6c3c18713104a37e419e832b0ca6498e40b8e12904b4b740c88e0f2652063c6fe85c31be64c1c6fa82771bda03740bb8057010202f434d87830e26033c06588251be206cc10392630b0a384a96ac52f087d498e0bb80c3019e194c195920386760aca412d2dd0322383c994818f1bfa170c6f993071bea09dc6f680dd02ee015c04080bd0d361e0c389814f0a0e030c06780c70c7e071c40b8e130ca6167c1958e0506760fac1f782ad005a099c0538164902f033c96a45c3829e141c0c8818f25ba05dc06780c700ae180c2fc81f505fe20942e18ded1bfa383c06e827b2652205c99692db017a370434a8699006a1e743c8868b0d8e20741088df1260237d40d880ff040205942bc81690bae025470982230ca62d3a40ec0cf018e476c0fc92631be9205e96e818f0b8637f413d8ded01ba209430185f903ea0bfc0a7850700ae0d1c6fc8213067a205c40e45c380ca170c90180dd253a38ea901c5c32406084c0a08e3aa40720940c88177018e015c993827b0282395496d80ff1b8a059403e816926661b2c3af9202a667033c06391db03f2498c71b45c38322170c992c1411ca934a621791ea8b87170c993882525ba063c30185f903ea0bfc0a08d291345491e92381fe9a53033c694471597360c7c5a045c3819e030c15982111aba20940c88177019e031c02b833b264e09ec2e193251cbe39ec98582391b8e06ac2e9807d0e2a39fc329832aa64b06449808ebd260205dc06180cf0562174c12c8ebf1b9a10bc329807d017a0cac34d87830e25478e71b93011c61357606180cf01ba03547188d5d1b89170e13d8825029e141c0c88177019e015c2e187830e260cac0a091e2904b4c9441253318186033c1594825829e141c0c792dd00ae37b46fe80dd04f64cc41a392f304260cf440e8825064a213240ed2dd1bda063c6fe833d0322383c9948177019e47dc11d92df1bea088c40e8bd6a6634b740c88e0f2652063c6fe827b1bda03740a7850702ee033c0638057265a02f434a879d0d164b6c6e0803501fe05940b48097012a0fc411d83eb25be38146fa859f10894cbe19d823b05594cb6040807d1bea4cae9858dc0a65310ac7015325831e0b8c9925327831e4c960a08e3ea647109c05e52f39d860b8c6fc45c384ea06c4040869b0d9202f410085790b86175c8f58f32a4374bcc5e94675802202f433a866c8db71d7c36d4e639cc63a9c044921aa6430d1c188531f85ee48ca98ec2db06191c5638887150f221d7c363869d040202f42bc842f22f247aa98bd3171c594c060da9300a6370a042e9531987de39ca98bc3131d7d1c7e3c8871ea62b06d4132531385023a02394c7170e514c460a08e34a61f05e471a530d868a0aca985c085049e08d293dd27b01794c2675383131d854c1e0448834a6030224126823687c706cc1f14e51a48a394297bc6551ae14bae31b830ca3c303f403091e0a5934ab434752a3862608aa94cc45d0a0a13c2940c5051aa548d603184da972f063c14283369573020411549bda51602f24c1c283055a030c8d048bd85320a6c63046bd850208e2283c0570cd64b74043832305ba260c30185f9117a0cec55c80cf02ee063c0c882ff246a01a45cb8d4511824a040a089bd1c1e37d407f827702ca0cac0b487150ebe1a7435e80bd0a0e06a2940c057010e38fc72a8e3704ee0cac07f871502ca1d7c0b492038d3a1a4c05e8421084e10ac95c8e48972f063c0c880cf172e38fc8f1ce551a53194c605c5d31cb12e5e0c780cf028220744de4ab9a34219aa382c7a10e0922f633583231306019496e80870c0617e431f92451ca2250c55c8141260237e496d80ff05fe059c14180c3246a0ab413381c711792ae696e80870c0617e471d92cd01fe0bfc0b382831571250e03292451ca2085445e8d291c6122f60a08d291be119ae1918983117a387470a866b1b1a084c70c82f9259119ae70a88bd1c3a190402f804300e2483c06280f102ea174c7138e2d0bba250c0ce819b18c219ac1a345d18b0a0a442e848bd917a22fe02f92fc917b363445f8345172e387c45f83231306018407e8c0b019e0a0c14381391c3238b418082111c2a385c0a3817d009e38a4090849909a222f47154c0b917e03f419189830c82302c70c83010422385c027811b02ea03ac6aec259056122fe4c188bf172e302c70c82111c2e34a616d863d0621302e17c8322972f480c6f44ab981860aca45fcab91c5219042fc8601050a385419b8193032e37a471584a10a7e22fa55cc9830c8217c43008e1f18162e5c70c8ab9042209ec07e8e1705b6013c090811b090e05a42b981eb03de08ec12c824d0356370c70d91f301aa00d41168095189f1b6c3af8692981738a432080f31c4e38542a285331816357418f8c4e972f0a0c1594ac781d609641564a4f8cae318a421c08501d60964940483583760a2411c46778db6) (ReplayFast.packedGroup 6 0x1d740338d5d250e38d471f8e491c6e478c32984eb0472084428c802b2666122416e813aa50f10bc40e817700ae01fc05e86990f221c940338d5d0d361e0c3ae86950f3a1a2c3518193019e031c94393110ca64b1c2758eb5046a4c2c11d93371bb94c4603f80cf018e3aa411a930b04764cdc6ea52c782ee1454758820d019e19049858175033e24da943c42f103a05dc02b807f017a1a643c8872500ce357434d87830eba1a8c0c985ff0bf216249438e871d2614c632984eb0a621452943c42f02ee015c03f80bd0d321e4436386950f3a1a2c06780c70af647fc11c823526164c040d5823b03f6084499b8dc6a3ff3aa475a865309d635026aec0cf018e015c1f7802f06920d5411c8ead1d0237fc7584067885e20740bb805700fe02f434d87830e261a643c886c70e4a1a543ce868b0d46064c06385ff0bf2302c1f583ef0b120fc41a48d5d06aa10c490391ff24ae019c6ed816b2571495e03f8e8b1b9600e40b5809680cf01fc02b857b24c20e7403383ab24fa375a8ffc0571c6a391c7218dff8af64cb26aec0c70d46064c217817700ae01fc05e869b0f061c4c60583ef06921a643c887251aba38d47268e47075e495a6aec5b90d4619042a080c7032610bc0bb805700fe02f434d87830e26302c1f583f10d2a1e7439a868b1aba194c1898329183e303c0d0852f257215ec74b4d5d9dd63b9429783af0875302e0bb86a5108a302c77348458ca60c4c1a083288d4b1a9471f481d8d46064c2dc820d019e037406f80d501c2385471f8e551cb238ec6e28e4d2616481c71b86a59c920c4c2cf84eb18011a8e2dc86a3041a05dc06780c700ae37a46f98e0f00fe1a9499488451bea08e40da8df104224d04709827d103a2ad406f80d5265637e255ad1ff03f5211635180cf108a1a8c6f982750b72383c994820d1bd22ad47028c0b89d6167c9434ab5841a37a403f8177018e015c1f78e0306920d542bd8dff07560e7439287910d3202f406e8dec8b731a8c10686030bf2065c0ca82ff1bfa37a46f985b9042608446fc8df1260237d418993411c262ad40fb8b4f0b822d2255ac6a3032a37cc2dc82131bf24d041068de9032e37f41088df1260237d41898d5d156a302c60f4d5d8bfe17e42c48c18981706543518df30b72084c6fc93411c2608346f481971bfa08446f893011bea0c4c55a85b518352ad62ff85f90b1116e635181951be6065c6fe8ded019e16e442286a5041a37a403f827b01ba05dc02b8ab50d961d7c34e92c701792ad613d81f9063a0c844d845b98d4606546f986a5032e37f413d80cf00ae16e40fd85790bae384c40ec57b1c051a9606780c7035606c411c8df48b73015c3518195032e37f41068de91be637b406e86a500fe09ec30185f905fe05dc06786cb0d8a1d7c3ce869d0dd220749798347054e4bec2dc8844903b06543518ded01ba08346f4807f1be6065c6fe827b02ee015c365875f0d3a02f436387910e221b6434980cf103a37d40d88313065208bc2e28844903b08340ca8de900fe37b406e80cf018e08d4985823b266e3702352c07f04f605dc06780c7103a1b2c363875f0f221a7438880bd064e0c4c6fa8239005e0fbc702842910891a8e0bb80cf00ae180c2fc812502824c449a686a5063609ec17182ff156a357460580d526b21a8c9998dc50d8e4c2c3c88e370e224d0a9acc31b024a08340cc4c0b82ee0b8c13d8ab51aba01fc067805726661b2c3af869d017a302c9abc42d1c8d1a8e6ae831b068e1a8a9a7c23b046935761068e14956b083470a821104260b8c13d8177019e015c03f8e3b1aba478c0d88313169e0c9c38887130f221e0c3638ab504024cec72c46a582821a9471f530d8b3e3aa294dc27d00ae037c05e86950d321e743c886e90d8e0a9c0fd85b30af24a6a352c14126a23954988820d1c2a4c34352820d1c2a01fc0bb80cf068a38ec06f8c0b1c7610bc95d92bd1c6d4c3606180cf04264c3471d534d828208349a69351269e38529a8c1971c7d4d3e19d93110282030c067934f02824d3472a833b0d4a38fa3c5c7a10f1617b2352d3110282033c19982dd0d4a09f460546a580ae03dc0bb93330d961d7c352812f0922391a9a6c33b26220504092820d0c0617e418d82e305fe4d3470a86a326a24d564d19353863e262a9a8c0c3019e084c1598ed88d470b8c13d812500ca1a8c72846c9847608aa351c0f700fe05dc06180cf00ae391c9a98e4d0a721474244812f0d461e0c3649350a6a705dc06180cf00ae038420f80bd0d321e443639351a6664d3e10982b31c754d3618d8125041a140c0cc47158e2a4d2e18e8321180d2d665ac8c4b064a2f2a8c9c04f23254d2611d91eca68f2edc2da8bb2a6870c4c1935341819e174a97cc0cf018e06ac0d892f8a67b1224292851ca66f00d499b533b8af2175a99bc16b0129170e75f93011cfd08362e1820d262208340c892dd260e4cf49a0933b266d4d0632085f90c02020403e80831c6e373475a8eb1240e124425385411d6e14bc43a5337a60e083499b81411c6d4cde106818f02ee031c02b9337028238fc9a18277006a03fc05e81650d2a05a43ce868b012a08ec12093411c614cde06a9336a68b09dc1368ec2a6874b6c6e25337829e141c06780dd01c239346e29207266e39229a0c1b3267f013c961533d841a0644992533b885e)))) (q (q (ReplayFast.packedGroup 6 0x23d62988067019e032c06386410c7e03f46eb811d0906492c17c88f50829492e06180c707d602ac6ee84eb1bc5375e033930723d6493c4a185b7041a47cc0bb80c3019e032c02880491b9a4c9c6eb520380ce4c1c8f5924f0636250c2db820d23e605dc06180cf0196031c72c8e371caa4c9c3528e4306aa0fba193c067260e493c0bb80c3019e032c0d983268a630834033930723e6250c0bb805723d6493c05e869b0f061d74925931124063afc75a85311c6d480e8f5924b26220834033930723e6250c0bb8057249e02f434b879f0dae0c4c901822b04764cb2901d1eb24964c44189820d00ce4c1c8f9894302ee015c92780bd0d361e0c38985b70186033c06581ab260e493c193c20505ba480c193532d8b6e4cae06180cf05614ca61068067260e47cc4a1817700ae47ac92780bd0d361e0c38986990f221c942db80c3019e032c1ce857904160ab416e833b064d4c9e02b80bd0d361e0c38986990f221c9434b879f0dae0eac1a5839d0af2081c10581ab05ba08ac9978326a6330cec156531180ce4c1c10692f98a0e4b9696b8e2ca57f167c1f24531a4da14c475e526d80ce4c1c95f52638ca613ac49b524f84ee4ce2925c94323d60834033930723e605dc06780cb018e015c1f583ef07fe481c1f8924b1d7e3ab413f92130179492e4a1820d00ce4c1c8f98177019e032c02b8277017a484c7108dd7006a49f472152138d321e443928349005e015c1d593270739250e8f5842d08563ccc0ca92131cb1205e1f78eb48b6f019c2db89431d86205c003494380ce16dc4a19253102e3b72486c16b1219318e2cf864f18490f7613b8313001a003c0b083dd045d250e1068067260e47cc2db8ea704ee05dc02b80bd0d361e0c389820d0b6e38740338177019e032c06388171dba38ec4a18ed9032a05046fc4943a60e3a9c13b83130ca6301c19684eb05ba3b3c47ac3ef005e08122dbc067102e16da412c05724d916de2db8067000e38fc47a8067260e001c8f485b7041a47cc0bb80571cb24d5c05e86991c2a38dc1a3879106262f5c5e987250b3e209247ac0670b6e001c19f8e3e904b4d5c06380570b8239241f78e4706920d541ce83ab1c8516f632d8d448b6f019c98380cf018e18fc2e98007068e23d492585b7067a0a7c7788ea90b7a00bc0d983ef04c63b9c2cf89668b7b019c06780cb040a0be497c45b780ce033c2e98007068e23d4925930723d2083431f85bd0b6e38b475f928704c606cc03380cf0196081417c92128b6f0834033930723e605dc06780cb018e015c2db91f7042a2094102926325f600bc0d9859f2631209603382f9128516f61068067260e47cc0bb80571de216dc41291f68b6f16dc2de8c62a497033c2e9829d0536493c9258ef0a49f0a6c14e89a505360a7406785d3041a019c983924b262d23d603380cf0ba6001c1a3930711ea493c6338bd518c2088c75f8ea90ca63af495fc195257d493e983833d0532493c75448f580ce4c1c06785d3000e47a41a3820d02ee015c320863f26220cf49728e1f011a05ac0ba826511e94c468f9924118ce2f5463085c5262e3bc2972c33d1de24c442118429085a4b92988c33d041a019c98391f302ee015c1518825842a209497cc1411bf9485690a8f19084a3c92963ceef032a37f294dc69501794a369038ee6a50f0cf41898a56904b209473351eb902e019a412c2f9104947a69a282711d51478e05e82a30d2a1e7437493351d5208f47334067819e174c0334d5d862614bc5e64a95a3e6386c0d88ab4903b10ac71146bf86262ff2351c42b1dc9019e351819300ce16e62dc827d04fe3a1a2dccea304f63bc2033c81d0d46064c2dc820d02ee033c063805700ce3a8c7168e591de23ccc8f5807f017a1a5434c879d0f221afc3638a951d7e08e411a81ab036a08ec73f8211006e07e40ec814705ba0b248f48f30952b0834716807f02ee015c8f580bd0d2e1e7c36b86af0186031c18981b1045608ec54a815b02be003400084eb1e4a0fac1f78f1907e20d5493e8f071bce0eac903872f1e59019e40e86a3032616e410680671d3e3bbc7158d5d1d7a0c4c8f1842d1e29478e6ae8ebd03620834715807f02ee031c02b80bd0d2e1a643cf87910dae1c94117859f1e420fbc78a834906aa15ec9968f029abb0834715807f02ee033c0638057047200bc0d581b507de39ec790821108522ad42bd8f1480cf2074351819302ee015c21791e3068e019c943807f017a1a643c887251aba4a3471a8e871d263a14329929aa51b033c963928d0426084473152c783260d1c06780c7035606b497c82391cc6194c71b8eb525370cf42758c4aa51b10bc0bb805700fe02f434c87910d8e064c1a38ab503f215ec16e8ee50ca64a3494d8e4909d61c52946c65325360cf49468714a53701fc2178c4b25364a362758ecea50f1a8c0c98347085e08340bb80cf018e386470f8e151c3a386c3298213067a08e442681ab2535019e351819323c60d1c217820d02ee02040338e191c3e385470e81b104260cf494d51e3885e20741068177018e015c8f185071c324a1c8f992d7017a0fbc34c928f1c460d241aa87911c421c949965287841a05dc06780c700ae08e498593010356370c70b807d04224a3455a51e3885e2074351819302ee033c06580c700ae01fc05e86990d361e443c187250d8e) (ReplayFast.packedGroup 6 0x144610981b10b9e15e40fd8ab50d8e14443c88c290db21c44115829d065105662e9829304d6032427581591dca3b9c775932f87d60fbc1f88349258d05662e98291050e09ac06484eb030a01fc0ac932f07d60fbc1f8834906aa4bb499953498756083610680bca6731cd421e5333830a01fc9998e971da63c3477e821301be10ac99bc3ab10494cce0c2807f00ae038421092c71d1e3b2c0d8821315694cbe02b8f1d1d9e3a4c07084210362084c994d2ed15694c6619f82a682b3174c14680cd030a056240bc0890472008440b52c39d9e3ad418d863f01da39241a391df9bba09944a1c23f250d205e31f8089046a08e406881b526511cbe21080e100ae0ebc21f850507411a8e1cd8225891204e20acd2c31d6100760ac894302aa055c03f8057003a089421885d304d60a1c149828d0a623aa43518ec301aa00d411f927b01291a3601180d0844b007403f86410c7e089404583eb07de0fc41a48355083602342e9826b052614c43978ee48ce308f43f6422589d605648ef85b6803b13ac18993190042007401180cd0472205a0acc159044a4ccc777422586264b1475e415980c24c640ac92c11dc90566030931909d605640aa815700fe015c215932f266e10c496085311dce035401a808b07d60fbc1f88349012e1a3c34687910f3e19c434b8011044a02f299bc4eb00c24c64320863f266e022c1f583ef07e20d241aa841b011a174c1358293258e14c299bd3331dcd4cbe99793271d524cce14992cea65f3ad4773828b259d4c661899319265b4b14758532981da09a2993c089051a4c9611c802f07dd4c661898157258710ac275807f00ae4b0c21892c51d6a38dc05a808b07d6037401a83f124fa4c4613585d2a58b0a342e952c3885613ac03f80670c8218fc961808b07d60fbc1f8802f06920d5420d808d258a4b1c05a828d04714b1e03f872f81c20ebc39752c584d609c4068823901d63a9a961c0571c923ad478e80dd011220d41468239075e3a4c0da827b1ce60c9e05e8211006e083634c92ad00dd019e067820d064e035407080671b86389c90385d326214a3679984911c25390e30085f9094e3aa46fa8ebd1d7e12443298d088d4b378c9038f288cef379c9038f2c8a633bbc7758dd509d64a3205acebd1b9a3adc27592071d69019e19380df01ba019c71d91fd064e037406a8dc501c239349038e4900ce4c1c71b93411cb2167c71f80b506260d346008e4307ae10345f340b5864e037406a8dc501c239349038e4900ce4c1c71b93411cb2167c06f8e3b016a08348f98e3f0d4a0c4c72a81951bda03dc2988e310366096402592c28a63015c01b81af0cee08ba193c20d064e14c4711526d9c263bc407b924b86260582901cf191c8e4854211816b253d47b634f80bc98c70c4c63145b79c1e13ac70245318a6206542db51eba3d609dc77251eba60e3ac28c4c7910ce12ade9278ab692874c9470745318a6216de19392c51c8d14c6033832712864c1c758820d23e605dc02b81931dca0c4c13b80bd0a621a5c3cf86af0dae47ac0ad800b045608ec78a820d00ce4c1c8f9817700ae02f434d87830e260c9c2db80c3019e3c6432993190651250e06785d31a523c52298c067260e0c9c75881931dca09dc10691f302ee015c05e869b0f061c4c8f58f151dca09dc1898f190ca60ca40ce8e46864f0834033930723e605dc02b91eb12860c9c7168e1b0a6209e405e4e5f8b6a300a55bcea904f23bc2193c327156e140c0cb935102824b1a55bcab70b6e019c10691fd03312ade193894323d60834033930723e605dc02b812503264b1c7548ef104f202f434b879f0e5a397c55b8ee69cbf0834033930723e6250c0bb8057064e47ac7788ea904f202f406780cb018e375e1f7921306aa3b82193c94323d60834033930723e605dc02b924f017a0c9c298c94323d6019c10680cf0196031c98883ef24260d5471043278a620834033930723e6250c0bb805723d6493c05e869b0f061d741938ebf1d6e38dc6eb926d1d7a194c2978514864f0c9c1068067260e47cc4a1817700ae47ac92780bd0d2e1e7c36b86af0b6e030c067831302b6002c115823b0561378624184e89baf14c41068067260e47cc4a1817700ae47ac92780bd0d2a1e7439a80c71d6e38dc1d7926d1d7a13ac2978eb508761b261f883ea864f1b240b48531041a019c98391f3128605dc02b91eb249e02f434d87830e261a5c3cf86d70d5e16dc06180c71cbe0c4c1938161231200340058dd7045608ec0549329075e378272fc1690a620834033930723e6250c0bb805723d6493c05e86950f3a1cd406180c71d6e38dc1d7816b1b9a012405583f1033e10ea364c169041a019c98391f3128605dc02b91eb249e02f434d87830e261a5c3cf86d70b6e055419391890d92000c01b8e5f1b8e4d2411548f587e210ea364c067260e08348f991eb249e250c0bb8057017a1a5c3cf86d702aa16dc34d87830e260c9c8c4816911ea06541068067260e47cc8f681411b8a38dc3648e30a3db37d46e08df10d9347b40d786c8a31305ac71b8e31035e090411548f5a3d6250c1068067260e47cc0bb8057249e02f4298815502a605a434b879f0dae19b418d80cb018e19042f8863f0c020664901816b01fa375c47a924b2312121c1b983ef0062105c0d591ed002208ec1a7822b1d69)) (q (ReplayFast.packedGroup 6 0x9e402b80bd0d321e4436387250d2a1e7439a85f902b217fc2c480670c8224ec99b934925e2307c61285b326a22116723854110894d461d7857b25aa38d2978c07f030a09e402b80bd02aa4bc4997534980ce02d49128ee4a66f4b3c78652f18d2a1e7435c806725e24b1e963852f1c8d4cbe03392251d0d4bc634e875f0f0a09e42bd935e9277022c49d52cf84f2019c02b8e971dd606c42bd833905ba0802963cee5066e0cec0d48e469de300742fc81590bfe162404d818500fe0c4c77892c38ca64b0a938c35501d6106a778cef101aa038433b4ef19d4606c413b85f90bfe16240458d2900ae02f434a86970d321a6c3ce879f0f221e0c34087350dae1c94389822b1de23b74909823f06aa379c20283ec9de33c640458d2900ce20f405a8f2d127703cc346c68d07dd02d602b83af016920f660f832d03ee26c205ac08b0a1e14241cd843b06920fc41f6409b80ce026c05a93071d520a3c19c82fd259502d600e809b0a2e05640458d29030a01fc05a883d04d60a2c14083ef1dca3a1c76183550af6037c10993371dc120f605a81590d43022c992467d8b6a16ec93b81551275145e3768ef0816b026c0ac801d1a52061403f80571d7e3a04754827d0a2e4c6493880b48a2f007475f8e8104fa026c7548eb102b2022c14283eb07de0fc41a48355258e4d2205ac6a100ce0ce416e867d259e37d204dc15901160074694818500fe015c31f851704d60fac1f783f1005e006c1a4835501364c1c1418eb11d5a3a9c96380390756037c05a80bd011a1a54132879d0d161c6c04c836b2456156c0f6409b82b2022c28b83ef005e09ac41e8281046e026c8d9c0df01c21b669a892071da5026e11d801d0bf205642ff858901160fbc1aa83eb1a52061403f8057017a1a543ce86812426194c8d98431240e4b0c03f8057017a1a543ce868b01160fac1f8815501364ae46e58dd10af61b628d9c6410c7e106c05392f12365484e02b8ea31e323b74783821300720eac037483d82b2022c28b83ef06920fac1f8826b003a3ac475f92c7107a035405a451782b2022c00e8d29030a01fc02b93190a2e018c9838eb1249e02f499791711d5a484c1f7532fa60e493c045932f1d6d4d7e2ec85cca633022c03380d301aa038405a82390042034228bc01d063616e40ac808b1a52061403f8057017a1a543ce868b0a2e4c9441e52f182aa4b0e6128c1f0b6630a2905c035013146ce4a589470b66250241ec653003a34a403f8185063616e402b80bd0d3a1d7c3c286950f3a1a2c2fc81590bfe16240458eb11d0215ec60f85cd02aa176405a80350d92025a28bc08b00fe019c75f8235047208ec01781b507da39fc1f8917d006e02646f3415989d60074694818500fe3c940ac883d1d6a145c773828f050a4bc49af451789d620f475a815904d600747928d29030a01fc02b83130ca6145c1418ecf01be02f434d87830e261c4619f83288a2f00742758f250ca620f475a831302b209ac0668d29030a01fc03380571d2606c428b80bd0e220b7417191b30b6d1c4602b832d0e221e44363806903f1145e2758e930ca60c4c0c2869b0f061c4c3ae832d06520b7417185b70cce145c41fc489027920f600e8d2900fe06140ac826b00ae13ac1408ecf01be032441a8f2505163b9c32992950db302f434e875f0f0a176c2e641598db200742758f251a52061403f806700ae482c75a8279107a3b9c19c92f1017a1a6434d87910f061b1c38982f502b120f675a83130ca620fc41e80d101e64b0a978c0dd1c914ab679285ff0bf24c62905c01d09d63c94694818500fe4ab406f80d51d9e4c2c6ee46d9803a13ac7928d29030a01fc02b8f1d01c2482c13580bd0d361e0c38992f11d6a1b64773828f050a4d7e7498ecf26bb084c95e53198b124a5460f52f19a5201fc0c28f1d01c2015c13580bd0d2a1e7437480c91e4a0a2c41a82811dce3a4c76785dd04264c62905c4eb1e3a038400e8f251a52061403f806700ae4ab475a8279017a1a6434d87910f061b1c389815925e2482c77352f19e4a0c4c3298f1d0c82150472488458a5e303a0acc27900ce3a4c0ac8ee706720cdc16e884482b309e40c28158a55b015c044883504723a4c0d581b504fa39cc10892951569211602b91db04260d1476746d989d63c940c2827909d605664228e48803b01fc02b801d02b24bc4045932707de3c5475e83551e0600e41d5935d1e52481c6f180d50ba609ac14382911db23a7c11f81b1042608ac03792ad0db14d7603f805701c2107c2e9826b050e0a441498ed91d3e3bbc109818304194bc60ac801d00fe015c79085d304d60a1c1488293051a3b6474f8eef1d7a037c0d8821303064d741ed92f0a6bb015c994535b8dd24c62288c41d00ae0d3c288533380ae14461d7839c864f015c41a82391d3e06d413d83271cf5056603f818509d6174c064826b050e0a44149828d02b214447548ee51dce3b0c1f583ff07de037c1a492ed26b114460ac84310ba60a34148828704d603242758185003a01fc99983eb240e0ffc1f7834926924d4402b85cf0af24d6474785111d954d6602b842b24e24d329a8c0df01aa37429a6c0570e4a1b1c1ce83ab1d163b1c0d8821303f54d260c2807f00ae02d47538eb11d023ab406a80350856084c9a45333851a0a44143826b00ae3ad47678e9301be) (q (ReplayFast.packedGroup 6 0x39cc6e3834f006a02d605a80949bff09fc03f818300ae02f434c87910e4a3ad47408eb100ce015c1a78c218af6211642283a2935700741eb8f25242a3afc0448835063616e40c1807f00ae02f434c87910e4a26ac78c4a29891249224d5c067069e26ac1d883af1e623cb44d8c5390a3d26ae033805711eb0e6c422c4890a4520ce34c87910d8e3afc04488351d460c6c2dc806700ae170c1408211035a08e40fc802100560b7417181371c250f5e2e88bf70db20f5c397d32d0e23109419346d984e209ec74243d797ee060c03f8057017a1a643c887250d8e0f5c1f6ceb107da1a96146933a87db015c7478eb11d9602241468239042606ac0fd43d780ce148c244851f00ae0c9c1a783a3073615e41d883af0bae0a34194ceb70a723ae2193d2c51d69026e07b82e32491007600e809b06523c5419383ed065a3bbc1eb85319e6614c413c842d00fe015c0d884db0af61c4455a432d87da01fc0c1831306590fb606a80e10d490cb679982790db23c54216808b00ae02f434a86990f3a1e4434587250d8e0fb41968ed90e5e20947949207107a378a412c5dd18521704610472f80ae02f434c87910e4a1a5c3cf86d7104a0e7410a800f069639ec1158f03036615cc029823b03d90cb636c8f331e2a10b413c8057017a1a643c887250d8e0fb4031869b0f061c4c34b879f0dae019c141893b1e521cbc9998579040e082c0d582dd045e1704196472f81161cba1f6cf3304f23c54216806700ae17fc2fc8e9f0b1206c42bd820110660e8416e82e3091204f47074327803a026c79983291e2a10b4045807f1d7a20d474f827d0af621141f68eef03060c9a422c09b1d7a0ca406f931905023b62193c08b106a3a7c36c8f15064e2094388c2131db11b6678a83ab075e3c0c8b88f28864f3c54045806705020c9c49d83af1e510ca604d832901ba395234ece9f1e6617fc2fc8f150b12172e2bd8c188a270a049854329803a026c7998f2108520ca477783ed1d7a167c28985319d3e47f40034513803a026c79983ed1d7a01fc0a784db1db2084c51492bd0a2626aa26dc067244d0fb603f806700ae022441a828b1d3e08e419c827d035606d416e8e7b042207e4365875f0d3a02f41ebc1791ca90ca600e809b1e660ca49838c631d790ca600e809b1e6610a403f818300ae09fc05e86970f3e1b5c74f83291d7a167c18981b1045d0ca604d8e9f003a3ccc214807f0306015c13f80bd06523b6410985db04fe02f434a879d26b50ca604486970f3e19b434a879d0d16026c03f805705024c2c11a82391bc608ec0d5803502b3482c04a83d7016b054c008409b803a019c0ac809b0db20ca405a80dd01aa0384298828f1de2001a05ac09b003a056436c83290a2e09e40458d29030a01fc02b80bd0d2a1a6434e879d0f221d7c34587350e4a1e1426d80071d863b9405a883d0a6102d605a85dd07da172a26dc01d1a5201fc0c2809b02b21b64194851704f2015c05e86990f221c9434a879d0e6a019c141893b09b61c44033893b0c824d24612884507db022c02b83af11ea16cc1f648f5875e022c02b88f489b7019c141893b00fe061413c815509b61c468fe8eea89b70a0c02b80bd0d2a1e7435c8067258e015c05e86950f3a1cd434c87910e4a022c1d785d907db10fc21e850507e20e6c1a483ec8653061403f831309b60a0c8d9808b09b60fbc1aa8349005e0a0c13b821f1a52015c31f80bd0e221a5434c869b0d3a194c3ce87910f061d7c39a87250e261e146ff832d06523b84903826514c6495c2e689b1053a3b2a92bc2dd00c615e410449b180ae17341ce829d07563b1a26dc4db01aa038433b865300d226c226dc27700c6087c0458d2900ce015c31f80bd0d2a1a6434d879d0f221e0c39a87250e26136c3888653065237fc770920722e209941f580d11852298c222829d1d8e2f841d58eca9dc33b847694dff984a022c6948057185216cc2ee8ecb075e23d699983a10692141447a83ec8e2334a413b8057017a1a6c3c187130d321e4439286950f3a1cd43458f191dba37fc05a87109dc330a414f89b09bff022c33b883d847e1b2490544db9a52015c05e869b0f061c4c41e8653065a0ca416e833b00c618fc15980eb09b6099c157483d80ce24ec6948057017a1a6c3c187130d321e4439286950f3a1cd40318f191e5a02d419682dd107a15e4105483d80ae02f434c87910e4a022c999872f86920fba36cc09b02b20074397883d1bfe037c06a80e10a620a1436c4dff803a056404d872f107a145c04583ef06aa0d241358d29030a01fc02b80bd0d321e443928dff050a4cdc9ac857b233d37fe00e851700ae3b947438dff1dc120f604583ef06aa0d2413585f90bfe1624694818500fe015c189883d017a0354070929f0cee194c60f857b252520f613585f90bfe16240c292c30d361e0c38986990f221c942fc85ff0b1234a402b8ea31e323c1c41e83ab0a1e0e6a397c15900ce1cbc06e80df01c21b64778c93b1c991cbe04d801d1de2145c13c8159011634a40c2807f00ae02f434a86990f3a1e4434586c725e24cdc39792cf240e45c41f583ef07e20d249a6857b24ae38d2397cd2900fe061428b827900ae02f434c87910e4a1a543ce873526a215ec2ec872ea6a3467c74353378a2e3b94747935d1d954bc600e8d2900fe061404d8ef10a2e) (ReplayFast.packedGroup 6 0x1a643ce87910e6a1c9421d839b07420fc41a483e725292f961d780b517ee145c21685f90bfe162400e80670a3e1494291848900fe015c1a7839b0e421c943ce87910e6a1a6421f843b07b22f945f3c157017a09ac13e932e97cb30942dd88f494b3288451285c1145926ae34c87910e4a1a543ce8735075e015c1a78511073615ec2448e850a3a17744d549158af62094742490d84e609f474240d38c8218fc04683f5082e2f9c5f685c117c902d605a80dd01a6391a475c2e30d0b167c5a440d3816a037406a80e11b8a021406f8e3b03fe0c4c069806708820f5c9038e4c8883018c14180d087af17fc2fc8bf70b12392472c8e350b3e172a0ffce370a2637120a9cebf0a26379a05ac01d00ce18fc05a821f06260f5c28f815303fe11048d98ecb0cfa4a7c2e88f03011a08fc78c85c504ca298a33ec42324151106045801d07de0d5477a80670a3e14941f583f1043e053c320863f1d1e19f45fb8ecb08824a7c046823f04ca391c0ba816b11d51106109803900ae0ed403786850f221ce42ef84408cfb053c32085ff0bf23c642c48423253e02349018175122a19f448c41ff82a600741eb80b5062609dc216841f03fe174433bc08b07de0d541a4802d0046019c28f83eb0626087c18d863f17ee19dc9038539088609941a3890d1e022f7c52c829d17853c061d883ab1e012436320814f02ea3b1c6e88e3b0756243233bc27700fe019c02b8e971da63bf40d8821300720eac03786810f3a19a4362801123b603dc16e81371c1107fe045801d07de0d54033851f07d601fc0a786411e0e45f433b8f2d0756110c72c81751219054e00e806707ae147c29285230912022c1f7835506920fac1f880b504ee060c03f8057017a1a5434c879d0f221a2c39a872503fe3bd401c81531d1e46cc7659237253e08fc04c5237876a10ea8d9c08b07de0d5401183eb0c7e0a0c49d80d101d6461a0a9c3d7011600741f7835500ce147c1f583f10692148c24480b504ee01fc0c18057017a1a543ce87350d321e4439281ff1dea00e434b879f0cda1a2c29281b101360044701815309324ae478883b9087507fe02b81ff07360ec41d58f010a723bf21ebc01d07ae39ec784801d016a0f5c73d831307b646ca905c5d11e3146ce7818f3197ee4852781c31b1d96391c1a38ef9867a2f4a73dc0670a3e109420f8f1d0a7239240a38f1e87af02d41eb8e7b18c63c2273dc3d71e32174473d4ee18506174a73dc0b504ee01fc0c18e8f03623c6473d8eb98b9e3a2e02b8579156a084c7654e7b850e39ea04dc18300fe026a73dc5d31e310f5e05a827700fe060c02b80bd0d321e4439286970f3e1b5c34a879d0e6a0c4c00e806707ae318c291851f091214946ff839b0742003c1a5822f1df2193c2d98be1087e0f0478e4dff87620ebc78f85391e3926ae292843e91eb49dc60d43d793560f5c2e88f2487af02d413b807f0306015c05e86990f221c9434b879f0dae1abc00e806707ba23d414885230a3e12241cd83b1075e0f5a4d5cdff016a09dc03f818300ae02f434c87910d8e26ac7928e931d9e39ce10992ee935702d413b807f0306015c05e86990f221c9434b879f0dae1abc10f831b003a019c1ee89ab1236148c14a848925da0e8a47ac0b504ee01fc0c18057017a1a643c887250d2e1e7c36b86af003a019c1ee88f5123537fe6ff8bf71e4937fe05a827700fe060c02b80bd0d321e4439286970f3e1b5c357801d00ce0f744d5891b0a46147c14384891e5a0e6c29c8dc787623cc24d5c06700ae23d61d788f49237019c02b85230a3e12241cd83a3076215e42eb83d79e5a14e479841ff80ae0ebc1cd933d087502d60c1801d00fe02d404583eb07de0fc4017835503fe0cfc41a9327047208dc140823b07ae3c647478ecb1dea108c1098039253e48dc6e343d7885a107c7838677242600e49648098867f022c1f7835500ce147c1f5831b029e19047588ead085a107c1d58ebf1d6e481c2e984431b9a05d41438e37068e05ac753833d123507fe03385230912022c1f783550692008c017831b00ae07fc41a9327047216e414080bd0d2a1a643ce87910d021c94909833f1ce63a3a19fc05707360e8c1d5857b1d1507fe04583ef0692015c75881ff0e4a1e4434c80bd04d6174c92740b5803a0f5c90a89ab04fe060c00e807f00ae02f434c87910e4a02d49838eb51d620ca6983834f03ff019c02b85230a3e12241cd83b1075e0ca205ac9ab04fe060c00e8dff016a07fc0c1807f1d1e09fc02b80bd067e0334739c0890d321e4436386950f3a1ba413f806700ae3b2c1098dc7047608dc01581ab03f20b7417181371c05371e13f82a1107f0cf4723433f811208d411d86950f3a1ba413f8ecb04260cfc15041ff811209fc03f818300ae02f434c87910d8e1c940338dc71d264a54767821303f607fc0d5800f05ba0b8c11c83a31c0a033441f4dc780fe015c05e86990f221c94033834f02b2148c28f848907360ec41d78c219d3614e474b4159869e015c05e86990f221c940338c20816b022403f8057017a0a049808513046a08e411d81ab016a3c2434b879f0cda1a543ce868b00fe015c7378ddb006e056205ac07f00ae02f434b879f0cda1a543ce868b1b8e00dc7398e931b960d3c05a4e7380ae15ec1088ab49b8f1a5c3cf866d0d2a1e74345807f00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x25c77340b580ce489c05a4399a48e02f205ac0b5003a2fdc1cc8ee487bb022498688868733145c74385ff0bf2223a05ac399003a02d41ee8bf70e762456033851f003a053c32092151e1a022c1f5920722e214e422181751dea480c78883b712451cee033851f003a053c21692151e5a022c1f5893b22e214e422182811e024c5c5ed43dd97ee34a4799842d122902d61ee8399030601fc02b806717ee16e405e86990f221c9405a8be70e7502d603385230912147c02b8f2d1e3214e46e380b4911f162469943dd873200740338bf707ba3a7c74b8ea30ca603cc603888f11220344189931287bb060c03f805717ee16e41ee80bc9e073ca475e80f318413bb61d284529d3705ac93143dd803a17fc2fc8589122a0f74699c57b1a7635042da8d3c8a33194c28c8d4109160e5c74d83cb19150f7600e8f3310660c4c3288c06873334cc1ee8e870732007403385230a3e2fdc24485250a2e3b942ff85f9075e26a42bd85890e42350469d879d0b6a1cd421f4e6f8f3e1cb21eec3dd1a67107c2118bf71e310f761cc8bf70b720f72610c089050203421eec0670a4612245fb807f0306015c05e86990f221c944d486970f3e1cb436b86af0d2a1e7439a86810a3e14947478f190136380c24c8f11077210ec1f883dd1e12296604583ea87bb007403f83dd07ea4afc6ed85131d6126a602b83af01690e661cc89a91dc926ae2108f1493530e6400e8bf7122b17fc2fc8f151e3216243298d411a8a16cc6a446bf80ae02f434a879d0d0201bc0018ab48a33194c28c43dd830601fc02b800507ba01bc7588211260239ba1ccc01d00fe015c2ff85f9083e0ebc5fb85b90b120e647778e870a2e06142bd80bd1a8234ec34a86990b6a1e743c887350e4a10fc28580b487332fdc2dc841f00fe015c0c1839901790f9674085131b950e6602b841f075e2fdc34c87910e4a02d434b879f0e5a1abc34a879d0e6a060c2fc85ff0b1200741f3839901160fac1f783f1069210f49429332873310c43208541075e107c00e807f07324ccc94a857b07ca3a7c71a85b325a90f9e21886410a8200747998e59106614bc35f4399803a01fc006834f07320574724819f1a6502d61cd83a106920d3c8ca92951e49025e0c1801d00fe00341a7816106260c9a00ec067016a007406e80df1c7e489c71d401d87ce025c00e80670e77147c78685391c8e051c788469fa582145a1f3c69f0ba21cec00383e68e7702d400e80670a46025c34f85d10a2e108c983848900fe0a0c1f3833905ba0bf477e8eb11c0609e4968469f812e019c05a869f0a2e0f9c91387178bfe17e47478ecb0b12084c2ee8a588d3f4b041f3c097016a3b9204bc01d00ce147c05a809707ce1a7c2e880070e2e051c71f469f87ce025c05a801d00fe015c2ff85f90d3e145c2c4842d17ce243439287910d3202f40bc81571c7638d42bd821313511a7e1f3801d00ce147c05a873b012e0f9c988869f084a0074033851f016a053c320863f0ba60324149828d1dd63b0c7738ea9240e0fac6ea826502ea38fc221816b047e23b234fc3e7003a019c28f80b50d3e1cee1d892c10e2f3bac29c8eec8d3f025c00e80670a46122403f80570d3e02f434a86990f3a1e44340872507360d24002834f232a01bc76782131d251a7e05a81790ba60a4c71f43e7812e0074033851f0a4a148c24480b500fe015c20f83af07ce4c1c2e88517000e3aa476182790bba10fc39c873b0f221c5c392869f074202f40ab882487cf0ebc20f8097003a019c28f85250a46122405a807f00ae2f7428b890d122a055c05e89ab07cd24562fc85ff0b1224547834bdd875e107c02b85d304d60a4c1468ea91d0e3b0c0d8821311860e6c1a4834f232a3b9a461c7270ebe1b2c97681fa812f0074033851f0a4602d403f80570bf2180404b91b30506230c7708517242a2f9413c8efd017a30847738bdd1e3930862cf8c209dfb053c0bc92431c7e3bc617e833898430d3c14180630912019c02b86410d2e1a643cf87910e5a1c941f0839b07460fc41d283ab0af2081c00c8027005e110407985451dfa13441c44be5a60e147c29185f90c023adc7548bdd8a720ce417e84a29187025c1418067003a147c8d993070a46122405a807f083e174c28b88c31dce3ad419c82791c920b7417e817925a23812461c0b500ae007403385230912147c292809705060ebc2e98517083e10c403f8641069e0e6c39087250f3a1e4439a8699087e10ec1fa83d9118602f40ab8bdd09ae1512461d30704f216fc6e688c3122703ac22043d78af23c0a04bc0b5003a01fc033805717ee145c2168be518422f9c39287910d3202f40bc80971c9238fc0a8c2851de1025e05a8bf70a2e10b403f806717ca308402b801d17ce1c943c88699017a05440ab81790e421e74345814f0c820f541eb81ff011a00d404b83d902ea244a5f3c42d00ce148c244851f00ae2f9c1a4834f232a4a546ff83a0984309ac91285b897cf10b403385230912147c02b839b07460ec42bd8c2097cb02d45fb8517085a0074033851f0a4a148c244807f00ae0ebc5f283e717ce15ec8bd8279261e02f25f3c057003a019c29184890a3e149405a8bf70a2e0ebc5f283e7085a17e42ff858900fe2f9c783517ba52a15ec04583ef1d0200bc35e4f07885a49dc781c3a122f610fa1f3c42d0d2a) (ReplayFast.packedGroup 6 0xc4c418816102be002c0b4822b047608fc11e83e79b964a0c72e43d78d321e4436380571ce50c9e1128005003a3a5c1eb8eea812f089400e807f00ae0f9c96293111d52060c05e8be50d2e0e941d5879f1d5a1abc3969171012e174c19380c50b8f0f7c1f8844e87cf08940028e971d6e3bac13d8089051a08e411a8183035608ec2eb4225800a02d400e8ed3044a0f9c76580071d0a3b742ff85f90c7e15ec2c48d3b17fe27fc10885c7043e167c1118ecf152e481c13245c79d4e0a2c73143e7a582089605a8ecb016a3b0c0c1807f00ae171c76e827f017a1a643c887250d2e1e7c39680051da6007403383e7260e3a9c112889107620cb44d88ed687cf3b745f383e68b8f174405a8ec3030601fc02b86d9017a1a5c3cf86af1d9602d47618183003a01fc9628ea7261208940b0815f07620eac07a81691dae3b1c02884830239001605a8005083e108c78c867d25823b2c211841f083a3c644d5801d1d1e3b947848213264e171c19f457d86260b8c5a043d78426171a07cc213233d001600280b501f20f5c003871723e10f5e002801d07ae15f49838ee50d92177460183131d611b2607c80051e3115f61eb80f9000a00742be45d780fe015c05e86990f221b1c00e821323ee4d2c0fc457d8bfe17e478c858917b90f5e05a80051d9503e696085d1000a03e40c18ee481f3001407c8ee481f706c475c40f9800a0f5c2d880b5003a01fc02b8271017a1a5c3cf86af0bae0c4c6008c0702c2002c07d80f90d922ffc2a6861d0afa1e2c3b846c99d163a3a2ebc0b500fe015c00283d707db09c405e86990f221b1c1f643d7816a3b2a002c0b5003a17fc2fc800507ae001c8f8858917ba2434742857b155e34ea1ebc0b5000a0ebc00e806700ae175c983891b0d92060c44785170a46147c2ee8bdd091214941eb46c9800a175c9838ab7003a02d448d83af00fe015c05e86950d2e1e743cf87350e5a26a428b8ea90bba371c445843d0d923b9a4d4c0050bae4c1c55b807f00ae02f434b879f0dae1abc34a879d0e6a1a0400e80b512360ebc03389a906262f6a4d4cebf0bba352421f86530a4a147c75e45d7816a001400e807f00ae17fc2fc85b90b12175c05e81830a2e2f7476145d78bf217fc2c485b9075e019c34a86990f3a1e4434087250d8e26a4244852307ce2f7494680610bad2f762ee890c8baf122403380571d464a34109806f000607e416e813c87cf17e42ff85891d863a1476e8ed90653194c2bd8d40800b4b0405a85d100ce00140c1888f0a4612245ee4005875e02d403f806700ae0ca49a280bd0d2a1a5c34c879d0f3e1e4434086af0dae1c94363822517b60c4c74382130d7e476c037857905ba00142eb839b019a1224096813d1bf9089603f8057016a4d1405e86990f221c9434b879f0d5e087c00e8067261220b40b080f5001a03dc1cd82251bf10ca605a83e706521b641378e8686530f9c1d7807f00ae02f45f29327051a0ca25f2c07f1d02084c97686be87cf02d47618ea7264e0a341f34bdb803a01fc02b816118060004005806f053608aa48dd3091dba300472f8c06921b35246a185c11a79224676185311db9221e2dc890d23e11cee92882751d09171e18989a687cf02d403f80570db202f4194d33b0e7502d603380b505060ca41f385c70ba634a43dac9151e29171e1f38283084a10ac2e3893b1e61171e7948f1d2366147a1f3c41f083a26ac28f91b31e110ca605a828300ce2f6c1f380b505064c1c031801d029e019c320832906720bf42e986ed2596171c079893b01a2021444381750b3e1ed4724816b1bb9171e72681411c110ca619483e7016a0a0c9838063003a019c2e988911e0e45ec2e348919dd6145c079893b1e2203422e3cebf1d523adc32980f311220342298c3130ca6301a194c3e7016a0a0c983801d00fe019c194831b06720b7417e85d30dda246c07b85c70a62148c5f2848904f24922419c8330179171e2fc86010a06129c2e3491b865202d4033828306720bf41f39307003a01fc02b8e091bea24ec13c8e05017a371c419ce6f0d2d171e03f80f70922340c68485c724910ca61f380b505064c1c00e807f00ce015c2e98ab7017a1a5c34c879f0f221cb43928dd710663bf4196851f23660ca46ff834f1b8e246a419c07f00ae02d4983828307ce174c55b80bd00c60074033883322f70c4c60388310ca603440798f2c9baf3aa477585171276371c77348338d361e0c3ae801d1066194c28a86631a910f9e05a828300ce2f6c1f391fd01690f9e05a8dd707ce17447838ee49e230f747734f07a60e00740338f150a3e3c648d98eb10626300477ac59f1e110f9e03f8057016a375c8f580bd1dea0f9c7724dd7816a4c1c00e807f00ce015c1d78dd71dea2adc05e86970f3e1cb477e8ea90a2e3bbc6e3851f23663b9a77ec6990f221c9434b879f0e5a1abc05a9307003a01fc0338057065a148c28f848923660e6c194800d24950cb600e807f1e663af41968dc71e41375e05a8283260e018c00e807f00ae3bd455b80bd0d2e1e7c39683e71d52145c6e38ee70116375a1f3c69b0f061d7428180b5260e00741f38653180e1454189852f1c6d3bd677080b49b8f0d3c95f45318a623af25edc1831df90ca634c87910e4a4c1c1948eb4911f060c0c28eee8e771a643c887250d2e1e7c35785112666)) (q (ReplayFast.packedGroup 6 0x38ea1f5c0051c4a17441a7842501aa001470e827100ce180c2fc8e190426174c1468e1b03620fac291851f08b638a424c853909ae37a417f8e27068e385417183af067a2d4222dc0670a46122402b83b111860e6a1f5c0051c32084c2e9828d1c3606c4212808304e2037c02b816126510f9e9a291e91d4d0356002806701aa468470f40d597ee019c320863f01aa4c1c14191a10cee19f4218808b07d60fbc938844085cb0fbc711802d02cd035606a82df80ce46840028e2281ab2fdc2dc800500ce015c06a852309120f9c04583eb07de0fc4017802d06920d548e78e211c5a38649478039075610b41d187210e461c9c3ce879f0ebe1c6c33686cb06d60da435e80050a0e152c02b91f31c3606c493092b70022084417282df08b64a221f3c06701aa148c2448bf70b72468490a800500ae38b470c8e250cfa15ec1a793010746385c39381ad04221d7c36581fa81ab17e45fb85ff0b1216e4002806700ae0584364808b07de00b41a48355239e38847168e2b251e0eac2168653073a22dc39287910d3202f406a83e7240e370a364cbf700ce1b248d085f90bfe162400280671c4e38b470c8e2b0cfa03cc329857b01120a0445a80d08d932fdc00281610b72019c8d080e1242a00147168e191c4a15ec00e467d800a4be233bc0050a0e019c7138e2d12764b5a2ebc59f1be9171e75f857b1d01146613d8e8087db0e6470f43e781ba038472643d78f72388a1ccc08700ce1ee2196c39b03ff48643404161830e062c70792dd1c55007602b80830cf61442002c00501ba037c71d84db000a037400e8e3e812f3a1c28b85ff0bf21624772857b1a75007600e8097000a037c06e8e3b000a035406e81fe816b17fc2fc857b0b1222146a086531e05025e18989a700d2001600e80b5012e001419686ed000e0894952821302c10cb600285b101f70c6c34f4005812e02d400e80fb065a089400283131802301c2e283471cb20a9e19e8bca800b025c1968d29000a145c1538eee865b17441cc8ee507320cb407d80b5003a0c4c1a3883f17950e661cc832d01f6025c00e814f00ce1904212842b07ae3bbc773851f1c7e022c903917107d614e422181751baa3c040b5892287af025c2158425000a02d400e831307ae19dc73d43d7843e18fc790920704ca378c11f8a5a873303ec0028eeb1e1a025c2e88005084a10ac78e86771e510cb62e880b51d8603ec1968eca867f1c545ac432d812e001405a842508563b3c33b8ed881f7025c00280b5003a03ec6948225065a10b43da432d8a2e3afc04488351d460d1c72c8213067a26d2153c42d122908969298edc81f7025c07c8ea91d6210ac388833f1d7903e6993872e812f02d400e8225012e03ec376800701f205862ff85f9140e28042e0858913fd03ee9608097844a001405a801d00fe015c1938097260e47a405e86970f3e1abc36b80fb054e0cb477291e9064e01fc1898c01106205840af8399001605a4115823b047e08f494f8ef507ad0cb615380fb000a0c9c03f8057044a02d404b930723d202f434b879f0e5a1a543ce868b003a0cb477585171b8e3b9c0459207107a3752196c2a701f60014193807f00ae089405a8097260e47a405e86990f221c9434b879f0e5a1b5c357801d00ce0c4c6008c07106205840af800d001605a4115823b047e08f41cc83d70a621704422832c87af379c9418e7e8733301c6008e5f1e590a9e04b93071d62025c9838ea901f60c9c11280b523d2007403382a70e2a0d1c5ac42a7a60e01fc16e82f91c8637d429180f7145103ee2e88097864e089403f8057012e16e405e86950d2e1a643ce879f0f221ba435786d70d8e03ec1cc8ee5003a00142dc832700fe0c4c6008161001608ac11f929f054e4a9c75142a7864e01fc00e831302c203d44168c0700ce015c10991db24c20b74153813724d90e6607d8ee501f63a3c07d832700fe015c04b85b9017a1a543ce86e9044a007410983d707323c6450382a78b8216ec600831f054d0f5e07d8eb08733022405e86950f3a1ba41cc8ab505ba06ac38a823704760a8207dc005064e01fc02b80970b7202f434c87910d8e1a5c3cf86d70d5e1a543ce8681044a007407d83d707ce0c4c7438517042615ec93043e78bf217fc2c480b5003a01fc6008c07106205840af8bff001605a42e0822b242608ec11f80511bce03b405443d78bf2025c2ff85890b720c9c112801d00fe015c1eb8e871d52145c10980890af634ec55a8d41035616d411b823b05450f5e00e8005012e03ec2fc85ff0b120c9c03f80570b7202f434d87830eba1a643c8872507ae3a8c5f385191d3d0f5e00e80b5000a025c07d85f90bfe1624193807f00ae16e405e86990f221b1c112806704260f5c40b80c50bf217fc2c4801d1a66007405a800501f601fc02b80bd0d2e1e7c39686950f3a1a0490991711e4a0d3c1e085c687af3afc95a857b17fe0c946a040fb8bf217fc2c48e971a663cb204bc327016a01fc04b83d7268a0fb41f380fb1d0d0f9e03f8057017a1a5c3cf86d70d5e089405a801d062620c40b0815f001605a4115823b047e08f475c83e687db0014193807f016a0f5c9a2809701f63a5a1ebc327012e3b941938097044a02d403f805707d90c9e0c181791c7d025e04b8327016a4d14112801d00fe015c05e86970f3e1abc36b83d71d0e) (q (ReplayFast.packedGroup 6 0x17fc2c48641032a3c8432992ad1a820c4c0aa8eb51282144c0ba40b581a6019c5fb85f90bfe1624932807f0186033c06580c70c82180c05a82ff02a6059c10f93010a2608d411c8175047606ac19681511d1e37cc71a83e51cba0d3c07b816b0076035c00883ef0129054600282e302a2362a196c005065a05446cc432d82a200146d58d871b2215ec0b5890282cf17e42ff858902a2059a0a9c5f90bfe162400281511b7d034e2fc806717ee17fc2c4860301a63a4c792929502a60b9617f8e0505c64d1c5d841539e3a19040ca8e490a823c8429786531ab1034e0338bf70b7217e42ff858902ee180c05a82ff01a60234289815305ca0cb463183e4865b0b8c1eb83131be90b96172832986261a120b3c0051b360c4c1cc41538bf217fc2c4921500fe0014320863f1b7e3a8c7098f2d1e32396498b82e301ee03945a48b41168e49241ec839716762ce41e4841481a717e42ff8589242a4994320863f082e05d40a981671d2e372c71a83f501a605ac47f83251255059e31f8641082e171c2be851882a73a8c7098f2d1bce054c17183f506262cea05ac06717ee033c06580c7032a0ca40b383ed016a3af20a9c07f1e5a054c2e18e5907ea036c01d927c80cf019c00285cb1b19019e03380050b96368a033c07f08b6019c04482810472008411a823b0a264c040c184db0b9600141968dae8b97019c044828107db0fb411c432d800a36fc2148d9900b60cb22e3c63f0c82105c1718e091b82380c1fa80d30af60c9466245198a322e522bec57b1e1a376c1fa8b790b822dfa28ccbb107b22dda283c65d1a91136e07980d087db03bc1f643298bf217fc2c480051b3236fc6d59173065236ea22dd31b00cd0fbe8c4868e87db008400c8070865b00146cc8db31b2a361c13d803b07ea036c04bd27b0131019e2ff85f900ce2fdc0b081831dce3a1c75485170b3e162477280970af6055c60c4067800a019c06ac8bf1b45019e2fc8bf70bfe162419681610c06019c17f831301aa3a4c7028f25252a0b8c5a340d5865a2fdc0b083130c0617e403382ff01aa0e64077805f0bf2180428f85230946135c03c43eb91f60c8448543d785c6380c70985d70b950e660028d991b1623ac6df40d581aa017c0b3432d97ee180c2fc806705fe3aa47408df505c60b9675f85ff0bf23ac42c485c70c9e2eda06ac6030bf20bfc0028d991b16368c8b9857c80cf019c5fb80d502c10b7e0b58dd482b33ccc320815881ab0354077806123f5059e18981670b3e3094329869c82cf17e42ff858901de190479984eb02a205662a081591e590586972866a82b30c4c2988bfd0a5e39620a8c3cf0b2e476403a40d5800a17fc2fc8d991b4636bc6df83130b3e16242e58daa817300146c880e51b6502d675f85ff0bf23ac42c485c723fd019e75a8bf71d7e10a4740805b000a366c0778e1b00c2019c8f98e37016a02f406b92051b9902d675f84291d02016c34c87910e4a02d42918eb109120d3c2e383a2816b1a6c3c1875d1c6e3afc2148e811d523af432984eb0a2a14bc05a8eb080f7011c03d40b38082483a033c06704ee09d474340678a323aa2004c28705650016033800902a20014147833905fa4aba002c06702b2022c1f581590116002400280b31c360a2c99240b381aa001470e8e19042605647118151017202cc05b80090a0e015c2ff85f902c21bb42c4928f245e2594930921f0cf2481c1d78e2682b300240338159010e059c015925502b24b7400481610dda05440028507247a167c94b4161a58200220acc0d502a202cc05b8009000a019c02b8e191c3a084c0ac808903e60a2c11c823b066e0ce40d5919682b30024960867c82a3019c0ac800902a248ec0b041518012019c06e80e102a2116a0b0c39902b20354004800500ae17fc2fc8e191c463874109826f05be1bb42c4842d0af62a543ea92ba82b300240ac806724750566004815902c2116c135c345172d058606e80051c290566004806702b209ac19b8161010e4b740b3802b068a08e439d92ca82c30024033826b066e001470c826f068a38720acc39901aa002418d80051c3a389470c815908521a7a0acc213000a3894041800900ce015c05e92bb0d3219f470d879105261b1c948833881ab136c004c00507da035400281590012018c98383e70ba205840be866d25ba38520b0c08b000a019c172808b00ce05843dc800500ce015c70e8de923e638b406f842d017a1a643c88725232a0d241aa8e2107560e6c24484910a4638aa0b0c00500ce015c96e8e1d23e638b406f842d017a1a643c88725232a00b41a483551c420eac351400982b20354002806700ae002405980b902c2148c8ca866d09120d241aa92dd0932388470e8e231c323c0401c8213065a01ba004c1590116001403383d701aa0564045806700120fae0b3802d07dd002636c82df000a015c7168e1d1c324a3c21680df042646541aa8e2107561afc33c800903f50b7e002806700ae4c9c8ca802d06aa473c7108e1d1c46386470d80390756037c109806f0d021e7436292ee82b30b7c1f58159260e0e6433e45d78bae384a33bcecf1d4e167c76e415981aa0fac2dc83990bf217fc2c49215000a38b47128e1902b205f470a41598af6020c0028e1d0426037c0ac8e2b0ca6288a1f5c2df07320faa336c18702fa37b222dc0dd01be) (ReplayFast.packedGroup 6 0x16c19e80e307ae3c840ca82ff1c0a4bec1718b3716ca0c4c2e285b51d6a4d3c92040d380e6033c0638067068e059c30185f901a6065417f8159046a0e6412982a71c6a38ec72c8ded1c620b8c107935507c90a9e11d86030bf20bfc19f86d9030601fc153833d01c64bec1ed8329065a37cc02c85db24810cb697d805b248247dc2da820f16ca0b8c6f843299d4639fc02d820f23ed0a9e30185f905fe3a1476e92f306820f920acc6030bf20bfc1a386d902b20a9c71a8e371cb237b41718328854f0cfc0c1807f067a038c97d83db0bae016405e869b0f061c4c153859f07da3a02153c1831d463afc171934282b319dc984921a81a7019c1a3816701a605647428e3b044a3b7476c805b065902d65e58bd309d6167c799407380ce0d1c0b386d9030601fc0028641016a36bc7498ecf1e4a392402d833d01c60a9c04483d71e420fbc046804101d2147c29180730a8a0f0c35d87830d3623c405e43ef9d9e3924071807f0c8237740ba816b1242247c28f85c50a4a47ba1ebc0051b5e017c7248f25030601fc3208d290ca602f46258bd70d2a05543ce89210d72010c0ba81a901d214bc2958f1d23223c7a153cecf1c920cf479283471d6a0c4c5e98bd702bf16d45ea40b580ce0d1c0b380b5054e05640af83d7000a06846c843ed85c60f963278b6487af022436c818300fe0014320833d01c60f5c7518d99254a0104074851f0a4601cc2a283c30d761e0c34d926501790f5e071833d0112060c03f864100b60f5c21480bd0d2a1e7435c83e5008203a428f8523078601cc2a243e5830601fc071805b085202f434c87910e4a0014291848924ba36aa1ebc05b01c60cf4044818300fe00143208dbf008203a428f852300e615141e186bb0f061a6c05e84251e310f0e29280e90082017c0d48169078602aa0afc6d9030601fc32081750a3e148c292848902be38d472c93571b8a016c06c80bd0d321e44392925d1c8d057e0c1807f067a038c1eb8dcb02d61eb40af43d7830601fc02d815f02d6379c21480bd0d32376c3c8834f0af61c941d1415980ce0d1c0b38159034200146df8d9122e636ec19e8653189505661cc80cd018a19040ba91fb000a36fc6c881591b750a9e1a386d91d0a38ec1128edd00b60cb476c82a700b6060c03f8dd101ae02f434c87910e4a148c244925e8733022431f921d04690cb636c818300fe13ac3298c4b034e068c28a80bd25161d72115c0051b7e366c6c8859f06263be20b3d2c52682019c05a8eb5062600146d7805f1d9e19041a38e49067a059c07480410456147c291807323061512039c05f00e508ae5e58bd7000a36bc02f86411e42143c2848bc9179a01cc29f41679d6a3b3c31f91de816b02d403386d9030601fc002834702ce36647408e851c6a017c0788313067a038c4118bd317960f641ed84eb178a02f474f86950a3e1e7429284430d7206a40b592311b95059e0338347016a1b64069851f0a4a059c1158313065a06841cc43c3888601d21ccc539000a36446db833d17a62f2c1ec8bc5081a110c6d38bc3075236aa196c067016a034c36c83470a3e14940b382a7800a06846cf422b800a06846cd416780b6060c03f86410c7e09940ba8167062606c419682a70732371411f80d914be08ac1ed866e87330e6418982a70c8218fc19e928717a648ac1ec8045178a0f0c20c4399800a36444a18d86865b00148eb8d9e82cf060c03f8ea71b9a38dc0b580d9067a057e0d4891f123a1aec1ed89bc81a7019c1a380d30342190431f826502ea057c1898167054e13ac72a89431bc50a9e5e58a5b067a08fc6e241679c76374476c816b09d624420afcea71b9a38dc75e816b067a13ac48e40d3800a366c6cf8d9122e60c4c15340b582be3a0418980671d0a02d402f8641068e034c71a80e900820cf45e584eb02ce3a7a0d0c04100be483a0afc067016a017c36c8641068e034c074804102be059e28f85230a8a01ce26b807282bf03a402d818300fe054418981b103421a5c3cf86af0dae08ac11d927902ce05a40af815b01ee16da0d0c1a11da6393479480e32645068620e80bd01ce039471d4167808203a4042805f0c8217e431f8601015a49d420a80fd078e48b20a8c6410a823a9c71b8ebd1d6e0cf4275852f1889034e03383470c82180c2fc863f082e05d40a8851f0a46151424c82ff01a5054631f82650c8215040a8831302ce13ac4888be317fa2f2c52d8093034237120a8c6410a823a9c6e68e371d7a3adc1fa833d0a5e30ca05ac6d9030601fc0028d991b66366c6cf805b01ce107405e869b0f061c4c1898183000a19046c88151067a147c29193430a8a0b8c24c8d8a80cf019c06380cf02ee02d470f8e251c32020c02d827b2682058471693010a2608d411c84291c2e370c11d801900760cb404b80d71c290cb60028d8d07ee0fd471083c31c4d0b967758ee70c8218fc6ea841702ea0fd40b5892682b33a6c6c3415389d614c40ac40d38c8218fc20b817505ca0c4c069832d05c63a5c71a81531b950cb66f68e0902a63702172ceb71c6e3a046e68df507ea05ac17188fe82cf378c72a8f2902a705ac1fa890e82a319042a0800522e636ec6d98d910a5e2ff2069cb4916820f6459d40b580ce02d40028b611b4502d62fc806717ee17fc2c48603016a3a4c792929505ca2fdc79292950bf2)))) (q (q (ReplayFast.packedGroup 6 0x4ea09cc06102710f5e307857687871844243407580be01d20b2c08702c901c61ea80708733022435e434381e246121a0c06322b50cfe0028dbe865b00146dd4329800a36da172c0051b650b7e0028dae855b00146d542a7800a369a135c0051b3d08be0028d9a845700146cc4167800a36520b0c0051b21057e0028d8a82bb00146c34159800a36320a9c0051b45054637b80d58f0e1b8a05ec5ad04c502ce90b86d680e3019c1358067050a020c1a2931f066e490c06380cb0186065c059807100ce0a141a283370186032c05e920500ce0a141a283370186054415640bd817a019c1428345066e065c002917301a902f60598067050a0d1419b81970186032c063931f2486020c05e8071a602144c0f986bd0476006403880051b1a36448b98d951b0e03dc01d816b01ae02540ae868b0f3a1ab205ec067050a0d1419b80c3017a0ab4065920502a318fc9108266817b00146cd859f17ee36fa059c067050a0d1419b8197263e37a42db80bd016603562de8c46817b019c98f8285068a0cdc0cb8de90b6e37b4320851302ea37040b5891d0cb624da059cbf70bad01ce03e80d9048600ec04a406780ce001406a807301664c1c1a38067017a00146cf8d91067a00146cd8d9f0c7e4b6c07f8d8704ca473c11f819114da19446dd40b380ce001405980d5817a368a059c06725ba180c2fc82ff00e60d1c05980bd81fe2d848e740b3a5ba00146cc8d9f1b163644171833d131a4ac416d830880e701cc031800525fe01cc0318067029e02cc19186d3003200ac8e780c300e201cc98380051b5e366c770859f1b7d02ce039806325fa02ca05ac02d071d02ce0398283260e019c0028daf1b363b846df80b501e60acc2148277000a4b746c580591b2205f404180b3017a035c96d8d86816b00149838d9b0b3e10a413b92dd1b1601646c8817d01060a0c6d980b9017a1a5c3cf86d70e5a02cc4c1823b045a003c0d783e11b2a0fd45638d8681671a6c3c1871304ee00146c8817d05ba021c19d832b0ca64c146dd407380e6001406a407380ce4b7430185f905fe22fc039407780be47ea039c14f06464b7404380051b3236bc6c88d8b00b609ec041817d05c62fdc6df84290b3e366c96f93010a260a0411c823b1b2a361c01580d70076025c8e783d903222e6c3298dba80cf019c98380730ba20582039c06700c600140398da300ee03c49398005079e368a03bc0731dce019c9838ea90ba2145c2cf8e3f000a368c03180b305c901ce039834700ce4c1c03b8ecf1c923ad419e831317ae2f4c2e8815f1e4901de0338073068e056403b804300c608aa03bc06700e60d1c0ac930702ce010c05a806300e2190406185230a3e151426b8076816b05440a983131db2395419e80b4845703c403841678ba2019a0acd307000a367c2e8822a80e7019c002815900e6368a0acc159000a36bc039806682b3019c0ac8073260e00146df8c631b350566770806681a719bc1174073a44203bc141930700c618fc158920504cd019e0398e1900b6389404180671c3e1b6470e866b068e38540be833d01c6034c0ac81611c5a022421480bd0d2a1e7437482a702ce47dc99a823b0b6608dc0d58ab4854f38b470e85ff0bf2389c2ee85892499056670f8e1902b21094711415981c605f402d8083017a1a643c8872502b10a56044916682b3174c2e780cf0af2148c0ac8e2281a7019c0398e1f068e386436c8e1d1c2a038c0be8e2b103a0cf40028d8d01a6059c14a816101120b7a14ac05b0ba6173c14685791529059e0028d8d01e2083c8c28e1681a738ac70a80051b1a017c712866b0c8218fc71385410a5e31141ec8c330166105a039c07300ce3b9c03f8e3f02f2034c97182951d8638fc0718e8700b609bc05e86970f3e1b5c28b80051b46017c0b380f1079e0a9c03a8ea9002a0b7a153c26f000a368c02f81b10b3e08b411e823f1cce48446ea41679d8638fc0718e8700b609bc28b83471dd61774153808902ce08d411c823b036a2b541514167819e059a153c0e300b609bc05e86970f3e1b5c75481b10b3e08b445e8a24852b145c77380051b463bbc27583dd054e0a5416fc0f100be18fc1e7918500ea00640208269046d0a560028da31dce3bbc27582a701e2145c1ee8e3f02f201fc76180e31d0e016c13792e3017a1a6c3c1871300be3aa414a8c0b01a10a9e77785171c7e3b0c3208eeb0a8214bc2ee8d3481a73b0c71f8e87000a368c0698329079e0a9c2128ee4854f00146d180f1065a399c0d682df01c605e4137805b00fe2ad435282a6865b017c19642a79d5200146d180f101c605e4137805b00fe02f415380e304de016c0028da300be0b7c8f1832d808a01d216fc0051b46017c1078075008a399a153c6990f221b1c34a879d0d72038c0bc80051b460a9c2e980c9019e147c29283c305be06a2194c3472682059e32086030bf2147c291854509b2126417f830e82b3122492d40d39c7e05e41a3807f1dde109c27580d3258a3b0c071805b04de02f434c87910d8e3aa40b382a71d5200146d180f10c7e300c6a1822302b22a6a153c26f00b60a7c97741679d5200146d180f10c7e2f2c623822314ca05668c2826281a738fc7618eef09d60d1c3208eeb0a8214bc1a18c4480e7059c03386d9030601fc30185f9068e01cc06380cf01a63a4c7678f251c92) (q (ReplayFast.packedGroup 6 0x812000c313047e1ac40ad800100162432358c6b30d621b6c348869d00060252486c26d121904be0c080f7025d2ffe074807497fb111c2a04be7a34205d23abc57d0ead2f9623186330c152f8e02191dc97bb13848e04bdb8bd20b3a512c54b0ab9178e2f185e514492f5e27d854097971b7c3764bb18c8e2eae0ba804901592e5e2d9854d0b412e562d680a704c902d600b80b496f3152c2af8b5991221db25a4c085011216ac0f1826696832d047f783f31fd52d061fa83f720d51cee2218544882f140420b43178e760c5c467c65d0caa233a59bc4dd07852b562af8ac78a621bda55ac2b705992abe042808723712a6e31784a28e3b02fc38e4a99848208f48064a97852e0c6c1a34a959ff608fc8694a6583a226f252fc339068d1e6623985c30f3218e239dc3070d7a1cea446c3d90b411ede1ec84ee8e77009400a830702350bae31382ea8e6b115c2588472862f1cec41d83170e6a1edc0aa888c94b7009400a811c8e6b28a427d8734945302140438174944b11cc453c2cd104319443a346bd810a009400a80870d790c5e4108317038e2a6416d880e862f208418b80c9004e08143ee80bf010a005404480872316229c7fa908b205242247b3823f068a050484248a78112021c45d82231ed208448464821914e208218bc82105761fd418b88a7864a235a18bc0bf010a00540448087062e1c1c3378a2504ca09842d581c7114e26f445d4a25868a40ac8c5908702823daa39dc0c70e7522762be87088e6b1cd444e4a238a621572503c1d111d526f62a5855e936b032405f82b09363184c32449ab88a6105a4d4c64702e9070e4f389d306c627120e0c1c10386182a4d3c08104da4b624c1c1b3040d250e29089418186114249dc0d901c63cda49bc52b0a663f6a495c211035a0762493c65d0caa329a491c91f1246195c32d8c64924736143328c68923f197432a866118cd2476030849e8ac7152c2b1491b8a9215345d5478f883e0ebc3c783a087bf13ac1ef490d847e243248ac3b9076a41b2488c26d04de4002487c04f0241243604a8c4f15710f862cf83e09217022414580d09207155447fc6310c1502ce13682a101662ae247dc3d70b5216ac05848f184ba0ad607580ac855f0ad406282ae91d715242af48c388ae12ac23948bd8a2e1d8a45bc5492511048e27b83c2823f048c00b811e87231d040b74387870e006c1c848b181da02b2448c6510595223e45b86571161222e39f87650aba179c23848858c66129a422c38107ad20fe0df9302907b16d42d248358a1213ca418c07f01061ed422c882d8eaa1aa42394737890e1cda411c35f0ab920762a985510061205e15c83188fab020c04087b98a96169a3dac45909e91eb614592e08f47005c0f447a1809a02aa3cfca59232a0d548c3479d85b6013c0f74797a3ea1c8a3c8c39d0f1f07fc03747898f123ea413f8fb28f1b184c30781ee8f1309cc1388fbc8f0f0eac1d891228f0b40842bd901a8f0716b420c41ed80a607b40f5802f022e0e3a3bec0c50ba51dde077804722fd1dd60c681368ee7036c01e83f901311dbe02283d100e90f361e680788d5b0f2c356476981e60ac23b3c03700dd1d862ac860a8ebf13f430886488ebb13fc324475988161922069c08104ee0c4c069474f86ae0e223a6c46307851b4e12e86d28e8b03cc159473b804a04da39ac66311911cce030819301a11cbe142872d81d60aca392c02b02351c860ca81368e3b00548c54719850e0ac238bc0f3089d1c360cb870c8e2b134c23191c08e270d2c1cd471186ae0e32386c29301a11c0615c83148df70e2c01781ee8dd300bc1c546e78c1a1922371c66b26711b7e14985d48db30b7492446d787da1bc236ac34b07391b4e20880ac8d971cd421d45c58ae60e321f7c5c507dd1b2629284e88d8f15cc0f546c581da1034056435786b20d5c30546c38dfa1bc2360c25f0c911afe137820f0d751af609084ff02e91aee06c803b04861a9235bc04523150cae32b832a8d5f03f48c946ad8c7a166a355d26707391a9603e923e812f01f404b46a380b62ad234fc0d724f90076212801c8cf3017433c469d81024a8a04dc27b01351a6e027919881f3087c07c4699883e4cca34bc00522e501be02b806e82b701fc0ad41f980b607e204cc07d013108b6040822c873f01741cf439d80ba0e7204ac07d01290f8604183e0873701741cd43a380ba0e8a1d0c05d074107f602d81fc8403016c10041fb80b607ea097c059025d0f7e04183de8d2b1e5c3c646858f2e1dca33ec7970e9919de3cb87008cdf1e5c3b3466d8f421b7a335c79d253500463ce80108cd31c6438646518e321bea2f6c7190dcd175e38c86d48b971c6435545c78ec21d622e2c7610e9d170e3b087448b7b1d8439945b78ec21ada2bec7870ef915de3c387748a631e1c3b443ed8f460fb228cc7a30eed145e3d1876e8a2b1d7c3c245138ebe1b0a26dc7830d75121e3cf871c88b71e7c36043ef8f1e17b21f6c7890bd90046334801087cb018c36943dd811246a2118c08904610f6e027919c8163021405840ad810a02b2102c063040908260318208840f018c103420b80c6082a11cc089047108ce0448232846b022411a4237811208da09bc061026d04f6030813c827f018409f407980be01e2055c085015502a604280a8815f0214057413b80c2) (ReplayFast.packedGroup 6 0x1bae22d86ea8d2703041d2844e872b003c0938ddd0d2624ec488409984de06b4121809701320e5434792b303f524ee02f8db51b520ea46d2491192760fc429b8911074a0334060806100be01540108c631f9e3d847be8f8d1f8a05ec01f86491bc616b42088fd5056208cc7a484251f5e381406b8c69012d318e030805f18c63d740a18f7898c7018402f83a91eb6050c7bb4c07841e301a49dc9110026008416d8c630f1a45da488c0cb00c218042fc84a30a451a4e1d28de7081610341ff83f1001e049c6ee80211b7e37b434991770f4b017c6fa826a8d270cec14b82691c06017c49d80cd00c2008411987a5122238143498d8d9ea236347c6469380c6018402f803b01321a4c37782a1041e36647cc4e0982863d4a702c06300be09bc1368f8e9223017c49d806300c201547a18f371e723d1479d8f35122205ec107842523ed380e066805f004208ec1198c691e7208f479e4ded874a379c20583ff001e049c6ee8ded22ed31a611f82431f09164e6348d590b2537b606680cb066e019a6f3c02300261844307838c9bbb0e9402f8fdf1fa20eb41d48fdb1f8e3774204c0230026102424283889bbb017c7e88fdf07523f1c1d68fdb065a36e41d280c1113319240fcc40b089d049e00783a500be226409385390a763dfc02f832d1b7218f46ee81f91f613776030805f1ec605ec07180c1089e017c1968db90a6a3f1c32483f100be018c7cd826f1fa2033402a80211bc616b42088fd704663d2c2128fa7186700f442ac23f012d14d62418c32824f22641d2805f0046004c6f38127065a3f6c1d388551f8d049e00788991bce0e9429a8ddd074e049c031805f0046004c11588551f2530ce7018c32824f033402f8023003e004c01081271c0a38242418389024230cc16d91951bea059c11c806704c637b4338c671045d38266fe805f054e1922702c0c100be004c701863d0b3a16a42d58571015a3e2401d8f40824f018402f81271c063d6c7bb817b01ca18f420f805f00aa38147d0808104ea19ac345859d0182017c01180130b5216ac2b880ad07d23e247a08fc104820fd404c4e05819a008411985ab0b39380e2418daa824f033402f80211bfe08e4093822e9bfb007c00985c58c2637f2093c1271c0637b2093c1b10102107c065806100be008c00f80e71bfe0a9c0af919505be473c92184830b8a0d3c95881269bff26c400f80131bfd380e00f80131bea26c46ffc6491bfb18440904df580be008c6f9d1951be301c416f4ded80be09ac6ce86489bd33f4c1fb8f469bbb22640078ddd09a2032c2914ddd80be18f46d882e50a6a0e9400f80130242139432482d7092e12546ee4de780be22647e88023003e379c23c849508d9379e44c805f001e3f441d2805f0c7a14d46d482ad0196007c009852309a2125c090864905ae377630585670b3922660078ddd1131378e0608401089d37761d583b500c2376c29c9077028242fa6edc06120e6050485d48999132003a42ac48310a9375e2278dd58b52167244cc005074a008c00f80131132120c1c68389023a36de30785a922d122660308899075e36dc83348999132374683581412165226629c906f028242da42ac38d071216a4619400f801e21fc1a8c35111310e8e0608eec85cf36fc17383a28f9b018c883885522090e8e87283b921c50d4632e889485cf08443e642e18182113a006c57b04fa49bc93483a3001a0d4c1a8924905ce0b846e6c63907da1e4a007c525001d372e37b84a50431371627e8c32899318142fd84a2801f0e9406084c908a6003a619c01f002630cc0904c658c2645a2007c05f001e31947ed41f983f219223edc59d0b36153c1eb41f9819a03042ce85ab0561049e137805525b223bc09381f88993003c1d2887f00c213246f087db075637146e3cc19028241aa34fc07f0d3d371643f8de11b87030422990b28fb703043ed845321751f6e060806108a6050483944c98cbe13241d883ab001e0e9443f80c100c600842299109229636fc87482110fb5370683e8141218136fe2b9879c899321fc6df84c90cb2234a6dfc00f074a0304229914e98d318bc6344dbb8de60b4a2e2c023002617126dbc141216136ce2b786489b5f16b4053841a801f10e443f800e8f23147c196400f8cbe2312001c00f00061e42093c129024e19d26d5c023002615bc1c64da78b5619226d1c5c308ed367e03083af1b3741d40a090bc9b333d4c0a18f709b2b018c0308d91828a051c8184d8d82863dba6c5c48f207d361e864821521ed35663158c6890ab018c02f83ad07723e52428c855095612f4428485590aa12b44394d43841e08447d74d4196b223aa69ed0491f1a050484e4d3ba0a205048524d33856e074c2a488eb0c4a4822684c145207d340e681887309962142681c4b509722152634c06108c6128a43fc87f18cb032c28f487f8c7a31a4030907f10fe31940a090c298d318f443f8c6918ca01840a3903a98d318f443f814518cb018402f8fdf1ec6123c7e8487f80c218f424f887f0cb221ca631c013004216a42d681f0988f4c0c37c85c30e6931164109302986726c4280811c983303042294c0b87a201e2603c26f0d4519e633c81fa9807181430481c498030d2c1d4839a97ff09f40fd490d8242046c359c4ff078502ee1ce80bb03f51ac60208bfe82b70a3c778400b837a))) (q (ReplayFast.packedGroup 6 0x1b82372c57b0b12223a370c6dd0a06171c1f886470dc216ba124c07d0102035412481cf0fb11b8604180810dc2231c37287310a32169c2a6858b111d1b9637088c7010601f41fe83fb08621b943e48545112d1f2621987c88dcb1b9443683610f93164442e46e589c2137c42e8433112d1b8632a88cc8b8f01fc04185ab114a1f543bf85c709e622222d2c80d0b4a195c46045df8cae199442645db89ba14f22d2c6dd0b4a020c04085db0faa20f42ef466f836608122efc7f70b5622a22edc6dd0b4a1dec33786570fee16ac454854b0abe1f7a2d2c08300fa02042ed85a50f021dfc2f685bd0bbe091a2edc07d01021b842ed82468dc3020c03e86e50b7a17641fd46dd8106020436e85ab0b52219443387e70dc220f443446e180fa02043c085ed048e0a6c3e446dd8dc201f404088630b5a1fbc45288a30dba091c14d87d08dbb020c04086dd0a3220f4454455f83a6157a370c6e10fe216b443287d50a961dec337855f03a61f223f8c7f10faa152c3bd866f0abe074c3de46e180fa02040ea82490dc21bd4337881197b6157a406c8111019177e2ef83fa90d7198c406485589a60f0a408c65710212146141820a8fd3074410c88eb0f9b1d9436847cb8056005c0f7467983660822001c0df00050e7e1a5839e8007000c33c47a7832e147a39bc6230c32187c6be46db8d26327c2d98ca28d2716ec2da8c9a8cf70d9c1b289c28217042c8e745938322058a29dc60b06ae14de2ab803087bb06ec1ee400f9b0e084c00744e789ce14dc47481d311e514de0e781d111f1139e46c88e103aa236a236c0fd05e604da21dc3b307f200f406d841f069611b4600872324d2121c39c8369098210ea236c3b307f200f406d84b1096a0da439b843a881312c425a84bb19c1100603f805d0916061433d8c0082570d2c20f83f9007a1dcc04b868f025649a41cd43a381de302a1a8c57b17fd0b9e281853e85c3116423842b1835a301a0d2c8ef03f5062655c86db134d0266236860a80ab17f430482fe801f084486a400d856203041d2845305ce0b841588099001e017c31e83a3001a3f342978350801b0b9c17080990c7a0e94007850300c20ac427384e908f2129c3178401074612240c484a900c6017c2158537001a0e9c2978f931f9215ec449400d80c6017c02a8f971fba15ec44988b30f4e06940064401819a17521d1c05f1eee3dec1d38f7885630b8404c800f00be0ac42048f7885630e8c17082e7001e0e946fe85930a76017c7df84011e8600f406b82ad02fe140c2a082b10c91100602f82ad0a061504349864885630334060805f00aa008422783f10b5a10041198fcb1f46109c13a8097047e0ac47d6469381821044227453b8132003c204c5030b2614ec1d2863d081114ee00785351bfd14de030805f1eb60e9c7af45358a06032c030805f0046007c30085f902be46548e784a709221a5c43844098c8e14d42a043a385c20b9c04c83a500c6017c7ca8f93074e3e5c29d863d00be018c6cb822b0a6a1922170c0990a6e0b841d1853b000a37fa1d1c3a305c310241da82e11bb514de04c8409076a0b841d2863d1bb614d60608dd688130b9c42a82e18132102417084f9000a0e9431e8dd51bfd10261d783ab05ce0e940308dc71b850b861d282e1075e0eac17380611ba10b9e04c83a50046004c173848307110b9e04c800f0a060e9403084830c7a139417386010bf2129a173c3a50a6a02620c4c06100be05fc0c48f4e824f0e942ce4099824e007c0098537024e190432383a5013203046e2844c8133049c0078503123a00842c9840901321f34349914f217a0ed429782e722891a4e1d2806110a20edc1dc914320e61214246886a8813140c2c9891d074a017c204885107620eb424583a910d612147e144098a0624740318061004210241d583af2296442483e8dbf092243a410887ca8b27007c009853789f613dc08e439586521922093c00f0a0614fc1d28c190a06247409383951a061026281891d00c2017c7be8fd91ec214bc2488872872b01841d783b11b81049e1d28c190a06247404c8d031b3e453a04cc503123a018402f8f791f9e24dc7ae848d10e5003e1d2800f024e0e5420483af07560ec429b80990a8a0e941d783ab076214dc0028593019a030444c844e8a6f1a4c8a68537229502661ca8409024e02623c3c1d50eb30b4c0fccac70ac902661d283ab0762164c0fc80988b27379c77f41f987620eac00283a5019a0304031806100aa008432481f920da440c3c38de301be09bc85a844f229205ec1f885ad0822109411990170eb2445a04cc3b107560ebc00283a500c6018402a8023002600848848f27229641f489486491b7e037c109856f1b5643a41c58593006e0fc42d684132046090c3f480988813003c093839500c2102448883b9028a41ca488c3a5229e0ed44889144927709d492c4409872a049c03084091b3507e606081f888130e541db840910ab21548584899a3020ac242ac0610282419a3acc03510a9102606083a5089e003c0938395081214dc0028de70eb1102600283a50182454c78983b70772451c8a8840911310e56093800f074a017c1ca893b1f9e3f341d989111f7d24ee02f83a512763f641d389111f891fa609587e89277017c1d283ad07523f0c488c5450d27008c009848509f20e221cac3950d25) (q (ReplayFast.packedGroup 6 0x12c46954025804a2cba537ca6f098612bc5384a6f94fe12dc5374eb98fee13142588eb79906195c6434eb599aa12e463d4eb183f20b2a756c4a30e421272754c6150c3234b2753c6150c362efa751c6370b39198632e86608b4f087c1ea85a69d3f07540e9896a9d3713ec29f4cb587b232d274bc6370fa93a2e2878e8a9cb3074472c86389d27116422b8d049d1f1e5431c4e8b88ba46b2743c4d70e752cbe00a8120965b2cb45974e81994e196c6174ca99952195c6524e7b9cf6352a73fc4fb0a8920b60e88a2e89e320b42784e7b8cae351a310c61f0c422e42739d1bb09e139be271873a98933124733c65b0cca3522624cc4b0cae3122731c45908ba3352667c44701a11d5e3ab915e96b312cc667456383aa2d642b14e5f8c5e182c29bc5550a6d37061af8dc09cbb107433a4189836209b40c442a381ce177413982a29cb345944de47758eea395632c86631ae139365d386571745392641084749c0b38143784c3b83aa30ea637c36706ca31ba3a5c2b7166d175e3b685d722ad124e166874b09251a36045868c987730ec5224e4789fe1d52721c54b0b4538fe0ea8b788fd307dc3f446a78de61a9a71bc54d0c4a16cc71ac1f70afd1ed63da8e318eae1682716c475112e289233ec45d0a0a19f494c4e2b912e1592714c51f0941389600c802b0241388e1b0914b22920fd480b48a7856e0d844534c3f987e34463328d109c4305d470fc0490241386e26584b518e9386626284b11901385e2658c7a9c2b1314574435b86b60fa2709c1090275383e21c806d1fb136ae6d591589c0b1d442784e03856e370a6ffc45d0a0a46ba6fec3d9172d37d600c802f071123fe307854f11fd37b626084c51925379e14d82449357021404580bf135512f66f384bd099a102466a4de79bea37b46f34df5999a338425b8c769bdb12bc2618c809bcf324c2568d129bc7185430d8617176d377621b843915c92c5e2a685b30b452c1e5838b170a0a2c4a583c50b0a122c1a6edc12d20f5375e25d84cf190137566ea913b0a6642ba6eac52b0a4e42aa297d0ad227214bc89e4dd18aa607126e3d195083108ce14082329b8b2e8c3328b5a9b87073c1654dc188aa0f0a3aac46309aa0f0a3a5c6f30e9519f63aa867d235d36be1aa83e89b5719f43aa4da3809202a247cc50911f12b6e0ea8ada9b3f00b400d811a9b3718c42ab860a9b3301b40a64d878c0a17f410185889ac7143c6854d5980a20e2a681c62f0c1533ae56a82d28563038c15847cd8f9a085a671c1d5039e279a64fc4591937115c6834c6983aa074c4aa409f8a02027a445c36711152c6e58d874308e1318e315860a914f229c23b476b9b461daa61dc1d312d930661b3855c98171bdc29888ea980f0adc31283ec97ff0adc1654be5958e0b4a59bc8a70e692cd63a385cb02992cc609687470b96052258dc53114492c465638a248c9b19342d04adb83a6258255cc4af097e342a54cc45508e52a5602580aa949f0ba43618ab4938703b405549a783a623aa49bc35b232924ae31485888d430314350491d8c5e1622488c10f006123e62858cfe91e703fc08d470b8e160c62477c9c90cce26ca474c8e90cc6197467048e999be197c67c48e191b6195c32a8cf891b733ec32e8cfc91b3236432b865919bd236667d866319c5234e46988d90cae19546af48d991a6358432e8d6291a71964331865f1b0923164628b1b0cae2c7a462c6590cc62cca460c02d232922e606786a0916700b400d81209153006c0f746618cc23182452c46900611c0627c86e6837f06fc38048a388ea225e2e1876a91271e54447c6f30e7e222616685eb08e521ce67985bb19d521c62da85c1193921b62da85c11aad21a609691bc90cb16d42e08cec90c716d42e08b2890bb11ac30546e381ce1b8a426c5ef0c9120f615582689073205c0df92e68fef1fdc61e865718751fde32d866519f51fce2d98cf08d2b1a543bd85a68e131fcc33286670e111fce3f986590cae31423f9cc670cc6314a3f8c7f10cca199c58d47f195b6198c57047ef8b12166a3f3c7e70cb64bd2349c69319411f9e5278c608a7b110c271853c8fbf0e0c3ecc1e507ad1f5697486570caa35fa3e4c7c90cae197446947c99196195446247a58f4a195c3328ae28f4b2ccc32d8ae08f1f195432e8b328eff1b8432b865d16691dd66a986571a9d1c266b0865b18a11b962c485948dc32ccc32a8b30897b12f425f84ab19091b7659485c116651b6625f84ab16211b4e27d8be6800309c400040d38306034a352c0d90d49100621584008d3b2a6454a45db81c21e3a00ec0e10039171e3088be48b7b00dc49545a584ee1a7229ac4f7166d10c62808dae82b7064c0ad4181820a1dd2066c0ed0da5032e03f80831c4a388c0408e1b260e38649938e2d0bfe17e4372402382ca00b40b19195031e019a010c021019a08e400f80cb239e47cc030805f02be056407b82ad0046465416f84250f4a018c115826f0a6a0cb429184890302019c94e86d90671042e0c8810a87fb13546ac43fb80fe01f40b74249901a1694370807f01020fec3f9883904920ae4384831887f722e436e808300fa16ac45287d50efe16f41fe83fb06ce0d8c218886d10ba176c44b808300fa16ac45287d50efe16f41fd852d0b8d1cc603f8081102d176e32385da8dc3169445c880d0b4a) (ReplayFast.packedGroup 6 0x113a7f7d2090ab9069639381ad04de06920fdc1ad04de07ea7e9d2190e353e3e202838e9ecf065c29f4c099812354a7aec63105fd0c6615c8223063138d63128e349dd714347754bd38a2e1bc23aec6110eb92f460e982b716f12d7e08080308dd300643744ac5809202c252ec0490062043c0584a4d89fa0e041e14a3180ae28c2519c63f04c63c1a518c05900ba3d72375c41f0846449a0ecc0df04da06bc01b823d042a0a8437581d8930f191c13240ad89fe3e3a020c0410159254e02588b08347297451981d312a5034e18984290b3e034c0d18bd291db3bbc1aa806690ab13dc26886fb80a20f0a2c9c32505760c522bac45d0f6d1006231885485e3348c2588cee851b038c200425598be2f441928b5e840f0a3c10241ed82fa03948f64163851a08e205bca1b130e07544b54073839e07445924047808e2b140e78a4c808f074c0e88a3080170cec27b85250c22035c0238593090611fc2a28ff51ca2058c08b864903da0bec1038345200e01cc35f80b70d22085426d81a902f63d4c1e0856f0b2e0bd4147800b0c520bc2103c04709063fd427b8e510c2215141a383c11fa507b62a2840b0aea081c1a3825b03d9081e2ba8545068a1bec12a840b011a081a37dc575081616ba103c3c11fdd058e02384831fea394427b8593067614943088207047619242d5816305f61aee16d869a82c7035c01d80950d22136c0d4817702c5081e1038ff509ee120c2a280470c220f0437d42078d763fd427b84830a8a164c0239007040e0bec12183c111d9081e02882db040d1aee02384831fea13dc2a285930c223d9c35d5007a00e051c0a0905aa00f402c7ab4f67874a1bee7288fd28d77401c1d2853f0a8a035c19d8525201a102c1a386fb032e0bec039869109b606a40b1c17902c63d3217dc2fb028e3d9a05bc0d700e61aec34880b709b606a2806ce510c91401e80381412017050c7d742fb9f1a050c7a842078f46046a0dec20b040e0bec0de5007a0b63d5c1d890588df7014416d85750df500a6014838aa003195432e894a9ffb0f042a24ffb836e1e727fac4f7090614fc046819501fa01443908301023647e40ba4ff3896e186431c91c91b853fbe028838b0b5e00bc3ce82609fd70ce42ccc0c5089d0bc6186859905e20bec2c1860a9fbb0e2c016811a9fb7008c0ac4fd38c92102c38b459382d605a402384f7090614fc7e981110602164c3908f4c9faf0f042274fd3890601440b4804711e601440b58169023603f47a6cf4d1fa510961a7842507393d360a381431e993f4e7b6814120593f46061844e8213042409f4fc7802e3f1a7e5c19502790f1e4ed809312c9011e27b8047078e03c42a284dd23b902ce0d7823d01653f1e016838a878f13dc1e34dd5a3a615121e3c04723a601d41e38544879b03c41e6452f832a147a144cdd50a5d06ee0dd828904093ece07e8b61026d341e7b4820b0212033c09b4105820a341a7d8c04302413e9e09e813b0186005c03a49399272314c0cf89209273069c0ce89389f4703f409d4fa18522082a7cdc19302793e5e82b82411fe53026604832517393e3e8a083c29eff11ac251400384de000a7bdc5ad055d083602b820c9ed306f410447bf8112021413087be980310ac600472b8e7e1caa7b3c14120912086981882111853d8e06f806e86a310b40d683509cdf0ae41f6489f8c2211e43054895912a195c44f453d89f214f23c1c0a70f05211627c8e6e8fbf16b43ef46ab8b522112095c05902550d462bd86ab06a13d7e15582a901a13d2e02891a502393d1e26e853e9e87050483a438980a20e2279dd1cb236e4c0a79bc26904ce0aa411c483d813a20f220cc08501161062074c133094502b607480ac800303640004857899a133c42b4f33832e0cda784d0db1e1243c2798c467239d3cb61f480669e5305d407f890e9e4f01440904f25858a473a75eca5900cd1136226851e8e6f1cdc75e497b92f60f644ba4f218446091278fc04f03d11fb613587ed02b92176317885c9e3b1a7488790070486433278cd1cf02e93be60458ef89e2b436c88d824320253c4e7899111201e090486b4f139e2608f4121900a9e273ff411f90d09e2343bc812824322553c36190831f148d3c2632990ee9e0f09ac033867102cd3c0e18e8aca9e030a0411a4efd84460c52693c04723b91136061844c9a0f063409c47ed83e61fb411f822e9073088c41c47a380561e8a65acd07196a349a010c02102ea021c77880ff259a01440338ef986aa00c277ac3e90aa20d541eb428b851608e2338c1f30ce108b62cf822c9de300bc015920d1ddf46540334eed8186148a770cee1157d326e7318c9b19b52ce63188ed90c15269618f8b38931b26949a9898c9baf13346eb4eeb839e085a773c1cf25cd3b9606280c3066d3b866c1822318553b76086803085830afc16080309db30b0c76c46c5809a1b1276cc2c50061269619083251349385e14882069bdb131c2668c7699c337b470b8ce09daf18cc23582c50c15386e0538416967f0c7c1908b3e978f130470d4b55978e0c945aa4885826a2212767c4fb0dcd040608081030c15188630a86208f0714043c14ebf977e0c746144ebd8c2e3492566c65518512b065608325159929d627d864894e729d432b8a729d6b0c0c4914b2f9d6a13142588c848f3f1e7c8c64a7199f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2e0c888c1239d1d5e05385ad1b8d12b622e81550ead0eee25691a70e560eea743c4670235399e52686050d5538561bd859a95cf2b9c70a8afc95cf132c2608ae69b3713548424d9989963662645c9a517c100a600a80289243153471a49098a3640fa1f5c3eb11fb2424490832511f9322623181229897399c6254c45988a46fa63fc5e30c71025e06b809695b33c0c56c4909863e0c744844b7985722de2179c2f3094531b626284c118d9298e06c809694af295c53146158c3618545c94c758c42189c5e04c3b8c224022000c1830001300627c8f72841b107c10647eda43e1fb2489c08512252ff62458c008e6f18dc39b4b4789f22ff242ac46310a904ae1d3812a8547108c151461f8c3e3a2a597c2c918751cde30a8736930f31d4597450b89f23a1a202c2c31b350ee663f8c8b0a1632221dac1eb03de06d44c343b3809e471a1c5c4f90a8907c602780310236243c0f8837701590d560268355080a0e2a1d6c3b3168e0ec41d683a91f850ece1da83b9076e0ecc7e643b9a2860ee47df43b5876a45128bdc115021e14da8b9c3cf079210c28b4c28f0415459e26a8358a2cb0c748a9515b89fe10028abc2030389454e15d82eaa2a303f409c514f8a9e1aaa8a6c62f08c612728a4c5491c690ed61da914ea08306e42b5879c9c3335240aa894a9aef35dc6bc85c11afd35de2da85bb1aed335e6be8d850b66360a666c1cf03a22c8a63bc4c719ad31d626784bb098e31d25e3cbc71c3231dc25c8ccc9fcf13f41e14673810219ca7f2d0411fce3f928a3c54f1a0544ee25180fd1d5944e60fb9129825a0bb20a4c12d0291449e0288483234a048288bc1d31817302c16951118ade165a63cc60108fa1b9a3abc3d90eae1682236c54918310d6623183c300a20e2c016835906aa12742518195240204dc23680670b8d1e2e15d878a887b107c21e4b1196224c0a637cc6f18f20d8c65551058caa28b287bc65d21d3195c51750e38c6e234a869c3cb089543260a18fa4a18305040a18f48a17f12647e5506985723ac27e0c5851f410f8621483e087eb3f0c1fa8fc08cf72d0483441c38cf6070c4ec505380a222cc1c65041811a3f9c820824320a542ee00c802b023942de07f91b893970d9c57341c3838619ec1b089caa167044c08685368e23014438850a385b6243a33dc67b0385109e18e832518610f7e21383de9c5b01240ba48a586ce38b244ec10311490c562d1889d0629425640e81e320ed270e02489c28d4f0124055414982921a9c55a4ceb83a633aa849c4f711a52d5e59f8b569ee717bc2fc91808ac3074c2b082d29edf3dbc8498f730422428a849c215041e3dc27b7d0951ede084c84950b18c7a452a2b0cac70ac12de60e98b78a1570d548ca508b89ee1512204c4092116131c2668ccca11710248458d12a11b110c8c3508b8812130466a50898322473a6d3c60f1b4d0ed65a383b51f9d421e2d6844ea10b118c52650778b560f5a2c9c2230b2541ce0cb8520a0cf03b40544e1b8b5a386a5e6c4051b5d0f861a683e08a27113c833918087ff0f041ff844e83b708440d68037179a076c289868683fb07f43ddc0370f7541be02291dc8dab107c1d386d4a0d7113c833889981e62262833c44f09f2114a389c0f30e25361e1618d871b354166216857b07391f861098f628e270a1c068422d84f208b2106c3a70e250806070820c827f064c09f412f84021f8409746e38bba1b8a3ddc7bb00dd3c3602f80ef01a137b60be82710cd533860ca8138979f0f246934bcd81c201ba5aec58d0b561f6a5a3cb471f8a0ebc8a54b47874e0eac7ec453399c2133c6f645278a66149c84f425584aa307c18e8bb694c72ebc62c831d182d295e52b8b5d064a2f3a52bc321063e2d1252ac25506420c7c5a34a4994aa292452b832514d929567868a55063a298a5adcb5b064a2f3282bc0c323153f9e82b8241047a3f9a82bcfe3047e410a81fc1350c6612827fac45d09dd3e3e6d28b431b5935463078613036607ba5a1c04d0c1e18441aa8f8e94771834308861314762d0c25584b316092d0e51d860d0c262d0c7fa4a3b8c1e183451d8ff5095e35440e98a109477183c3068611095612cc51d4b43895e2c724dbc60d0c260c4246fc31f06422d0a46ec8df034e067c46e48df936e067446f4c3d81e201e24d2c32113492fce5c28bf3063a30f25fdcbfb17260c74621503b92e231a44dc4c2d985a30c43338c94985b196c32c8c2ca05703bc03c488d8a9a2232804c4631a053c7618f8f1c9fef115c2578472906f16a481540878446022c0428089010e024c8048ff707b2055441b502b89fa0e0420c502586fa1002718c015004e07ba277c3d91c6213ba811c5ad22d1408601a86a4a03711746034f87810a02241328085002a022401385ab03de098279fcee702a305447904f3d9e7a3e1c79c823d1e7d3e1e11f82411f0d3c7604280891e393e7e23184d109453e1639481ec9e7b3cf47c282431f3d405e6e582ce8fb316ac1c287d8a027099c807c0eb0155402e307861320152c66307860d0b392b6e07080df1da107f60d6821103f928ee67381d313dd25f64be8b1903a228ea54fcadb153e073c504500da45227ca805c25903d5338e671860f0c22402c4ad4ce38c1e1844671500b83a62a027fac60f0c22184c66e89e503a62bf2201c40301da) (ReplayFast.packedGroup 6 0x36e06d812a99a3038c6f641fd842207f25a4c28303790bc666882f0915b02144564911969224422d3c7cf0b4e1e0a8d9c01b014a01446e34bed97da30e28d8c357071f01441c751af8c5e118c2698eaca35b182c1ab847f07110dbe1b7853496e70d945b95187a30e2e0a8a0c02d228146a6254854508110dbe1b78e04a34f18bc65b4a999532182a8d0c11108ca216a8c3ccf319f62a0c2c98beea29b197c5d142b584b20ad21dfcbd7077e3a6a749c4d322992c2625d84c719a512fe25f84af161111c67498470a2f716d46b4516f83fe1092643c2b7169529561bc841a91f323e4643425594aa09525acc3d90d292ae655c8b58a1fb185c87e47b788b21eda8b2c4c719d132de231913a97db32dc8b28beca2bb30e418e8beca28311a47565105868e065c0c9849e8d2b0aec34a50fd8c32186c5c550c58b5a1d7a859ce19185142b61bb82bf1c0942a628d816c952b03b454a509d8fda0d1a84ac65f174d3f9632d8c569e4b3c9417f4f7982020472790c3771e41337e31b88e0899b131c2668cde9ee7151422480769ebf040c7934f458cba4412171c5ab05c53d062a885531c091da6141876888a3031422849e5a18a2792790c54f070a337277cc77d08a5242623184d112113b6676c80669c53134c25081971c5103a631980e889df15342774cd1898e12ec6684ed7a3623b5a698c36f1129321e6438d309dbb030c2904ed99be21fb266ec611103e22ba5accb5919b927964f184b313c9381608c8e049d1f098c6bb82649cbf191c2a24c77897631da724c8470a89381608880309bd3195c6b44d038cba4bda654c33101a1227644e8d02991311a4485400b89a2002c6444c8b88b23924981416d89ee05b2640c4d1191105b6268853e801705b4005816e8f9307443e44bc3877214242878c8096a3029c2808174934b13e440c4927924e32a2213c9a516a226942138bc286a344fc89890fd21b60d4489949a599160c744d28b709b2b418c7dc814121591c2e15d82230e1535de02581ee9a83070411b469584461a52699c2b71a811c2e1ec845d02aa1c2c27a4149833e12d40a44ccf9fca051479e4b39a60611740aa8e0495d70bec6c6909d028a40ba1fac1cf03a22baa009c62700250fce1fa8de907e60fe47a24973967225ca627c8b10a8930861598260967307544ab4b15a00e42a256fc6050b1102be07580ae8baf074450382990bad00360068b14876700341d94a5d801a45ea0f8c00d03e124460069094913b003444e4537801a14da485c00d1cbd22d600690b28e27003438948af801a2ce240ec00d103922b60068a5c815b003405648a1801a3d7a44bc00d1df12256006891085830034160488b801a333a43fc00d1db114ee006853a90ef0034610485f801a242a386c00d0e19216e006916e81a300340684847801a4572018c00d0061207e006914090371de43b848198b5a26c2404cfd117ad20064458e8e8ff316b437347d7958e281a3e9c8970e691f263e489bc8f9f16b405382668f933c843b647c582aa024c0b747c19aee3dca2d2c5a9230d14b617a81ba8a530dcc7f3403b807609040d78095189e1692249c00d02263b72220c0f308810fd61fa8f4087fb123c7bc436986960da21a8c34b06a10b8e0f18268818316a427c89b080c743bc7ef8211221501861078d9680bf131c3b5401f9ec20b8c7dc4013825a0adc249400d8f9200340098847003e0c1c090400d801a164442383050b1e0c1c02f881b0fa622844048bd11159017e4238307001a164418280c100be1f3c3e287c10a920adc6038ade80bf211c183800d0b22138418280c107fa017c40c91170ff1017e0fb805f10ee34cc400405f80c60184096905100c6018402f812d1b2a3d4a006c00d10b5030600680c110b6163c45786571169030622a800d108e0304031885b09c22f74182885f112a21fc22886630a5214b43eb91c3103d217e22a800d10b614d427b84e11ff9216e42d865710bd467e7b79007028e050c17d919d841e3d4a827c211209d466679e8f13028a3f92648c5ab0eb92f6e3b286f317b6157a465d13520c9212e2d58ece908f211c32d88470cca232a423c84710952fa610a8f9897bf44d483148478cae211a5ecc65f19212c7e58f8bd9086e2f7a58fc43308722fa258ac611020211fc1d946c38d860bb24beca9f12f900060b58000960f2c1c58f8b14a32f001c7774f218bda3c822e6c5cd20dd464632a8ca4a3130e9c8c04b4187f200f41d3834b0daa3f4c1b54983957a0a6463345cd836601148c580c51682260a211c42304e617742e651858b22234a30ac6190c29460e06d80e51ff12f561928bd4a3030d2c83c5135a26a12442469132a26b44d4247913ca2ff35cc32b8d6ea0f30174216926a9fdb195432e8cc8968316343ce467b968219ec7f683f920f145f62d6908ca18b12bc25f89f2887f108c2ee843e81f703ec0334d638a9a16cc2774d538906047a48cc145218923f60a290a48f2f08343cb877280070ebc00143eb87d623f448c4b1f963e143c5844c879ac6354a5afc5090a0a321a597c05f00862d7a522cb2f131207440e98a44a287253432b8948a07f34ac804c6571a5d1b8e21186e29f8703cc2294d778912375c25a8c9299af35dc66b4fbf85a61436286821c8ed70d9c3b58c189ee7375c64284cb1a253c0e245848d20bd)) (q (ReplayFast.packedGroup 6 0xe24644859a82d70e548f4803b03c2242c38b816b1cfe2f5c24a84970c26043408982d7103a182a0b5c39506020c1c01d81e1022e13a4086811305b6166c3ed816b0c8e23c40ba81810707042c24f42d58e2e15120f0c1e1121600ec8f48307072a045c6fa91a50c26044c16b881d113d078601d890b23d20c1c18083950c26043408982db05ae207448883d70b3622741a381f3241a07145d8828f01860ce201dc307060207841a2803b00ce167485585ff0bf218fc1eb923517ee1fba119c8c11d5900ee8f48307072a184c01d82d512ad05ae3178eac8077242c8f48307072a0b5c61d90bb00760304274838280770e5418381e112160b5c61d86131e9600ec274859b0fb618bc2a786470e2e182c24a85408077242c1ca830723d2078416b8c3b1e960c0485d8853068a184c2cd87db0c5e2d742a7889d0c8e1c5c1198101009215140b285330076247438c80c3075a4aac4ac87ae80773db47dc8fd91e923e947c68f7d230605ac01d4c3b9876166a4accd3d042234ea118c62f2275078611883011216079c0f181e1068e42748f380a883c308c448581e103ce0e5416a91e9060e184c2cd889d8a9e22724abc90b03ce07842b5889f913a166a210c42b08423f32118c2311216227c06085a91e8217fc85d83d72156019c1458a32913f242c1838231113e166c2a7839509a242ec180834710a64b0448e489f84620c04485889f060e166c2a78f4b23e20f5a44fc395113e3202118d1e9060e0e54118890b1e8213a429990bb06520e0e30991c906ea0e0c160803101fa132442e859a92170c1c2ce47ed8fda10cc21c89de8fdb283c21a89d68acf0f0c32383d684630c1c11884e91bc204642b380b118ea16722b3c307046213a408c8111072a118c1a382d723d2159a118c34725520c1c18083950fda14cc85d8f4b10a6213c11880490162242c0e184c920ed08c61838533109e0ca47a590bb25520b5c8f483950c2631c426490770b36112c44e801b07d208c4789895912b6388c4ab4c71909e070c485d06d1f8a050485a47ed868e0c043f691e70d4d1fb608c8111072a118c1a382d723d20c1c2b3c6130fda242c2cd41bd851e06f21cacbe3060e0e542b3811709c9159e1838566922b41f448a8f60930f3fc48608ff88acf0e542b38e7f11a5159e2ce8395022e159c18089870652030436dc4fb1fd5159e1ca8117097a0ca422585010b3a16a44d84471994a31c421b8c92872b2f8c18389270db60c1c1ca81e10b390e56238856709061214183859d0ade227c3e08394913f0c1c8f743958c260e522b3c3070fb6191c23885670b3a3d041d685879fa2478c2254567860e167423886db0b362d743ed863f0ace0afc44f8587038a2dc678081f3068d1b6e2388b7123d20c1c36d859c96e30c1c23891e90b3a0b6c3ed85670232207c702835d1e8229625afcb5f16e11f0668987c0906f3f9c41b881e8db70ddc70246938db61a4a689cdd71a252fa67e28f4907f23f625bac57b1fc12dce7ca83a91f25273e7a289c9a1d228aa42ccb7316e9214e1f28207068d213e4278d431f1a084c86b484fa1f62fa4865482780a23de21c6c05107191ebe4e4865f139d021e42c884f104e1f943d7808710a5325664a8f989787197432f8d5a924b106c52c447197c611c208ec02d00360472238c9250c6e261c18086150c721e5439f8ea309ca0ca45e180c105b647cc1af86370cba11c447051f38c6e13943ed91f18c8e3fae2a287171fa23fac1a34a998c260b5c54c4c95a2060eac8834bc3a1c624925afc65716d90ee65e183b916be32524e8c6570cc63252438c9cd0cae274236dc6db10e147be18084f70b3a0e042b789b11b5e019c8f391eb889e15128f4c301062d478e291853ea3bf0b9415383a7055946f632b8ccaa01334ac6a3850f1b09344e26584b91a253e9e1c0844a8ebf16a43af4c7b88960eb22aac5550aae3812492c925060e261a492c307124e249418384e50c2631ec1808fa72012477c09691bc9f4f04f47cd8fcb1f4e033c06183470a860ca483551bda1ee2f8c8de51df8cae2f02642c6571dc131ee1838d2b19f21cd43a385cb06022ef4515812d00da052a5b7c993025a278a59ac29b0f912cc632b8bae924b0c041838b35178e32144928c7b19262dbc0cf8b310e692cd61838b35178e23a48f183070602198c50891df0e6a01b43a385cb0295478e3318d12966b2f1c5158ca51abe25246958cf900da067c59a873490e321c465351df825a2e928edc433198d476622b8d2ca3a7323c3318ca099470c1c3ea43bd886a0ef2349c6931945472e2318e358c5644ea395c5490ed50ef61b083bd0e5611da1ddc361072e0eea481c81d10fe171a457c9030a6e22ba6e0c5e708e92d66044808504cd2bf62a685c11c692bee2a6845916b112fe358877704d112ce25f8afb09662bf22aec54b0aba37041f651c98b521f6a8e3c4f72049468641b8e67234229328e1c37d18e930c66178657186146e61af91b8a377074c5ff45e58596179431c4c3b8a9e30ea8dcc4550a6946de15d913898d30454087881c946b31a481d81d1146929e621c8a789ebf11547f34f418d5620dc7a04c7582220464488443f81ce10fa30cc61918e9387623f8f5e804319040104df982f238740bd92dd1bf1459e31f8ded84d20e6413346e38c56459a095c2730dc5) (q (ReplayFast.packedGroup 6 0xb82057c317123d017e178865d0caa02bc66484730caa1c2c5c2805f098e1784400470b8c3602d632a88e1098e02d2239c655175e33a430d91650c721e5439f91bf1a7102be05782f1124600ec5f9859485e3248c32e8655177e197432a8cc9015e0bc47a28929007642ec1048ac50cba195447088d31af62af44a584d7098e1e4a178c03b08c60df408884d317e6159c3d785fb0e1502d632e8cfb10023fb2057c2d705e2217c2398017016203f418780af016a20b2057c03b0b1a00b401580ae91ef2d8403b88bf018a297a239c85f124623dc01d858d08e5217e08882f0905b20b432b89c91ade2aec42f839503a2411247bc6550c2a31dc470865d1fda200497b482d929a332c55f8987105a25aa178c13b158a059417888f71242245c32b89c91a8e35bc4a48abb10be05540e89028922f2d3448b8c1517f229845f589af025a07444b5c0931fc52486615894d1a96261c4168155205123de09d816505e23d148e686550cba35c48598d2d177e0744096902885e30bc4494830e905b35cc4168abe8f3319544708c770f311e1688790cd041e43d2178c2f111a51c2e3098119061e207401d837d07ae18fc3058695103e12b65b88c0285e3165418784ad21760474057c20907d211cc65188f70e160bc40578bb8895b0c3c09d803b0f0a2b1408c84f709ba0dbc4b58dd103ea21442568ca311ee2ee466b8bed0a9a15fc3b88779190a2c5a256cf45239a333c25647858f0a42ec11b4785861e00ec0dd821f158a046427b84dd06de25ac01782951e020fa45028ca311ee1c2c5dc8cd717da2c5c2a6877b0d0a24842bf8a530f0a2df2502c6551e8a197442789f7897634b24f2c357036d2586042884f12c126ce4d986651399258678987be92ab2584333895493c315ac2e34945928a182a4d0c089010a02fc0648c2092d707845f147538b521d4a4a2c1c5103d0bc61788cf488a311443a2493f8cca255249ed1d70a891d860078f95041e3eb20dbc1b70ec124d6494891e87df06ec82842b58c4e0fba025c04b0569133632e84cc917b22f48a448df8576237a45ec8bd140d24ce22c879890370f6440d465f8cba453430d865f178623a45518d57181a34d457d8cba9253163401d49078a96153450a481b972e206c71b42f199de33e42d982f0920b1cf437e82ec87df0fbc6ff48f791ee2e443118bb491ef18943138d228ea738541eb469590a2082c1478346895b213c0dd8f1283c32d548c540af815e241447b40af815e2acc5308a93153a29f42a684ac815f327c14d80af04461d4c3a1873503c22e4465a86948ea703542be8247162e1d4a385c70b12d523964f28a1113ee12ac4f7470b940a289c47289f7134226bc38589e0920b24d44948933122e24fc48389451cc60f643118694815f30745a68c0517d6308c0fb83d9012643e405790028f27024c0fb900485e30bc467a46958a9a1a523a9c093198511ce239865d14e111ce87e86390f2a1e4c39f87530dfa19742398bfb237e33cc1ec8caa88e743f45fd8473237e334a239c45d08e613d40aa88e3120a46dc49e4bfb9a0a3fdc66c47578a021d5a5f9c111235d2fc62a583ec97df19946b847418e821cd25f6cc1d127e348c69f8bb519861c2c5594395872a331a5e5cbcb0cca199c6a742f199de15341784bcb989a198c62b4bb99afe331c5de8d2b157625246a3870b184d12b62d984ac9733270c2a24785920e2e645da8bb901260f643c24bc988b2228a5e2c54911452e9e4e183d296b714fc77691ea81330d5c04c48238a8e208a5a5c3c9078511ce2398bee91bf131c22c8dcc863b0c7446f8b5a86430c7c1908b4a91470d9c4518c1896af2d5c0a381431eb12d5e7ba814520652c265f68b7e94e32c2453849879a5e04b45e047c1930e34f41218b148e9b12a43a687c096ab11242a2436f82320dba3cfcb5716aa1e7a5abd12f1f6a0ec48984b55876e0ea47db4b3b96760c941908bc496772cec18f8b5290e742245d8486588d2318a3f9c7f310ca21ca18ecc0f18a60c745d34b3f818a175259ec26702e626c24abcbfb16ae0c9459f8bc88fe733ec3f98cf6925b33e42da8cfc924b404c131490b8cae3f9244fcbf316aa0c7c1908b3c90771fd4111883a88e332f4238436f903e0dba44ec6650cb6329a42fcbbd025a34aa3f7d1372226167c89f47af8c0e182485685668f3f3ee41d591328f2315944758367198118be9408d3885e324b466d8bf1195a12b466a41e185e20782299ccd7179513a60969082894f16cc8bd449799ca46fc69b439586ce33e20f0cd3f237e33ba01dcbe3007505fe21c8b7a82d7190431f806711da249207dc99f0137198c4cb403b872a1224180803b02d618fc0bf81e101f612541a2806702a60ab424b8bd705ca02e485f851b0f3e3a2c20f815f1226056404d822a892f19042fc86010a72481c253818102e912560b08447068e09ac9608e6a888f05e40bd815925ba057a07dc1610c8217e430085450a7e08cc223851b01f6019c16f885f25820d14117826b0b3e39ac0bc832283c305ac01d830703c2045c27441e1822e14cc194417f82d600ec1808a5900ce0d148f3816104d605fc960844f1cd639fc5eb817b217e057a0bfca5900ce0d141358161258239ac0bb817f0f2105ae0b5803b1b6e242a0b5c395060e47a401d816b0c26043408b811305ae) (ReplayFast.packedGroup 6 0x197446f8379135d237e2a58933185233ec46f8d488647251c1918c248e0b438c975803b12423a5c4f187051369278e22184f909ba15124dac63711c247347a284c71cb124ce5c28b9b098e24ca191c649064605546a249afa2c614d24a2c659141d248648982db11fd244e32a89130f1d245e15c8c869227197431b8f45177e2f443ea42ef85de37b2481c50f1fe9208e64088230b8d11d61b3847491ff18dc0b28922919f195432e89f690cb13dc0cb88930802148a42bc6fb1fba0f0a41ec4f71e8d20de3068864903b0e0441b40038426000a30cc4890c3114a623285288cbf190428e85450886296432f80668f5f118c7144003883e000a3d0cb4905fd1e6696681748e9b0adc15c898a82cb05943a687939e8a18dc3ea854b19d50596871878f0602059408b80b50e9912ee3d689a882cb1e3c01d83010caa010431b8793022213740b2865d1fda1f544678d4921660dbc1ec802f07d242442ca84bb17e634b23c9c78f0e9a0c0405ac6370cba3a9c05a474d8082340a39bc1d314811c1632e8ea68c6b0d9c1b18c7c8c63074c6994567898623822a8c293068d11ee0ea8964870b1df456f42f199c214fa177c04905e107ce18f8c1a8083247c020858d05de01040f9837d070a16ac4168027010a3cda1c2c04103e60bbc3828637070a0cbc19888d309fe2abc26e8e48870b01040f983470c6e0bbc1be932b11a6456c29180ae83e711ec1a282ef070a11ec2d5883d008207cc1e2881d21c511ee17783850b56438c307893514e90e1617780410e0a0e14197833108f618dc4698493955e211c1604385870a11ee39b86370caa1e6432e91d911c10e161a382ef00821c14871932b0c660b04224876908f64b7479241f38b5607cc13142efa1c60104382805f070a12a4177832f0662124c1be84f70a6a119c2a842ef80820bbc249c493070b0104382805f122e0df427b84dd0a6a119c1c2832f0662154608d80151c910e16020891705df0df429a860520ee13dc81283472656148c7a341f3a0ee154c14540e9868e1c5c73f407b88c603a4075404180f6010431a40eb870a0ddc481404181d6010427b807b09520b52020c05f0c1e18dc07581f3008216ac1318269260e1ac4177844b1dea278c2cd42ef8b56098c044882d107a2512020c4ff00f61c1431b804110ae375c3a6838506ee043c481863f1dea349c78340418082166a0f9c7050c6e07cc2d5826304d2166c2a78a5316b907ce075807b09521c1431b82ef10ae375c231859b0a9e07cc2b342ef80f6017c38280eb12421542075c7af00f718dc46982ef00f603ac55784ff00be183c81588ff0b5619244169127065103ae31b807b00be03ac2d587db234a234c2d5860f09f629d40108bcd00ce483471040eb8c6e234c177863700f61c5c3c9854f09f615145eb84e50a361b4c07589130e32247223dc4fb175501ee17787050f26153c4d782ab20ee1e8403d89170b56099c2a790770c62183c79b8ef51be2070423d8648935f18dc46988ff922e1c143c9854f05de3c044d7805f136a40ac5138c8109a20ca479042ef8e0a017c30787930a9e281417785ab04c620f413490770d6223fc9838daf128a112c4f1c4ff0af21924135816705be058411582e50106111c20e82b0928b449c40e48ff8c6237d498381630b110bbe50287050f26245c02090e283e7349c2a7860f1b5e3c1c790896b135d010627f86310a9e183c557834705de0cc417a81f30da601044f1863f128a23fc7988e2c940b1c143c9854f140a16ac131826920ee294e3d093070c621df42c44a1189ee15042a284d11dd9281631b88d30c1e1c143c9891700be281431f896b14223204513c6370caa19743bf91cd124e3d146968c2905723fca508c7050a9e26bc31f88cf1e41281627b854f07ae349c4f1c60f0c923bd478349af8586455a4b5c237052a361a49acef500cd248642a846309a203a408d491780be23de31b877f10022382449c3c51ff921ce32b89888c6b197431a482d98d241da40ecfd71cfd12de4e284b713c520062f188930c711d4e07782688e1710d46ee8ae88e0b017c975465f832e148a31ac4cf17b1154632e84cf0976320a266c957084e0e5c12a43bf832203421bfc6330c16128c17b806685e3249435380c50471017e32a805f077e31d41bf805f077e31d483b854f123e0c041788de30c721e5439f91bf0a0d0efe02f891f0076470c1df84938caa0dfa1dfc35f00be247c01d83010b1a378c31c87950e7e470c32a847705e10dfe26382f0837b00ec48f40af9d360f2c5eb40998076248a02fc9350c6e11cc04c805f022e18dc05783710ea60f5c0de84a9123e00ec08684cd1cfe3a6c224887286e315442a984928583135c73f41bd81320f5c02f891f1bc6045c307811311ee18e43ca87050e7e3d14400810d0c8e18fc48f803b0c6e2a642fe86350582135c0de8e9b11e2146c78c42c18c6e197a0dec34709ae06f442740998e1602bc48f803b06fe017c1b882c1021a207408b860f105a12a42668e7f0d8a0084254803b0c6e026426684fb077e39fc28d885f8d8a3c62416c05f1bc60d7c08b86390f2a1c1439f8477100319748c340998c6a02623d7c655099e131c63e47938c6e166a02fc05f0e1718dc239c30112450bc632e8cfa80bf02bc31b805f123e00ec2c687530bfe030446942e18986)))) (q (q (ReplayFast.packedGroup 6 0x2c62c5811717c600ec05881bb07d62f1c47784270666446c86d82151f710fae3098be31d9e04648118a73071610448cc41199cfe16bc130809d089d02c608b8be3007602c45e3884f11dd02c6309803b1d9e02c4811838b08220e1408c89b2870b155c0e292c5125504665398237084e0ccc34e87848163045c31486130e2202c44c741119d9e16bc314803b0c26268445a860b070a113a058c03b17c6213c08b8eb88013043408b803b061e021c31482d70c26162c3888be3055e408c004871707590026086808700760b6c05888b5061e184c1579023022e0b5c00481bb07ca3f0459e802f084e0ccc32383e905aa2f1c3f791d28013184c314860b007624ac1c28008821b2f8c7d182db00760c3c086863d004e032410280bf010a02244d082b312c2257404287c715461f92086c03b061e18f401d830f010e3e8c16d82d70c52184c0868111023214dc30583eb0f3e00ec5f186130c52044408c85370c1611fc63c88191386112c20890c5176a3be40dd892a938718a408881190a6e2f8c309860b08fe0eb240ccfc307591e7e01d830f010e0b5c16d8fa3021a184c3148111023214dc30583eb18f211f43cf86130222046429b860b08fa11fc5f1803b0a7e151440c90c50822148c5da80cf04692066309860b08fa2d6a3cfc03b1ef60b521f5cbe300760fac1dc851d084e0ccc5ab913c87d731e423e811917c600ec5ad908b218a3dec8338a73084e0ccc5ab8f14821b00ec18780871f460b6c16b858b0c52184c3888be3007604345e38c2d138e0ccc3cf83eb033e0c72086c58b0c52184c38890bb17c600ec266810d09f2206432482af046e0eb43a7c41117690436309871117c600ec5ad90bb0c26191c08683ad13860bbc5dc44cd8076103e44e8c30821b0abc32382ee810f00ec0438be30666054c26682ac810f00ec187863d010d02c606480bf0565021e058803b061e021c16d8117019200548ee8027041202fc04482b30b2e25843a78db7178e113c27d840e810f00ec187863d05b602c401d8027002a477452d80bf1342165c40e8087089e04341d649c7a16a42f41d58f7c92bb2e5425c8ccf12b927165ab89591f7118d664c863518e5263e4e2898f138e070c09684b120d92a8e7b78aa30f8102c6058859691bb265c09689f28ea706843a980788163237408b80b100760c3c3a7c05105ae184c31d8db70e9d244686e911f042a3ef246ec0b100a200ec1878613021a18ec2b48f78821b184c24291110c9102c601d830f05b62f8c05881171b6e043408983710c7a24441eb82af0c8e103c45888dd06661e7c5248255113e255c1cb84c5203a4394121912491bb0abc2e7869314e60ccc213911f21ba090c80a440f8b9e2f8c1d686930a8a2f1c1998427227d02c601d830f0c7a00ec18782db17c63e8c3098b4b11ba18ec2258f410b5242ec324840f16920abc5dc80b091bb2d2c16d8be31f46156c2e783ad0d2602c411d8c75163a2f1c10491551fc243c40ed910c81632f8c01d8a73016242ec5e3820911b902c601d82af0d26173c5f181190ebe02c428e83b91e222a8c8634b4b9f460b6c01d830f0c2618ec5cb8baf1696270c2d582e304ce0a043a24b4b8c262ebc01d8bab17c60abc5628b4b177304748c78d41176b0ccc3cf919914912d2e5d785cf0d262d2c5394baf8b5245825a5cac516952eae27b875f16b52e5e16d8be3211642ec1d68b970b5626941774b9780760c3c5d582db0c762e5a5d5c38b15892e5e539803b055e1a4c2e78613169704748c78d410666109c34e911491bb0abc5a5884f11b92d2e1578b4a972b3dbc036814305f646748034b4b9ede26ca551c14702860bec80382431e6929ee3b090d494f329e42198435154529e653c8a7a87a30f445a548bba002450a13ac05b04e920ee41d88ba97232e4414c91c49723258c14e8a18970b1d145ca4b7d872e024c80e4b5d963a2c5c29a4b558b9e0cfa13ac1b104ea19ca5a6c0a715bd2d262d58dec963b16ac2a981df07ad2c5e30287d9103d20b61c0882c960b13448424afba37a331a574cef11c412b7e2808be68ce319c40b34ab38b7635b2492c55b0b290e561ca8657124926fe516865b137d27c64f889ec9533074c0e88a3694c3195c33289c093e3195c4f84a2794c2289a520c29f053229024b4cb2d03a62a6239bcab30e6e25a2559c1d103aa261254ec6630cb228b254ccb2d03aa259a473c8e30cae239a530c6630cae284a52fcc2b0cae309a529c65719e128162698115140914a6294811511291b6658e86d916092496665836719f911c62388d5f23b63292293c1c11249130e29390ea896f12dc25784c3138d28d62ad8a3490c7218c59643699fa60da2513c9451459283e078841a940b34c405649f79d0e47024d7c6f32605244e0538501135e05d2222c0b5123d0c8e221838a816b0c8c4898445022e02d2222c63712260c8c22288d3136b029c2d6803b134a008484644458646244c01d90e3022e142c30a8637136a1f5204fc445013d19c6338826a935f03fc793494791520eca499c3c5079610c23d6c7ad17292486078809e909b17e442648df81fa3882454c02f115120263608f288e0b0644404461b87820f2c1e1437983d60592191c91f12421954975803b0646186c84a850b0c290c8e31b88d312421c142d692eb0076184c32a84f90646) (ReplayFast.packedGroup 6 0x65c0008541230908e62ff8601240e0d720ccc5731086030c06786410832008c065823904f2066439990571fb608bc1358153065a0b940b0833d1ab9066601180cb0ae6210c13c81770186066419982dd2316008c0658005055a3f6c117826b065a057c21080b904da4b4a13cc0c30bf2180428e87a7032a122425183e70ede0ab4153815314620b940b0841f1f0a083211cc0c3019e19041f88525071615043b781951e660ab413581531462477c17281610172107c66886ca83cb15cc32080bf07e216ac132841b17ee0d0c19f815d055a0a9c7ed822f00ba10b401e82790d3e058205fc60f012f029c04b8b5101fe408c56f920d1de2033c0b582391709025e171857308620d0c3c181df03ca0acc05f860f16a203fc49b868f121a24cc8e792dd241a033c06181910ba6114c2898c010c060004196809705fd0dc645c91ce85c70acc05f882d05c50ace05f82b285c7029c4898b1d169102fe04580bf155e386c3c1837b08a50ace05385ab03c60b8c3e7837107ae0a041bd803b0e8a0acc35084168b27170c6e044038576164c19287070cee0baa1ffc76d056e22421cccd790cae35f204bc4fb0a060bd417c8305068e2f5c5f180f30ed228c42ce823b1b4e05840338d29088e0e6455b8a5907fe100c1f882a702ba00f404b46ad8c1e0f5c31f860a8ce71f2c027842715d207ba213c80903d50fae59f8078801f003c427429187d62f7a13ec2dd025a3e8c103c63d20e9060e00c8724816f0374070903680e7183c2ca401b816e006c0398e9f1485006e50d807315550006213801b0e9e00b401781832582058c9a0877d02a6019c11791cf0d1a225c0ac828723be09ac201815d000205820c1c183084e006c3a785ff0bf200b4017827d040e37c213ec01b0e9e060c115833f04fa016c213802f04d60a4403382df06660a2c214803b045e28cc0b0929d0362167c8ea8447047619ca148c5ff0bf2006c016802f040f225c156858923be0a9c1d486ad0651060e213801b0e9e00b4017930707ca081c102822f04d60f9c0a98067019e0a445438897239e296419f82ad23be0a9c0ac83f100ba10b4201818318660572213c01b0e9e00bc3b0820702a6214c21347618ec24b049a0877d02a6019c3468427050e0d1a3b0c5ff0bf20cfc2c486928e9f1ac403a80f123ce05aa2b1cca70ac646420dfc1bf2605158e44e8c2f00762bbc3b08b6d0e9e325c6508bd113990fb62a581d505a2158c378835f1ebe0fb23b5c2d5068d1b8e27f86e28e9f1d3c2c58c9d0ed62bbc5b68ca7139a2ad437b857715fa32823cfc46309aa38d23c2c2b703ee1b0c701476b80763a023b0c9270e9f22741828c2e8e8f078c02f472f853607dc7758e02862b0c9418a471f839e3cfa34ecb9118ae26e414d8a66889b45dc226468f83ca077c018462f861218b418845fb8bf6181c3d0430f861e00ec18645cb810209e48c0455787f20e9c347871f24d20d2c36a836b0af2249229bc17501fe3ec2255ca3520762b740e78a6688ff45d424f443d953225ca0a5c14b11f2347221dc33300cd0f263078bae86a3110c52a42d99c6e2f4c55a42378186033c1e5906a83c30404487885b05b220da0e1c6d50e4647d43b981d1168105361d3843c829723e4317413d827604f400b905681a7184c8d8400f81a6003c0a5820f0ec2123c7a9414b9f16123c7a8400f801e08541098d8a822743bc895820f2215034e53d848f2086413c7ab401f846e044c7d182db05ae18f431d80090b22163c18383a50c26007c032807703420f3c1e480c5167e082c0698edd02960ccc08683510512282c4f98f0321fd052e19981c304aa295c4ab889f063a152425588c30ed61d0c3a385310b96281c0a6814b1492069c096902316a5070e1448c3f226a417c8318fe920c210ec82e40d389f6078200fc3330b22163c00f80d30356095452b8957113e043418e85490c4612c446182951a7a2c543a181f5041608542bb80cf1ec2160429084911fbd034e2c78591003e184c27d853f1462070c14a8f69126e034a0e1c333021a06ae5ab8d9481a7173c1998613052a070c0dd82091ed206ac085847f1a7a2c5410a8f7d1f723f847b68fd501a63e9223fc33316ae12c44ab43eb9e06232a1c2c65713f1070e2e783330fe6227c488401f86660e94309885122f20abc81191b10386095452b8957113e04342a484b10ed6256459d8b7f003e3e6214ad19f109d08de52d90bb023a3e8c16d863d0c7600242c8858f060e184c11b8559165d08de85d811d0c2608dc2ac8826846f1c2419990bb04120f4c221823704aa295c4ab889f0a9212c439a876b0e7a2cec37e8b08846f0e942e781c396ae27141a8400980760c3c31e803b00120ccc7d18be302be054c1568329091e255a08ccc970cae3262088cded0e5e098a086c98d016327043328a2c810f3f2c29f400980760c3c31e803b061e021c086811717c63e8c16d82d70c52184c2c58711001202c408881bb075a046422590230e9e319208cc6130c522f8c08b8711075a06ec01d8ecf0232408c20881bb1769044605881170c52184c2c5871117c600ec0888bc7109e070c280902318ca28a445a83ad0b12104414a8f1312a9070e22587ed038642c2088c1170c52184c3888be300763b3c1d681110822408c1c2823717690446309862917c6045c38881110759)) (q (ReplayFast.packedGroup 6 0x198c726470784ca18c468e46ed860a1b2c5f18fa324891b7618285f90466019c95484a28db30c1c1a28677109d1b2e5f1832884cb0c1c1328b2c8d3f0d1c45f86d884cb0c1c36585790b9e1a84182869f04ca443234fc3070d9615e42e786a1060a231473f91d70db2099613281f70d3d1b6685381471f391b2e2bc85b30db91a86182869484f30c1c13c469f8cae2b2a23bc477131119f6096867b872e12e47d190748cef1f2c48746178c2e25f233ac1d317c9185e32c82848bcf32545b983b7076244022e8cd250cae34822e6c3671c5611d213cc279162513b64bd8b2c883b197c29f43f3839e2a2a1a6d0711f92050485c42b58cfa0d4427682b4844b19ec0a283f284032eb45038bb282f3089481840f7828e050c7ad405982f201fc02c907d1ec241ec20e820080b305e403f8059028203dc7ec8fd5069a39722e5d0b51eee051481a45b99f02246481e45b197c63f622d2c2c90b222e742d28dc4859f0b3c2f588a28b4b231405a8ba5132e163c0e98c0b173d16864de8b2c8b3f0adc5274027804e00540f4433f87020cfc733459383a60b4c2b085930df1144e73380408a1b001c3af44f3898a2362278c9a3132226544cd891b133a170448144bf9cce165a0b1c0511b3e046c0b18d588967137c27b860102461bec693919b1ca1126e27d8da688ef195c1d3427d92e22604182839704fa25ba230c59110e10e9e516800b128905761d3815c85c70df45ae41958c2e0b8a084c1950211063e01186411de23c7c12c8be7031e013c0f783151d790196032895885e303f4178445f88d2128a229cc810f5d002e00589be86eb137c2a28fd11f9e42f48a88f42801728b400586551455002e005845f060a0dd4183845288bf137c27189ed0076117c4c2437580160c1c4c2845f13da0bae74d8e7f060a3f2c30684fb23ae394408781151d9e42240ba818910ca0dd2005c42f00160c1c4c2400b885e0c144cf8ab50de21bf415b800b13ea0bac51683251359002e471842f0592047c182899f156a1be42db8a03001605544d6445f885e0c144cf82b708de0b2459b89f5023e0b74229c43113da10bc27d84d90a8a3a6c8eb8a030a06146c22c92ab1ca21b9c220858f0b2221145108a19178a277a220c45910e20624262814f09e110c685492ab061a18ac7cf442f9e8a28aa214c4fb09b21daa114d02b068d089e0008f2c812345a47b88f9902864aa47a9408f87b2055479d8703260605f437b86f10df215f43a892a10b6e457c279881702de179c22f8461044e08a4048808f0b4210bc33a4421930628b220fc29b053a270203cc6b100f2349c507441b8536073c2868dc2882f1644646441583a63ac21f3c1d3053e08745ed86d087c3303c32b8c0c87bf0d8c0fcc1d303f246ea1c5c7d723750dd673f8a75019a0d1a1b4c37b0b490d7626e84e111a50d466d58dfe869f1aac020434386fa13dc26e833f809e055a19ecf9b068d0ce668f8d0107b232c2193c73508ee0d8475b4315800e369a171c61d0c4634ba159c60f228d0a9e023896f12a207544cc42a38956196c142ca45143a2ab40e78b2682ff10cc0bf42798cae2c3a0c4c1751c5a03b40c44275832e0ce2133c6b10a6d099656481f71309094e02480ff02e2046a127cbbf176e16cc5dd424d97aa319a116d06f0ea5077e2a685c103bd089647e8f708213126c084420d92f2074451c41e597422a840518d5483bf088c15d8314833335fc66384ef1a8d06262089087116106160d7822c82ef12cc36c41638ad204020aec20d007a0fe41b44157823e046c08183c282a338c44a340d1936a029c2d684f906a2244c8be40b982a24b9a051c29b03a207dc3e68a06814318f48924089963a16446fa402d814609a2003c641017e0fc42d5823b000e4c1c01681df049a15cc129828b02c6106c2dc8343055a49941538fdb04d6057419f842d007a0c9c531402d800e02fc01180cb0c0617fc2fc86010b561ab41bd8375097e3f6c0b3802d1be609a2016d3070456016c04483f104762f34050840d049e019c16f82e504d61074073820f04de00b419f870d055a0cb41a783df030a20ca016c5dd0546280c0ab89ac800f17fc3ef80bf0b56001c13388fb017a2f343bb8df0800f19042ff85f9017e16ac2b98419005a001c132841b17ee03cc1a1833f055a03442208fdb045e0a14115858902a615ec18988f4800f02842ff87df04ea02fc42185ab0bfe1f7c01680a1047605dc003819903ca49948c5826b1fb608bc0a982e501720ab41158313083e06220f2c5d10b9a0cfa0ccc84307ce15cc01180cb03ca06642e682a71fb608bc0a991df05ca02e41568313104a172a0f2c5b104d63b2c7698e3b1d8e089476185cd00ba0d2c1d381ed1d0a1ca482c40078c8215cc20a88430046032c0f286ed000e221c13c8ecb1da638ec6fc8ec71d0a15ec072918884f31bb40cc8275a31608e6223816083cb0a4c34641998ae6499401180cb07e2462c8ef812b05c905de42192070686019c7ed822f04d6058416f92c102f2038c19f80070b3e10a413a822a805b16ac3208573083202fc01180cb07e2033c0618177033200b46e38eef232a210c0cb8733082a0d0c96082a7045e09ac0b0815f065a0b7c19f9197110e0f8407180591a5220ca0ccc5ab0c8215cc20c85ff0fbe02fc34781e5108608e40cc83470662) (q (ReplayFast.packedGroup 6 0x3efa132c387212e428484c909f0ca618d2112c3871f1a3c2486f806d0c69086618286050461085e279822518da31aa083c10710b907960e98d8c81ef00b400080e9060a03dc0f2879f042e158c5d98ced198213144534217805a00040f283050f3e03dc10c8663042d086673f80f703ca3a6c22780f3068e4aa417483050d2a2f8c2cb860d0432113210bc5971972105c225843500da13cc2d841e581ee03a418285912396079410b8de88467198c0f24217860a472c0e9821717022ddc1b385cd0bd6105210bc3052396294c15b841506ce195c66241e59766359c67681d307fe1e4207bc0e9060e0c140f285912396085c07b8bb31ace2f446ba42178a0207e60d0853683cb165c0c9c1930c0236da07bc62b060e0c143068591108a03dc3318d4c81ef074c0f280f7204507963318b9f17a2079207bc60102ce08cc0f580a71db103a63158307060a18340748b2903f2164459080f7165a2b4c59a8a3f204645b48b9821681ef0c1c074830503f2472c58085911642202c57b836704ca231427d8e9b11263dcc28d92ab01ee172a132c3052396164407486a1060e099436c8329118a13ec74d8e7f0dce0d1c28d8847055216ba132c307079e0d8a0fccb2915da165c036879f160213143658db7077a2bda074c3070b1e162c0748563164601b40fc86e3070e2c0c63784c5059d07e61838b230ac60c1430681f9098a0a0458141f997c61b2c81181eb0e6e3e32074c58b0b1e0c1c074811900da07e4176826506c739fc46242ed860e0c142628aff050310c446242658a022f8c183811900da183436590230dce07ac51e84111f1a0a6c7a48faf048222641408fa483f3162c2c781190dc62bd41c38aff086a13141b08fc523ae42c2074c58f060e09940fc80e909f63a6c73f851b089e03b45f340e98b16163c371838708962b9c38580e91396452a0fcc58b0b1e09943718387060e2b940fc806d098a0d94167cbe31f8909962c783050a022f8c1008e9b1cfe146c95586d31ca210443734201860e23120fcc6e315e503a62c5858f07e20d8c371844b070e452a000c001005a163c2e8406988362a32000ceb7060e0c140348be3000203a42d685a903d601b40fc84cb1f1a08041068b0a8403074c1f941f9918a2e1c6878bd11a1503a62808be3060e45ac37386cb0a3a2f1c1968a4d07862c1c0a5835f0996074c83483e0800301a45f1830501d21c040008495068a3bba074c0691cfe140474d81890322148a034c3050db601a2044c2d5089e0d1c062827480d300b4183830500d2162c5f1844b1d6e0c1c182806d011223146858caf06c607e45c3408989963f6421c8433196501a62258eb7161a34845c58cb10b2e343403682b7086a132c20d8fd9151a16ac116402d8af201a40168eb70b2e01b40748069005a3adc2bc83050c1a02fc2d586ed0eba08b453a8bc70112112c1048fd91f3207dc0bf8b8681d300b40348579060a03a43008e130b2e36dc10084fb127a1b9c16a8695043315c414a420181d2180403485790b2e36dc0168eb7060a0994036844b0432292c5448a7903ee132c1004219839e08640fb8dcb1c0508665c78663170d03a6034802d1d6e0c14132806d0af22f8c0f08a4b056e07dc048901703a62a2c0748db7149a1b2c2628a7e81d303a45488eb714ee10d4544844b099616c20f0c1cf05a61bdc2528219043a07dc14d8b8e805b0c14315802d2275064e36e8db6805b01a40168579032618ac2cb86011b6e11ac3048605060a1e7c183860d0d7a07848d68e1f07ae473c4d44193a6564412016c02d068a0c142bc85970f3e02fc04482090b5608b4167844b0b9e064c03684f31fb23f847cc81f702fe093c4368ba0832715e41828b5f0d2607dc34f910c805b15e42cb80bf060a1e7c04483071f0e064c2d5846908d61a3c0168030832718ac18282ed09424aac0c9834685db15e42cb85ab045a0b3c3d3834685d3180436e42cf955e3a6c425851b11421252100d1091fb245a4114406984ca0c1c18280690c76164416791cb04020ba45288aa903ee152439b8bff05da1bc2174c2650b2201a418282cf2396080417491b485db0adc31286fd180e0bb422a812509450ba62a481d30abe18c43b6865125ce291a100c305039e080416986f70a62281c3978b308403073c2bc82e917ca0802174c1cf0c4a07dc70187850dee1be429884a50b86281c10c8145092d0b3e16782e9171e0e2c68c42e98e5e195c5c942cf949618c4545410384d212ec13040698b920c1403483070c56472c7d88103227509c68819109200a1e5c883406984ca0c14306833b0c7616442e491cb0a321c1c034902322da085e05382331db101a6034812983a634cc5c1406983a615240348b7b11d62b1c1674069847607dc15b862503a615246dd8bff202e1b4437f87710dee015c034821705da0ba48a485810a6209c4094842d1832219c9204707860a2eb46b88d6b15fa1dc43799303182514662c882650a3218c432b82d91ad90d6e1ad82328c3b0c14306902322da08cc03345198a320c1459845198af20c142a4855f0ec6146432b861d01a22eec5cd8b7f049e223230ec3050e19172619d830504ca08ec2c887070cae18745c7887d10f6346415b81f70a92074c6dd90170da21bfc3b88069042e0ba4176857f04e2061c2e492408e0f0c143838b928e1b) (ReplayFast.packedGroup 6 0x412412c8ff0813702440008489060e0c144b789990312064c70681e1068e035c1d381d70136412412d86e683c30244182800103264b044ce89a3074e16d484040d781220c140008307032640e47068489031208ec0b4833b068e418c1d3817d01361b9c12e82511fe2415406b809504ee1a2c387832a813713ec04d419389123e8a0c4c1eb054e3e8c8244091800204b402c8305012239fc0c4844f0b1e13c20c4ce7f1d360c1406280f304ea0d1a048c001060a024205bd0211fe102462448a9d11b901663068307020e04dc811809103d614043738305000212247d18b710312189c096904920aa01644a7895b12c6259c3a68ab50dee1bc4298855c80b306bc81c8307047a090482d8ff1068a22fc20882530826101c0d58f61122a40b48368277016e00dc02c418983d626744c58951054e088c868409188de0624306813720460c1c00083a7020e07ac18284891f4602420c4c501060e07e209bc63f0652010c5e789212315041e6db85910d9501a66db86011499000600083a700020e1400bc307060a005c3158068809b195c4d140178002005c02683050f3e18ac183860d144e13ec5578e9b1cfe146c8eb92ab1ca229d408384270b5e22841a381031efe387a083c60d1cfe475c7288a751d36140c27d85911b4e15c4438844105aa0624262895f02e21f02026c3050f3e27c200bc04d002e000418383050326041c09b8e4706be10c45048a0d16220f8209bc30511b2264c4f389eb1d360adc71f851b169a256a083c193074e140418383050c1a11bc5138e9b108a19cc133851b10e24aac5a684c50123086469e404d80022a7200bc001074e0c1c4394001802e013400083050c520c1c034404d84f2005c2c78eb70b16000418383051b3e047c5f1804d090a35640368091125e2e2468c82b708362a2c3fc8cff1fb605545fa4091860a005c2c582790b1e3adc000806d0d762f8c7d181e4809b000400b858b0d76163c5f18eb7012201b40264091802e09e42c581d31a32195c68e404d9f1a3e241d48f8a802f041c183801700021a6a00bc3050122005c5c58307161a041c68a8bd11a3d005e0838091060a005c02691171711013600b862503ee013445f83470636167a026c1f7060a0c1c0008183041202447d18179005b04dc7048f98802f0c141838001030608240168091002e041c7d18ac303ee013411d813703c208347a9814302f108360488307002e0c1408380011f4600b40c18209158607dc0268805023e010c45f881f04d2191c1e841e19f322f3c1e78270826f3644032404d961608340268d092195041e2c8802c8157047c02189f6809b2b0c5868a390fd22c2a00bc02d00020c142c880170682082433c820b10a2006406280aa802f0004183869b005a00041838017020e01244fb40178122000418280170342000409b804d201e0a5209bc1a1005a00045d3401782760cf400b900e820f000407bc307023d03a60748c1f0cae306a074c1f7222e2d12055c0a9017a02aa016c02d012318ac0008307060a01a665b811e805b3adc036802d00020c1c182806917c6060c104809103ee24045c384cb033e3df2048c183023e3adc30685e71f3208ac31d8dbf0996058c7c188c51cce4032034cbe300d23adc0368305005a0c1c56181f7012200040748a39161e0a6c10d86cf0a2e38dc59640e9860e047c27b83050b2e369c19f822680d32f8c0008307023e3adc036802d060a01a407481e1149503a627b8001060e0c145c680f705a61bdc29889bd01d103de27b8001060e0c140e980e9971212cc6d34069860a13dc75b806d005a07dc15b8ab50122405c37b81c703a612942bb821b052e01a407486010c7e17fc1138067078609a4355835481d3369c68b8e371a3101a615b8eb700da07dc80b81cf15220b64547402d9d6e0004183830512622c345c58ab50df219fc08f80691a1a13dc5f1802c80d3067c6cc402d9d6e0c1c000802d023e0c1c5868001060a2e2c65883df1a2a0adc0368d9f00d2014408d80e91b4e0ce41f482de81d332c45868931158a2a343d181cf01263ce2034c06d10f22c340ab83c300322c5c0348d20805b0c1c000811f09fa2f8c0168157009e12fa016c4fd060e2c341af83811a2a1aec0e9878702ce1fe45464001805a0c1400080e901ee041c09b8345042e1eb45a84217860e18ac2c5858f0a022f8c1a292a91efe0c140f586710dce08a41c18eac826f18ac083861d060e0c1418b91410a020d1c9958217026e3bbc3738225003208a41188e47024108c631591410b1e162c1c6846321121282114c5011c4226a42098e46844b4cac28082170a52473c71042198cae0a1210bc46b0461041e31581071efe041c315858b0b1e1b8c1c38307060a08641128229050207ac1ad920d1c422f8c10b42818b1e162c10c83070dc60c1470f83452146040a114c6e3060e08a2112c58b0b1e1b8c1c3830703a60464112822989f63a6c8448e20844b112c5f183ac84330c14183858f0b161b8c08382290852086424f81910a3d08662c583870c5638841ad8219121e085e2258d3d02e6085a10cc58b04c9041e2c5858f0dc60e1c182860d04324aa41148227068e10a408382970502112c3908fc1246a0eb411281d302310a0618282190c56163c3068345044e041c09b93410b1109960e98774844b08942798265028e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c2c8813b20de02de1e480b38652057c24782ac812f139c0238149153d02561968329091a057a035c4b111b100d61838035023e000400980951166038c04b80b700d60c142c780b3096a3932071c60d2046029c0108756816f0c1c01a811f0a02035c04a8013000204dc05b87f9012d035e0fc811e816f1834183806900b1025e0e781d3153e068c4108a8080d700d4183811f012a18340348501000212241828fa300262f1c5f183290ff201645f1806a812b000424481070b222f1a034c11f121e1e8c04b87ca806b0c1c0348183006a20740278e66806b0c1c034800109120c147d184fd006a2f8c00986bb1ca21fe4048caeb00d7073c023886914e501a627e8305000212247d18069006a2f8c0358627056e024425c8119025a12d40af8c8f0ff20fb4539409180d60c1400084891f4601a401a8be300260244434830703d6046421e805880d701a401a8be300260004183830500d602440f5804700b101ae25c84b516d100d627e801300020c1c18285910b1e470430087f903d600d4035809500b202cc25a85a481672ffc37b86f10a621bf405580b3137a12d46aa40b3896a3532055c2b70c4e44e204ac1cf03a6011c5548aa705b22a92035c1a116c23cc40ba4059800212241828fa31a7900d62c8830709fa470430087f903d6000424483051f46163c00980ab006a016402384b51a7901660008489060a3e8c1838183041212d418381eb00260004026c12d00ca3d8201ac591060e07ac182897d0b4a000417d812d205d004e0008307060a016400984b5097221c42c8858f016600d44f188c5009a265a01ac30708ee0c140008013097221c42c780b30b2200d415b8ab50dee1bc4298806b142a27fc50f845d17e101ae0008013097221c42c8858f00d627f450b8907203501ae02c8001002612d425c88710b22163c18280b3009a13dc15b854920361574500404d856e27ec5058a09156a11742a486d6806b0c140008013097221c42c7859109e1004e02c803500021224183830500d63e8c6cf8091012a115423e83a707d2035c05b804d05ce004a06bc96f09da376a04ac03500b202542c8858f060e367c0c1860d016e13dc49e86fb0652156408d863b020102de05b830700020c1406b4095816e00041838305012a035e07d88c502922ad44fd86f10e92187c509409597c60ca402c806b012200d418384f71b4e215a048d0c50c020ca45ee8be280d702dc02c803500021224183830506763e8c0c18d9f267e035c0718627025a4124048887117c602547b0857900d605c44a787bd12c60adc55a81cd01e505c619d8305060e000402c80b709123e8c01a81831b3e4cfc06b80e3025a41240488871012a2f8c7b0806b0af2189c0b8897f0fa20adc55a81c901e703cc361417190e201ac1838305067607540e587c301e641440dd83e520aa076482d40f390e202dc00090390336081c1c986a3056209ec82d834520c502460c1933f09123e8c09690491b3e035c2c780f301222602079c4891f4604b40c1858f0412414499f90491b3e035c079894f12c6052455a8a9f0a921bc427b8c071126115409140f3825a163c0c1933f2092081c2bd9081167e368c38c8ff10486416a071c3050002016405b84891f460c1c01a81831b3e4cfc06b896f13320a9c16986f70a62038c2c788eb1335038e1838305006a000402c80b709123e8c0c18d9f267e035c1538be31a79035e2c585911cce21c445680d7132225445be899a81af1224096867d078e3fc205bc03511cd026e3a588d880b30c1c08f8035800200d425889f10002122401a84b910e2163c25a805905d6282a02cc059060a000401a84b910e2163c0598591096a0c1c04d88c5016e11744fd40b794120adc2a480d7016e3fba06bc54908aa301c378930307c102de1af86b28137000424482ea80b3000401a84b509120c141758996806b0004244830500b200d42c5809b09fe16447d18be310e21b2c3ae83a7016e04b44cd83970cc60dd44cb40b79ec241d41d5856f20d9026e01a858b00b200041838305013602dc4b7898112ee04b42c8848910e20d841cb914520ea469409d40b7860a00d42c580b713d200042448b6f0cf6118205bc001060a1d3459b40b38c46189c4cd409b806a162c02c800109120c144c889db0cfa118201ac09b00b20c1c01a89d9000202cc4ee854b060e25d415b80010912275415a82eb13ad02ce4ba82b7166e274a04ac4890cfa09f4048c47b142900d60008489060a3e8c04d809102d20004182833b2072025418d834520b6038c06b8035209203cc0d08f610312095c82a80b303b202768a989af0dfd00d619d830501220d1482d8035047605a48f286b720a23d840c4826f04be02da01ac23b20b605a4062809d1fe203cc824866f20a209bc352803d006a41b45e78f6081e73fc482d81c70d7e0fbc13040d781220c1c0f590490c2e024470680590c1a16bc53a409581220d1c1d3809526560c1c35e81710e26420402c87170b1e03cc0f590490312035c4b285bb12d905c618381eb209239fc83e843712f9035e43b8bb120aa05c41208ff0812b0d1c155807701220d1c15580d7047640e4831817d02d20cec7b080dd031209747f880950d22136c33181a8831302447068059060e1d7437388b3071e05cc8368ff107ee0fa483d40d78066462c7b08037006a) (ReplayFast.packedGroup 6 0x36bc1bf400b80d6018c26a84630df6011c1818035021e0d7c00686330c220d5c7fd89a1115e22540e087cf00f2171c2a387a50fce022437b930301221584530800a8123242c60b40898a6215f4411890b197e34e46b88dfd1ad101e6023806309aa0c0c00685c70a8e0d7c03c88c507c24c0c37b8a23179501e61af86670cc62f2c5708561074d00d601a811a80d7121403140658032149a031c4d5008e118c3aa8e471fce191c32083030b8e060c82082ee808f181c15e82c500c6011c3ec80651c8e046a032c06300b33204469404d85961b82023c04700c60b1416182bd00b21674269915b009a046a02cc04700c60b1416182bd08c61354026890c808f0b1416182bd08c6016408d804716a1018e319848308c60bca02cc5ad014a013c6f6404d88c61bec32384ff07b60bba023c2c5211222148e740458e6e2aa201ac1330c663dfc1e281330c6600b46a98f7e805b0c0c04c402b8c42186469740298aae1dca009c1b31aed00060008489005a0034014858f178e162c01a8013060e0c1408f8be30d9619dc02281731c3e0124373802b11e2214c4274045808a0c1c00680290b1619dc2c78001091200b45e386cb17c600d422583870c52004c182860d0376160c1d68101023201640908a99003209841548204808b0c1c00680290b1619dc2c78be3000212241828fa3006a00b42258387178e004c032804d17d23f1442c8b66805300a445f802900ee00a4183800d17c601147d885910f95011618280c5041600b400084891dba004c0148307001a01ac5f1813d02262c1c03c81d30b22052a014c00d005a00d40098001060e0c140148591118a011446c87350e7a1bf40238b6901563232023c8b3071231ea022c307000200b400688c501360c140008013006a00b400680290b22112c2448bc7008a2dac7078bb2808b00d40068001060a198c2b18b8316f605fc1dd4029860e00a401688c480530004009804700c600a41838001005a00341828013006a011402380630cc604a2031c305060e00040098035005a003472a8044808f0c141838001002600d4016800d0466011646288d908ae01146a68cb903a61732022c62300522e7439a82b7025a07dc48240298fa6269a006c04700520034182800109123e8c016803500260c1c022858f08962f8c462858f15d6074c1d68118808b003402280290d66045418386bd015a0c1434a8c030c021d745b8825104ae040c1a34047808a00a408a86b30c020034182858b19220c5c0568695095900a60228305000212247d18bcf005215bc059875c80530c1401480470b1e1a52023c305005200d437488528053011402380350b16163c0148a5d179e18ec182800109123e8c01683070c1a018c3ae851d0129018e7e386e9058e18fc8d64047979e00340228305000212247d1802d00260c1c059800f0eba0d142b78aeb0b9e23140e981ab181212d402680651f9e3e645ba8ba8801b011427f800d008e15cc1e14047801a011430085710eb9003602284ff060e18343e581eb001a1acc300875d0d82096c02286b30c021d741a3920d135100361838e3111520c1400084891f46014c0f781b90c762f3c059800c808b0c1c0318047034241bc02292210b220ed45e78156808f018c023800109120c14306863b011215ac7d19193012a0402044c3070d36018e0488307008e00b4009800109120c147d18183016e018c0d08077117e010c5f180c501e2055c2c882050c8e09a404b808900f2426c245909e80c7011c0008489060a3e8c05b8091005a00d40098aeb03a6033403180e30b22112c2e783ad07721a4c2748b5e81c7000424483051f46004c05b8aeb03a600b43ba40638912162c2c7814b023212e403140cd860e060c1828852816f00b41004091805a0c1c0098001060a2f3c048859103262bac13288c481230c1401a8091068a089c183860d1b3e12146d98d5881232f3c1838047006a00043068091016e025431d80cd0b1e058a066c30500020254183860d1c3a3da205bc091179e0a54009409180021224182833c8113011c016801300020c1c182808900f20244726812d2096122c82340918a56130a044c97d033e139a03cc1132092124487240478002122428e802d808e13dc29f804709ee15140168035089e00042448eec808f00b407b84fb060a39fc74d8035011100b6183802d09ee13ec08f402d860e164401687cb214614fc00084890b220c1c01681eb0cbe1b9c12d8865068d00b649e85910a7e140c00084890cbe0c14043858f00260c1c306889300f21a8400783450c920c5c04888a104a206440ba811f0246115457581ab005a05e41088f7d07fa3d3a016c03500260c1c182802d1e9a084405b831301d2011a05bd0c91ea9024600084892656148a03cc58f060a1a5449e853f0a8a0004244865f060a021c009860d001e192402480cc808f2cb45678ad715a6358c5684035812213e449e83050002122404884f9010e01e40718307006a004c4228e5115d60f24023886907ea28da048c307006a231203cc307006a23142d6800109120c1427c8701010e024201ac00109120c1401a84f9010e01e43fc80918a8a475c0594079860a0004244803509f2021c0718079108a2f8c0098307012101e61828001091200d427c8087006a16a427c859100f202dc00040e380021224183830503d6)) (q (ReplayFast.packedGroup 6 0xe8c518834501ca032c7228e571bd638f413f818716320e941e283cb1c82392c07080f081971834308861301ba05047008e111bf6047c216827f02fa05a405b80cb24d21ae41d081a9074a1b22072c0730bea2a6c1d185790c1e18346c48d8f1b7a36a46d0817b04fe16741d283c5079636946d880e501e104be30786110c26050433b8dee82570be4094c60d0c260c3208dc5f30bde1c4c2c440738c1a01ca08cc60d0c261b840e983a68227044c2e085b31ae104566b284a71acd044e5598d6a8207158c4e88927081e000426685630cae136426f8eb717c22bc46238c7c811f023c2cd404b820e126c1a3804b000d036606c82430541013631c87950de6197431b804c82030a1c2a8404d809a1e3a07dca2f03a235ca07bc6550509023e07b80650f2a1bcc0478041038e0b4a047c08f0b1a03dc31b80fb020212f425b81cf020e29ba080c0f7011e03ec08081030cba27b40e78a83020f13e418a41038c6e040404788e88203200407b40fb81ee01946dd8794811f03dc2a7834f00ca1e5437981c725ce023a07bc78f0b1a00b2079cee502d5019648f863711a61974079810101ee473432e865506021e3c07d863900ca178c6818cfb160a010426887a31cfe464a080c6550cba03dc8e683010f1e03ec31c80650bc6340c67d8b05238e01044a9808300f503ee32e8637098e133c67d8927238e1c541bc40f78cba18dc180878f01e6002c47084c718fd03ce75488cf0c7101960ea8064811f1974566407180e2023a078c071230103a6038907881c701c409540d180e207b2008c0710021033603891ec819701c433540b780e249ba059c07123ed02b658f83e08157108420f8a6d053e25b204ec8550069026e0e78838800f16ac0038934813302642838d4a8133312c04bc63d0001025631e8fae8123428c30883b28103388408f404d922e013203acc271d3601d404886e10076135c0404075812e3a6c26880750129020674d80af09c901d66c28e9b17ae13ec5a3844300761394370811500ea02640ba814f01021c0c1928bbc813310443ae90090659024667c8e9b095202446134097812e1b84057803a812f0c6c04b8d2b010202745de4097984e3a6c26b803b0dc20c3c040ce9b095202040b68cf9012331146a34081a6061be42e186f125421d440488097010210ba04bcd2b17ae2324198832f1116331c6a390090aea35fa040c347052e02540408d7f102e1c7c0a78b51157502565eb8347107a1c5a040cd7f0446020455d40919a561cd467c40898112115423e84792342163466b839911a60b9c0cc86571996352c2778d8281130df429a88d2810713ec0ba87050da5020605f80d10b3901fe0e78de680fb16e40a181471ec901ee16d811f068641bc27b8183009e367c0f48da7000e0fa476c8a9514221a9a038c0710caa19744664079839e0e9a038c07900e2177c46640798cb601c442485df00e301c403d800109c6137c01d807909f6099c0418081012a032c11782df11820dc203cc07100f601e405580890002138c26c84a900fa026404d809680fb01fc03e87a901221faa055c0230195026e03f807d10620c9c1c887b2813313e43fc409780fe01f43d8886101231d040b7407980e201ec00084df09c600ec03c40898002138c01d84df011201e63ff80791051022600084e30076203400084a909b2138c01d80890476137c03c87ab09f6099c048809584923b3a048c08101964b7c117408987f61ad437a86a911121cd4401407b91aa195c463407180f601c41838089012221ac041807f012a456441a88810002135443740958eb619a43988001012a20ac26a8828812b020c1a883051029024600084a9106102264038079105d01ee44d888300f621d422e807f01060c1c27a88c50eb619a439883e080f7000425484d51062236203cc83f0e6101c632c88d480d7195c62e40658c7217942f08ad480c70cbc65440479aae07dc5d1400da62a09a2005c463008e0034005806309a601940388633094604cc035407180c6011c006800b00ca134c31984630c22279454d813300e2045c0a8407180161844023800d00c60194319846309a627943578a9a80cb134c31984630c223204200864100ca06dc24e852f08bd0196269846315363a4c09a851e80170194005892280cb0194006800b0b29019603184d30e2a011c231861100ca17fc52c837e80cb018c2698463153604cc38a80470c6618442028071140a22bc37d864700c901c603184d308c62a6c09a81331d260c0400a80c90236124c28f406ba15601aa032c06505dd01ae900806680c70034005859c801b0034031806b0b562d6403c813301d601c203cc047001a171c26480790902369a03cc06300d616ac038c00b0fb501ae023800d13c1018e023800d0b8e118c159800b0c6618441be91c322b6018c35784530bf64c82031c37d22b61c54023800d0b8e154c2d582ee801b003432090250016166a006c00d09a2190481285ff0fb2001c00584890af2477452c82dd00ce0b7c17b82f500e2057c115826b04de37849668b1d02b20a2c09781b1045d003632085ff000e011c2318611001a0f0a005c04708c6184426a806300160e0403585ff001901ae00585ab00c6135402385c70ada2d6403d400b80d6135423186fb00c6011c1818035001617fc03c80a7004101e62318611001b) (q (ReplayFast.packedGroup 6 0x7ac00e8db11b2616146de85dd0dc20e9c39b81cf1551007602980130052009401c801c80a7183c306812680731614081860d0c1e184c491833b03d615e41e2803900a6177473e8f2f042a00dc00d80571e2e12bc2ed40578c22184c671897680a717bc30686130bea0e9c10a8e7700a6128c17c830c80a718343088a7080733cac7858e7504e6085401b81310d021a1c90c86ef084a036478d8b431bbd0076306860f0c26004c0f580290af200942c2859d003a0e9405d8f0a803b032c2bc860f0c1a16741d2801d1e2e3c1473e86d503fe04c200ec5dd074e08547368e690daa1c9c93485150e72108c32c843e802708ec0148579004a0054307860d0c8617d40098db10b0a16746de85dd003a014c1e28d9304c636d408c81bb1ade0be454d88ce803b36c42ee82731b52039c6d286d50e4e1bbc28a82a50cb6108a009c029004a183c306861300ae007478585850b3a3c5c1d285dd074e0854736805300260f8c0688ef31bb23b8c70083f9030e038a00ec585047600a42bc80250c1e1834309859d074a02dc05d801d1e0a00e436a87230e5247d43448773026237940098e7c803b00540128adb005215e42ee83a7042a08ec3068613061a0bd417c801d010237ba00ec2730c1e184c00e8e651dbe004c06d8dd2803b09cc02b818701c603a4078801d07e20d241f48ef68177005456d860d0c263cac77d827301e20c3417a82f91dd2061c70340b7802a190c029826904c62d0c05b8e751e3600dc8b78130816f02dc73e8f23006e04c40ff8510816f06ec13985dd074e0854738801d0a5a0be473281871bdd00a62bc8025002a190c7688d9d0b0a03847648edb075e00a406e8dcf016e098c0dd852d05f23b046fb827f030e03c400e80bb1d8902de00a80250af2367476485851db63b4406e8dcf00523984375860f0c1a184c491801b02ca0a141f880df016e3b145a18ecd0a220f743918ea524fe061205bc05701c2005430686130daa49a439c830d029a0bd417c85bf1d8237dc0c380b681bf00546ce8037004a3b4476483af020603842bc80df078a3b141a586d50e461ca4243868906d6074403740df802a367407b8ed481bb005476880291cc2183c30686430c260234134809080530054307860d0c26014c6a8801303d63b140198dcf047600a205dcb431d99014e0298d50804b2c641e58b19019a183c30680251cee03bc2ca4025804a2c6408280cd02560f0406580df074a046c3409219244604bc1d2801501ba3b247418ec50696084405d40dd874a08540fd81291d120d2c212839f17fa0e7474884891d3a10b404580dd1d41037e0668b19020a009409583c1019614b406f411b802a051c71c81311c5d037e1d280df0d02046c1d280f7026308547b140df851e0f041d29219025e037c7558eaf073e2ff421284891d763acc0cb808b108e41ca097c3a51cda39a41a58425073e2ff41ce8e71091239e4216808b01ba39f206fd21900ae0e9400a81af01be3b24762834b073e0044244848f01ea37dc17e813e81bf0e94306821501be09b411e806f0d0e1bbc150833b124504ae2bc8072804b183430780250af21652012cb191b520f046d280cd1b2636d400a8d9d020a183c2f985ef0c1a00946cb86e5052604ac10781a482570e941cf842517fa28ec6d68db90892065c3464025963203346c98105002a183c30686430c260094221852d05ea098c185837900350096082860d0c1e16540668d931b6a17d4012815b153504a600a8ec903f63a3208dc0151cc2183430987e11cb6051418682f91bdd041600a860d068e248a07bc015028e38e2077c3a50af200546da8ed51e1e0f0401b821501be3bfc037834b0d024864911839d085a3cbc2c28e99017706b405d40e5925a33d2065c0cb1b4a00fc6c940dd8c8a0a4c0cb8e4920e5034600a860f0c86184c0d982f903763a3c0f540cd8c1e184c3088676802b005458c40cb807200dc734409181ee006a040c04f1aa10096307860d0c22184c0bb88e51476074c55c8d1a802b19143088613019607e406580cd002a02446c98e2f01020092048c0cb0122184c306801501a21dfc30681d3139d0346307860d0c22184c68d8ce7164a311c60a4091802a033430686130622183c0b280910c1a184425483230811024607b89331c9e36d404881411c15033632286110c26402c79440cb8c22184c08f40918c8a1844309810511bd0206717860d0c260c343228611025e06340988080804b4544097401580e615e4244860f0c1a1844309812905ba032c07281330256009400a84990b3a0e941e283cb019a037404881fd006e3a347448e950bb6070c70f8dc8819b015c7198e451c7a394c7258e4104f6062c21580e1073e1ca40664091802a183c09480cb0bde04ac306807301ca16741e583c5074a12640128057026615e424485f10c2617d40688e3111520242068ce5b1cf239b47328e691cea10ac13d80d1073d009609b80158252032c072813500e6183c2f9860d123a0a1c2ce802501de462c00a8f0c804b032c039812901ca04cc09a86110c263c9c012811b07a504de065812b01ca01cc2bc84890c1e183424c83a31b72365c6c78da91b4210ac02d827b0b3a0e941e583a11b62034639480d082570d144db40e5819604a44db80730bee0d147ae40cb936e0cec0398579091217d42c2812b1536) (ReplayFast.packedGroup 6 0x2afa04fc0030fe9026e0018d5e811f000c6c2408d8006332a042c0031855020e0018d2e80cb000c5e040638006309a02fc0031779012e001894c8083000c549402f800640fa016c113022900a60148ab1053e29a2014c29905363172001d0e3005e000c16d805e800718dc186802f008216a4001837b211a023427c84190096027c04286551e8a18dc03287950cda1dfc01482970156018c1a34029866a073c12540038206010401780290c6e00b403287950e7e000c8e4835f002a0b844704003808200bc014800280970214020802f0caa3d1431b865d239a1f54614804b0efe386404d404b837a012c04140858082041c0174041805e18dc0428747061a00bc0208085038e00bc03287950de61d1c31b808b85a61dfa042c637011602148e8408b805e010431b931c810b3d140178655008201943ca86f30c6e19746148ee705b61b82041c5a909f20dec846844301521504061850b0a4500a60418037005100be0178d02800f001c04c40838c6e00dc582808e8097079c02f402f8096111403287950eca00bc47f81c7137a1982025c4450602111403287950eca00bc47f81c70de6012a02dc00111a500be3c9805b0ab61e3c0de8083010a00bc3ce4085805e00dc2d6811d014e37b2041c4450f1e020c0de8037057a016c03287950ef21cfc3b285ad0ab618dc74b854b144a26f41af81c70b4e42ec6f680a5006203f40458015010a087c983828b1c863d7403387f30176233c8df4085857a03f42d68ded06020212045c2bd01fa16b42a585a7006e42ec6f683010ab60f543dc821f010b02f4088872d05063d742ca4083837a00dc02d85ad010a022c38e8ed918ca296a02dd1cd123e02d403287950eca195432e83a714ca3602025c8110b41009616e8b3b22b900361b08102800f001c31f800d04d20684003863f001a098c983823b067609ac115805b04de4ac411c8347253a39ac07c80b2801b001c00680a701c10036320863f1bda3bc40ba4007800e4884320834703421e62003c025000e019c0258103001a481c1aa91de801b020c31f800d0f39020e320825902ea0b6c0c7404b94b200dc46090a2804b071c05f81e3004a29640338345047209ac735858d0b9d0096000844b05ca231405692e70ca21e6c0038227060a01942384007868a039a000c4fb004a369c05f80010106012c3588161088e001c12c80e2800f13ec0128da70bfe16ac1eb80bf0002020c358804b00764aa48938e508003009405f84fb1b4e0004057858d008214cc00340af804a2abc17184fb1b4e078c79481a104b21252012c4fb01be00940d090b7127a010c26e83cd2346462c0908bd7068e03141808274804b03441a380af032e037c00092a9004a2abc43280d702ca039429c8847051e0a544e440d789f60b6c06b40e5815e037c160800109f603441a388652352224c9608025255245fc64d8395069a039458d87d4815f02bc06f40e782c2111c071c26b1cd604042e940d1804a0344070ca59068a019a068c2a905562abc27d805704ba05d406883bf1d35034627d805704ba05d485b86d3211203445eb400189c6000206fc0970b3900964da802481bb16b427c805680db01b408140db83aa0b4a034cc410cae310a001c00300d10366001816281af000c33940d1800608da066c00312d5032e0018f788177000c76b40b780061c4204ec0031a0d026600190228103000c7b44073800629d2037c00308090186001853a80af000c3244037806e138400080570a7a1c2202bc03709c213f438a873b0a39014e0008708809b189c8944039a0ca42bc0a08fba806f278c4694033800618cc179860a805b00a431b81030ace00a4016865d1d4e18e43ca888f19bd00b60de878e805300a40de8ea321c6071c2b98c81119e185402640299d4601040de86370052144c8a784a91bc618e43ca86f30caa19743bf8ab5177d00a60de81030c6e159c47b4025800613ec2d69023014e2d448d98ef103de37b200acc49012e0052004c02d0011007626f8a4d1cce119c0c181f080370d94081401989ee02743aa40159cf6195404c4013811200b2001c0030c8a184430980d68007004c01280150c1e18340398579003600740018d9d1d4a3a0c56d893b24461a0409380150c1e1844309876700de398401987cb0241000e00d80150c1e190c309800303d63a3c00c87cb0b89007600980cd0039006e00d81b5009e1e3200dc015000639840098e831b3a00dc0128adb1da2183400e842f00e615e430786110b3a006c1d2823b0ece07f40ed86810d06486422d85bd0cba0adc4f78ec90bb61b5434c862708ae0d4c7f740038c1a004c00e80730af2009400a860f0c86000c0148db11b2e07ec366859d00361ca41d282691b52109436a8f8e805301cc3068013003a000c2bc8025002a183c3218adb00523a542ce801b074a09a474687670d02486428886d51d222d0c744402980e6004c00e8003006e15e40fd92230d02014c3f040038af2004c0128d931cb6000c73a401d803a00a46c982131cb500a610a8060803b00546ce8e6104223a0a00dc0730af2183c306859d074a007400980150c2610bc0148e610cba006a014c5790052364c72d8003800639b2014c60f0c1a184c048401d8026009400a8db11d2a3b4473a8adb04261eec0fd40138c1e18342ca8029004a183c30686130026)))) (q (q (ReplayFast.packedGroup 6 0x8d479e806d139d008e8f183cd0a46150200bc007001600ba008c01701ae173c2cd80070022234c01b84f709ba012462740118022001c2cd85950ae2234c27b802300ad0046003859b006e03a400587d50a9a00440528041016a240c00a401181d2001c2ca87d50a9a166c0058195002600442d1877b0f021a142f6857f005600d43bf811d048900d63ea80e90a9a168c3bd86f50026090c045402b8faa168c3c085ed1ffe00ac808820f139d00ae14b824680230df42ad800b08de087c110802b1ffe406480f803f047a01741a5811520221c6c9959219002203d401a90270856044c24881391f2d00d6005852280570df42ad800b08de090411f90e121ce436401e805d06964cac08a871b2432004407a802b21e22ff429190f2805700dc005846f09ba434c290813921da43cc826849102b9004e1808013000e00ec04485948027234c00384f700761374009893d0016021c8f18033268206ac327807c8047137400580f68027001c005803b09ba13dc0438117005602240018037017e02b406f806506de155415f801303ba24f45cc815f13622bac3ea80070016020c04282bb004600d437f804d03ea08440e282511ead00d62a587650f1646e45124023852e083c10a8261260e3d4a009c007022e012c01d8037011a022456280a500a2024c16d8fe2800f016c011806300ca02b4491801311a6001c0748595006a02343ea881b0029001e491801300b6001c01180a5015a021414d803b0b1a017c001406392460c0402d405f8f921f5202dc05b0efd001e009865700be001c46d808d1246016c3bf89290006013c45287d480bf005c49140238cae004a003c0130cae001c02f892300b61dfc0428007009600ec1ea88d30b5a037400a8443004605548c681a102b1017e3ea88db0096248c02d877f010a00ec00988d3006a037400a84430006008c0aa854b1c4e17643da4007800e248a02dc05b0592047a02dc92300b6004c87b865723a2073c16986f701aa034403f4059952e3bf2019cf6723c5004e009803311c213e402c86e100be041c2d480a700c601bc6db91ab22d61f544268603002a088c64581bf06be0c6c356806723aa4652037c0590dc202bc0318107014e4c0c378801525420554095405f80660164470805f00c602ec62386e080bf000c02c86e111c2018c00a8c8b0a16006a02cc9230076142c49187d5011e238405d845700b20004057801500c61cd40aa850f1ce5016605d892300b20c0402f4059814e023c2018062806b00ec06080350b1a068406b8b548067248c4698059006601bc031807501d2029c047847300be077c3ea4075924600cc01d858d00b101be49480f88067016449188d311c202cc370806f01f200542c6803300c501be370892311a6238405980a700de17a416686f10df21d442db8063002a1f1445d812700e901be05386e100f21b8403782b900c501be05988e10dc2023c16886f10ea2005403184591cde192c09040598006023c05988e1009e11d43a1873d0afa1d4400a87d50a960f6432687b6809f116400a403588860da2019c00d1915006627c840d0a89005e07c88d28027013c04d400b8016005c009830e802f004c00b91c70b2a134c00591a6802f234c009c62b09aa32dc005c01309aa005c0058c810e11002e00984d5003216445f1800b002e0abc6cd846306ee15a42b983e91e0e00ca009c0190016118c064805906fa349c037801900b20e040648013001613dc2688035189e043c557802101d501be1c0837706fa004c08c80e105ca166c2a7806f019a33740f480c5013e039405481cf219d032642a88d2803300641808eb50031014607780a48033006402884f709aa005c3844051a126006609784d5002e006402888410cb622aa028c12f00a2006426a8017179501460978755006a01442ff8a5d00163b3c2cb80370b5d0146005812f09aa07ac3aa8dd5002e118c01982a302cd0066097875506be002c00c85e90a962cb416686f70a6225a42b24019803204bc26a80170fe204bc3aa805106be1582028c75506be135400b800b074e1e1c49f4019825e1d5426a86330032224c1ac4019801604bc26a81eb0032043c3aa8633179e2424028835f002e118c01b8597055e0184064833701b61f8c3fe87fb1e3a204a06dc56101b61efa030c37310fe018433888ec825f04bc087800b11a63204268890910be39fa097c03500b104ae18c87d4809f19640474031809e06cc01840f98b2a16ac2cd80f916b20b8c2ca8107000216ac85d82ee81f3166c2ca800103c603e408f40db83aa2b5406d4129815e018c59c80ba824f140c090c7b70fa904760e789ce823745c434b411986fa3e9a03ec07d0b7242040a08fe0822b0e941b64113874a0e6a081c3ab020504461d88102820b0edc0814101898a040a07ec3a90205007e181801e81f70b6c33b403580a200d207cc089068503de320841c8113164404440178912005a078d119211e13ac88e4003800645fa009c003002503be00180fa80eb000c03a408980060222015c003005503a6001839881cf000c57d40e5800620ea071c00314bd0386001847081bf000c4c340d78006335a068c0031dc10316001880e817f000c46b40bd8006234205dc0031a5502d60018a7c8167000c66340af80062522056c003145d02a600187dc814f000c55d40a58006) (q (ReplayFast.packedGroup 6 0x25a014c00d0092074c3ac400d80020094048803b00b2010402d810100da00a40068387059d00a601280910082016c02c8be3000201b401d81010652047c33b8099017a3e32012c0250062000a012c0250002019403140258002016401285ab00ca0134116832901c90096000802500b600c404580ab00522ab4542806502022f8c00540298062000c024802500b602ac0e780290dee0b4a014c06500da129410e4025804a016a013c1010055009601980090126000402c808b00ca15e401381c7020201b401480251fc2213c7128e16804f000402c80650af204040368029004a3e3471287a3004e07c2019c0c90063012402d89a7009219d402d402b80da00a6014917920563f82014d12d07d60252012c001015602c402c8077008606848eb8029004a00fc00f8fb30992127c23f80cb1cbe030a012cbe300820094032805b0cae0112011c03f23c100862d980e08023195c037400f811a0c8475f400b80da0252004c0010075001e1d381d31acd000e07380c900e900060268009015e00041ae8007006e0104032803f0016037c29f83cf0c36140c22a860908ce005423282f10a4600cc06380cf05fe1754018805b15d603ac03e4001802a03bc61e800b00b2001c00880010786008400780030099003e003800b16a23f448f185210236003a010c059000e00041e180ef22e200440048c3d007e022c36286c71e0e008408789a901160164003800b187a161c01f8059000e0f0c36386fb015e002c526859700c2031c8f189aa804302bc01f80e901b10006011800901de1804005846700b2001c61e803f004214742918ce116b6031c06780d50006000402b81eb0816174c05080ab01b62bac03e89690b6a1cda010c059000e0082011c00900b2001c0108467000e002c28e8523032e33845ad80c700aa14a410181b3097d004602c8007001203bc008810b004314fc026401180b2001c01f83c30df6094c07f88f30042473c02b840b1fa1003e011805680130024292800b0a3a02241ae8007006e0024292805f0016003c00882890c3600d44a0801508ca3cc4284850507d203c469689f9053e01a2008c00f0012002c06685050029003e044805f0012002c1ae8fa30022033425a800f218500461ae8289079e00e2007d07f034e04b404340098112002403280c10016033402080bf0c46034427b80df00d614fc30d83cf01ae115408491e3019e0354105800f038e0b6c45b804b0056195c48b400980160024005801100d203cc06f8d1081e70d74005805f079e3e8c0d5401180be002c077801101123e8c01b835d0016250c1484011801600441e080088113002c004c00901110046035805f00163e8c00883cf0355004661e801081df013406fc4f700d61512046c0df0119026e32b865b0119011602280db11d61db432882d31482026a03fc65900fd03b6036810100b23ee2049c65b0b8216ec049405180da0142075c02d03a62cb44318af91656358c5994019807e0062074c40b00ad039e32d8bee81cb126c08f40878cc60232022cccd008900960128965010e0a741d340e380e203163328d7a812f195c038404b80962b6404b40a181c6039404a81030141007600e80c516fd039607e81051f59038e7d591210222448a061c0c300e6147a06ec0ad0012037205bd05305ae02da04fc0bb00360302006c03b0036003404f4035806a1142014c03501e5009601a8028803b00d40124001803a0002070c03525f5025604a800081bf00d412640a181420002055c0350155037601a862e81b700d434e40d7806a043206ac0352661007e00f800081a300d418e40cd806a255a064c0351215031601a8b3a818300d452b40bf806a095205ec035095502ee01a889e817300d449c40b5908a0002059c4e3000102c631d8000815f18b400040ad8c560002054c0351871029e01a8c5a80d300d403440a5806a30da04fc0351869026e01a8ae0812f00d45714093806a3182048c03518a9023e01a8c5c811b00d45b1408b806a0aba044c0350611021e01a89ba810b00d45364083806a29aa03fc03518a101ee01a8b6480f300d46334075806a3162038c03518bd01be01a8c5280d7137c00040678cb635ea032c5910001018e080803a809700d4025405f806a0cca02ec03500d5016e1d3865700a5016631e800080a700d4058405182023ee2026c0350e11012e32d8ac0809300d43d240418b1e000201fc303000100f601a8a59087500ee3fb8035812e0002017c01b0b2500ae15c82b7169d008e4d484110895006601d8332802f07dc12740138b160002008c01100263edc0829132802703f40818fb8802344c47da8111225d001e27b80530001000e00084f709be000c091916316b5000e00084df09ee0024001833f16b5000e00084df09ee002400180070c02215c0c180190f3a459a003d0c501b1000e00084f709be17f42fc90c510ad0006491801511a6004c003800b002e00443bf80010006143c32b81288007234c0088001000e1f54009877f017a012c056808516f201c4001850d011900468e880070022004c01187d50efe00ac0e3914f012100ae16986f12542038c15c80590171008e073802300260c32011c02326560cc41a34023800e002c46984f707e2478c26e80230026148c2a087170b32113c076859d00561e8c8e7817500f500ae00388d309ba) (ReplayFast.packedGroup 5 0x2efc029854903ee252c0008009033a005c2608d61016a003a00bc0592149004e00880e3000e00143328001004a00242a4803f006a082400984c100de02d400a8bc90151004e0128053007e01ec051808503ee0164004872b0152269405c90a48023038c0038011000a0024026802500a6152401f8073009e228c33280a900f616b405180848023038c01280530a9200fc003800500f2006c5df85d7157a0264007c01517923322003c00b000201040038049004a0034007800b00b635a41f38d7a801f002c01c4007800e14940264007800200fc020800f015a016c0098007004603440a9809d1f22011c00b8fa9053e004200bc03f01aa4aaa003c03f00be001c2548013007e03440d540138002003c01f800709520104009801d0a16005c0c080230042033c28d85d50a861e241e0801500323dd47d48f6b1f6a3eec1468fb6802f0004005803f000e12a401e805b015a0104019829522d202047ac8455002e00a2010c03f2555007600080d5007e48cc00980410a16005400c92ab1eb1006601f802908b2005e005803f017e03045e2801c8027004c00380010016050c09280ad007e12a4285923905ae00c401480c1003a0d9c2e54013824a00fc00384a900be06aa007c03f00be001c00484b1019a054c00f400780b2016c0008041000e45e400740078002004c7cc8fcf000e01047f0857b00e2023c2da80a6801f003c009c0010016001c006803f008245a47d08fb91fc202fc049802100f1003e0058007001a0b6c42740078002010402d800f1f72004c00391691f321b7c7f0801703ee024c5df4017800201040098066800f00040058041007e0124012800700663e32009c0010016003c7dc805b00820a7c7d7923322f200fc7f0804907ce00b2007c0010016016c020800f007e0124012801307ce304418f8d68802707cc6bd400f8cca003a005c065000300bc01f8be3008a016c02c8019005204040368001002600dc05f829f0016009c4288093002e3e62000c0010b2d00de009802f007e006405f804500b601b4014810100b22f8c2e780e10b663f82000c02f17c6016401f801900520404194805b00da03740098037000200ea00cc02f00322f8c02c805b00a20022022c009005e00645f1803f00b6003c076403b80b23f12017c025005e004c01d8067011d00ee0178013004a199404b402f8006016c004802f009100e632d800c8003000405b40378002027a01ac001217500ce00080fa803f000400f40318002034a015c001019500a600080ba8037000467d400d8092003402d801b000200ec020802e8037006c012808e8037016c000800d007600a400d8041004a))) (q (ReplayFast.packedGroup 2 0x132432084fb0055003e002801f0c8224f2003c65b018900160008041000a003c02e865b001d00160078005004a00fc04d4005801e001c008802500b6196c0048093000a452445e87710eca11b432b8083014a269403f401180160324007c00f0007002c001400f802601e400980e3004a004401f80350412) (q (ReplayFast.packedGroup 1 0x3a001c00100160032000c001008201340008005000e02cc1e7854509f2005432d800908b2000c00485490cca228c6644011800a00fc7d9893d0086) (ReplayFast.packedGroup 0 0x162000c0268059000200140088068800b013400180590912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36769 : (runProg 6 (evenMask 217) (s36769,get4 s36769 0) p36769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h92 h93 h94 h99 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u28 := (R u92 Z1394 92)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s36769 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4278,Z6959,(R u1 Z5 1)⟩,⟨Z943,(R (R (R Z5168 u84 84) u109 109) u117 117),Z943,Z943⟩,⟨Z1953,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1953,Z1953⟩,⟨(R u121 Z2959 121),(R Z6206 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u127 127),Z7289,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5271,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,Z5673,Z2173,Z2173⟩,⟨Z3351,Z6404,Z3351,Z3351⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4957,(R Z7605 u99 99),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u92 Z1421 92),Z5377,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u126 Z2394 126),(R Z5791 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3575,Z6616,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R Z5083 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5468,Z1755,Z1755⟩,⟨(R Z2637 u52 52),(R (R (R Z5870 u117 117) u120 120) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3809,(R Z6792 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4364,Z7026,(R u65 Z26 65)⟩,⟨Z1030,(R (R Z5184 u84 84) u120 120),Z1030,Z1030⟩,⟨(R u7 Z1986 7),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z6264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z289,Z4674,(R Z7410 u80 80),Z289⟩,⟨Z1203,(R Z5294 u117 117),Z1203,Z1203⟩,⟨Z2238,(R (R Z5702 u117 117) u120 120),Z2238,Z2238⟩,⟨Z3425,Z6446,Z3425,Z3425⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4990 u127 127),(R Z7705 u99 99),(R (R u74 Z490 74) u76 76)⟩,⟨Z1560,Z5403,Z1560,Z1560⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z5808 u120 120),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3642,Z6664,Z3642,Z3642⟩⟩,⟨⟨Z774,(R Z5100 u84 84),Z774,Z774⟩,⟨Z1790,(R Z5490 u117 117),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z5994,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z6821,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,Z7203,(R u65 Z62 65)⟩,⟨Z1082,(R Z5205 u120 120),Z1082,Z1082⟩,⟨Z2056,(R Z5622 u120 120),Z2056,Z2056⟩,⟨(R u126 Z3198 126),(R Z6318 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4719 u117 117) u127 127),(R Z7479 u80 80),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2255 12),(R Z5744 u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3489,Z6498,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z551 12),(R Z5050 u127 127),Z7795,(R u12 Z551 12)⟩,⟨(R u64 Z1616 64),(R (R Z5423 u93 93) u109 109),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z5831 u109 109) u127 127),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3710,Z6723,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5126 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1856 116),(R Z5508 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2836,Z6036,Z2836,Z2836⟩,⟨(R Z4126 u84 84),Z6857,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4519,Z7260,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5233 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R (R Z5647 u117 117) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6358,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4915 u84 84),Z7545,(R u7 Z341 7)⟩,⟨Z1355,(R Z5349 u120 120),Z1355,Z1355⟩,⟨Z2282,Z5772,Z2282,Z2282⟩,⟨Z3530,Z6572,Z3530,Z3530⟩⟩,⟨⟨Z625,(R Z5066 u84 84),Z625,Z625⟩,⟨Z1723,(R Z5439 u117 117),Z1723,Z1723⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5851 u120 120) u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3763,Z6760,Z3763,Z3763⟩⟩,⟨⟨Z899,(R Z5146 u84 84),Z899,Z899⟩,⟨Z1894,(R (R Z5531 u93 93) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6084,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4190,Z6880,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4294,Z6976,(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R Z5172 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,(R Z5566 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2963 121),Z6216,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4639 u109 109) u120 120),Z7308,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5278,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z5680 u109 109),Z2189,Z2189⟩,⟨Z3359,Z6418,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R Z4965 u127 127),Z7623,(R u65 Z428 65)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),Z5383,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨Z2404,(R (R Z5795 u109 109) u127 127),Z2404,Z2404⟩,⟨Z3594,(R Z6632 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5087 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5475,Z1760,Z1760⟩,⟨(R Z2665 u99 99),Z5962,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3833,Z6798,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4383 u93 93),Z7174,(R u65 Z30 65)⟩,⟨Z1041,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6280,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R Z4691 u127 127),(R Z7440 u80 80),Z294⟩,⟨Z1210,(R Z5300 u120 120),Z1210,Z1210⟩,⟨Z2242,(R Z5707 u127 127),Z2242,Z2242⟩,⟨Z3437,Z6460,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z499 12),Z5010,Z7723,(R u12 Z499 12)⟩,⟨Z1577,(R Z5409 u120 120),Z1577,Z1577⟩,⟨(R u64 Z2460 64),(R (R Z5813 u117 117) u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3651,Z6680,Z3651,Z3651⟩⟩,⟨⟨Z782,(R (R Z5110 u84 84) u93 93),Z782,Z782⟩,⟨Z1820,Z5494,Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R Z6002 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4055,Z6830,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4459 u120 120),Z7211,(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5209,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2074,(R (R Z5629 u109 109) u120 120),Z2074,Z2074⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6328 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4724 u120 120),(R Z7494 u99 99),(R u71 Z325 71)⟩,⟨Z1288,(R Z5324 u120 120),Z1288,Z1288⟩,⟨Z2259,(R (R Z5751 u120 120) u127 127),Z2259,Z2259⟩,⟨Z3503,(R Z6506 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R Z5054 u120 120),Z7804,(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1659,(R (R Z5427 u93 93) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z6727,Z3716,Z3716⟩⟩,⟨⟨Z869,(R Z5131 u84 84),Z869,Z869⟩,⟨(R u116 Z1860 116),(R Z5512 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2842,Z6050,Z2842,Z2842⟩,⟨(R Z4147 u84 84),Z6862,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4551 u127 127),Z7266,(R u12 Z158 12)⟩,⟨(R Z1128 u94 94),Z5242,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5652 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6370,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),Z4921,Z7557,(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5356,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),(R Z5778 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3545,Z6582,Z3545,Z3545⟩⟩,⟨⟨Z652,(R (R Z5070 u84 84) u120 120),Z652,Z652⟩,⟨Z1734,Z5447,Z1734,Z1734⟩,⟨(R u116 Z2589 116),(R Z5856 u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3780,Z6767,Z3780,Z3780⟩⟩,⟨⟨(R Z911 u84 84),(R Z5152 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5539 u93 93) u120 120),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z2946 57),Z6172,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4218,Z6908,Z4218,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4311 u127 127),Z6991,(R u1 Z18 1)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨Z1966,(R Z5572 u93 93),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6230,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z265,(R (R Z4648 u109 109) u127 127),Z7384,Z265⟩,⟨(R u71 Z1174 71),(R Z5282 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z5690 u120 120),Z2207,Z2207⟩,⟨Z3376,Z6426,Z3376,Z3376⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4971 u93 93) u109 109),Z7639,(R u74 Z476 74)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),Z5388,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨Z2415,(R Z5799 u120 120),Z2415,Z2415⟩,⟨Z3609,(R Z6640 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z5091 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,Z5479,Z1764,Z1764⟩,⟨(R u116 Z2706 116),(R Z5972 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3854,Z6809,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4392 u93 93) u109 109),(R Z7189 u80 80),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),Z5193,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2030,(R Z5597 u127 127),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z6296 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z298,(R Z4699 u120 120),(R (R Z7461 u80 80) u99 99),Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5304 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2246 12),Z5720,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3446,(R Z6468 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z531,Z5024,Z7772,Z531⟩,⟨Z1585,(R Z5415 u120 120),Z1585,Z1585⟩,⟨(R u64 Z2464 64),(R Z5817 u109 109),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3671,Z6700,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z5499 u117 117),Z1827,Z1827⟩,⟨Z2825,Z6010,Z2825,Z2825⟩,⟨Z4079,Z6836,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4478,Z7223,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1106,(R Z5219 u120 120),Z1106,Z1106⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5635 u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u64 Z3221 64),(R Z6336 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4729 u127 127),Z7508,(R (R u71 Z333 71) u103 103)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5332 u93 93) u109 109),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2269,Z5756,Z2269,Z2269⟩,⟨Z3509,Z6514,Z3509,Z3509⟩⟩,⟨⟨Z603,(R Z5058 u84 84),(R Z7824 u99 99),Z603⟩,⟨(R u1 Z1674 1),Z5431,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z5841,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z6750,Z3733,Z3733⟩⟩,⟨⟨Z877,(R (R Z5137 u84 84) u127 127),Z877,Z877⟩,⟨(R u116 Z1864 116),(R Z5516 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6060,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4167 u84 84),(R Z6866 u99 99),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4590 u109 109),Z7271,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5249,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5661,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z6378,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z367 71),(R Z4929 u109 109),Z7563,(R u71 Z367 71)⟩,⟨(R u92 Z1369 92),(R Z5362 u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5782 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3563,Z6600,Z3563,Z3563⟩⟩,⟨⟨(R u74 Z683 74),(R Z5075 u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1741,(R Z5453 u127 127),Z1741,Z1741⟩,⟨(R u116 Z2599 116),(R (R Z5861 u120 120) u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3786,(R Z6780 u80 80),Z3786,Z3786⟩⟩,⟨⟨Z915,(R (R Z5156 u84 84) u127 127),Z915,Z915⟩,⟨Z1924,(R Z5549 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z6180,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4239 u117 117),Z6913,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,Z7015,(R u65 Z22 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5180 u84 84) u120 120),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1975,(R (R Z5577 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u57 Z3021 57),Z6244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z270,Z4666,(R Z7403 u80 80),Z270⟩,⟨Z1193,(R (R Z5288 u109 109) u117 117),Z1193,Z1193⟩,⟨Z2222,(R Z5697 u127 127),Z2222,Z2222⟩,⟨Z3385,Z6434,Z3385,Z3385⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4978 u93 93) u127 127),Z7699,(R u74 Z486 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5397,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,(R Z5804 u120 120),Z2427,Z2427⟩,⟨Z3620,(R Z6652 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R Z5096 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1779,(R Z5486 u109 109),Z1779,Z1779⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5980,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3863,Z6814,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4411 u93 93) u120 120),(R Z7198 u80 80),(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5199,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2047,(R Z5607 u127 127),Z2047,Z2047⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),(R Z6306 u80 80),(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4711 u117 117) u120 120),(R Z7467 u80 80),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R (R Z5309 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2251 12),Z5733,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3469,Z6480,Z3469,Z3469⟩⟩,⟨⟨(R Z541 u76 76),(R Z5041 u127 127),Z7787,(R Z541 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2485,(R (R Z5827 u109 109) u127 127),Z2485,Z2485⟩,⟨Z3691,Z6717,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R Z5121 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z5504 u117 117),Z1836,Z1836⟩,⟨Z2829,Z6018,Z2829,Z2829⟩,⟨(R Z4121 u84 84),Z6852,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4500 u117 117),(R Z7241 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5223 u93 93),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5642 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6348 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4904 u84 84),Z7521,(R u7 Z337 7)⟩,⟨(R u74 Z1322 74),(R (R Z5339 u93 93) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2274,(R (R Z5765 u109 109) u120 120),Z2274,Z2274⟩,⟨Z3521,Z6524,Z3521,Z3521⟩⟩,⟨⟨Z618,(R Z5062 u84 84),Z618,Z618⟩,⟨(R u65 Z1695 65),(R Z5435 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z5846 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,Z6755,Z3739,Z3739⟩⟩,⟨⟨Z885,(R Z5142 u84 84),Z885,Z885⟩,⟨Z1879,(R Z5521 u93 93),Z1879,Z1879⟩,⟨(R u64 Z2886 64),(R Z6074 u99 99),(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨(R (R Z4179 u84 84) u120 120),Z6874,(R (R Z4179 u84 84) u120 120),(R (R Z4179 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4604,Z7278,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2166 74),(R Z5669 u120 120),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3326,Z6390,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),Z4946,Z7582,(R u1 Z404 1)⟩,⟨(R u92 Z1375 92),(R Z5372 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2388 126),(R Z5786 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3569,Z6608,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R Z5079 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R Z5460 u117 117),Z1749,Z1749⟩,⟨Z2613,(R Z5866 u120 120),Z2613,Z2613⟩,⟨Z3803,(R (R Z6786 u80 80) u99 99),Z3803,Z3803⟩⟩,⟨⟨Z938,(R (R Z5164 u84 84) u127 127),Z938,Z938⟩,⟨Z1937,(R Z5557 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6192,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4254,(R Z6942 u80 80),Z4254,Z4254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4279,Z6965,(R u1 Z6 1)⟩,⟨Z958,(R (R (R Z5169 u84 84) u109 109) u120 120),Z958,Z958⟩,⟨Z1954,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2960 121),(R Z6208 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4623 u109 109),Z7291,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5274 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u74 Z2177 74),(R Z5677 u120 120),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3352,Z6406,Z3352,Z3352⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4961,Z7608,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u92 Z1424 92),(R Z5379 u120 120),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2401,(R (R Z5792 u109 109) u117 117),Z2401,Z2401⟩,⟨Z3589,Z6620,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5084 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R Z5470 u120 120),Z1757,Z1757⟩,⟨(R u116 Z2643 116),(R (R Z5871 u117 117) u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3823,Z6793,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4369 u93 93),Z7027,(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5186 u84 84) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R Z6268 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z290,(R Z4679 u117 117),(R Z7412 u80 80),Z290⟩,⟨Z1205,(R Z5295 u120 120),Z1205,Z1205⟩,⟨(R Z2239 u99 99),(R (R Z5704 u117 117) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3427,Z6448,Z3427,Z3427⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z4994 u109 109),Z7708,(R (R u74 Z492 74) u76 76)⟩,⟨Z1564,(R Z5405 u120 120),Z1564,Z1564⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5809,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3644,Z6670,Z3644,Z3644⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5101 u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1791,(R Z5491 u120 120),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z5996,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R Z6822 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4454 u117 117),Z7204,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨Z2067,(R Z5624 u127 127),Z2067,Z2067⟩,⟨(R u126 Z3204 126),(R Z6320 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4720 u117 117) u127 127),(R Z7483 u80 80),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5318,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z5745,Z2256,Z2256⟩,⟨Z3495,Z6500,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5051 u117 117) u120 120),(R Z7798 u99 99),(R u12 Z553 12)⟩,⟨(R u64 Z1626 64),(R Z5424 u93 93),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3712,(R Z6724 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R Z5127 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5509 u93 93),Z1857,Z1857⟩,⟨Z2837,Z6040,Z2837,Z2837⟩,⟨(R Z4127 u84 84),Z6858,(R Z4127 u84 84),(R Z4127 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4531,Z7261,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5234 u93 93) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6360,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4918 u84 84) u120 120),(R Z7547 u99 99),(R u7 Z342 7)⟩,⟨Z1358,(R Z5351 u127 127),Z1358,Z1358⟩,⟨Z2285,(R Z5773 u127 127),Z2285,Z2285⟩,⟨Z3531,(R Z6574 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5067 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1724,(R Z5440 u120 120),Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5852 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,Z6761,Z3775,Z3775⟩⟩,⟨⟨Z908,(R Z5148 u84 84),Z908,Z908⟩,⟨Z1895,(R (R Z5534 u93 93) u109 109),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6092,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4192,Z6903,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4296,Z6978,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R Z5173 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,(R (R Z5568 u93 93) u117 117),Z1962,Z1962⟩,⟨(R u121 Z2964 121),Z6218,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4640 u109 109) u120 120),Z7311,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5279,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R (R Z5686 u109 109) u127 127),Z2194,Z2194⟩,⟨Z3372,Z6420,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4966 u93 93),Z7627,(R u65 Z431 65)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z5384,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨Z2407,Z5796,Z2407,Z2407⟩,⟨Z3595,(R Z6634 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5088 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u116 Z2694 116),Z5964,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3835,(R Z6799 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u93 93),Z7179,(R u65 Z31 65)⟩,⟨Z1044,(R (R Z5190 u84 84) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z6284,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z295,(R Z4692 u127 127),(R Z7456 u80 80),Z295⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨Z2243,(R Z5714 u120 120),Z2243,Z2243⟩,⟨Z3439,Z6462,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z500 12),(R Z5011 u127 127),Z7727,(R u12 Z500 12)⟩,⟨Z1578,(R Z5411 u127 127),Z1578,Z1578⟩,⟨Z2461,(R Z5814 u120 120),Z2461,Z2461⟩,⟨Z3653,Z6686,Z3653,Z3653⟩⟩,⟨⟨Z811,(R (R (R Z5111 u84 84) u93 93) u117 117),Z811,Z811⟩,⟨Z1822,(R Z5495 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z6004 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4067 u93 93),Z6831,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4466 u127 127),Z7212,(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5213,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5631 u109 109) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u64 Z3217 64),(R Z6330 u80 80),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4726 u120 120) u127 127),Z7497,(R u71 Z327 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2260 12),(R Z5752 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3505,(R Z6508 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z5055 u120 120) u127 127),Z7808,(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u1 Z1663 1),(R (R Z5428 u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R (R Z5837 u109 109) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,Z6728,Z3718,Z3718⟩⟩,⟨⟨Z871,(R Z5132 u84 84),Z871,Z871⟩,⟨(R u116 Z1861 116),(R (R Z5513 u93 93) u109 109),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2849,Z6052,Z2849,Z2849⟩,⟨(R Z4154 u84 84),(R Z6863 u99 99),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4554,Z7267,(R u12 Z159 12)⟩,⟨Z1129,(R Z5244 u120 120),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5653,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z6372,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R Z4923 u93 93),Z7558,(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5357,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z5779 u117 117),Z2310,Z2310⟩,⟨Z3546,Z6584,Z3546,Z3546⟩⟩,⟨⟨Z654,(R Z5071 u84 84),Z654,Z654⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨(R u116 Z2590 116),(R (R Z5857 u117 117) u120 120),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3782,Z6770,Z3782,Z3782⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5153 u84 84) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5540 u93 93),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6174 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4219,Z6909,Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4312 u127 127),Z7005,(R u65 Z19 65)⟩,⟨Z976,(R (R Z5177 u84 84) u127 127),Z976,Z976⟩,⟨Z1969,(R (R Z5574 u93 93) u120 120),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6232,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z267,Z4654,(R Z7398 u80 80),Z267⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z5691,Z2212,Z2212⟩,⟨Z3378,Z6428,Z3378,Z3378⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4975 u93 93) u117 117),Z7656,(R u74 Z483 74)⟩,⟨Z1461,(R Z5389 u127 127),Z1461,Z1461⟩,⟨Z2417,Z5800,Z2417,Z2417⟩,⟨Z3610,(R Z6642 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z5092 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R Z5480 u127 127),Z1770,Z1770⟩,⟨(R (R u116 Z2713 116) u120 120),Z5974,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,⟨Z3858,Z6810,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R Z4402 u93 93),(R Z7193 u80 80),Z35⟩,⟨(R Z1072 u117 117),(R Z5194 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,Z5601,Z2041,Z2041⟩,⟨(R u121 Z3060 121),(R Z6298 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4702,(R Z7463 u80 80),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5305,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,(R Z5722 u120 120),Z2248,Z2248⟩,⟨Z3447,Z6470,Z3447,Z3447⟩⟩,⟨⟨Z535,Z5027,(R Z7778 u99 99),Z535⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5416 u120 120) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2472,(R Z5818 u109 109),Z2472,Z2472⟩,⟨Z3677,Z6708,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R Z5115 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z5500 u120 120),Z1829,Z1829⟩,⟨Z2826,Z6012,Z2826,Z2826⟩,⟨(R Z4091 u109 109),Z6838,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4484 u109 109),Z7227,(R u65 Z71 65)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5637 u127 127),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3231,(R Z6338 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z334,(R Z4730 u127 127),Z7513,Z334⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5335 u93 93),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2270,(R Z5758 u120 120),Z2270,Z2270⟩,⟨Z3512,Z6516,Z3512,Z3512⟩⟩,⟨⟨Z606,(R (R Z5059 u84 84) u93 93),(R Z7827 u99 99),Z606⟩,⟨(R u1 Z1675 1),Z5432,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z5842 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,Z6751,Z3735,Z3735⟩⟩,⟨⟨Z879,(R Z5138 u84 84),Z879,Z879⟩,⟨(R Z1866 u99 99),(R (R Z5517 u93 93) u117 117),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6066,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R Z4170 u84 84),Z6869,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4594,(R Z7273 u99 99),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R Z5255 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5662 u127 127),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3322,Z6380,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z370 71),Z4931,Z7565,(R u71 Z370 71)⟩,⟨(R u92 Z1370 92),Z5363,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5783 u117 117) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3564,(R Z6602 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u74 Z696 74),(R Z5076 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z5862 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3787,(R Z6782 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R Z916 u84 84),(R Z5158 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1925,(R (R Z5550 u93 93) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6184,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4243 u120 120),Z6916,(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R Z7016 u99 99),(R u65 Z23 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5181 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1976,(R (R Z5578 u93 93) u120 120),Z1976,Z1976⟩,⟨(R u57 Z3022 57),Z6248,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z271,Z4667,(R (R Z7404 u80 80) u99 99),Z271⟩,⟨Z1195,(R (R Z5289 u109 109) u120 120),Z1195,Z1195⟩,⟨Z2228,(R Z5698 u117 117),Z2228,Z2228⟩,⟨Z3386,Z6436,Z3386,Z3386⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4979,Z7701,(R (R u74 Z487 74) u76 76)⟩,⟨Z1553,(R Z5400 u120 120),Z1553,Z1553⟩,⟨Z2434,Z5805,Z2434,Z2434⟩,⟨Z3632,Z6654,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z759 12),(R Z5097 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,(R (R Z5487 u109 109) u127 127),Z1787,Z1787⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z5984,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨Z3864,Z6815,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R Z7199 u80 80),(R u1 Z41 1)⟩,⟨Z1076,Z5201,Z1076,Z1076⟩,⟨Z2052,(R Z5614 u120 120),Z2052,Z2052⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z6308 u80 80),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4716 u117 117),(R (R Z7469 u80 80) u99 99),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z5310 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2252 12),(R Z5735 u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3472,Z6482,Z3472,Z3472⟩⟩,⟨⟨(R Z543 u76 76),(R Z5047 u117 117),Z7788,(R Z543 u76 76)⟩,⟨Z1606,(R Z5420 u93 93),Z1606,Z1606⟩,⟨Z2491,(R (R Z5828 u109 109) u117 117),Z2491,Z2491⟩,⟨Z3696,Z6718,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R Z5122 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),(R (R Z5505 u117 117) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2830,Z6020,Z2830,Z2830⟩,⟨(R Z4122 u84 84),Z6853,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4502 u120 120),Z7244,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R Z5227 u93 93) u109 109),Z1115,Z1115⟩,⟨(R u57 Z2093 57),(R Z5643 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6350,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4905 u84 84),Z7535,(R u7 Z338 7)⟩,⟨(R u92 (R u74 Z1328 74) 92),Z5345,(R u92 (R u74 Z1328 74) 92),(R u92 (R u74 Z1328 74) 92)⟩,⟨Z2276,(R Z5766 u109 109),Z2276,Z2276⟩,⟨Z3524,Z6530,Z3524,Z3524⟩⟩,⟨⟨Z620,(R Z5063 u84 84),Z620,Z620⟩,⟨(R u65 Z1703 65),Z5436,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R (R Z5847 u117 117) u120 120),Z2560,Z2560⟩,⟨Z3741,Z6756,Z3741,Z3741⟩⟩,⟨⟨Z887,(R Z5143 u84 84),Z887,Z887⟩,⟨Z1885,(R (R Z5524 u93 93) u109 109),Z1885,Z1885⟩,⟨(R u64 Z2887 64),(R Z6076 u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4182 u84 84),Z6875,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4609 u120 120),Z7279,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5265 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,Z5670,Z2167,Z2167⟩,⟨Z3328,Z6392,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z405 1),(R Z4952 u93 93),Z7584,(R u1 Z405 1)⟩,⟨(R u92 Z1376 92),Z5373,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u126 Z2390 126),(R (R Z5787 u120 120) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,Z6610,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5080 u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,(R Z5461 u120 120),Z1750,Z1750⟩,⟨Z2632,(R (R Z5867 u120 120) u127 127),Z2632,Z2632⟩,⟨Z3805,(R Z6788 u80 80),Z3805,Z3805⟩⟩,⟨⟨Z940,(R (R Z5165 u84 84) u109 109),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5558 u93 93) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6198,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4260 u93 93),Z6950,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4280,Z6967,(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R (R Z5170 u84 84) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R (R Z5564 u93 93) u109 109),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6212,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4630 u109 109),(R Z7296 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5276 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u74 Z2180 74),Z5678,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3353,Z6408,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R Z4963 u120 120),(R Z7613 u99 99),(R u65 Z424 65)⟩,⟨(R u92 Z1427 92),Z5380,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2402,(R (R Z5793 u109 109) u120 120),Z2402,Z2402⟩,⟨Z3591,Z6626,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5085 u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5472 u127 127),Z1758,Z1758⟩,⟨(R u116 Z2646 116),(R (R Z5872 u120 120) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3824,Z6794,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4371 u93 93),Z7031,(R u65 Z28 65)⟩,⟨Z1034,(R (R (R Z5187 u84 84) u117 117) u120 120),Z1034,Z1034⟩,⟨(R u7 Z1990 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6272,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R Z4683 u120 120),(R Z7419 u80 80),Z292⟩,⟨Z1206,Z5298,Z1206,Z1206⟩,⟨(R Z2240 u99 99),(R Z5705 u120 120),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3428,Z6450,Z3428,Z3428⟩⟩,⟨⟨Z493,Z5000,(R Z7714 u99 99),Z493⟩,⟨Z1566,Z5406,Z1566,Z1566⟩,⟨Z2454,(R Z5810 u127 127),Z2454,Z2454⟩,⟨Z3645,Z6672,Z3645,Z3645⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5102 u84 84) u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z5998,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3907,Z6825,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4456 u117 117),Z7207,(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2069,(R Z5625 u109 109),Z2069,Z2069⟩,⟨(R u126 Z3205 126),(R (R Z6322 u80 80) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4722 u120 120),(R Z7485 u80 80),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2257 12),(R Z5746 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3498,Z6502,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z555 12),(R Z5052 u117 117),(R Z7799 u99 99),(R u12 Z555 12)⟩,⟨(R u92 Z1637 92),(R Z5425 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3713,Z6725,Z3713,Z3713⟩⟩,⟨⟨Z859,(R Z5128 u84 84),Z859,Z859⟩,⟨(R u116 Z1858 116),(R Z5510 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2839,(R Z6044 u80 80),Z2839,Z2839⟩,⟨(R Z4130 u84 84),Z6859,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4539 u117 117),Z7262,Z141⟩,⟨(R Z1126 u94 94),(R Z5239 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5650 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6366,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4919 u84 84),(R Z7548 u99 99),(R u7 Z343 7)⟩,⟨Z1359,Z5352,Z1359,Z1359⟩,⟨(R Z2292 u76 76),(R Z5776 u120 120),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3533,(R Z6576 u99 99),Z3533,Z3533⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5068 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1726,(R Z5442 u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5853 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z6763,Z3776,Z3776⟩⟩,⟨⟨Z909,(R Z5150 u84 84),Z909,Z909⟩,⟨Z1897,(R Z5537 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6098,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4208,Z6905,Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4303 u120 120),Z6983,(R u1 Z16 1)⟩,⟨Z969,(R (R Z5174 u84 84) u117 117),Z969,Z969⟩,⟨Z1963,(R (R Z5569 u93 93) u120 120),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R Z4644 u109 109),Z7320,Z247⟩,⟨(R u71 Z1171 71),Z5280,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z5688,Z2196,Z2196⟩,⟨Z3373,(R Z6422 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z472 74),(R Z4967 u93 93),Z7629,(R u74 Z472 74)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),Z5385,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨Z2412,Z5797,Z2412,Z2412⟩,⟨Z3596,(R Z6636 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z5089 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z5477 u117 117),Z1762,Z1762⟩,⟨(R u116 Z2695 116),Z5968,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3837,Z6802,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4390 u93 93) u109 109),Z7184,(R u65 Z32 65)⟩,⟨Z1046,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5591,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6292,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R Z4694 u117 117),(R Z7457 u80 80),Z296⟩,⟨(R Z1229 u84 84),(R Z5302 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,Z5715,Z2244,Z2244⟩,⟨Z3441,Z6464,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z503 12),Z5019,Z7729,(R u12 Z503 12)⟩,⟨Z1579,(R (R Z5412 u117 117) u120 120),Z1579,Z1579⟩,⟨(R u64 Z2462 64),(R (R Z5815 u120 120) u127 127),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3663,Z6688,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5496 u120 120),Z1823,Z1823⟩,⟨(R u126 Z2818 126),Z6006,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4069,(R Z6832 u99 99),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4467 u127 127),Z7214,(R u65 Z68 65)⟩,⟨Z1103,Z5216,Z1103,Z1103⟩,⟨(R Z2078 u103 103),Z5632,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u64 Z3219 64),(R Z6332 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4727 u120 120) u127 127),Z7503,(R u71 Z328 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5327 u93 93),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z5754,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3506,Z6510,Z3506,Z3506⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R Z5056 u127 127),Z7812,(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R u1 Z1666 1),(R Z5429 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z5838,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,Z6748,Z3719,Z3719⟩⟩,⟨⟨Z873,(R (R Z5135 u84 84) u120 120),Z873,Z873⟩,⟨Z1862,(R Z5514 u93 93),Z1862,Z1862⟩,⟨Z2850,Z6056,Z2850,Z2850⟩,⟨(R Z4162 u84 84),(R Z6864 u99 99),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4579 u120 120),Z7268,(R u12 Z161 12)⟩,⟨(R u7 Z1132 7),(R Z5246 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),Z5656,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3319,(R Z6374 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z364 71),Z4925,Z7560,(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5358,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,(R Z5780 u120 120),Z2313,Z2313⟩,⟨Z3548,Z6588,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z5072 u84 84) u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1736,(R Z5451 u120 120),Z1736,Z1736⟩,⟨Z2596,(R (R Z5859 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3783,Z6775,Z3783,Z3783⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5154 u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5541 u93 93) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6176 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4221 u109 109),Z6911,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4315 u93 93),Z7008,(R u65 Z20 65)⟩,⟨Z982,(R Z5178 u84 84),Z982,Z982⟩,⟨Z1971,(R Z5575 u93 93),Z1971,Z1971⟩,⟨(R u57 Z3019 57),(R Z6236 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z268,(R Z4662 u120 120),(R Z7400 u80 80),Z268⟩,⟨Z1177,(R Z5284 u127 127),Z1177,Z1177⟩,⟨Z2216,(R Z5692 u127 127),Z2216,Z2216⟩,⟨Z3382,Z6430,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4976 u93 93) u120 120),Z7659,(R u74 Z484 74)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5390 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,Z5802,Z2425,Z2425⟩,⟨Z3611,(R Z6644 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5094 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5483 u109 109),Z1771,Z1771⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z5976,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨Z3859,(R Z6811 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4406 u93 93) u117 117),(R Z7194 u80 80),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5195,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2042,Z5602,Z2042,Z2042⟩,⟨(R Z3069 u127 127),(R Z6300 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4706 u127 127),(R Z7464 u80 80),(R u7 Z305 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5306 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),Z5723,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3454,Z6472,Z3454,Z3454⟩⟩,⟨⟨Z538,(R Z5034 u109 109),(R Z7779 u99 99),Z538⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5417 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2481,(R (R Z5820 u109 109) u120 120),Z2481,Z2481⟩,⟨Z3689,Z6714,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5119 u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨Z2827,Z6014,Z2827,Z2827⟩,⟨(R Z4092 u109 109),Z6848,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨Z88,Z4486,Z7234,Z88⟩,⟨Z1109,(R Z5221 u127 127),Z1109,Z1109⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6340 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4731 u127 127),(R Z7515 u99 99),(R u7 Z335 7)⟩,⟨(R u92 Z1316 92),(R (R Z5336 u93 93) u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2271,Z5759,Z2271,Z2271⟩,⟨Z3515,Z6518,Z3515,Z3515⟩⟩,⟨⟨Z609,(R Z5060 u84 84),Z7845,Z609⟩,⟨(R u65 Z1692 65),Z5433,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z5843 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z6752,Z3737,Z3737⟩⟩,⟨⟨Z882,(R (R Z5140 u84 84) u109 109),Z882,Z882⟩,⟨Z1871,(R (R Z5518 u93 93) u120 120),Z1871,Z1871⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6068,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨(R Z4171 u84 84),Z6870,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4595,(R Z7274 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5257 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z5663,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3324,Z6382,Z3324,Z3324⟩⟩,⟨⟨Z387,(R Z4934 u120 120),Z7569,Z387⟩,⟨(R u92 Z1372 92),Z5367,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5784 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3566,(R Z6604 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5077 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1744,Z5458,Z1744,Z1744⟩,⟨Z2605,(R (R Z5863 u117 117) u120 120),Z2605,Z2605⟩,⟨Z3789,(R Z6784 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z917,(R (R Z5162 u84 84) u120 120),Z917,Z917⟩,⟨Z1928,(R Z5553 u93 93),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6188,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4248,Z6918,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4354 u117 117),(R Z7018 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5182 u84 84) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5579 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z6252,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z287,Z4668,(R Z7407 u80 80),Z287⟩,⟨Z1197,(R Z5290 u109 109),Z1197,Z1197⟩,⟨(R Z2236 u99 99),(R Z5699 u120 120),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3388,Z6438,Z3388,Z3388⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4983 u109 109),Z7702,(R (R u74 Z488 74) u76 76)⟩,⟨Z1554,Z5401,Z1554,Z1554⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z5806 u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3633,Z6656,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5098 u84 84) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,Z5488,Z1788,Z1788⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z5986,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨Z3866,Z6817,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u93 93) u127 127),(R Z7201 u80 80),(R u1 Z42 1)⟩,⟨Z1077,Z5202,Z1077,Z1077⟩,⟨Z2053,(R Z5616 u127 127),Z2053,Z2053⟩,⟨(R u116 (R u92 Z3117 92) 116),(R Z6314 u80 80),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4717 u117 117) u127 127),(R (R Z7470 u80 80) u99 99),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),(R (R Z5311 u120 120) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2253,Z5736,Z2253,Z2253⟩,⟨Z3473,Z6484,Z3473,Z3473⟩⟩,⟨⟨(R Z544 u76 76),(R Z5048 u120 120),Z7791,(R Z544 u76 76)⟩,⟨Z1614,(R Z5421 u93 93),Z1614,Z1614⟩,⟨(R Z2501 u128 128),(R (R Z5829 u109 109) u120 120),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3707,Z6719,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5123 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),(R Z5506 u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2833,Z6026,Z2833,Z2833⟩,⟨(R Z4123 u84 84),Z6855,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4503 u120 120),Z7257,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5229 u93 93),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R Z5644 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6352,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4908 u84 84),Z7538,(R u7 Z339 7)⟩,⟨Z1341,Z5346,Z1341,Z1341⟩,⟨Z2279,Z5768,Z2279,Z2279⟩,⟨Z3527,Z6532,Z3527,Z3527⟩⟩,⟨⟨Z621,(R Z5064 u84 84),Z621,Z621⟩,⟨(R Z1706 u99 99),Z5437,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5849 u117 117) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R Z6757 u99 99),Z3754,Z3754⟩⟩,⟨⟨Z895,(R (R Z5144 u84 84) u117 117),Z895,Z895⟩,⟨Z1888,(R (R Z5528 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2888,Z6080,Z2888,Z2888⟩,⟨(R Z4184 u84 84),Z6877,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4611 u120 120),Z7283,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2169 74),(R Z5671 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3331,Z6398,Z3331,Z3331⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4953,Z7601,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1384,Z5375,Z1384,Z1384⟩,⟨(R u126 Z2391 126),(R Z5788 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,Z6612,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R Z5081 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5462,Z1752,Z1752⟩,⟨(R Z2634 u52 52),(R Z5868 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,(R Z6789 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z941,(R (R Z5166 u84 84) u109 109),Z941,Z941⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5559 u93 93) u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6200,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4264,Z6955,Z4264,Z4264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4283 u109 109),Z6973,(R u1 Z11 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1960,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z6214,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4636 u109 109) u117 117),(R Z7298 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5277 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,(R Z5679 u127 127),Z2183,Z2183⟩,⟨Z3357,Z6416,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),Z4964,(R Z7614 u99 99),(R u65 Z427 65)⟩,⟨(R u92 Z1433 92),(R Z5382 u109 109),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2403,(R Z5794 u109 109),Z2403,Z2403⟩,⟨Z3593,Z6628,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R Z5086 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5474,Z1759,Z1759⟩,⟨(R u116 Z2648 116),Z5956,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3830,Z6795,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4376 u93 93),Z7035,(R u65 Z29 65)⟩,⟨Z1038,(R (R Z5188 u84 84) u117 117),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R (R Z5584 u93 93) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z6276,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,Z4688,(R Z7422 u80 80),Z293⟩,⟨Z1207,(R Z5299 u117 117),Z1207,Z1207⟩,⟨(R Z2241 u99 99),(R (R Z5706 u120 120) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3433,Z6452,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z496 12),(R Z5008 u117 117),(R Z7717 u99 99),(R u12 Z496 12)⟩,⟨Z1574,(R Z5407 u127 127),Z1574,Z1574⟩,⟨Z2459,(R Z5812 u117 117),Z2459,Z2459⟩,⟨Z3649,Z6674,Z3649,Z3649⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1819,(R Z5493 u127 127),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z6000,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3955,Z6826,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4458 u120 120),(R Z7208 u99 99),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5208 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2071,(R (R Z5628 u109 109) u117 117),Z2071,Z2071⟩,⟨(R u126 Z3207 126),(R (R Z6324 u80 80) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4723 u120 120),(R Z7487 u80 80),(R u71 Z324 71)⟩,⟨(R Z1282 u93 93),(R Z5323 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u12 Z2258 12),(R Z5750 u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3501,Z6504,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5053 u117 117) u127 127),(R Z7800 u99 99),(R u12 Z564 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5426 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2507,(R (R Z5835 u109 109) u120 120),Z2507,Z2507⟩,⟨Z3715,Z6726,Z3715,Z3715⟩⟩,⟨⟨Z864,(R Z5129 u84 84),Z864,Z864⟩,⟨Z1859,(R Z5511 u93 93),Z1859,Z1859⟩,⟨Z2840,Z6048,Z2840,Z2840⟩,⟨(R Z4144 u84 84),Z6860,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R Z4543 u120 120),(R Z7265 u99 99),Z157⟩,⟨(R Z1127 u94 94),Z5241,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),(R (R Z5651 u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6368,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4920 u84 84) u127 127),(R Z7551 u99 99),(R u7 Z344 7)⟩,⟨Z1361,Z5353,Z1361,Z1361⟩,⟨(R Z2293 u76 76),Z5777,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3534,Z6580,Z3534,Z3534⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5069 u84 84) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1729,Z5443,Z1729,Z1729⟩,⟨(R u116 Z2587 116),(R Z5854 u120 120),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3778,Z6765,Z3778,Z3778⟩⟩,⟨⟨Z910,(R Z5151 u84 84),Z910,Z910⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R Z5538 u93 93) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6100,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4211,Z6906,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,Z6988,(R u1 Z17 1)⟩,⟨Z971,(R (R Z5175 u84 84) u120 120),Z971,Z971⟩,⟨Z1965,(R (R Z5571 u93 93) u127 127),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6224,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z262,(R (R Z4646 u109 109) u127 127),Z7344,Z262⟩,⟨(R u71 Z1172 71),(R Z5281 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z5689 u117 117),Z2198,Z2198⟩,⟨Z3375,(R Z6424 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z473 74),(R Z4968 u93 93),Z7634,(R u74 Z473 74)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5387 u120 120),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2413,(R Z5798 u117 117),Z2413,Z2413⟩,⟨Z3606,(R Z6638 u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R Z5090 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5478 u120 120),Z1763,Z1763⟩,⟨(R u116 Z2700 116),(R Z5970 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3840,Z6806,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4391 u93 93) u109 109),(R Z7188 u80 80),(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5192 u84 84) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5595 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),(R Z6294 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z297,(R Z4698 u120 120),(R Z7458 u80 80),Z297⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5303 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2245,Z5718,Z2245,Z2245⟩,⟨Z3443,(R Z6466 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z519,Z5023,(R Z7769 u99 99),Z519⟩,⟨Z1584,(R (R Z5414 u117 117) u127 127),Z1584,Z1584⟩,⟨Z2463,(R Z5816 u127 127),Z2463,Z2463⟩,⟨Z3666,Z6698,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5113 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R Z5498 u127 127),Z1825,Z1825⟩,⟨(R (R Z2821 u117 117) u120 120),Z6008,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4076,Z6835,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4472,Z7216,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1105,(R Z5218 u117 117),Z1105,Z1105⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5634 u117 117),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u64 Z3220 64),(R Z6334 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4728 u120 120) u127 127),Z7507,(R u71 Z330 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5329 u93 93),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u12 Z2262 12),Z5755,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3508,Z6512,Z3508,Z3508⟩⟩,⟨⟨Z599,(R Z5057 u84 84),(R Z7823 u99 99),Z599⟩,⟨(R u1 Z1672 1),(R (R Z5430 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z5840 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R Z6749 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z875,(R Z5136 u84 84),Z875,Z875⟩,⟨(R u116 Z1863 116),(R Z5515 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6058,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R Z4166 u84 84),(R Z6865 u99 99),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4587 u127 127),Z7269,Z164⟩,⟨(R u7 Z1135 7),Z5248,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5660 u120 120),Z2136,Z2136⟩,⟨Z3320,(R Z6376 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),Z4928,Z7561,(R u71 Z366 71)⟩,⟨(R u92 Z1368 92),(R Z5360 u120 120),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5781,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3550,Z6592,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5073 u84 84),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1740,Z5452,Z1740,Z1740⟩,⟨(R u116 Z2598 116),(R Z5860 u120 120),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3784,(R Z6779 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R Z914 u84 84),(R Z5155 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5548 u93 93) u120 120),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2949 121),Z6178,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4231,Z6912,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4319,Z7012,(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5179 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1974,(R (R Z5576 u93 93) u127 127),Z1974,Z1974⟩,⟨(R u57 Z3020 57),Z6240,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z269,(R Z4663 u120 120),(R Z7402 u80 80),Z269⟩,⟨Z1182,(R Z5287 u109 109),Z1182,Z1182⟩,⟨Z2221,(R Z5695 u120 120),Z2221,Z2221⟩,⟨Z3384,Z6432,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z485 74),(R Z4977 u93 93),Z7663,(R u74 Z485 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5396 u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z5803 u117 117),Z2426,Z2426⟩,⟨Z3613,(R Z6650 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z5095 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5484 u109 109) u117 117),Z1773,Z1773⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z5978,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨Z3861,Z6813,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4408 u93 93) u117 117),(R Z7197 u80 80),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5196,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2044,(R Z5605 u120 120),Z2044,Z2044⟩,⟨Z3071,(R Z6304 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R Z4707 u127 127),(R Z7465 u80 80),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R (R Z5307 u117 117) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,(R Z5724 u127 127),Z2250,Z2250⟩,⟨Z3456,Z6476,Z3456,Z3456⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5035 u109 109) u127 127),Z7783,(R Z540 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2482,(R (R Z5825 u109 109) u120 120),Z2482,Z2482⟩,⟨Z3690,(R Z6716 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R Z5120 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z5502 u127 127),Z1833,Z1833⟩,⟨Z2828,Z6016,Z2828,Z2828⟩,⟨Z4116,(R Z6849 u99 99),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4488,Z7237,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5222 u93 93),Z1112,Z1112⟩,⟨(R u57 Z2086 57),(R Z5640 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6346 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4732 u127 127),Z7518,(R u7 Z336 7)⟩,⟨(R u92 (R u74 Z1317 74) 92),(R (R Z5337 u93 93) u120 120),(R u92 (R u74 Z1317 74) 92),(R u92 (R u74 Z1317 74) 92)⟩,⟨Z2273,(R Z5760 u127 127),Z2273,Z2273⟩,⟨Z3519,Z6520,Z3519,Z3519⟩⟩,⟨⟨Z615,(R Z5061 u84 84),Z615,Z615⟩,⟨(R u65 Z1694 65),Z5434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z5844 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z6753,Z3738,Z3738⟩⟩,⟨⟨Z884,(R Z5141 u84 84),Z884,Z884⟩,⟨Z1876,(R (R Z5520 u93 93) u127 127),Z1876,Z1876⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6072,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R (R Z4178 u84 84) u120 120),Z6871,(R (R Z4178 u84 84) u120 120),(R (R Z4178 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4598,(R Z7275 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5259,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z5665,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3325,Z6386,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),Z4935,(R Z7581 u99 99),(R u1 Z398 1)⟩,⟨(R u92 Z1373 92),Z5368,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2386 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3568,Z6606,Z3568,Z3568⟩⟩,⟨⟨Z705,(R Z5078 u84 84),Z705,Z705⟩,⟨Z1746,Z5459,Z1746,Z1746⟩,⟨Z2611,(R Z5864 u117 117),Z2611,Z2611⟩,⟨Z3801,(R Z6785 u80 80),Z3801,Z3801⟩⟩,⟨⟨Z926,(R Z5163 u84 84),Z926,Z926⟩,⟨Z1931,(R (R Z5555 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6190,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4251 u127 127),Z6920,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4358 u120 120),(R Z7021 u99 99),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5183 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),Z6260,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z288,(R Z4670 u127 127),(R Z7408 u80 80),Z288⟩,⟨Z1200,Z5292,Z1200,Z1200⟩,⟨(R Z2237 u99 99),(R Z5701 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3390,Z6440,Z3390,Z3390⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4987 u117 117),Z7704,(R (R u74 Z489 74) u76 76)⟩,⟨Z1557,(R Z5402 u127 127),Z1557,Z1557⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5807 u117 117),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3635,Z6660,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5099 u84 84) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨Z2735,Z5988,Z2735,Z2735⟩,⟨Z3868,Z6818,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4420 u93 93) u127 127),Z7202,(R u1 Z45 1)⟩,⟨Z1079,Z5203,Z1079,Z1079⟩,⟨Z2055,Z5618,Z2055,Z2055⟩,⟨(R u126 Z3197 126),(R Z6316 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4718 u117 117) u127 127),(R (R Z7471 u80 80) u99 99),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5312 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z5742 u127 127),Z2254,Z2254⟩,⟨Z3488,Z6492,Z3488,Z3488⟩⟩,⟨⟨Z545,Z5049,Z7793,Z545⟩,⟨(R u64 Z1615 64),(R Z5422 u93 93),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5830 u109 109),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3708,Z6720,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5124 u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,(R (R Z5507 u120 120) u127 127),Z1855,Z1855⟩,⟨Z2834,Z6028,Z2834,Z2834⟩,⟨(R Z4124 u84 84),(R Z6856 u99 99),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4510 u127 127),(R Z7258 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z5231 u93 93) u117 117),Z1121,Z1121⟩,⟨(R u57 Z2100 57),(R Z5646 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6356,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4914 u84 84),Z7542,(R u7 Z340 7)⟩,⟨Z1352,(R Z5348 u117 117),Z1352,Z1352⟩,⟨Z2280,(R Z5771 u120 120),Z2280,Z2280⟩,⟨Z3528,Z6570,Z3528,Z3528⟩⟩,⟨⟨Z623,(R (R Z5065 u84 84) u109 109),Z623,Z623⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5850 u120 120),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3756,Z6759,Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R Z5145 u84 84) u120 120),Z897,Z897⟩,⟨Z1893,(R (R Z5529 u93 93) u120 120),Z1893,Z1893⟩,⟨(R u64 Z2898 64),Z6082,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R (R Z4187 u84 84) u127 127),Z6878,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4618 u127 127),Z7287,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5268,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2171 74),(R Z5672 u109 109),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3337,Z6400,Z3337,Z3337⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4955,Z7602,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1393,Z5376,Z1393,Z1393⟩,⟨(R u126 Z2393 126),(R Z5790 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,Z6614,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R Z5082 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z5463 u127 127),Z1754,Z1754⟩,⟨(R Z2635 u52 52),(R (R Z5869 u117 117) u120 120),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3808,(R Z6790 u80 80),Z3808,Z3808⟩⟩,⟨⟨Z942,(R (R Z5167 u84 84) u109 109),Z942,Z942⟩,⟨Z1951,(R (R Z5561 u93 93) u109 109),Z1951,Z1951⟩,⟨(R u121 Z2958 121),Z6204,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4275,Z6958,Z4275,Z4275⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36769 ok36769)
