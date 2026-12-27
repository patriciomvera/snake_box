import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s36989 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1026915282369413164) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 8412697176895033917484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 9150611997831264501844) (lf 13624713357) (lf 13624713357)) (node (lf 974947) (lf 8191075026037589147668) (lf 974947) (lf 974947))) (node (node (lf 270345) (lf 981901276059746388) (lf 270345) (lf 270345)) (node (lf 16040452267) (lf 8265123228703135580212) (lf 16040452267) (lf 16040452267)) (node (lf 16577716439) (lf 1103489671851704356) (lf 16577716439) (lf 16577716439)) (node (lf 1720444884563640382) (lf 891813892027105312) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416458903) (lf 819740898920677404) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 9150611981338590085174) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 828747002958528520) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195179) (lf 936857586492899398) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 6715425585324827770924) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 8043744292016778559552) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 8781532959386884407304) (lf 135805726941351) (lf 135805726941351)) (lf 3514795))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 12416589961) (lf 819754093060210740) (lf 12416589961) (lf 12416589961)) (node (lf 14966972619) (lf 9150621006130030886998) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 891813891221798932) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 100060390441014) (lf 3557187619) (lf 3557187619)) (node (lf 2040033) (lf 1103509465208782916) (lf 2040033) (lf 2040033)) (node (lf 17249067233) (lf 7010528450110397169700) (lf 17249067233) (lf 17249067233))) (node (node (lf 1270046982634954770) (lf 1035913683047759900) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 864795044384964764) (lf 119852807815226) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17248821457) (lf 8781370829800298774536) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 8560181067388035842110) (lf 3391803) (lf 3391803))) (node (node (lf 6644080675) (lf 7896026213243641315372) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182403) (lf 9371972915721065496640) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 8559955859918876213260) (lf 15638257893) (lf 15638257893)) (lf 3506547))) (node (node (node (lf 1122439) (lf 9328721978) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 1035926877187293236) (lf 11745452195) (lf 11745452195)) (node (lf 6107586627) (lf 9150621011627589025888) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 828747003898052630) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 1117019160754192486) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 9150449851752004452406) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853205) (lf 7674476113383164837896) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1026906483658915868) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 1035945568885194810) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859747) (lf 7010528434717234380808) (lf 1859747) (lf 1859747)) (lf 3342663)) (node (node (lf 55528894341157) (lf 1144008871808286764) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1144031961552699464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 827437) (lf 8560027917512914272268) (lf 827437) (lf 827437)) (lf 3441023))) (node (node (node (lf 11611119757) (lf 1035933476740448320) (lf 11611119757) (lf 11611119757)) (node (lf 103915460059301) (lf 1026919677798449204) (lf 103915460059301) (lf 103915460059301)) (node (lf 186922681532436) (lf 1103496267042521096) (lf 186922681532436) (lf 186922681532436)) (node (lf 25233924200) (lf 828753601236353050) (lf 25233924200) (lf 25233924200))) (node (node (lf 152837888065559) (lf 9150359765465805717532) (lf 152837888065559) (lf 152837888065559)) (node (lf 9076653869361651826838) (lf 8043744286519220420662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195735) (lf 5682272789415183171592) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 936849889374634032) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 9371909845535072895004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197695665) (lf 1144050653250650170) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099005867796758692) (lf 936849886690279432) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408215)) (node (node (lf 15369281669) (lf 1116987273641525292) (lf 15369281669) (lf 15369281669)) (node (lf 12101532530700077023240) (lf 8043744303011894837332) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114718415) (lf 8191210129628363997196) (lf 17114718415) (lf 17114718415)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204357) (lf 819754097556504628) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 8412724198492798189612) (lf 15637733541) (lf 15637733541)) (node (lf 14832771213) (lf 9372062998708729348180) (lf 14832771213) (lf 14832771213)) (node (lf 811059) (lf 7305649324896429572116) (lf 811059) (lf 811059))) (node (node (lf 663585) (lf 1035944471588290644) (lf 663585) (lf 663585)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 16577650839) (lf 1103490771497566246) (lf 16577650839) (lf 16577650839)) (node (lf 141304358756543) (lf 7231979448788838760480) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805747849) (lf 8264961085922410414108) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 9372062982216054931510) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 8191047997842755108872) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 936859785516154954) (lf 3326251) (lf 3326251))) (node (node (lf 106113677910173) (lf 7822230229749414133804) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 9150548936441364922432) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 8560181037701221892104) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408231))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 8264961099116549947444) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040845519) (lf 8486511200076538052698) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1071957876316946452) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122323) (lf 1026943869403299936) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 1008906378532044854) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 1103509466014089296) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105569) (lf 8560081973902582349860) (lf 2105569) (lf 2105569))) (node (node (lf 87421711769747) (lf 7822284264148849655836) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 136347495497786) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 7231862342004387381256) (lf 6913040483) (lf 6913040483)) (node (lf 3326271) (lf 8560289153779092930622) (lf 3326271) (lf 3326271))) (node (node (lf 11208532131) (lf 8486322023603420708908) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 963886874261880904) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016101) (lf 7231817308207136849932) (lf 16712016101) (lf 16712016101)) (lf 3408249))) (node (node (node (lf 1122313) (lf 125353654517818) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 7822284277342989189172) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 9371981942711529554020) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 7231916392896497319958) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 1144050654123114616) (lf 14295474325) (lf 14295474325)) (node (lf 9002857884217955877012) (lf 981884780365283382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 5534689829625983565832) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 8560145025396877279270) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 7896161312436369653788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 1026940568519524410) (lf 1581121) (lf 1581121)) (node (lf 6778806309) (lf 8191120055436793167880) (lf 6778806309) (lf 6778806309)) (lf 3195211)) (node (node (lf 10773348927599370608644) (lf 8043645201829859950636) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729259987013) (lf 1117012562409111624) (lf 57729259987013) (lf 57729259987013)) (node (lf 201219084509286) (lf 8560054939110678544396) (lf 201219084509286) (lf 201219084509286)) (lf 810733704162213916))) (node (node (node (lf 1695883) (lf 116557292929096) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 7896161325630509187124) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 1103489670241091596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854497302812360888) (lf 936849887898239002) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 7084360458003596869660) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 9150548930943806783542) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862871) (lf 828744803935240200) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440925) (lf 8560145030894435418160) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 1008911876090298432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616103) (lf 7231979435594699227144) (lf 61029942616103) (lf 61029942616103)) (lf 3391835)) (node (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 181425458995266) (lf 9150548947436481200212) (lf 181425458995266) (lf 181425458995266)) (node (lf 16040927409) (lf 7674521155976508391444) (lf 16040927409) (lf 16040927409)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204359) (lf 954862086377865268) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 8486529189186280128556) (lf 15637880999) (lf 15637880999)) (node (lf 120960239353996) (lf 9150566962934502342742) (lf 120960239353996) (lf 120960239353996)) (node (lf 2007267) (lf 6494019607249497178132) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 9371954894725486215220) (lf 12953460911) (lf 12953460911)) (node (lf 16711868629) (lf 134703329247300) (lf 16711868629) (lf 16711868629)) (node (lf 140203773386943) (lf 7305793446681575456800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1515669) (lf 9371765730346996776988) (lf 1515669) (lf 1515669)) (node (lf 1414164371814563866) (lf 981890277923356730) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457250336) (lf 828750301493461000) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 1044957171689521246) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454623) (lf 8412526040109193527340) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1026920779927552054) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230536) (lf 9371765743541136310324) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15101206735) (lf 9150612001129799385178) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 8560172037099036901396) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 1144037459715145824) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 1144014369366425654) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 5903588682303826657288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 8412580074508629049372) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 1008922871206674490) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 94562832302124) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1035944469373550664) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878283) (lf 828750301761896460) (lf 16040878283) (lf 16040878283)) (lf 3506553))) (node (node (node (lf 1269899) (lf 139647305891898) (lf 1269899) (lf 1269899)) (node (lf 3020251149) (lf 8412580087702768582708) (lf 3020251149) (lf 3020251149)) (node (lf 14698569923) (lf 1103464381204840456) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 8560172038198548529174) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 7084324429206577840156) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 1116992771199664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810589) (lf 6493920521460625080328) (lf 1810589) (lf 1810589)) (node (lf 3195157) (lf 8560081977201117233194) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 8486457122796149047324) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 1035951066443415610) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778560549) (lf 7305703361494888349704) (lf 6778560549) (lf 6778560549)) (lf 3342667)) (node (node (lf 99517413499043) (lf 9150449846254446313516) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 1117015860944044104) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958063) (lf 8560081960708442816524) (lf 1958063) (lf 1958063)) (lf 864776899690758172))) (node (node (node (lf 1433759) (lf 125353386082376) (lf 1433759) (lf 1433759)) (node (lf 846771849111306380) (lf 9150539922645040398388) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834326425623) (lf 134702523645972) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 828753601639006240) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 8043591149838238384156) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515703) (lf 8486484158687564480566) (lf 1515703) (lf 1515703)) (node (lf 140202699612375) (lf 7453160220494521352200) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 999903583229689918) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1144019866924679232) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 8191210127429340741640) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277151)) (node (node (lf 1324114369164140578) (lf 9371900847131911159852) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1663171) (lf 8486484175180238897236) (lf 1663171) (lf 1663171)) (node (lf 17248886961) (lf 7231817312605183361044) (lf 17248886961) (lf 17248886961)) (lf 94567328596012)))) (node (node (node (node (lf 1335435) (lf 1026919680415924276) (lf 1335435) (lf 1335435)) (node (lf 15637815461) (lf 9371981911925203976236) (lf 15637815461) (lf 15637815461)) (node (lf 14027448519) (lf 9150593984532266614870) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 8560081965106489327636) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1144031962157006934) (lf 14161191059) (lf 14161191059)) (node (lf 1581233) (lf 9150620987438333214772) (lf 1581233) (lf 1581233)) (node (lf 2040023) (lf 134705745166440) (lf 2040023) (lf 2040023)) (node (lf 1153061708313116862) (lf 8560181050895361425440) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 828750302433935496) (lf 963856087936090140) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559197) (lf 1116998268757737530) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 7453205256490795139080) (lf 17248821471) (lf 17248821471)) (node (lf 3408183) (lf 8191237178713918963774) (lf 3408183) (lf 3408183))) (node (node (lf 15101075617) (lf 819749694074175532) (lf 15101075617) (lf 15101075617)) (node (lf 55530236715013) (lf 9150593972437638709312) (lf 55530236715013) (lf 55530236715013)) (node (lf 66527500755017) (lf 5903624713299868942348) (lf 66527500755017) (lf 66527500755017)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 11074183301) (lf 11074183301)) (node (lf 163830185680930) (lf 963869282075623476) (lf 163830185680930) (lf 163830185680930)) (node (lf 6107603027) (lf 9372063002007264231514) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 8560199058696801173524) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 1117018060974129252) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 8043645207327418089526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 7010393326728413020168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293443) (lf 909828290939273254) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 954848888547246108) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833775) (lf 1144030862041055290) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892579) (lf 7305658325498614562824) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 8560289158177139441734) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 1008900880973905964) (lf 1351717) (lf 1351717)) (node (lf 1468229559387742274) (lf 1008923970718318664) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15973761194) (lf 7453205258689818394636) (lf 15973761194) (lf 15973761194)) (lf 3416479))) (node (node (node (lf 3020136461) (lf 963875882702389312) (lf 3020136461) (lf 3020136461)) (node (lf 3020201997) (lf 954862082686779444) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 1103478674856214536) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7231844337501482516506) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 8043555121041219354652) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 7453151213295266594824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 8191210146121038413866) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 8265105201110486532124) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 1117018059967332410) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474179749) (lf 855785093397463048) (lf 128108474179749) (lf 128108474179749)) (lf 3473749)) (node (node (lf 11611185285) (lf 981879282807144492) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 1144039658134208584) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 936849886958714892) (lf 17114718415) (lf 17114718415)) (lf 954848892238331932))) (node (node (node (lf 106505) (lf 136348502523976) (lf 106505) (lf 106505)) (node (lf 12819243183) (lf 8412679166894570913844) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 134702523744288) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 7305703374689027883040) (lf 2089087) (lf 2089087))) (node (node (lf 10134659209) (lf 9150395794262824747036) (lf 10134659209) (lf 10134659209)) (node (lf 1515701) (lf 8486511180285328752694) (lf 1515701) (lf 1515701)) (node (lf 140202699579599) (lf 5903651732698609958920) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227943) (lf 999906881764573252) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 9371972895929856196636) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 7453367386077380771848) (lf 128108608643271) (lf 128108608643271)) (lf 3408225)) (node (node (lf 15503515811) (lf 8486466138791496826924) (lf 15503515811) (lf 15503515811)) (node (lf 14027415749) (lf 8486511196778003169364) (lf 14027415749) (lf 14027415749)) (node (lf 140753462165680) (lf 7010483405318030360596) (lf 140753462165680) (lf 140753462165680)) (lf 954857688331354156))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1116987274648551468) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879637157) (lf 8486484153190006341676) (lf 11879637157) (lf 11879637157)) (node (lf 14832722061) (lf 9371972926716181774420) (lf 14832722061) (lf 14832722061)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931))) (node (node (lf 401417) (lf 981901276328181844) (lf 401417) (lf 401417)) (node (lf 12819226791) (lf 8412697181293080428596) (lf 12819226791) (lf 12819226791)) (node (lf 14967038103) (lf 1103509463061299236) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563509310) (lf 936849888300892192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1319063) (lf 7822239228152575868956) (lf 1319063) (lf 1319063)) (node (lf 16711688377) (lf 9371972910223507357750) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 7010456377123196321800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 999907981276201030) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 810742494819418156) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 8265105220901695832128) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7453376393276635529224) (lf 131407143297191) (lf 131407143297191)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 864791193073483830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 7822239241346715402292) (lf 15637881009) (lf 15637881009)) (node (lf 16040714443) (lf 9371981935014948159574) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 909828289731313684) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7748434236364146507923) (lf 1117012563684425818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 954863182198292534) (lf 3557187603) (lf 3557187603)) (node (lf 136354475983060) (lf 1103496271203270726) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249067201) (lf 8560054952304818077732) (lf 17249067201) (lf 17249067201))) (node (node (lf 1270064574820999186) (lf 1116978477548388380) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1564735) (lf 123151745351738) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 6493992579054663139336) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 8781541996272953114686) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 8043600165833586163756) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 9150620994035402981440) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 5903633720499123699724) (lf 16712016103) (lf 16712016103)) (lf 3539315))) (node (node (node (lf 1237127) (lf 116557561364538) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 1116991671687921716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 9371981940512506298464) (lf 14430150867) (lf 14430150867)) (node (lf 17114800375) (lf 828750302432985110) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136283283) (lf 1144040758250029158) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 9371810780636921724982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810651) (lf 8190984947447971807240) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 7231979452087373643814) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1035913683047874588) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 1117010363385823290) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (lf 3424585)) (node (node (lf 55528894275589) (lf 864785691287486508) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575395639430) (lf 1008926169741606984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 774704907278172292) (lf 1116998270033264704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460059277) (lf 1035926877187407924) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916741) (lf 1103509461182251016) (lf 14295916741) (lf 14295916741)) (node (lf 16712130793) (lf 828755800259641370) (lf 16712130793) (lf 16712130793))) (node (node (lf 1252047979033059346) (lf 9371720694350722990108) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 5903633718300100444168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 8265123215508996046876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197630113) (lf 954868679756546112) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 999900281473581064) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 99517413499013) (lf 1144008871808401452) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077006856) (lf 8265105231896812109908) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718383) (lf 8560145011103226118156) (lf 17114718383) (lf 17114718383)) (lf 1026906486007955484)))) (node (node (node (node (lf 1335429) (lf 98965375107124) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 8486511174787770613804) (lf 12416589991) (lf 12416589991)) (node (lf 14832672909) (lf 8265123247394833252438) (lf 14832672909) (lf 14832672909)) (node (lf 679987) (lf 6494001592850987663380) (lf 679987) (lf 679987))) (node (node (lf 663601) (lf 1117009265149542484) (lf 663601) (lf 663601)) (node (lf 4362477613) (lf 8412724202890844700724) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631495) (lf 1103512761730449446) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310388959) (lf 7305766425083811184672) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416458901) (lf 8412535038512355262492) (lf 12416458901) (lf 12416458901)) (node (lf 32439015923739) (lf 105557948629050) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 6051252706886319079432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 999913478834339920) (lf 3375413) (lf 3375413))) (node (node (lf 123705863954589) (lf 7896017206044386557996) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 9371909865326282195008) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 8781541966586139164680) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424615))) (node (node (node (lf 4630683653) (lf 963870384875814966) (lf 4630683653) (lf 4630683653)) (node (lf 1044936280432230564) (lf 8412535051706494795828) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 8191210134026410508308) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465157) (lf 1026943869671735392) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 1026920777309962294) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 5460866824533992112136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2105537) (lf 936849888569327652) (lf 2105537) (lf 2105537))) (node (node (lf 120407194837147) (lf 7896071240443822080028) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 139646433034298) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806339) (lf 7453223270889304653832) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 8781650082664010203198) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 981901273039798344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 7305604284502109274124) (lf 1908965) (lf 1908965)) (lf 3424633))) (node (node (node (lf 145140366778372) (lf 126452897726522) (lf 145140366778372) (lf 145140366778372)) (node (lf 3288703019) (lf 7896071253637961613364) (lf 3288703019) (lf 3288703019)) (node (lf 14698602707) (lf 9372063007504822370404) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 936849887629803542) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925125) (lf 6641602571436743295004) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 1008906378532159542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 5682263782215928414216) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 8560289140584953397286) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305586188) (lf 8043735265026314502172) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 1117012562409111610) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047258181) (lf 828759097586614280) (lf 7047258181) (lf 7047258181)) (lf 3244363)) (node (node (lf 11611185315) (lf 8265006130714777223212) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1144034160575987784) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 828759097855049740) (lf 1958119) (lf 1958119)) (lf 819740903416971292))) (node (node (node (lf 1302663) (lf 117656804573256) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 8043735278220454035508) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1761367) (lf 1103490769752735756) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 999900282681540634) (lf 2105589) (lf 2105589))) (node (node (lf 12282224791) (lf 810733699665920028) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 9371909859828724056118) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 7010438362724686807048) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 882809992917844030) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 9371927859933582409756) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 1026926274868215872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 65427989127239) (lf 7305766411889671651336) (lf 65427989127239) (lf 65427989127239)) (lf 3440987)) (node (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 9371909876321398472788) (lf 14698537163) (lf 14698537163)) (node (lf 17248936145) (lf 8559964871516177481748) (lf 17248936145) (lf 17248936145)) (lf 1116978478823964700)))) (node (node (node (node (lf 1335431) (lf 981883683873701940) (lf 1335431) (lf 1335431)) (node (lf 15637733513) (lf 9150611975841031946284) (lf 15637733513) (lf 15637733513)) (node (lf 120959836651660) (lf 9371927891819419615318) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007251) (lf 828759098391920660) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 1008923973604081750) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 8486529193584326639668) (lf 12953460909) (lf 12953460909)) (node (lf 1761493) (lf 134703463465030) (lf 1761493) (lf 1761493)) (node (lf 1153061708850118878) (lf 8560172043696106668064) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1319049) (lf 864776894657544220) (lf 1319049) (lf 1319049)) (node (lf 1414162721943142426) (lf 1008911876090232890) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 7010483398720960593928) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 1071984267011932264) (lf 3506485) (lf 3506485))) (node (node (lf 12953329821) (lf 8486313016404165951532) (lf 12953329821) (lf 12953329821)) (node (lf 46734143692867) (lf 9371927879724791709760) (lf 46734143692867) (lf 46734143692867)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 1035927978913873974) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432214152) (lf 864790088797077556) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1843409) (lf 9371972930014716657754) (lf 1843409) (lf 1843409)) (node (lf 8121147479) (lf 7674737328758622568468) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 1144037459983581280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 864791188845625398) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 855785095410728998) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 8486367050803601473564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 1026937269984591930) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876195) (lf 6494001586253917896712) (lf 1876195) (lf 1876195)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 954857684640153644) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1117009263874179144) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878251) (lf 7010483400919983849484) (lf 16040878251) (lf 16040878251)) (lf 3539321))) (node (node (node (lf 1400971) (lf 105562176553024) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8486367063997741006900) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1103469878763061256) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8560289131788860375062) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 774704902646890524) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578646) (lf 1144014369366540342) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 891813892698193962) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 9150539909450900865052) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 1117015860944044090) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134550210374361710628) (lf 7453277314084833198088) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375445)) (node (node (lf 125905692565667) (lf 9371810775139363586092) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 1144037459110920264) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 855785093665898508) (lf 17114718439) (lf 17114718439)) (lf 85770967253020))) (node (node (node (lf 1695903) (lf 125353654517832) (lf 1695903) (lf 1695903)) (node (lf 846773498580074636) (lf 9371900851529957670964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 1103489670777962516) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 828755800662294560) (lf 2007229) (lf 2007229))) (node (node (lf 118209782210711) (lf 8264952078723155656732) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099679) (lf 7674521149379438624776) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227941) (lf 1044939579503476798) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 9371954881531346681884) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 7896161332227578953792) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 8560145008904202862600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 161635054829607) (lf 8043744281021662281772) (lf 161635054829607) (lf 161635054829607)) (node (lf 1794251) (lf 9150566961834990714964) (lf 1794251) (lf 1794251)) (node (lf 15638077617) (lf 7305604288900155785236) (lf 15638077617) (lf 15638077617)) (lf 864785695783780396)))) (node (node (node (node (lf 1597579) (lf 1116991672695062580) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 9372062976718496792620) (lf 12416491657) (lf 12416491657)) (node (lf 14966989007) (lf 8486529212276024311894) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 8781442893991406600212) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1144031962425442390) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9371981916323250487348) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 134706147819630) (lf 16711950549) (lf 16711950549)) (node (lf 1148553160883421374) (lf 8560226086891635212320) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269787) (lf 981870486714007580) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1144019866924613690) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 7674566185375712411656) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 8560172060188781084734) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079196) (lf 7084369473998944649260) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953940559313576148996) (lf 9371954901322555981888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 828743704692031500) (lf 66527500738633) (lf 66527500738633)) (lf 3391859))) (node (node (node (lf 13221666949) (lf 1144014370239397942) (lf 13221666949) (lf 13221666949)) (node (lf 163831125205026) (lf 981883680853540916) (lf 163831125205026) (lf 163831125205026)) (node (lf 6107619411) (lf 8486529217773582450784) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 8191291198819703324692) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925139) (lf 1117018061242564708) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 8265006136212335362102) (lf 169328347742228) (lf 169328347742228)) (node (lf 990912328639266970) (lf 7231754255613330292744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 963856087936204828) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 981902372551442490) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 7674593206973476683784) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8560289163674697580624) (lf 3211591) (lf 3211591))) (node (node (lf 29140078338083) (lf 1026915279751823404) (lf 29140078338083) (lf 29140078338083)) (node (lf 118211393151171) (lf 1026938369496236104) (lf 118211393151171) (lf 118211393151171)) (node (lf 15973564586) (lf 8560009903114404757516) (lf 15973564586) (lf 15973564586)) (lf 3359103))) (node (node (node (lf 95118293049477) (lf 981890281211904064) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 963869282075738164) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681647172) (lf 134702523547656) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 7305631313796454940698) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 152835740327954) (lf 8264916049926136627228) (lf 152835740327954) (lf 152835740327954)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 7674512142180183867400) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 8560289142783976652842) (lf 3293463) (lf 3293463))) (node (node (lf 6936696433977169445004) (lf 8412679153700431380508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744817) (lf 1144039658134208570) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867797004484) (lf 882806691161735176) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490133)) (node (node (lf 15369347237) (lf 1008900880974020652) (lf 15369347237) (lf 15369347237)) (node (lf 12101532530700077023300) (lf 1117019159478976584) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718383) (lf 999900281742016524) (lf 17114718383) (lf 17114718383)) (lf 963856091224653852))) (node (node (node (lf 270349) (lf 136348770959432) (lf 270349) (lf 270349)) (node (lf 16040468655) (lf 8486466143189543338036) (lf 16040468655) (lf 16040468655)) (node (lf 14430134471) (lf 1103489671583268896) (lf 14430134471) (lf 14430134471)) (node (lf 69826975227999) (lf 7674638256163890004000) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416376981) (lf 9371756723147742019612) (lf 12416376981) (lf 12416376981)) (node (lf 16711622837) (lf 9150593966940080570422) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 6125012661583527231496) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260711) (lf 1044942878038360132) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 8486457142587358347328) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 7674728314962298044424) (lf 131407277777095) (lf 131407277777095)) (lf 3440993)) (node (node (lf 12282355879) (lf 9150548925446248644652) (lf 12282355879) (lf 12282355879)) (node (lf 14832771275) (lf 9150593983432754987092) (lf 14832771275) (lf 14832771275)) (node (lf 130857454665904) (lf 7231844334202947633172) (lf 130857454665904) (lf 130857454665904)) (lf 963864887586111532))))) (node (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 9150566939844758159404) (lf 12416508069) (lf 12416508069)) (node (lf 14832771269) (lf 9150621005030519259220) (lf 14832771269) (lf 14832771269)) (node (lf 974899) (lf 6272631656766815633428) (lf 974899) (lf 974899))) (node (node (lf 663561) (lf 1008922873824018516) (lf 663561) (lf 663561)) (node (lf 16040452263) (lf 8486484157588052852788) (lf 16040452263) (lf 16040452263)) (node (lf 16577650887) (lf 134702523793446) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884026638398) (lf 999900283084193824) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1237129) (lf 7896026204447548293148) (lf 1237129) (lf 1237129)) (node (lf 2039993) (lf 9150620988537844842550) (lf 2039993) (lf 2039993)) (node (lf 9371954918370892693662) (lf 7453178234893030866952) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3260715) (lf 1044943977549987910) (lf 3260715) (lf 3260715))) (node (node (lf 6510092321) (lf 7084360466799689891884) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 8412679173491640680512) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7674737322161552801800) (lf 135805189808295) (lf 135805189808295)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 864791193341919286) (lf 1409359877) (lf 1409359877)) (node (lf 15637815433) (lf 7896026217641687826484) (lf 15637815433) (lf 15637815433)) (node (lf 14966972615) (lf 9372062999808240975958) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 936849887495585812) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 963870381587251254) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1103509465343000646) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 828759099465662500) (lf 2105593) (lf 2105593))) (node (node (lf 1270064576834273307) (lf 1144000075715264540) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 35738356244535) (lf 125351037042746) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005126304) (lf 828752500516749320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 8191291221909447508030) (lf 3506491) (lf 3506491))) (node (node (lf 3422871587) (lf 8264961094718503436332) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 9371981922920320254016) (lf 14295801989) (lf 14295801989)) (node (lf 1908967) (lf 828747003226963980) (lf 1908967) (lf 1908967)) (lf 3252619))) (node (node (node (lf 1368199) (lf 119856096297018) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1144013269854797876) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 9372063005305799114848) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 7674566193072293806102) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 1144040758518464614) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 954863182198407222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853149) (lf 8559919828922833928200) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 7305766428382346068006) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305635348) (lf 1116978477548503068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371810785588483047582) (lf 1144031961552699450) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258211) (lf 7453250292487068925960) (lf 7047258211) (lf 7047258211)) (lf 3457353)) (node (node (lf 10773132750418740527108) (lf 7822284272944942678060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575865442438) (lf 1026940568519524424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 24562753638) (lf 828755799320117260) (lf 24562753638) (lf 24562753638)) (lf 3539327))) (node (node (node (lf 1302667) (lf 1144019867529101376) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1116991671688036404) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804037) (lf 1103512759717183496) (lf 14832804037) (lf 14832804037)) (node (lf 16712130745) (lf 855785094605422618) (lf 16712130745) (lf 16712130745))) (node (node (lf 10671546515) (lf 6715425576528734748700) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719541) (lf 8412679167994082541622) (lf 106115288719541) (lf 106115288719541)) (node (lf 140202833862875) (lf 6272568599774962565128) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375389) (lf 1044936280431722544) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615890572) (lf 8412697168098940895260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7121298999747529801888) (lf 963875879145504832) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273482311) (lf 1044936277747367944) (lf 57731273482311) (lf 57731273482311)) (lf 3490135)) (node (node (lf 125905692565637) (lf 7896161321232462676012) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 8412679184486756958292) (lf 1663051) (lf 1663051)) (node (lf 17248936169) (lf 8560172032700990390284) (lf 17248936169) (lf 17248936169)) (lf 1026906486276390940)))) (node (node (node (node (lf 1597573) (lf 864790093830291508) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 9150593961442522431532) (lf 11879637129) (lf 11879637129)) (node (lf 120960239354052) (lf 8412697199984778100822) (lf 120960239354052) (lf 120960239354052)) (node (lf 1666396739890462770) (lf 828753600833699860) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 981902375571374166) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 8486511179185817124916) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 134702523875376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388927) (lf 8191210140623480274976) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319061) (lf 8486322014807327686684) (lf 1319061) (lf 1319061)) (node (lf 1414164371814629418) (lf 954868679756480570) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818512) (lf 6125039683181291503624) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391797) (lf 1044949475108126800) (lf 3391797) (lf 3391797))) (node (node (lf 12953329823) (lf 8043591158634331406380) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 7674755336560062316552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881714614408) (lf 8486322028001467220020) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6510223433) (lf 9371954915616207143002) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 1035951068658057312) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 5534653800828964536328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17248821441) (lf 999900283352629284) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 8043645193033766928412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432213954964701238) (lf 963886874261880890) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6913024067) (lf 7674584199774221926408) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 8781695118660283990078) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 9371765739143089799212) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1008922871206674504) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8559982881516640485388) (lf 16712016101) (lf 16712016101)) (lf 3449251))) (node (node (node (lf 1122437) (lf 126453166161978) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 8043645206227906461748) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 9372063008604333998182) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 999900282413105174) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295408773) (lf 6715389547731715719196) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1026920777310076982) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 5903624711100845686792) (lf 1810645) (lf 1810645)) (node (lf 3260681) (lf 828759099868315690) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 8265096193911231774748) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 1144034160575987770) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 7010555456314998652936) (lf 7047258149) (lf 7047258149)) (lf 3260747)) (node (node (lf 12148056227) (lf 8412580083304722071596) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 1026943867054456904) (lf 57729796874311) (lf 57729796874311)) (node (lf 2089199) (lf 7010555458514021908492) (lf 2089199) (lf 2089199)) (lf 85770967138332))) (node (node (node (lf 1433735) (lf 119855827861576) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8265096207105371308084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 1103496267310956556) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105565) (lf 8560289133987883630618) (lf 2105565) (lf 2105565))) (node (node (lf 14429708439) (lf 7822230220953321111580) (lf 14429708439) (lf 14429708439)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862815) (lf 7231799291609604079624) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 891817192172601406) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 1035933474257174592) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273252903) (lf 7453340364479616499720) (lf 57731273252903) (lf 57731273252903)) (lf 3490139)) (node (node (lf 161631833481250) (lf 8486457131592242069548) (lf 161631833481250) (lf 161631833481250)) (node (lf 1695947) (lf 8265123246295321624660) (lf 1695947) (lf 1695947)) (node (lf 16040730801) (lf 828747003763834900) (lf 16040730801) (lf 16040730801)) (lf 1144000076588236828)))) (node (node (node (node (lf 1597575) (lf 981883684142137396) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 9371972904725949218860) (lf 12416589989) (lf 12416589989)) (node (lf 120960239304844) (lf 8412724221582542372950) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007219) (lf 7231916391796985692180) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1026938372113596502) (lf 1812127763) (lf 1812127763)) (node (lf 1450157) (lf 9150611980239078457396) (lf 1450157) (lf 1450157)) (node (lf 16711950551) (lf 134703731900490) (lf 16711950551) (lf 16711950551)) (node (lf 1153061708850118846) (lf 7674737335355692335136) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1515681) (lf 85766739279900) (lf 1515681) (lf 1515681)) (node (lf 12953559221) (lf 1026926274868150330) (lf 12953559221) (lf 12953559221)) (node (lf 193520556703776) (lf 7231844327605877866504) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522869) (lf 7305793463174249873470) (lf 3522869) (lf 3522869))) (node (node (lf 15100813469) (lf 9150395803058917769260) (lf 15100813469) (lf 15100813469)) (node (lf 55530236715075) (lf 8412724209487914467392) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500755045) (lf 8560289124092278980616) (lf 66527500755045) (lf 66527500755045)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 1035927979182309430) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 98960878813236) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8191246162823429537812) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 1035953267681312868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856932) (lf 7822284278442500816950) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253867210) (lf 6493884492663606050824) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 981871590655615114) (lf 9150449837458353291292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117039) (lf 1035944469373550650) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 8191291226307494019142) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 963864884029112364) (lf 15235113123) (lf 15235113123)) (node (lf 1468220762355195970) (lf 1144030862041055304) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16040681643) (lf 7231844329804901122060) (lf 16040681643) (lf 16040681643)) (lf 3187075))) (node (node (node (lf 1663115) (lf 954868683179196480) (lf 1663115) (lf 1663115)) (node (lf 3288703013) (lf 9150449850652492824628) (lf 3288703013) (lf 3288703013)) (node (lf 8043744303020015894674) (lf 1103472077786349576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 828750302701420570) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 7822194192156302082076) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 7896161326730020814902) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 7231790284410349322248) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 999900283755282474) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 9371900838335818137628) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 1144037459110920250) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425509) (lf 7674638242969750470664) (lf 128108474425509) (lf 128108474425509)) (lf 3391829)) (node (node (lf 125906229436579) (lf 954857684640268332) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 1035953265466703944) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 882806691430170636) (lf 16040911055) (lf 16040911055)) (lf 85771235688476))) (node (node (node (lf 1695919) (lf 126452897726536) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8043744285419708792884) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 134702523662358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1810621) (lf 828759099197227040) (lf 1810621) (lf 1810621))) (node (node (lf 7896026205551422750854) (lf 8412526031313100505116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 9371927874227233570870) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612367) (lf 8191029983444245594120) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 891820490707484740) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8043735284817523802176) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 8781505937789120135176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342687)) (node (node (lf 11745419427) (lf 8265105209906579554348) (lf 11745419427) (lf 11745419427)) (node (lf 14698537163) (lf 9371927890719907987540) (lf 14698537163) (lf 14698537163)) (node (lf 17248690353) (lf 8559982885914686996500) (lf 17248690353) (lf 17248690353)) (lf 94567060275244)))) (node (node (node (node (lf 1335443) (lf 1116991672963498036) (lf 1335443) (lf 1335443)) (node (lf 15637880997) (lf 819754092120686644) (lf 15637880997) (lf 15637880997)) (node (lf 16040730831) (lf 9150611998930776129622) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 855785094202769428) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1008926172358901850) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 9372062981116543303732) (lf 3691421747) (lf 3691421747)) (node (lf 1843413) (lf 1103490773510832196) (lf 1843413) (lf 1843413)) (node (lf 17249067257) (lf 8560289137286418513952) (lf 17249067257) (lf 17249067257))) (node (node (lf 32437539397651) (lf 1008892084880883740) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685058205) (lf 116553870278714) (lf 12685058205) (lf 12685058205)) (node (lf 123710025113761) (lf 8191075019440519381000) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 7674737351848366751806) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 819749695013699628) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 8486529200181396406336) (lf 14295802051) (lf 14295802051)) (node (lf 15638257893) (lf 7010429357724455305228) (lf 15638257893) (lf 15638257893)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 105562444922938) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 1008905279020417076) (lf 11745468587) (lf 11745468587)) (node (lf 5839151171) (lf 9150612004428334268512) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 8560226080294565445652) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 1144039659006836836) (lf 14295408787) (lf 14295408787)) (node (lf 103915996995749) (lf 8412580088802280210486) (lf 103915996995749) (lf 103915996995749)) (node (lf 999919527894007962) (lf 7305541231908302716936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326211) (lf 999900283486847014) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 981870486714122268) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1008923970718318650) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 8560036922513145774088) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 55528894275619) (lf 1035922479140782124) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 1035945568885194824) (lf 127008023044291) (lf 127008023044291)) (node (lf 15168258218) (lf 828752500785184780) (lf 15168258218) (lf 15168258218)) (lf 3383707))) (node (node (node (lf 10537246853) (lf 1026926277485690944) (lf 10537246853) (lf 10537246853)) (node (lf 103915728511147) (lf 981883680853655604) (lf 103915728511147) (lf 103915728511147)) (node (lf 186922681647124) (lf 1103489669972656136) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 8560009910810986151962) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 152837887811602) (lf 8412490002516081475612) (lf 152837887811602) (lf 152837887811602)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576312652513886294) (lf 8191020976244990836744) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326231) (lf 882806693846089776) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 8486466129995403804700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 1117019159478976570) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004452) (lf 891813890416492552) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539285)) (node (node (lf 12148056197) (lf 1026915279751938092) (lf 12148056197) (lf 12148056197)) (node (lf 12101424440460528091144) (lf 1144040757645852744) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17114718439) (lf 1044936278015803404) (lf 17114718439) (lf 17114718439)) (lf 963856091493089308))) (node (node (node (lf 401421) (lf 139647037456456) (lf 401421) (lf 401421)) (node (lf 11745452199) (lf 9150548929844295155764) (lf 11745452199) (lf 11745452199)) (node (lf 14430134423) (lf 1103509462792863776) (lf 14430134423) (lf 14430134423)) (node (lf 69826438225983) (lf 855785095008075808) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237141) (lf 819740897981153308) (lf 1237141) (lf 1237141)) (node (lf 16711622837) (lf 9371954895824997842998) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 6272586614173472079880) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309863) (lf 1071964475802632260) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9371981903129110954012) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 8191237149027105013768) (lf 135805324288199) (lf 135805324288199)) (lf 3473761)) (node (node (lf 15503646887) (lf 9371909854331165917228) (lf 15503646887) (lf 15503646887)) (node (lf 14027415693) (lf 9371954912317672259668) (lf 14027415693) (lf 14027415693)) (node (lf 140753461969072) (lf 7305631310497920057364) (lf 140753461969072) (lf 140753461969072)) (lf 981879286095626284))))) (node (node (node (node (node (lf 1138821) (lf 1144008872681259052) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 9371927868729675431980) (lf 11208532105) (lf 11208532105)) (node (lf 14027366541) (lf 9371981933915436531796) (lf 14027366541) (lf 14027366541)) (node (lf 811091) (lf 6493992585651732906004) (lf 811091) (lf 811091))) (node (node (lf 401441) (lf 1008922874092453972) (lf 401441) (lf 401441)) (node (lf 16040583343) (lf 9150566944242804670516) (lf 16040583343) (lf 16040583343)) (node (lf 14430036119) (lf 1103489671985922086) (lf 14430036119) (lf 14430036119)) (node (lf 14093884494345342271550) (lf 1044936279357980704) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1515671) (lf 8043600157037493141532) (lf 1515671) (lf 1515671)) (node (lf 34638576115739) (lf 9371981917422762115126) (lf 34638576115739) (lf 34638576115739)) (node (lf 9371950412022486253726) (lf 7674539163777948139528) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309867) (lf 1071965575314260038) (lf 3309867) (lf 3309867))) (node (node (lf 10805829789) (lf 810742495758942252) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 8486466149786613104704) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 8191246156226359771144) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 100064618414134) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 8043600170231632674868) (lf 15637880969) (lf 15637880969)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1044936278552674324) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465171) (lf 1144034161448697946) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 981884780365168694) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1103512763877933126) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 7010555471708161441828) (lf 17249018049) (lf 17249018049))) (node (node (lf 1270064576834265106) (lf 864776895194464284) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 69823350956091) (lf 126450682888250) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 7010501413119470108680) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 8560226103384309628990) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 8412535047308448284716) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 9372062987713613070400) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 7010456379322219577356) (lf 16712016103) (lf 16712016103)) (lf 3375481))) (node (node (node (lf 1630343) (lf 123154631229498) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 864790089333997620) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 9150621013826612281444) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 828753600967917590) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 1144050653854679160) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 963870381587365942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 8781280757807751200776) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8191210143922015158310) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635340) (lf 1144000075715379228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019320927797406) (lf 1008926169741606970) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778806341) (lf 7674611221371986198536) (lf 6778806341) (lf 6778806341)) (lf 3162443)) (node (node (lf 10773348923200854310916) (lf 7896071249239915102252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 1035947767908483144) (lf 44535120453701) (lf 44535120453701)) (node (lf 24562876527) (lf 7010528436916257636364) (lf 24562876527) (lf 24562876527)) (lf 774704907143184412))) (node (node (node (lf 1433739) (lf 1144019867797536832) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 1144013269854912564) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295802005) (lf 134702523580428) (lf 14295802005) (lf 14295802005)) (node (lf 16712016057) (lf 891813891624452122) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159251) (lf 810733698726395932) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 8486466144289054965814) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195679) (lf 6493929528659879837704) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 7231979457584931782704) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 981890277923422272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 1071957875511640072) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)) (node (node (lf 125906229436549) (lf 8043735273822407524396) (lf 125906229436549) (lf 125906229436549)) (node (lf 22146539586) (lf 8486466160781729382484) (lf 22146539586) (lf 22146539586)) (node (lf 16040927441) (lf 8560289126291302236172) (lf 16040927441) (lf 16040927441)) (lf 1035913685262712860)))) (node (node (node (node (lf 1138823) (lf 98965106786356) (lf 1138823) (lf 1138823)) (node (lf 15637815463) (lf 9371954890327439704108) (lf 15637815463) (lf 15637815463)) (node (lf 114362766885004) (lf 8486484176279750525014) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023669) (lf 8560036929110215540756) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 981902375839809622) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 9150593965840568942644) (lf 1450159) (lf 1450159)) (node (lf 15101255893) (lf 134702926594110) (lf 15101255893) (lf 15101255893)) (node (lf 140204310257855) (lf 8560145022098342395936) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220745) (lf 9150404801462079504412) (lf 1220745) (lf 1220745)) (node (lf 1414164371814629402) (lf 963875879145439290) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818464) (lf 6493974564656153624584) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424565) (lf 1071971072872398928) (lf 3424565) (lf 3424565))) (node (node (lf 15100813471) (lf 8264952087519248678956) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266164902) (lf 8191264170624869285896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279761125512) (lf 9150404814656219037748) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1712335) (lf 8486529214475047567450) (lf 1712335) (lf 1712335)) (node (lf 8523817079) (lf 7674728321559367811092) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1116992771199549494) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 5682227753418909384712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 1044936279626416164) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 8265006121918684200988) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 981901273039798330) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913024035) (lf 8560027915313891016712) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 7674737355146901635140) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 864785690750566444) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 1026937269984591944) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040041) (lf 6493974566855176880140) (lf 2040041) (lf 2040041)) (lf 3473785))) (node (node (node (lf 1155211) (lf 136348770959418) (lf 1155211) (lf 1155211)) (node (lf 3020251173) (lf 8265006135112823734324) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 1103458883646619656) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 1044936278686892054) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295670933) (lf 774704901707366428) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 1035927976699035702) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 6124985639985762959368) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 7010555475006696325162) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638235) (lf 8412670146501176623132) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 1026943867054456890) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 7231916385199915925512) (lf 57731139018789) (lf 57731139018789)) (lf 3293515)) (node (node (lf 15369281699) (lf 8486367059599694495788) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 1035951066443415624) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958095) (lf 7231916387398939181068) (lf 1958095) (lf 1958095)) (lf 85771235573788))) (node (node (node (lf 1695879) (lf 123154362794056) (lf 1695879) (lf 1695879)) (node (lf 846773498580123788) (lf 8412670159695316156468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232641470487) (lf 1103509461450686476) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105533) (lf 828752502127362080) (lf 2105533) (lf 2105533))) (node (node (lf 14429905047) (lf 7896017197248293535772) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 8412697182392592056374) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245099727) (lf 7305586267904576503816) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178789) (lf 936853188446388286) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 1116998268757803072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 7674701293364533772296) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 161635054706722) (lf 9150539918246993887276) (lf 161635054706722) (lf 161635054706722)) (node (lf 14698504387) (lf 8412697198885266473044) (lf 14698504387) (lf 14698504387)) (node (lf 17248886993) (lf 7010456383720266088468) (lf 17248886993) (lf 17248886993)) (lf 819749699509993516)))) (node (node (node (node (lf 1204363) (lf 1008905281906409524) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 9150620983040286703660) (lf 11879620745) (lf 11879620745)) (node (lf 14027448523) (lf 8486511197877514797142) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7674638249566820237332) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 9371972909123995729972) (lf 12953460909) (lf 12953460909)) (node (lf 1843415) (lf 134704134553680) (lf 1843415) (lf 1843415)) (node (lf 1153061708849987774) (lf 8191246169420499304480) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1515657) (lf 954848888547131420) (lf 1515657) (lf 1515657)) (node (lf 12953559213) (lf 1035933474257109050) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 7305631303900850290696) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 7674728344649111994430) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454621) (lf 9371756731943835041836) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 8486511185782886891584) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 8781695088973470040072) (lf 57731273498697) (lf 57731273498697)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1116992772206690358) (lf 13221601413) (lf 13221601413)) (node (lf 1342104577746755618) (lf 954862082686664756) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5839167571) (lf 9371981937213971415130) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 8560181044298291658772) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 1035953267949748324) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 169328347856916) (lf 7896071254737473241142) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253867162) (lf 828739306377019400) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 891813892429758502) (lf 3260675) (lf 3260675))) (node (node (lf 981870491076804746) (lf 9371810766343270563868) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117023) (lf 1117009263874179130) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 7010510420318724866056) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 981879282807029804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229558448218178) (lf 981902372551442504) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15973761226) (lf 7305631306099873546252) (lf 15973761226) (lf 15973761226)) (lf 3219847))) (node (node (node (lf 1155085) (lf 954868683447631936) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 9371810779537410097204) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 1103473177297993736) (lf 1744981) (lf 1744981)) (node (lf 9372063017957162926262) (lf 7010483408616565243930) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7822230220957683957892) (lf 7895981168451274506268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 7305577260705321746440) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 1044936280029069354) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 8043744272225569259548) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 1035953265466703930) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 8560081958509419560968) (lf 125909316706469) (lf 125909316706469)) (lf 3424597)) (node (node (lf 12148121765) (lf 963864884029227052) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 1117018059967332424) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 891813890684928012) (lf 16040911023) (lf 16040911023)) (lf 954848891969896476))) (node (node (node (lf 927837191354269830) (lf 126453166161992) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11879702695) (lf 8265105214304626065460) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 1103478676466827296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753864720572) (lf 7231916398394055458848) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10805764245) (lf 8486313007608072929308) (lf 10805764245) (lf 10805764245)) (node (lf 12953526453) (lf 8412724203990356328502) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 8559964864919107715080) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 936856486981271620) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 6644342851) (lf 8265096213702441074752) (lf 6644342851) (lf 6644342851)) (node (lf 108203214782563297027211302) (lf 7305793433487435923464) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375457)) (node (node (lf 12282290339) (lf 8412679162496524402732) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 8412724220483030745172) (lf 14698504387) (lf 14698504387)) (node (lf 140753462165712) (lf 828750302298767380) (lf 140753462165712) (lf 140753462165712)) (lf 94567328710700)))) (node (node (node (node (lf 1597587) (lf 1144013270727770164) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 7084369478396991160372) (lf 15637717129) (lf 15637717129)) (node (lf 13893198023) (lf 9371972927815693402198) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 882806691967041556) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 864791188308705334) (lf 3959857203) (lf 3959857203)) (node (lf 2040021) (lf 1103496271069052996) (lf 2040021) (lf 2040021)) (node (lf 2105599) (lf 828755800930730020) (lf 2105599) (lf 2105599))) (node (node (lf 50031738724379) (lf 1026906483658801180) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 117653516124218) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 8560009900915381501960) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 8191246185913173721150) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 9150611986836148224064) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 7305577262904345001996) (lf 136904835916005) (lf 136904835916005)) (lf 3473779))) (node (node (node (lf 7231862348606289805445) (lf 9060286522) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 1026919677798334516) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 9371972933313251541088) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 8781695095570539806740) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 1117019160485757030) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996995733) (lf 8486367065097252634678) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101305051) (lf 7453115184498247565320) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 1008892084880998428) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656622) (lf 1026938369496236090) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1859779) (lf 828755799051681800) (lf 1859779) (lf 1859779)) (lf 3293511)) (node (node (lf 29140078338053) (lf 1116987273641410604) (lf 29140078338053) (lf 29140078338053)) (node (lf 963883583311200390) (lf 1117010363385823304) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130857051963562) (lf 7010501415318493364236) (lf 130857051963562) (lf 130857051963562)) (lf 3408255))) (node (node (node (lf 11610988677) (lf 1035933476472012864) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 1008905279020531764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1103490769484300296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 828752501724708890) (lf 25233924214) (lf 25233924214))) (node (node (lf 1252047979033059346) (lf 8486276978811053899804) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576329145188302934) (lf 8559955857719852957704) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 9150548916650155622428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 1144040757645852730) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099004218327990436) (lf 909828288926007304) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359063)) (node (node (lf 15369412773) (lf 1035922479140896812) (lf 15369412773) (lf 15369412773)) (node (lf 12101532526851584983048) (lf 1144050653250650184) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911055) (lf 7305766414088694906892) (lf 16040911055) (lf 16040911055)) (lf 981870490002604060))) (node (node (node (lf 663565) (lf 139647305891912) (lf 663565) (lf 663565)) (node (lf 12819226795) (lf 9371909858729212428340) (lf 12819226795) (lf 12819226795)) (node (lf 14967038151) (lf 134702523777060) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884563640414) (lf 882806692772347936) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805764233) (lf 7084369465202851627036) (lf 10805764233) (lf 10805764233)) (node (lf 1581241) (lf 8486529194683838267446) (lf 1581241) (lf 1581241)) (node (lf 8265145767599913156766) (lf 6493947543058389352456) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162411) (lf 909835988728627270) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 9372062967922403770396) (lf 4362346525) (lf 4362346525)) (node (lf 13624713411) (lf 9371900858127027437632) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 8560172030501967134728) (lf 127008828350631) (lf 127008828350631)) (lf 3490145)) (node (node (lf 127005875298467) (lf 8265123224305089069100) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832722117) (lf 8486529211176512684116) (lf 14832722117) (lf 14832722117)) (node (lf 140753059315888) (lf 7674566191972782178324) (lf 140753059315888) (lf 140753059315888)) (lf 1008900883859898412))))))
set_option maxRecDepth 524288 in
private def p36989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43c547478f5a1d8a3a1c7ad0e851c6e3d6871a8dcf1ee437346b38f4a1aca379c7a50de51b4e3d286d28d5f1ed435747378f6a1d1a39ac7370e691c9e39b87268e2b1cdc38a46ed8e6e1bb23bfc7810efd1db63c0876c8ecb1e043b2475b8f021d6a375c7810dd51e363cb878c8e8b1e5c3a246bd8f7a1af23c3c7bd0f0d1cae39587948eeb1cac3ba47738ee61e4a37ac7730de91dc63c887708d631edc35847398f6e1ce2378c7b70de118363d1860c8f3f1e8430647998f3e183235ec7990c19000e35e80028d731ae400146b78d6e000a359c6b300051ac635880028d5f1abc0014f8b80a63e2a7c1c6251f053dfe0298f7e83cf011c0f3455d8c4e1572163c62b058d0b2631582c884030114100424380a6090a0d8c05303610f0602383c081eb010c07a4063809e018a2b0c6270ac1157e313855e88d318a423442c58c560b12165c62b05950b0e31582c28cd31894334413380a204ca098c051026104de02881368787011c1e143c5808e0f121dfc047077d3dce1c28f729e8301147a05091850e40ba0aec53f0045056e0ae867502b53da618d826a84770b3c11d46f98a3a3da211dc309034608ec38187a50df24002847c5030a0a423622584baa1171734382c69f0d311b8e38286e286db19b433a836686cb0db43378364a11313644f947518e561d4282ec1ed0dfb000c82e86fca10f023c06d508580a205cc83e508382d201da840c0e7014541fe20d85fca0fb106c03b507b91fa0ca44895079833a07b283bc28f00ed41d636f873aa0e70de41f447498f6e1d22196c67d06591e6e3dc879b0c1941c636b86e08e0f1dcc38347418e561d02837c27b0bed41b682f8350a0d70c2411b506988761354256506789aa30fa832c17104f20d0a831c327069941863df87218f721c82382c7910e09407602782652039417e3d58730a0bb1dcc35c505b82061232360c6c10eb541667c2850ea0af18bc32e50558f7e1da63dc87689f6b1b5c381471f9f6a1c7a3d5c7ad0f55414e3b287810f851d563dc8754a0a30a7c15b501b8346406c800504f85e20b6a826c34d1f8b3f1438f504b84060b6a824cfe30569411e21985fca08b18e426c8682a0870a7c15a504182e20d1a81fc7150e6e40f63d98f46a0770a641b35039856a40de38a87370f66197a81ac2a506560c3a3ddc7bd0f763f9a819c29f061e40c638f87bd0f4e1972817c41d00ed40b62148502a0530a7c81446ff8f6a1bfa815c17900ed1b2e3d286caa0530ad47d4830e8f1f1ef438f46b58df21ad43c785c4a04f01cc1a35025856a408e7f1865ca0430a7c7f2cfe50cb9407e2d785f8a03b00d4031501b84721bdc380c7b70e0140660cb836e805b013c0168062a02f237c47b81c112e91cfe37e87730e7d40562108506a027068c0f7501186f211cc1dc500f80aa403620b80768daf1e9436b500b841217e2804c7910dc5401e14182de8dbf1edc36f500586b20d0a37dc6e30f221d3209ac05102691b6636c87910df51b463db86d0a0070a641b746bb8d761bf2800c1a303d93ffe26985249ffb3d3432d4ffb885610327a8c1df1ef904e60288138868318bc7a8433f868201c419f471d8d3e174c34a46c38d861c727fcc2b71f533ea438f4ff788ba3fd63ad865f0d831b043d84ff39f663eda7efc62f1fce3ece7ef87ba8ecf0a6435585fe8d8b3ecc362871f0ece3fc6187860b09593fbe07782de9fdb18c42cc865a9fd7047c0a24fe98eb60a7c3608713056d3f9e31786829f373e6c38f4fe5856e3f8e3d4870d8f721c327f0c7a90cbd3f563158fd48d7f1eac35f873106993f7e36287a70cbd3f76144834c9fb710dc22e4fd9863a19da7ebc63d076611d27eac2a705893f4e0bc834300ea14127e8c0a5056d3f3e31286a50b5e19a27e6c7bb0d8a1c2c15b4fcb8c160ada7e4c62f0cbd3f1e0c1850e9f8b1b143964fc38a1e10dc3bd8fc18eae11727dfc4d31f7b3ebc39986c10efe143a7ddc77f0d821ccc1a74fb9887212b27dbc63b0d053ed63628fb38e5a0d3a7d8c34f05a61cb438bc7bd0e2d3ebe0c1834e9f5b10ec256470f8e1e0d3c35f87309f571eec7d4c7bd0e153e9e14e82b69f4b130c33b479d8f3a18323abc7ad0ead3e8e3b387bd0dc93e863b687810e493e7e3a98f9d8f7a1d9a7cdc7bd0f4d3e6635f871b05a53e5e256860d0ed61eb43ce4f9588ea3e4e3a9875f8f7a1d7a7c8c6e91f1f1eb43874291852201da7abc6111ead3e3618c86769f1709fc1214f8989860fcc2064f878a1a3e163d587ad0ef5156e313855a9f071a743344f81886e116a7bfc1ab04c2090a7bec62b05ea0c541614f7b8d463de618b86769eef1cf47bac7910db115f6023841f0af30f042bc857d0c4506be034806f004506b60d681af0c453dce023841f077d3dc6321864709f93dbe2fb85ff04f63db621480769ed713242084f69883605b427f4f67899210527b2c06b03353d8e038819a9ec318ac0ef85609ebf1064280c04706fa0f0227ec50100e613f20f3c419077d07560f381d500453d762688f5b863e19da7acc6131eaf0c647aac4d10ced06c60d882428f0b1ee43c24f53899219da7a8c65d1e9f1a047a6c7a71e971ef43dd4f498c66197a7a3c6350cbd3d16223844900453d0e152832506193cae7958f1f0ade3b1a7a0c1b104fa080279fc4d5087612aa79ec3b307b5) (ReplayFast.packedGroup 6 0x11f406c86ab23ba479c3e58db306460cac34b87eca3cf11f407e81071f62040c8ef51dd85360a9414f913b10113ec600b806501ea122407e84831f6211f406c882d10861aac1528db306460cac34b88a69b6718d48ee485b9b3a37e40a08db2908711f427487df105a18d415280d900ce0194027833d10b60c9442182d31b3a0c3c3908718a3cb18d4152805500a61f643e88439064a0b4c38c8f998f36149c2de4e579f321f026d3cda71cad478e31a82a523b947868ed82d2a3bf047c02780511caa36940a18deca3bb0b4c32f91db8d861eca8ecc21706dd475e08f830f1f321c8a89fc62b227d37be02a80530b8237ba8e6c0f7002e019407d84e901ea20b43ef91cd10b543a626b84ac9f630154028908c9bdf427c418484583260da2421c635054a0c947d8447d88fa1f3c274c04f00a203f4081815a88fb208400b806501ea036402a80511bde13a424c884f0c6a1aac23e8483092603f408184bd1086211421c865f0f521e9c3aa871708ba475c05782d310160c8c87451d785360a7489d880aa3ab1e043e051d3862e45f28e7c67506dd38762e685fc9bdf0bfc70e4da79bde050c6d34d9d827a04fc6ce4e1d820e13a641e8821002e019407a8067067a473409d883d1042019400b80f500ce0cf4027805101ee066c27488510652374e7328dd3028238728e6c04f239a474419291cea3a3374c09f8e7ca39f4734027832910a213a442381831b62050407e8df6a39b014472a8e6503060c94194884709d2214212cc70d04b20aea0d9c1b3036a188a8e5c4d523931da43bc850ea38f146c28251c586f215bc1dc51c380fa021c65851c181960b2a8dfc6370d0146f60b58076a37705b403b51b9884e0f128dbc27504b646d60d58242a36705ac8d251b182d609e41ac833ca35f311c2e08a168f771eec3d351ada20e3d1a8d5d055095946a625383e8a34f1cac38445838b060802090c0950241469613c833ca347014c8d0c27f00ed467e397834ea33b00f40114237833e093411b519b8d421a4a0b7c53b0ca6188a04dc16f013603d28ccc47f232f10941e25167883e459a8cac2a7063a0b128c9c17104fe0cf28c8c50d0ef21dec3aa87ab08c211741e486030cb5463e7c787309fe70cac7f9518d89a201840b2518b9e9619fa8c0c4372301462626c9187a08a461628791838efe1f0a8c0d04508ba45fe3ab87c0a2fb0a4c1b7517b83ae0b0a8bcc0cf05ee0b128bbc6a70ced45d62638676a2e71a943345171889612da8b7c097026145b63738778a2d70e4422d516985023dfa8afc62522bd459e1c283c0a2cb018413951638b5a15728b0c1db22b9457e3528676a2bb16a4879515b8eba0a7438a82b4a2b3135c287515787e6433a8aac4370eaa116a8a9c44508d145462f385b6a29f0bdc165514d81de452e32a848ca293195416e51478d560a642fc514585320d928a1c4d90a1d450614e832905a544fe18a8676a27b0a9c163513b862a0b1289cc3a30abd44de3918f8f20a144d632a80ef05b944ce26984b6a2631aa433b512f8a6616da896c4c307e612d2895c75509b244a63bc850ca24f14dc01151258cde17da891c4d7095d448621c8fc19f821daa801c6ab2005447e13f8342a23b1aac33b511b8ef21dec3aa87ab08ba180c32f40d181a211a288cc5370a6a008a88bc6050cbd4456215850ca227117422d80a50722059420a817d08561452888c4450969443e3138676a21b0a3403b510b8b9a1a4a884c5db00ed441e82f834ea20b062c03b510381a60b22880c7ab1e8d43fe0578148a1fb0c8c1a750fb8b9a1a5287cc78f0dc943de3b684aea1eb09fc7bf50f38a661572878c29f062543be1498366a1db060c0a350eba0d243943b550e9862a0da2873c72321cb1eac32f50e3887212c2870c4d1063201dc0278160a1bf130c25d50dd86fa0efa3ccc78d0f3141f60b6907ca1b714e42db50d9899605926dcd0d91a3201e46dc50d9810201ec65f44ef89de112c25a50d782de026c09850d58bd208ba869c09f0261434616780daa19f112c25f84e10969433624180f4814304c409a80a10969432e0aa867682bb15040ae50c9899e19da863c64f0d250e261c483870c451bd618e82c28d77132420641c5838a1bd436d4363859e1aea1afc36306be19da862c4190781430e27586a12175430621c84aaa17f185c33450bd854e0b0a1aec35d0ced13a632686a109d21a5a85dc5e10d2542e6299855aa00317342dd46b58ade1ad480946bba10e1b6c35d9000a107010c84150b78bea19da85ac51d033542ce3518694a16305e419e50af899a19da856c31f04e142ae13c817920f93db60bc8f6c8de7067c11c86f3038d42a629c85bca14f0dcc1da50a58b9e01da851c17500864242850c79507553db61438f6ca13f14cc2de41f38db207ca84ec29f0619426e8218fa90619426615a870d0e5e0d3284bc0dd1eea1ada84ac5ef0ced424e33785fea0e3037483881228f6b1ed419e50338b7a14cc2a081e88f7b06b40f447b9884e14023dbc6bd0e151ed614386928f5b193434947a582aa018a3d1c691050e0d123d0c55907551e763b2879e8f2f0df41d5479587060e0431147938d42193427486928f231c5c38546f38de61c0a170c77f0a190b6616c861b05c11cfe39f83b68f1718d48194579808e15e22bec3850af91e063d6879c8ec7)) (q (ReplayFast.packedGroup 6 0x126424f9225246e48ec42588291065212e912923b246e01ac03784990a0a01b491e884b068a3bc442f923f0c7e0ecc44b523f90fa0ca4429485f90be0ca4461523b8c8a45ca425c06b244a01bc24c8505247a3ec4316864524763bc444b923f0766230c195884aa47f01ac912806f09321414778887d065620fa44bc06b00de141402288991122225c28687771e9619fc2b785671d9548ee191923f24820ecc44c923b11214906461923b115948fe43e923b10dd48f60238f02a47718b491cc68305c30b843e1523780da01ac022804305b219247d88342a46b0ca47db9233869a48c639a87c4a31b0c7c8c6522f8e1a0ada916c047008a174c2c75227863a3d52411c34b059e208a7c9c4c50ced11de23b8f9308b5489618292269053209c417882b244a20a2915c047008a48a6298858ca44f190c2d78f828f3b18f43ce8fd6a44b10dc7eb850d0ebe1dda911c04500860ccc16c52218c3a18840db521f833a07ba90ec1af0781486e21383c0a43314e42df50bb8d3e42ea90bc64f0d2948561f385c50ee61d3a093c4a7024d038e04a80e2871b0e34311521389860fac2775071812a04f48385211a20e1982907c15122dd436618f816121b2483604b8138a20b44148fe520b82360c3a7cbc2a5023e3e5a7d1c4ad1f46051a904c5d3240f192c34952058c62196a901c4430caa188a900c6ad1ef147fe077865523f513a6301860509d147f62658524a32b0ba48ca51fb889612d48b3848ca3f305ac8d151f786023ec28b4c533213e45a42db51f587e6104a8f9c66d07da10428f8c4d7095547be18f806104dd47ae194834ea153015402990a8a3d33bf46b383cb1e0d477626c8ef0a1c334d475a83cb1d6d433e3228fb18d4e19a2735c00f009e014c14981d704d937160eb82ca801f003c7d887f08fdf015402986170b79003e3e887ef001e224e449880491370c8c38ec64b0e39224e02a8053213e20b62e088ba8f8f094c6e2400f8d4e003c18c86251ea9003e416800f05fe1f1c07d849111361f723e3c8931b7e1f1a449c82d001e0bfc4498499113701a40328051111e13fc8f7489385fe1a9c24c91dc905b015402884d3105a130c25c482d85fe1a9c00791eb0c8e190c3f6c88f1126135c44d400f8fda01a40338065001e01440c990e08fdb11ac86782ff00d2019c032805123d213fc8f68643068e22cc7358ef1065620b408f87ec916722cc44f84d9114d22ce26a84db116547be08f8e6aa3db0bfc35391eb8b5e19a28f4c46b0d4e0bfc07d91dd897a19a42618055009e006c00385a923b912f6034806500aa014430c86430a0a12f23e8c4c90fa1479e0cc836ea3cb1e7c3ad845aa3c7170445551db8eb61e7a8e6c4cf0632476a6f7c4d1082136fe02a805323991fbe3f7805500a61fe46f786350cbe1e9c7a585c11ba616ec45e8dbf1f33170c34047fb8b9617e23fcc05500a6427a3f7c7ef0ff61fe415286351f3137b66fb8ded027e366a7ccc05500a6197c3d48f9900aa014421a843921be1ff23fdc7fb0fdd477e3d4870d20a11fee266804f00a21fec3e383190192058a3fdc0fb0ffa047c7a387a90ed2127424987ff20d21fea8eec3ab0825476e314911ca3a340dc15b503f83b609b27d8c05500a6170484f88489d4f40fc15b4e65a07e41426e6c32b068136fe418832b1179219e12682471b99210e3d4883b8e1a410a412cdbf04923a9a3e8c055009e10cc20847cb8872117207dc05500a2130407d47198e261d6c7ed44e988ba122615b847d8e2a1d72080c04f00a609ba07dc445097503de080806700ca11f42748719091203dc1a386a3002e03d4421864d09321fac41c88a3054a047c18787250eda03ec301863f095a230426985d30d2503ee23e848909d21c64032801701ea040424c87eb10720a9403380f7068e210c7d888a281ef005c03280f501f612643f5804f00a21f4473280f723a103ee18180fb0fd50406244871909d211f400b806501ea019c19e81010f9603ec18287ea8f9712643f582a500aa01443e58727061e047c451844b21bd1f2e02887c50f96228c08f8e648f970154028844b108612f446484d31f6d040600b806501ea126441c40fb820203ec6d344898e3211f400b806501ea122424c8839064a218a244c3230e3211f400b806501ea2094241849909121a5c3e548258d4e1a8c3e54809862e20223e5c8390656232238cc7cb0e320c8c41282990cea19b41b6810106d5209623e87191ba6219c41d83271049219e192832b10cd20b6453832b1059475e16991db0cb9473684f85c10fc9202602780531011433e6f787ee90870154028844b09e212f238cc7cb08fa1c6442180d923c5374e02a80532001210e33a804f00a637bc3f78809852609ba3e8c04f00a2374a38cc7cb08fa1c644128675009e014c6f787ef04de09c414481b9069a1cbc386904303ae202238cc7cb0cea13a423e80d9009e014c152863510861f4416987190e361c843988f43069a0a24125826f0f8d210e0328067067a13a423e801701ea015402791d71086433c0cd8da701f647440288e649b4f013c028885b90b6369a421d1cd1085475e31a82a51f6303648eb47cb9f62041c08180fd09d211f48ee91df0f95477623e8065002e03d48ee8fb1020e040c07e849309d203648ef91e4a3bb005c03280f50906041c24480fd09d2) (q (ReplayFast.packedGroup 6 0x34d403580110ada404439d874907d212942538d011cb604cc85b814d2386352a81bce1f080e0f4481b91df80f2377281bc015000a4934734ce1f0082011c2338cd31c420f4471385f30106384a70fc0411c3e38946b0810d24dd387e7348041079e334c0868e1e9cd3011c710810d0082011c9328d5c88cb120402384c9080a130c1ff92511cd211947108f011dfe399c253810d113a142c7404e698082130c92883ff080a13246b08cd31abe3404253810d113a142c6884465800a1194261925107fe134420286750902134c023804300220f3c1e88e251c963c247348f0d01ae11cc25387a10586223471dc6210c36123271bc305115d38d68ef8fec9c5308d47a147bb8f76415a6ffc00524d1221631a90231f4d125600a80050c52189c1d544818902125402088851bfe145c7144dff910a12540208dff1c5304446b14dff892a120444280410a3637fc0888e1f811234426ffc495110a010470f48858902125444285170a3602046ff4e15a06e41426ffc0470222222674183cf1d0122160408111021a3a12240c481109622bc4448dff115a0ecc2cc86311122196c3d487551c2a0f2c24988849c2b12046ff88ad109622bc2cc8495008238540888d649c2b12540888481109622bc6ff88ad0b3218c432d87a90eaa222424a8045008234d42b78d670bce35841e38d5b08ce221623088849bff125424088890b4a385442580411bfe044470bcd650792356a6ffc8af008204442338d651bfe128a70ac84b008e005400285a5022249d423384a324ba0eaa700c047008a14e42e985909bff16649364889892a011c0208111021a499c6ae458f8f521c347d34495892a011c0208cd70b1e0214719458f808e125471a8517090212542c78593085616ac2d288a9115a212c45786310cb61ebc3d387450ebe0f6c1c88397110a1334234843508863f5c448458f808e38d4037806b1c6e145c42588af0b32166c45688a9245a49742824495892a0f3c1e583d11c2a12541e584810b1e222402285e71b7238a4706856f0b4a22b2444c3cf1c2e38922c7c495079e163c28b851b1bfd163e71d85230102380224ac58f1112125442548898b1e01040228ccf0902125c457888919be15b4936c59b115a497445448898082334c4448cdb24d704540448ccc911301048c88888834f069c0d286bca457196c35e87a68b1f0104669858f11130454666458f808233742c78517111122e6360865a8b1f010466e806f00d6212c27f84a3088a1304234858f1113022466d458f80822222240c06f00d60104284842d0b1e212c45c8cdb19a6337408a8ccd0902128c27f84cd088a11a4444c40700f632aa240c041008a333c66e804719ae336c284884b002a001424984812322337c1e4856d19aa0eac9158888a32301042f9808719a1365e2b688b5117d22e6284858f008e010445c81111ab935ee1e48d7a9b03365c1e48d809173212c216858f008a01040888d611a6a46446b285e71172359a8c8c0410b1e10b40228d351096005400283c90ada356c23384a307564974444c8bf23222222913c5310ab922d62cc859b116938b60dc8045008208a2711c62b244d22e62b785a51171387e0888d609c370b8433f458f8b1e044470f48b9a4ee22fa2c7c42d1172163c1e583d11c2b38f4718840700f23682704c70d0575163e45c842d008e38cc71b83d71c5a101c03c8d9e8b17163c30b858a9173387c216884b1c2a38242c992770b5622e4286877b0e8615441ed4e09808e382270ace1f085a385270bc0830446385a70ac3cb1c1736e408a8dff810237fa6dcc5e71b7217cc0418e149b7317cc1fc84071c1604546dc4e0b808a020c7054db99b72020c70d4db9808249b46dc4e1f885a011c022926b1c4a388470683cb07a2387c71383f90bce388c714926d86f215bc90a526b821a49b493552779f0e1982935c84b0946119c9355275a4ea0f5c1e58f04a4eb3bd41e88efaa4d749ac02383cb24c949ce780927187963bda936c42d0926499c936926f81023a0a3d0c015000a1e82936c3cb008a010400a800524d60eac1fc85ab045e08c42ab85ed0b6d49ae0408e7ea4d305640315267808e49960408e80a41f425485b82309cb701ac9074e09843a38226d5cdab1cb605046db4dab828604f46d552638cc21b047c052618d3e19da92fc69f221d49762ce86512455496e317867ea4b30fcc2db4f8d8d563e3292bc061082948b6325922ca4ab41643305253864e3f9a928c06b002204e2927c0d7023149362d583aa9037088c2fe48039006206c0e088b8a4971c3415a5249a3be198291eccf9199a32ac09f8cca99f348f4658814119f148f60a1813d195d48ee91f8d5c909716bc4255237808e01046ae83cd1ac9462e7c19236a133011c0208d1f079a345a425c30510961a9484c484b909601bc036806b060a3e0c91b834510fa209c4298329093214147784f838c863e0a425c3010d4e20a42d786690c8a212c8c58875247a011491d8ebca48f10dc7eb524587663882921c4c3227d49060239241079e0f547165241808e010466b83c719a948fe1e783d51de948ee2b68f1085df19241778fb0a317011c0208d951e720f646c3509990520104334884b247a36561e783cd1b29225e1e78f0290bf0a7484c484b80de01ac32386430a0920a62d78305105120ce8c587769053) (ReplayFast.packedGroup 6 0x20c1118e768a37020401383570a360f4408a822300f236ea28dc08106ae045403c80831b5d12060138357079e04540418481079e0f4411180811d3512060408e7a86af053402087a506ae358491b808b1a96120402087a5029a010c674808f06ae358401383c71ab6146c239808b1a961a2436a86d110ca48dc0228d350b921e84692819d0d620de46af840100fe32da2e4c041008633a404780451a6a01ac22b80b5027612740cd835909260b646ac82cf1055146e43287a50082009c1ab8d61079a011469a80470086358c28d842d109622bc2e4882f05b20c8c3dd88b10d221a3c6b382df0ade187c2c888ac8b93212c45780411ac6010c67480451a6a011c16785c91ab11a2643287a50082009c1ab8d61079a05340218ce9011e011469a804721a2356435a8d630a3610b442588af0b931eec45886910d1e359c2b788ad0a721642240c029043234921abc04100861e940a680a509020d5c36d86dd0ee61d0408c80270082356c1b98e17008633a40228d3500de01ac02385e723d215bc2e483b90cf211ac23991c71ac50d5e013804109021e9470b8865008a34d40218ce9029a023c8688d5918b60d5c3448cb686af1024291909502aa0d5c7b24689804e01043d284811c2e17cc03e8d4a890301043d2802707f2357c1bc8ccf0daa1e94020814d008a34d40218ce918b6101c65b802707f201ec68888bf0856023c037806b21a203746ac846b08e6358c41486f9238e128c22290df0d1212047d248bf8a4621923d2c027008e0f3c1e880790f4a49d478684071bb91e960418079004e0f3c1e587a51dc23b742038dca8f4b17cc0408079004e0f3c023800524e6325c6ec8889081617c433b82670f492196020814d014a010c08c46b588e60372013c047004e1ad4432923f24ea3c042f988a981063b7a432c0470d6a009c43280851e012196023840700f2375a35ac1150d6920de41b83d507ae3cda41bcf2f07b23cc23d1c2150ab91b4e1eb8c9c8d6b009c02386b51d021e8c73c8837008e1b4c1118e98906f011c03c8db68f47020c01346d387b20f5c74a84071d211ad604080268a43130c20843e180da01ac19e425f89921482013c041008e010c677814d1aba0f8408a8d17011e037436a802701123612013c041008e345c35a825f004e00ac65e84071aed097e0208047008633bc04780451a7201ec65e84071aee0ff412f8d831a860dd4333425f800a018c023804104be021c6a846b58082011c0218cef1a2e023c0228d39014a01b4009918d00f632f420383fd1aee360c01583750cce090c6a1466783461ac22f7c6d30dc112060358011029e04c21f0c041008e35741f081150082011c2408d8487c310cc2358041008e357462f86b5085617bc2c9866707c2128c3a284cd0f5e425433082f1008a011c0208d39008633bc036806b106e0b3c6b58353067917be2f786b50082011c0a68d5d022a345c23580451a7202946c483050946133417882ff10ca1e8c6c58569117e22d41d1889d8ab6208e30e84688f4701040238d5d008633bc08a8d170d6a17bc6c4830505e20bfc43280451a7201ac2f68d51113a361c3d188231ad5227626c85cd11861664463486588d601bc036806b008e0114020858b245a17b428283451aa2361c6b584d9069621922f7c6b5029a01040238d5d014a17bc454889d1b12166c71b489d8d6a10ac02380411aba164c33383e1115e1d1431987af0cb517be0378047008211ac0358305094613341d184690c321874222855b09fe22742f385ef1b0e136c34988b08d6b01040238d851aba0454240c0891a2d05360238041029a120466c86b519ae01046688ccd00820f2466a4ccd808204540889191199934fe266844308d11ad666c8481029a011c022804118b6334c6ae8d351c2e179c2f991e91a9601f465b8409212a37fc35a82631a7d3366240814d008e010466c8d5d1ab60f1c6b04cd9829a120466c4db9808e010468a8d1b078e345a6bdc047008235ec6bb8d8507a636226bdccdb1afe0f1c6c94cdf9a9e0f1c6aa4cd78222335a290c5210ced33660888cd899b70f346bd4cd98082490466d4cd58222337a668c11119a91206240808119a2011c08a81111bf9334624080471c4204347404ccb8d521492664c5310ab512061e783cb029a011c240927324ea17cc0418edc890305341e583cf07a204447178db91c610d8626e87750db905360a6811106c1119602280411a76022468643619c3e0104232814d07221204021836108e633246f483d11b7237aa1b0ce1f090211940a6839119960f447058cd086bb0d841ae4cd19996011471e8e0f07f238e41bc8cd1238a38fc2f680831c31334639d8ccf8e920f9a665c041008a010c66d8cc9199e0fe42038cd919560de46688cdf0ada404439d874907d2129425392511995334602085f300fa334270fc465079e0534020926a88cb011c2328e1f1c66011c020808519ad387e088814c91031b043304465829a011c08884071b3e0104023807919ad053624a83910902011c0228041002a00142328e1f1cd20eac1fc814d1c42220472d920e910301040238eff09a6011473384b9094e22042d5822f0372077c23088131c5b1d7438a82ba829b387c73484650082120481b8cd300820fe46af8407092a05346b287a10be638b4692414d86f201040218ce9008a)))) (q (q (ReplayFast.packedGroup 6 0x38e679f8f9f1fb538de82486609c671c3c7d34e318b42156a717c183029538b62d68d209993167c664425b8462096c1174e1f8c8a161a5f0c4d709b22f8270cc2950bf9385e70487a89c1f10e48f84e0b88b611d41e3850c9c03113c3114deb887237ac8714dff887247c46f5cf9f08b537a626d8c169bcb113c078914a9b73135c3dd4db7a31e0d426d7c4d72469368e1a8905f0cb9353e21b8d4e9b2f183c33b4d43886e350a6c6c62522ed362e28a8f850cc1360e8788fa92085360631e87809af70c9c5ac4d5f8e8e11d26abc4d9064e060c8c34d55872e3e026a8c29304e5069e0578183034e3f6a6a7c0af1a85353618b911c9a8f16842ae4d438c663fda69ec03d0829163e2c78f469a770a740578ea69a73060c8d641e5874e07942af4d3382ce01da697c2970ee534b631790e69a530bb416c4d25864e40a2691c003101d34860ed85609a3f076c2ae4d1b815e345a68cc0030fa5345e71684609a2b000c4344d1383060512687c5ed0b11343605781831bed342e321869699f316ac2ae4cf782ce066a679d0610d0133be2d5856099db3f2c22e4ce98c5e18d45184ce789964362671c63b1fe5219e0bb90cc904b219c41248ad8c6622b2417c42b105d336e1e88cda99bf130c8fa4cd98c52480a66bc27923791b6e0b986da99ab134492b4cd18d56474a25ec6470979333e18a91788b070a142c14ccd86523eda663c16d2169231e35188c6998b031c8ca427d8d3e48220d8c27d0361330601a81e8997b16941e04cbb88520a0403b4cb5884a11fc86e46c18d823d22659c19723f932c632291f6918f0ccc90b48c38c9a42ca45fc62105bd22d60be8512915f13c48b848ad886e11e2448c63d0c6618e462648658caa194c1e1482f879e20da415ca61175e02bc4a04829815e4602401cde500f235fa3f3c6d901c11f8e22284b68fb705cc8b747d78a7a008a3d2c62f1ffa19fa3d1cedf1dc21e861be81e68ee71aac2fe47518af6486a37dc343218e0cf236dc4210966140a17ec6a505fa19a22e4c53f07e216da28fc4cb063e44c228cc175068912560d4820088cb00dc03143578a52165491541ef8ade07ba013c4d102c9000e0018357004e010c020811508ca0f2c1e48ce319ee088c0438ce688cb0d5c08a80430082000c013846519c633b40448cf3080e01ec6564465822a010c1e7846507a2010c08a8519080e020424a45198086394411180831c91125603c8da28903024409e84a707d21bec0914465810239121f0c4cd08d10d76309860f09190d4e21c845a834f1d543bc8514829b3ecc33f40138dee07ba001c027029a0d5c24081a706a6004c215811508ca053401383570902069c1a98013022a0d7424e800286bb009c0a683570902069c1a98013022a0d7424980038112000a1b1c6bf0cc1000e04780411a3242641bc87a11a1600a40ce80030ea20f9a1aec027029a0d5c24081a706a6004c1ae842d06ae04542408027008201bc0358891076611cc4568d1d0a0a192c700435d804e05341ab8481034e0d4c0448013822a023c0208015000a004c1d5849f06c60f841ae8d8d1a360de40438d55044608546c98d2d0ada00a42e4435d822a004c00a80050756127c1b1804106b90f8602280411a76101c6594363808a01041f08057008201ec68d8803008e011402082230bda347c2c58d968027045402080130a3e004c08a804106c6088c2f6849500f6346468f8d2106f215b490a4495808a01041f0c07b1a190d8e02b804100f6200a009c1150082004c1aec407197e32c41f08379008201142038cb3044633142f6856d242a331a009c115011e01140208d8d1a76346c6608379010e355400980dd0dba1d041dc856d0446364a009c04108d611cc6c8801310960e8c2514013881601040228d3b092a01b403580130a3219dc1ae826705e2090c19e8d4706c635ba347c2230f45146e2e5858a86a7069c1fc848106ae0454020840106a6146c03f851f80f6346a28dc48106ae009c0208cc1079a088c6624353834e0fe42408357022a01041a98d1b0116343a1a9c1a708020fe4240804100f6022466041a789020d5c08a851b0d1e0d4c0d343e1810e32d21a9c35307fa0104043807b19690d4e1fe8828834f009c240851b06ae04540a68041034e0d4c1bc8773011e0114020802b07920f846868d1f1a26434436a86b1033a087468543e1879200ac04780450082021c6a68d331aae434436a86b1033a0874691435380820d4a0d3c4810a360d5c08a8041034e0d4e68c80871aa5069e1ab81a706a60bc41f041a7804e0de41ab84810d1e146c08a814d00821b6c28f84130f4a134426184cd00560f249288cf90fae11641cb87e31052069c24c884b08e61f6a0d3c481029a023c022804109461fa4235925d0cc203743f387a70daa18c4358807b034e32ca414c0411007470c687451f8a3e104a3d2c0411a2a01ec65d46db80821b6c1e487739a2a021c6a746db8082102436d8c53010e316236dc041212a355c0438d1e8d1f009c24080410a36337c1ab8115010e36e2344c69f0d25146e2408357004e053428d82231af5146e02082230bda360402280470b160c14020808f008a0a5410a82f90ac2146c69e8d7f1a5e15bc1b9802b0b93067437e921e8a3701041e488b5100634a2240c357022a009c1e583d10902020428d84071d26) (ReplayFast.packedGroup 6 0xc9c55484d7154d4e8e34291bf186a135c6204fef8caa3fba9d0cb39208629ca9cfc0611bdd4e7607782d8a737031c16553998c420b6a9cbd14d094533ce1938cf306212a96193832915494e5631b8b04a7270c9c186539197c6136c5f6538f961a0cac55a538d86520c9c557538b898a04ac25d53899722135c5cc53878e361f029c2c16b06854e0e0b0810d02c54e062688412a6ff131425a4e77a0860c9c73b537d853e0a74554537b9086415a9bcc04300d60d0c16c537788a612da9bac63118454dce159845ea6e319442c4536f80061fd29b6c63718414dae50b81c115314da61be83c2a6cf4ba432d536585ea400a9b1c6ad227d4d860be84d323f94d7e13c8344a6bb4cfc161535b86520d329acc439086e2e029abc4330d5a0a642fe5355a4621a028d5c63909b610ec8d5867ea4bb134c92e535389d61a62950c43925414d4621c843b17d14d3e2e08a04a69b0fbc011534b8aa20d4a9a4c5c113111f5e29d87d6a68f14f4011534589b627d29a1c39d08d14d063aa9272a0771aac81d5129a08a44a43e0533f839a0774011533d85fe400a980c6552601415626b90e920aa3eda99dc29d1fc215242a28e36a5cf1a7c2e9827d0bf242ac2fb4fe18c6a3f827fdc4d525ce3fec987533988fa117a8edd1db08bd4cde31c843b09b646ac341533580ba009a999c11b02bd46168c28682a66314a43cd532fa3923cfa996c603095920ce419850ea113135c844532b999a4ca67d5838ca5a7135c9695327818a01740b15325872e0d4a991d18f056d4c8621084fea63f008422a530fa61e3ee298ec3051f054c6e17d8f82a63313542874f4f9e9e197a875c63321d53fee1c88ffaa62f01d414088c38d46230c27f8698a62b192c34a5313889a470a939c7790f7e49ca836d06d09554c462268622a25744ac7c0530f8ed64c363ab8352a4e718e426c9272a6170c048015309860a19a2983c637177947de2d691f6a60b1ebc3c68572a60710ac269850ca6030bc47f752ff895a4bf62698696a5ef18d497b52fb89a609f297cc11b02b54bde7fa83529f0f3e1c32f52f5806208b2874c43921d14bce2d581e10ac14bc614e863505a14bbe615843917f54bb62108504a5d70efc2c552e98c5e18d43188b06a5cf41a426a906ca5cb03242344d5f9abe1dea971d2e11512135453f52e189b2135c53a4ff3a0ae3fca96fc051009e058a96ec6350c662ada96dc43b15c54b6603a84fea5af13548368f3ea5ab194c0fe85310b4216227e8c4350c163f42969c4d9170149de3299276a46748cc34052d189b6496a967c58d0b124b3621383bea59713643d24fd19fa211a2964c11b0961460621d9180a58f169c33452c58b4e433a961c47525831d1c3b552758d3a49d27f1cfe305754afe26b8fc6a57b14dc90752bb8382280a8bbc4d722ed4ae619490448a7b194c29e8622806700cc03152b789b6135c60c52b5899a01741d284149b47060c6d152b389b63052958d0590cbd4abe3b18570a55b14dc0e7855c9c6314c471852ab8ca2188a954c6051c6d4a9e2498c1ca54b060c8f552a38b5e0c0414c822aa54310ec4f246bf8d7e197294fc5c3051217f294ecf8720ad217e194885ea4fb0a2493e529b886e30428cad1950cb549ce33f92730a194a661cb845aa52f00f41d54fe1853a1e6c7f04e33830638ca94ac60f0c22161a244c48908c14a4e26c867ea5230ecc2cc865f0f5e1e342b8528f853a18fc35e51278ac215741d391269fbb0c8c7ee528d96f217044e2506fa0de17fa945c5ab0bfd382e3bf87650eb618e470552898c72136466687bf0f821f0c3aa87470efe382e21b84d91c154a1e32982de9c7b10dc71e8fa6a483194c9205285838241268248f46a0730a7481c52798d4a49e2941c39708c14a0614c8772a4ff10cc292527d82fa0d4293dc4330bed49e632485af05e70bcc334527783fa413a93ac6430d2549ce21585c30bed49be144926d885649ae2e185fca4d3164c8a3526783820e3614e82b487170e2c1c652658cd2082c2fc525d82fa332a92bc289085617fa90fc29d243d4946144826aa40b1654902524d815e3912920c1fd0b1939162748e449c670ca471952378c662e2a70bc0af09d2385a90fc1b90569483e2d5855a9a8f14c46a35203882e108c2fe51f580ae09ca658c5a319613f2e7e5845e9c3f168c70f51e9852a17fa7e1c4d91f85412614e9048a38f0a1c2fe51c58bce1a4a8e1c64d0c4546563d487691e7d464682882b7053a2aaa6a8c3171aa1461e08f894084bb09742fe4e179c2e197a7f1cfe30cc1460626d84aaa2f301cc1a24f858a1e3e1432d517789b230328b7c1832391034626683a501a144a631790e4a2270c5c6c650e7864a46b2685c69d1a154366001887ca1a3000c43c48538006214a866c183218f0ca48d650b5823e43c2859c27f213305c41a1506d8ed244a281bc11b21e13ff6030831f1fef3a443304ff3a40a2a6a7d9c01d02713d9614e82b89e6311340114f2fa0da197a77fc17d02c13a6e14a82729d3318ec19486809d2b061c03b4e93814a046c0b14e9189a21ea43d887550efe444a73dc6a1240d39e621986a91c3139de7d4909c9cd30c9c82b8f9b2139399e8288fe320ad1ede14e87b71f4d396e7d586809ca30e442ad4e49827a0d3a722c65f1c7f1ea43868ced8eaa33b271ec47d08b9)) (q (ReplayFast.packedGroup 6 0x49e47d885ff0bf2242430b86470856170c4ac94a112da077c2ad88f30722101c7af829d127e0ad41d987110f46375c3a2824907ba3b4c0248f410461528631b85290fc20c5448e88f3053e0cac821870b1e961c5c35e868708de0b4aa4fd04311e55276658897120ae164ca4cc6ab05321fea848c317052652644b687e112e2415c902859312de1aac3fd47e18fc221bc18086a706ce0dbc0b585af0bfe42442fc52afa55e1f02a4bc3011962525aa4cc293062e076c135949912e2415ca4dc59321e5526665883010b5a525e1778f41045552561728fd4a9270b9485e5491862e0a5c355836aa91f00f439548a58cde19b4064849311491e4631d8790a19715bc2b48f049caf18ec72b8fb6a01b059c028900c82af055c865500582d640121dac379076952360488122836b090c0da85b6a91714cc2dc54898b9a17e2a3ad4750e5d521e2e685b88fc713043f152fda5fa143aa42c6a328ff0c6431490c8a07318d4a3f9038a8ef1c64828546b86464bf2a33c4d30a1d416682c8f48a8c71a7c34b50d98c663852037d46b28c601bc86c82f128ed4366a31946b00de21bc7a487a71e96436495c82ff10a501be4378f490f4e3d2c001806f00d61414a42946710f95216437800310fa3d243d38f4b00060114021904506460b644135467808a1364a339044a8c7434443794631095519ea338ebca9071c8439793dea9030c94a36547f837208b2905c2a52415144e3d987350f621dfc0c2851328fb022c1a8547b8b7208d487841ef833a07baa3cc3e50b6d51de0018826a8eb1c84a36547388564a02a38c11f20d151be0578fa6a8db0a7c187546b800621aaa34c43708e9519e02182cf1c99519608d90349e670f2c799489990de226426c84d71119518e001946190d6136443e545f852608a2a2ed0591fd9516e057846090df000c4375459808a010ca2bc61f0c2e0b7aa2ac29f0d79514e69a856f1ab951462608676a89f1a7c90b544d854a0c94168539b8d560a5c2fc507986360a9c17482c48dfb067437e9078817f131405f538180c24e029bbc31d27354d9618a936499671ab465944e1897e138239fc4c526ed07be2b7873f03dd36de6db9050a897095479754498a760efaa23c1d704e545ee18d917aa88b09f42e9871d0b3a42ac2fc5443815e4142a20c31b0ced50fe27685249f233e448285107a20e1972884c5d92211471e13c91c6a3771a848ba427b84f646eaa1ec337066a01da991d32327bd50ee26b8fb6a87300dc01d815aa79716e40d88590a6f316ac9bc831d03be4f2c2ae861f02220b229bcd379286f0c7c03081db1d3550d60278055082550ce0288055097550c68b390c5081950be16e820505c538069de8e00a857039c16f54118c32186c05153b38746156a979c3a725e54de6a1585ab255a14cc2ad855d074e06e49ee840107f20fb4a1693b328220bc49bc53b380aa1cac9d98076a85b0a3c2e885faa85713443138f8ca853076c87954278ca607f496743a18a6a0e842ad54258632065c80144ef898a13ba1d4c3a925e5508e0ad809b0231508684c82d8a83f187c30b82dca83b07dc0db541b822a044c117541985be0b740fd8342a6db18bc9b654178222043c118537f82f20d0a277d37f097613bca0ac17300ed504e329858ca823348c8688003281f4124413511fa23e05ac0b88160a76b4adc9da8c2aa7c34f845d351f3885e47caa06c3291439502e07480a2a6231954988537581724202448c89126e9502653683531501501e153816e9cb70c9c72d9042a80b174413a85fca80717442dc44e189c245c2a00ceaf1bba093476b53ff876630929fec42b1e794fee1a989c8a7f3091c1a652f982fa4be27d9c5cb0b713bf630286829d9f410c766c24721393a7e0d893708f8f3b343e38e9e9d433ecc1214dc79dd63be433e8efc904b20947678dc704a63a82395c0550e554fde33785f893330ca41938998a7eb0c9c18753f38836141205fc31d017e04b40b153718b164dc47b95377825a4dda975d37125d54fc684784b884eb09d413d85b8a7df14cc6a385cb236e16e29f6c27504854fae01e855aa7d305c409c472b86fe008a394c4d30f75171e2e3872b0e514f9e04780dca5b74b6c57653e589ae1e92387c70f05694e563418fb727294f8e1919148a6db22449b652ed81e60b7a0b4d2ed097504a6094815f02d2028a8a0c63b22814f865b0832516114f7e193834ea7bb14cc89785bd03564f229edcab909ae2aea444c8891a214d46862921b0bf54a6e9a8929b17e51e461c6879122814f6609584b6a3c318bc8f08fc8a76f194c9de8622a71b4e349db53d7864e2a829eacb5309b22d0a9e9d3c9225d4f465be8327166d4f3e79c8d951e754f361e683d91ab9380632a8e00a797157430f82c2a79316f42e88242a78f0d4c4ff53c585520aac01153bd855a4ef29bcc04500da4de29e1c0e902314f06225937ea77f283c50384d513f94ef615780229e9f18bc7a753bb8cfe1a1431b8b5d064e2e8a0a6c62f02994ee6301845aa76f2c641958ac091630b7c45882daa76b1364608539197c24e42458c27f02ea0d0a452c4fd0a0a04ac0c3815e913322c445284d511314ece09480b92763061c0ad53af8caa113c1578622a75b10ec26d8fd6a74b1a049d2867ea757132c89853a982ca058c0c38138a74f134c3d253a59d32) (q (ReplayFast.packedGroup 6 0x256000951f1ba602542b680e300aa014c2dd40e3918a20d431d806700ca013c2e183472a0e2184426832926aa01ec65c409580ce0064100806500a601446988cfb068e34dca838309107a208419488508003019c0329529000202543298346812b14e42c9858d000254a4033806503fa0d1a02cc46707550006a94951f00aa013c02980511a4e35640838ceb211e02546708cad19ca33d467884a706f20fa425383090e9e1d343839009024e049402c800120d502562c98d59020e33ac2b1804f00a6014404a8cc31a12352418480e30e761b7c090807b028234740858cdc81c701546c783790036001c1db83c91afa127c1d540958ac6015400d800700a6014423980951a0a351418480e307720dcc6bc83ab01f6126c24887ec81c701540298d45009e32fc39d8701046e01f469582151aa502562b1804f00a2404439d86df01c633fc6578309012a049a071d0110e7a1dc47ba847300a6014467e8095094e038c83a832b09bd33fe2b1805122e601f403f8cff1a0e082c2f6858a99d7158c02a80511ada340c8478ceb22e635c2847c055009e006c003908f09360eac28b840ea11f0154034806500a2423c2618502a2e7025423990110e7a3dd406e4d598c8a164c8b94d279ab20bc46ac9529119220e402782ff10c60ca465c82f9103a0a7469381b900f61c3a693c2f900a6013c69394bf052a09b26acd5291192164c6ac952f8ca654aa6acc8391ab2541c4314d5986523562a96c31721dd54ae0fe858d0c3e0b6aa94c5930b0d41d6029805119fa33946a4901120ea049aa8fd0a92a3d161e32585d30a72161aa93c30522e5547ea8f95272a470c14a915527917654962cb887aaa47164ca90c7ef22e5547e46083051ab9097633785cd04ba521a9a6c44508d2033406487db017a4d32a8ec1fd052a1694a8dc2f1045554660eb9376904713341d188232271545e00f84512a2b437ca5a84b483a714dc0e99138aa270c6c0eb826aaa2313c43d65355864e4d549ef42a38546029c15b550f864e51d49ef550398c6540c654550d83d608a2a85c4d322595426029804f04de003aa83c809001d54160cc84a2aa070f3c652550182060b72a7fc785249618242a941a5833a069415a50238c6a408c1c654fd8aa6182415a54fb8aee25caa7ccbad015e24faa7bc371075553d6294928ea9e7066499e54f1815e2512a77c635220d53b627c90baa9d725c40578bfaa9d31844a73c05300aa16f2a72c0310f2d538e31386290f2d53862ed85f8a9bf0a3c0fd8230a9bb14e42dc54db899a3632a6ccebf1c9e0b3c77954d785ea40eaa6ac5390bba16e2a69c3251e860d34928c23524a153460bc84fea99f09fc85850c98c520c7c864509b853e426aa66c0a52491532e3518317066643ba3edd0df0fb612d2700ce010045511634f85d30b3a51142fb427b885209ea179c64905e5532632684fb0d2d531e214842121b5531632585dd0b11530e26184b4a9831e8c1999451a212485a9ccc62928a13ece26b925a9f2b3e0421b8f949cb30cac152830c9beb14e47d94da59cb237d46d250bd85ce42f2996c4330d753ace2e590da9cb3050c6d24e039dda15b47594b178c324e6255fcba5162e0cac55f4dfd88320f126fdcf43064a41326f9c2eb03fa08aa6f8c4d71e963e74996867e9b6b48c48f54da99b52050409e8db49b5336a40a18e589b3f37cc6cf413f9be204fc6fd4df39bfa04fc6f94da59b6204f46d24df5828239526d0ce031b4204fc6fa4e5d8286050472e54bf917620140e0881ca97b025406e54bb8366090a8a2c2eb228952e60d98f8aa96f0a9418754b582e604c2a59c6910ee552c64a3893f09ae24f2333c5310b3e1572009c667002552be18b829304d552b62ca8574a9570c5c17f903aa9530fcc86f54a7897e139425b54a5819e0b2a360c6c11f01528e0c9831926790ef61de93bd1fdd528601e81e88bab17542c44f6185f6077c7b082c30cde42fe85f855c9ec3187c2ae438385f20e0a29dd3c5004602ec16243bd8a760ef42c6438383be4ab47b0855d058e0e0c01d80bb004547568ea8682a93f1de41a892570a29501e3159406a927156c1fc93c88f331e642b84f698a7216227a8c23521391f8690185cf0b6d1e8e0c6833106c91c4618a94928aef24bc3d187a90f5e1c343c68f69196225bc31b8f5112da14a43888cb112de1a9c18082990b5e4a8c2fc8fb103d6170c3238577127e0ecc4ac471199620a6438883170fc13d4618085ad05de3ec4484861b0c2e3d442ae921f11e53da67b4891ca8031aac14c85ab0bf13da67b4896d125e1e8c3d4870d1da606e40ef949e9ed33da4497509187ee12d27b4c6790f461ea438685c111b63da4479940103724242a00c6790f461ea44b885c111b63da4479831705325004390886f04d608d4a5082eb1212528c195891ca947427448e54a1862e1aac6688367064647e41a0842f0b8634ba7b4c31705321aac17a81d726ca3da41b390bd02d609fc1a3549d8b82236aa00c9710b2650044b68595293225baa00c7a30f521c3476981b903be23cc848d04312391e8e3d185930b5e415c4b847a38f463b4c4b682992122500449f85970b3625bc6588970a803236c82b89710602525c119802d28013b4e2d590f28f474244a4e896f0e2225c482b8599127d1c4614c86ab12de06e446d83010b5e) (ReplayFast.packedGroup 6 0x33f28bfc02104860a042e4517587e640028b9cd4b1dc20f5476e514f881242528a4c4fd02f21c727a9c6a91ea544fe35491749d37076474d44438886111ca1351378d3e0a3ca704fab871a3eac74c51038d560a5c2ff50a58ba242926e8c3a507c1370618a914e98530a9c17480cb058d223e15382e9226922366e8888d0c6230a438e888d0c6230a46e0863515da4b544478c26a15b08d4186488f8c6a22345768dd106760ce444f8633181621bc31685c113fe53b48868d58911b37446e087930c6618d4570862d0d421a5434984ed111e2234275908f867201da83fc31f02bd37466e0862f20fe2a246e88c330c6230dc31a8af51796166c95481b903825474503507f8c5e18c461b863515ea18cc609904b83fa37226e8c62f0c6a2bd431892d5186d372615382e91fdd3706318862f0b9a172c61b48378636075c85e471184da09cc33a883685cb0c54153871105ca412c1b34dab9b5637446e082471b9141d660784d9185141be0578caea0d719d41b4503f82e64c82819c6190c420b721c1c5ab070511860578fe908c1404626190098c5651027e0c31d22053da611a8e768dc71b8c0914f35899e4b92768c5c1141d3aa60bc85049d470fcc2de4e078c3e185c16d4df983b6351a6f6c287237936d604782cf0df907ce16781f3210d0dae18c836a9b5736ac768824d1d5136ae12982491d45366618a94949af30fb486d4cab9af236646554d9b85e20d923a8c37d0ea136660408d99022a366a6cfcf750d9a012a2c2c2cf03d915fe2bf85850c45367634986170b6d038616780e09b2305d407a40e183e603826c7c2870ea2109c00d80769aff107434885170a091e563ca919c8b8b08e48d385c49afb03ac16e4d79822e366a6b6d13728d9356634f8077221241fc85d4d538d0218bc9d14d49852a544a6a2cda51bd935066bd8b9e9a632de41938b3296bf266469885c11a6d2afe55f8b5f064a2c1a69bcb0317420c945ad4d318b8234ae6958abd06562c52695c329064e2aaa428cabf06522142242c48508f6188a4ccc999133626bc19589d2933326644d683251381349e24a82329a3b4e349f04d099e8e2c0a683cabb06562c4a682c5292959340e5be8935015e295267fd3bd229133f626293d899f71a7ca644cf589a21032678cda51bed33ae1789148994f12a41384c8b82e2028a644cc890ad215b46534c899916159c6444ce5806e538a670d503079a0f6462f4cdd86fe0eaa661c645197f172c7b44cb9836a16ea657c4391f8212aa656c5c1072e4fea556c32706522aa2464c50300d201da0a0c1412a4d231621c906c906b17044e1414182824c7428b883491330ca49eb489395be2ce41928b7e90ff2d145758325171509d613a88778ba217e241ac6470c32106c7b8850502e652a20a0c4a102824c7424c8f8909f9208631c930682831a942fb85cf20de20840a09415106921b68bf835290c717044ce4835a63a20f426186a5263a20d441e4861886e4d0422d4851864e2ab2427c6a505e521361e783c71afd0506003801b0ff205041d5483d8942126427e48378b6a104241ac3f309761864984482d801600841d548259b220f4479a482189424c74410884b09a621bc0238043000621f4a3084d7091a112c43648219096134c30c8647225a226240ec1831fd500063fc8000900b21fc19388408003014c6fa800089bf07f411840018002137c4398599116d1fb624e819a8ee33d1c7cd8f428e9f5254735474d83be351a39ec4cd074650d236fc04f00a642b2254c007003212a22b5c6ab227d137e000859b0b2a21da25ecdb5199912a614a81e88937015402784108003000400d8017000e0064a73853924390ee630e94e680d301a4032805500a24fc210dc04f00a619bc138410b849a09247034095852a17e2000c09500020b9c153917b24f2224a000c09502160be403380952152006410080010092164c11781df03ae0c2a085c59305f65482071c05500a6486204ac10b0002086c024859307720a5407188bb012a07f4178823087731fe4000821b061720b4402410b8002086c08582951125042e000821b2a0e164c185866f0bfe19d440e883910c6019c0328055009e005c003805300a2213c19e8325021609b418f81b90fd640a408f88a301f612e444580d7198e02bc6ce8df882170c9402a800700a62014819810a8617000410d950710c620e40338065000e00640808805109e0cf4192810b0ff207a210dc04924f2164c10d830501ee1fbc032804f002e001c02886690942127c336866f2706066c92742ef853e4c8a11bc59307a220da10dc2ef2a0d0506034806501f6126c24884fe81ff03fc16c41278e1a0e32092cdab1b3d00063fc80008217013c029882481c7013c029903e8003019c00c800101c6548c41c90a91182080409381412a0e218c092804f00a6380c10d810a8283019c032833d10120482093d5232152230403380190402019441c82990442218c092833d1c050496192884e8243019c032800f0679042e13688251009041e02a80510c3212f425f84ba81c749e445d80531bea0256a9288c08003374c04a800101c649e446040e3812a547c2b585670aca038c93c81071012170440241079192213c033806500aa014c028834310c60c9c6a08d6d1a0646fc18587bf29ce1e6c30e84a92952228a071d2791175))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3424c8bfaa9030c7c2498fcd2b3a0d848388317063656640c1890309324e344a9507197fa060c4aa4361ab3a51947e6831706360c7c2499599094a11ac1b0849920e202bc0c18e45188941c614f897f122239146d98f4720e2558a1b0d59d28ca3f3418b831b063e124cacc8675030a0a7c252846b2b42395c2699171023652043918f8f0e360adc1b09140ab4324240578e4509322beaacec31706360c7c249959928ca0a7c7e6844b094a11ac33a834f0e5e1ccc38687210efe0adca36811b09c212dc269850f2b3a02bc4b98e57121156765fe8e5715b151967e6831706360c7c249959928ca28c447284971452060c24c9573145d520e2258cf7033613cc25b54659f9a0c5c18d831f092656641929465235a4e3447d8183092e2a42a32c31b28ca126454e54659f9a0c5c18d831f0926566415286750932125c54788f90306556426991710236520c9fa4fcd862e0c6c7e6946509322952a32c31b062e3f3450f8a57063e124cacc938d8c760cac33a8fdf0cbe134c3d491710e4251927c8cf912a853fe62e180949f9b0c5c18d831f0926566414f84992b3a2e9c5608d03271a3fe42698fcc9ff30c5c249831f0636340c560829f0cea45c408d8ff9296d567e1c88d20ab3b0c5c18d831f0926566433a844b2b3a23fc9268ab4ab3b18d432f8e150f521e9ca9f87211e960cac81a91331f6d5666acc8b0d1466244c05784991c8a2c62accc4972b3229144738a3d143a0ca40c191ad0932290aaccc44b09325664ace80af2b3e2492acece4516a656745b05599ab322a8aacfc8fd12460ca4a858fdeab3b567414e863b1c664744491559d95463914557559b924a2ce49268b60ab332ce459b8917219a2cc272bc325054a395c6665585815e56127e6cfcd1f6d565e599946f123d5656326869702e21ed2ac9c295045156467a08201050a522a692c1b91a4934862d58d20ab1f04f49ef558d8722118215cc47d0571562e1938fdea387112c27888af0c9a1a5c8e1817121a556262999536ab0f24c40578b78ab0b060c17755838906435c8b85581980634de92689789a5734ac69b5133823644caabfc5cd2a2155f6193946ca02728fc599891f249a2d626c8d4b7061a52f436c9012813b02746c8557b813e04daabcc43b09b611d2abbc32b208954661958fb6aa2f18d43178aeaa9db4ed461c54cb817a033401140958b5e02526bfc1791afd4a4e31c9292909b0f3442643ef87de545a682c6311a094b9e973871c9a4f01c4693524f8c22493a954c6ab255143ee34f90fa9987168c6615343899a4d0aa62c2f92a31523617594caa77714e4a62500584f240129cac13d29191e8e17687a2a6db19e49b648918cb22242888c4c122214c9e32694ec9ec316b47b0525ba4b64eea277c44b09dd4c5e7f39394a5d718cc94843578c620d5a973d22d25cd349e19a9316912318bc4484bb789a24c9a29ec2ad0a791e861be838708d115fe5db8bcb09b22f0a1b0c36127cd15e67b987a1082111ee6938230883f107c8b38f7308f615fc2bc92eaa07f12cc81f5575831a0d921adc31f27d90d561aa835b0ced22fe30c88bea47748ec780524f8c2e187c9275573a7be417c7e455718a1a12ac21583e519e955be0738118aadb10dc748556b89b248e2ab4c3272311559e2d4931caacb185c984518389b24ae48c18fc6aac71ea439094b684f71a8c13d50bb8f56481227ac4f52175558626b92388efb1d143be555f8c8a489c1029228aabb046c25d555b863e457a422c319108955660c184bcaaaf10ac91c4e1b8b8610ac70d55558c8e47b245acd2f292210ac45a52318c720c9c83192310d054cce0529332aaa706548fe555182e204d2aa7c325296e04f48d6554d883a37b245cc8b906a5552e1428230a27f18a489f527f8d52132493f55498672485aaa3c3a31c61551629485970ae143be18b86ab21dd550e0578144aa830eac01b8f6a85d30ba429d80cb1fa954fe5bf80af126d54ee27b953b097212d40b886190d3554f603b84f50bc20284a9dc66d1b39028605084b899fb13bc1fa807709e633f2a9cc5dd21b554de2d58d1e80b300ec02c553583d60a241155533853e0ae2a98c2830401004e0d18012a2db3fac8b69318aa53047ca5b5527827a1f2a172c33305c909ee13d8696aa4b0c8ca5b5523865626fa856c32321595486152879aa3ff130c8ff551f89e2544e225912ca6e71d549b9879aa9c715243cd54e1934249e44fd46018a4e18047cc85b8a95b3a8c30e94a89caf395c3df87c50e1a1c8439a905127be41c49fa549590863f22a30c32720890dae14886ab06d551060ae85bc812b1a9404a54278a5218f43065415888a0fcc3ed8468a80f50f467d9108a7f71654318902484f71a8c1b4836704f61a529f8cfe727c31efc7f8c7210ed23fc29ecc131026e05cc25a424980ae09243e3438987120efa9ebc28321614ee600e8021224e0eaa9d1c03b2141169e2d382f2a70700dc8505347a772197a422c2ed10894d062e688c68f6b1ed434b5323864a0cac5b85321807200d40b1530780ca066a798c1f71fdd026604c8f30a5cb0bc40fd832f273945f6354831b05ee06648be52d5854e501c9a352a9862e4e62927c389078548762e692198c9a1a7c34a51c9954a2ada8ded38d161120ce26b8832a34f135c8e484aca33b4ed462244e789ce) (ReplayFast.packedGroup 6 0x125c0d083610f6a1c045bc8ab512522dd408f80ef16ee0a7c1788b630b3619843d487210ed251b41898323046a4874a0f85bd2a220f9489146cf864e417a0d0c7b5053e0d8418f87cd0d9e02bc0d0894f17db0614ab9494f928e25ac21c888112f2253c2cc8df912f9253e3308e370f5206e44a5c75506a60e4467748818b36220494c41a1863e1b3c0578d1906c21c0432681a10fbe241c90e829506760ce46ac46efab4e44620d0c6cf015e02c405484930f6a0a7c38084391106198471b87a903721c843aa8353072215444a583930342253c35785310abd1abe18f890b038f19bc2ee9217215a53720d0c6610f520914318879b03421abc37781c6929f0c7c677897492970c7c18d8cef1055220e18f8d1909261c0418d859300021f6497389430c62165432f882b0f5254dc293879a8fb3166c2cc80010b260c7c33792e7121a25d4077953705e20a54a0f85f906764422367c7cd09261ed41b0831f1a2a220c4a587d912721bfc4aa86cf0b3616644a7944512a11bfe26b958a8d9f19843d487210f6a0a7c71b8029063e124c3808883120634541228bed064651b41868091033e02d436786ff04712fb618f87d90cde5324a2849218cc21ec43bf866f242251ac28748838f9a0d8424987b50e0219bc0c1957312422b5c5fa8bab0caa220c33092110f620c8c3bf92fc9107220c2c9859925ce2fc2490c7b50f9a060cab980ab06c20c7c249831b048a047c809832312422fb490e95b097db164c0c1811f0b362fb482187130e1a1bac39790fda1da01f41a84bed8306047c14f866f17da1cbca4f4bed8e421bcc189492183060a7c3308e370f521ecc0dc86e70e421cd4876831306a2015c8fd47cd89261ed424b8361063e1f344908bed023e2532490c49709260c7ca7c83610f6a0a7c0578963124219843d4875506a638dc1c881b90aa233bc4b649218b3616644b68df912dd1f3624b8493063e53e41b087b50e0219bc8e190fd06464bec057890912c625cc32a84390d2e134c256876b1f1e1eac82186611fda06e42c987cd12414bee3da8497092643f419191c3243a2ff287ed46d20261c8439795b4a02751d41a749219242166c4a3871d128524864bc871d12e9244e32a86968f9b489c4b747b589260c5c18d831f12260d8424b87010cde287432a87b5147a239c51d8a37030610e43e6839108b61d743aa87350ef23f1c8ac84d3148a1f3e87e86968f9b0c6c18f865927ca0c6c18f87b5146e0d8451d843911ce125c51e8317122628d494c859b0eb61d543d887791fda415c7e38a4125f629123dac7b506c20c7c057891b08721f3c3e6831b0cb22454acc875b0f6219847e48fed0b36249449094452025566618f831b08b64a641c893e59a42404a3dac31f062e0c6c48984970cde2cc448b81830f6a0a542fe85f90856164c6c547b5863e0c6c24b8b3106c22cbc32c8b1d0f6a16642cd8b351bf2404a3dac31f0636170c2e693e52b051c06acc8457062e0c6c18f87011226125c33795bd015e1ed451e55bd88ae0d8418f86590636246c47392f7087241241c885511fc206e480985270abd566618f87012b32124c48b5599862e0c6c18f87011226125c33784930f6a2cc28b5c66f2b311ed60c182cd1e8e46b486387b10646560c3bf94c90c9a3f1c26987b49227244c51980af09262c32380c361062e0c7c3808635063656f4ae1892d11d210e48248fe10cbe06e42a485270f5224c43aa916b0abd570e0578a4d023e570aae2c4d727e1570e31a865f0f521c84a5b90350646487452b55bd86c20c5c18f87010c6a0b3432f87a90e42124c5ba8929023e52dc81a95bcab83173412e95bf87f216daadec323243a224a380c2a50c6a11ac12283251e8e36cc3d487a727ce1c8438b86d51e860b4438095bb834608e2adcc3251e8e46b4adbc7b30e6a56d6043834c9b2329b426b8a6a85a70a943df87c10e421c6c1688d9105a556565219595124556ce08f950eab632ed44a38a671f222f2aad7c04f04d9471e8e38342ab5b047c5f980af150d417e1a7905f20ad47ee11a91faab5708f42dd55a98372489aad3c61f0c3a569607880a2ab47560c15d55a196ce2dac08f920521e22db4acec2351be9566688685fe9f23047c0578f90a7e3047c9f8500780ce4ef48035595815e2cda50eca1d11fa02bc5515583948a24940578b38aac702bc7f455119726295c5bf953f1fd141ee2be907aa903072c0ec80228afb15f4a408936a00f19548038cfea9030cac47f54658eaa1f2a88bc7cb023e1d4c3ad878f0f62445c1874fe99fd21f2aa0cce4516194e365199035143d47ee144826c9dfb0c9c77e93f4a1a70c94a5b457d864e0c9448844f383064f7a1b0c31f0cea560c2be84f3063e0d8427886550cea0c5c178941921a60fcc8465065872e11822bed06506c2195418f867522e2435c2be82d903fa47ea8e1cd2d2af941c654588f503062942832c2f106c13f3621985fe8afb0d84225831f0cea45c486b914b096a13c418b86730cde419484c8171050e434c2be85f8915f54fc7e48d0289e3112c33a86730cde13c4a8891c30b6212d21b0c3170cea19bc1b084f12b2a22ba1b0c493063e0c6c18b95991f9a51941b08325064e244444980af1c8a46f4569846107220e5c7168d2a86c3125cace8fcd062e0c6c18f84932b320d84838948115b2)) (q (ReplayFast.packedGroup 6 0x18c428846e583ca16643378361015a051418484af0d5e414438a87b30e161e3c7ce829f092e38547e486030c5a1446446811f061e12b419184d30d2e144462146afa0a21c543d987130efe060c3308db70a2a164c92b44af828a02b418490510e2a1ecc385878f1cca079414f831f09263f2472286611fda25542cd89511bf21aba0f2c493028a02b418481e520a21c4c37584af06c23914372881d17551b960568145063e391449c41e5828a0c240568361063e0c5c0f290510e2a1ecc385878f2b42249a0f2c361062e0c7c2578145061202b433784931c8a4144385878f1f3a0a7c5ba89290dca047c32a81e48dcb4144389875b053e1f2c7538ab4895f125c18b8b69028a0c2414f80ad06c212bc377811f0dc91bbe24b831f127d12be2578145015a0c2414f83610dcb22348e846d181de33aa257c145015a0c24828870b0f1e0a7c18783232afa43c47ce86d1092e19bc11a8bd30c9a1a5c26984af07ca427a368c497179a051418480ad092e414438a87b3240a2f3c0a280ad06124144385878f092e0d8418f893f0a221b3608f8bc28a23567487843098926125c0568145061239145984309828a02b42498511063e391418489168a23124c0a280ad062e5062184c18306120d44797872f0c0a48ba184c1830a22197c30282b70e261bac18445118f521b9c184c07d029507260a5851500ae10ac0d0c7110bf9052644c8b2a828b02b424b836106360c5c33781a1028a28f45198a3b0292124c51b414983061f2c88d8fc722b21d742698a450e6a19343e74145892e0d8418d80ad03922a042498a6d028a1d4c3e541458cea0c6c1b08497015a0c5c0d081c9149e124c0a28a8114da10e408f8f9d21c612b41f284d306121ea437388af02910c2652f8fed1f922a3413e8a90828b2a045368439023e0e4422f875d0dda05fc0a241c9892606841b0831b062e07245268183102a204c056866f14d655cc88d8a890a2a143c32689210856134c2c9869706464c9c8b591ad0676289a0e4c1a1092e0d8418d8317015a19bc08f81c903060c242498a490f963e7c7dc43098306134c26b8a570c9a1a5c1919117061107267f586e90dca1bb437587ab0eae3e743c187330f960724184c4931491072608f834f06a20c8c192830909a60722184c4931446244c44141c9851212b42888603085619742c985fe838b134c7e341a1863e0c6c24b88f311ce0c5c47481a111ca0c940c291ac83430d8418f831b11e2125c479831711d219540e288eb039206843d8877f22b2248447d41c9863e0c6c2cd859911ea37e447b41c586360c7c475831f0636071424988ec838b0c7c18d8497062e0bc41b088f111ce02b43e587530eb61e3c3d88fed11ee37e40fe90711fde166c14d9057038e23ea0d0c31f0636415c47d831b063e1f247f688f7033f169497340df84fa1c7499384fb211d02de8b78fb8816705aca6440ad90aa1954249849706c20c6c18f81a1062e1ed433a80ad0002205c406881510221f240c1811f1242252a056c85501de125c18d81a10caa0d8418f87b50e0211ac18b82f1145a02b40be8113016607140e4811f1c8234040cf808f01be009437486d51eea1d5c36886cd016e012c1eb8352839329742cd8599150637e454241c58cc21ea4373819f023e29344a78a80833f340403c81468167068418d8d23092e215432a8361063e1ed4380831711d223ac47988f10dfe23ec3ec8920815b0c7c1b0885505e228b407781a10636348c24b8493062e1ed438080a508d6046402680ad016623a447688eb11e623c437f843911f622043ec88f50cc2076c3d4875506a60e44377855e816709146d2813d04c609a47208e631cbe023c06f8029033e0712056c85501de02941788119063e0d84516831b0926068418b87b50e0211ac1228e431caa023c06f86d50da21bc405983230612047c6d28a4d14d629741349211015a166c0e48e6e8613068418d8d23092e0c5c3da870106c20c7c47488eb11e623c437f92110fb223ea059ce43011e39540528e7d05b20c241038e731cde098c0148cf1016528b6abd813502e244d24a7d57312422a224a5c6610f521b9c3aa876906a6438c874839107ca295c87688af80ae104a441ca73064e36449f8485583421c0418d8a210e020c6c0d08361144e0c5c24b831f11ca287c51481830f6a047c2498a230872469c518864d10aa28ac49085991bf228b242ac43911011f3672e8dbb027a36b20d0c49303410796a36831306464bf44a784ae83430c5c0d0870111062ad432a87b506c22dd418f8929023e215c42a87cd0ce622bc21a86030a662fc44a5862306fe07949de4bf1a13e45a487982350b2640c487848af862e068418f88830e022ad432a87b506c22dd4494811f092e2ddc3378bf10ef21ea445792fb0e4a1db425684d322154bf61f28235213d4bee08f946d0646253c28680890a1d22be32c831f06360c5c4574bf18e421da4a3684ad0646253e26984d70d2e2dfa4a5c55f0ab606e42c9894e91070c5c1b0831f034202bc49684390f9a1ed414f888303722fc42c9866112961ea25f8c561244e15741c889330a4e18c48f24883862e0d8418f81a1015e24b421c87b5053e410ca4a8715126e1ecc44186608f9b06841b0831f062e1f3422b80af2b0e24b421c8881124d253e42186608f9b124c18b831b063e) (q (ReplayFast.packedGroup 6 0x2ce18f8945063e10fc4bd958912ee02cc4a9839708be3acc2e583f3038e25a4986872288bf0c7cac489770166254c1cb80ad12be10fc4bd8437063623e4491829f0fd6479431c819f12fd10fe18f958912ee02b44af80b312a610dc18d88f912460a7c31e85290d7a1d4c6aa89448613531c27f41c7863e248c18b8935063623e40e3897f29ba0c9c7a84123847e1504a0e40b3863e117c4bb80b3063623e4491829f062e24d4056895f0cde0a5421985ff0bfa25142d285c312f618f429483b32a8a1e2438687210f360ad421d843d087e06f40e186b306121b84091946c87130e242c8445f874634821b0c11b20250c264918323064a0c9c487897f03cb193c87d41d3887613543ce41c786360c7c47c8923053e0c5c49a8527038e17742dc8e29121d07261579080816702cc18f8317126a25c43f58923015a257c33785a5052a4b9c2ff897f085618e4193956a81bf15040db40b3863e25ec4b88923063623e4056895f01660c7c4b887e90fd619d44a281c9063e111433a80df072250520e4c9770746074c9a640df863e1fa43f580ad12be165c1f9912d2952134c0b980df0a4210ac286877d1e79037e13190a50b7502ce4b4843b09aa251414f879d1fae149c294876112ee1c3482181b9227102b618f80ad093202cc06f849312a5037e24c80ad063e02cc0e4897701be1d6c056831f093202cc1b089692b3e0d4a0e4c0df0eb60d8424c831f015a02cc4b484392532251206fc36109320c7c05680b312d210e41848923053e037c4bd958912ee14a43cf863f121e1fa43f585290f3e18dc4bf9327243a0ce419d80768167125c05683610932117c18480b316a60794615811f0cde115c05794430a221c2c3898afb1f3a1e3c3758655095d02ce1b08499015a1ba45e48361093202b43748309016602bc0e481b903b6345c1cb8c30839302cc3748309015e117c0c180ad06c2126433782951da630c41cb945b0eba1d54376877903911ba63748309016602bc22b845f030602b418f8499062e19bc08f871f0eba1d5438a87791f4e2abc32a850f22b21bc4269959b06720cec2e686fa8e3f02cc1848711815e1f2a374c309016602bc22f8183015a0d8424c95430dd23e3c3ab87cb28862d2a059c45f030602b41b0849909262fcc59b811f01651c0631b84d70d0502ce18f8361015a126418b845f166e1c041788a2d0612125c337950f1caa3024059819a8e03051456e46f183063f1c8ac84d30d2e2d8222fc309015a125c1b0831f062e19d43788b13171a24bc5cc811f09222ddca2180af08721c2c3898f9d0dd61d6c87190ff08be0f9402b839108251bc61b08317063e0c2405686f1172224b4588849116ea1c045c7906516cd1c063788361062e0c7c0568b9109222dd4588892d0612563471646f1893202b418b86f109262df2378c309015a0c7c18d83170de2126458c811f12691bc624c8457126a340c3e5875d0dda0604aa1447d88fa1f2a377c183023e0512372c11f21a51b1611a83108d5f2934474811f14650c2624c83088d0b16bc0a0430986c20c6c18f80ad11f22a1c521811f06121a143b48fb9092629c2342c0ad06360c5c18f84970612295447c8a8f0ef23f1a184c31b062e125c269866f015a0d845438a8f09ae2a74326869706460c7c47c8a550306467c18d8a43063e23e408f87210ed20c3c188860b046a12c41f2900081bf02b424b8361063612641848a8f150e037c26984d704fa2a7206fc31b015a12641848a4301be0d84543811f062e295424b8a8f03061b145218a5506460c9c38e8a9c8b4f1c8c3ab87ca86130c5c056849906122c6406f83611722047c24b8b990b4e2e9c2e594dd21b608d41f290f11f42448a2d3c317015a12641848b1901be0d845c8811f0ca219bc38e832328da1c942ee869321b6134c1f290f68613124c18445119f4e3ea486943098612125c056831f06c2126406f86510b4e2d4c5a58b370306519439787790a222d2c8ac959a8a23060c28845a78cde414438587130e1a3e743c786eb0e5e12bc08f8c2b030613cc61c90510e1a1cbc288c89b069d12bea36957d1a260c8c6228c2b25de4bfa184c497015a0c7c1b0849901be0c6c05781e50306124caca95ad2a1e404c44d8c0885a716943fd41e589262fea0a2c3250e3e434a06fc0ad06c20c7c06f849912d1037e0568497063e19bc0f280df0b4e25c206fc4990cde0c7c0568317063605140f282d31a32248c3f589450926254c21c83090e5e1de43df84af01be25fa257c66f09ae0c9c831868524de1432184c70d0eaa410c94c81b91a8e25da169c5a711f1079618f8497015a079424c897083cb0c5c18f80ad028a158c235849912461fac48783250b4a4b9c4bf863b05a650ea0a2c499126902b618f8317015a051418481e5095e14443578df91262166c92446af9c6a24ca288c361095e07940a28309015a144492483170b2616642cd86e50dde047c35746ef9bf22e3a372c31728522e72357c0010b260c5c3378df925ce0a545d085ff0bf2135c21585c30a1a37c43bb4511895e07941848145015a125c1b08317171a047c28885990b362e5c6fc8b948a232e34288864d053e19bc82890210e16180c7ce878f095a51ac18745119cce2e6a257c14506120a7c056849706c219bc828870b1f3a1e3c25786af0dca399c7f286030c5a) (ReplayFast.packedGroup 6 0x2f440638945177e060c8b6487d90fa047c691924d016e135452d4d2394be53e4722487d887223ac49d829f0c663d243d4875510fa1e6a690c0031ba6173434f860f0c220a5487d8693290e1f840bc91a08203000c18f869f1eba0a5408091ef0c22183c2e690fb0fc208f481586929a330c7c030938102c60f94964486986361a7c804862b0b9a21a414a85fd229e511a434c5cd0d3e21a41fd85f69a2f2f145eb8b6b179a345c530924d1c8a250405284d1063e0184002829502c609bc0dc811b046a360a68bc69f1c46250408f8183016e134c26a8bbb0c9a1a5c19191ad106e2b32673c0030fa21324219869f0b9a17f467384ed09d641da68ac5392795339e2e6869f0a4a422c349864f2365210621987898d3e173470c42e9964a2ca45858bf1164210e46738b2305d228d49268915063e018414a8ff70b26117a174c00310821a7c711831b122a060c2e687cf0b920ba45508635235a4ac4191878899cf1a7c21984c9201228d4673924d1229339e03081952aa613b46734ccf863213446c64921aa4221f62a3835285cb193c172427180c209c2438c29f06ad21be0fe93ba904f117c41385f690d3000c2e6869f0bee117c6e98d9d0b6e42ac425c61721f5209e001864f242e42ac349480f803a4c7a2dfc5390bba16fa3e9d5411f111ca60c180408847000c3f390910045057625f84e50c3a185c25a85b100dd04c631180d780060572063d4f1176501be272919a80db000c9ae406b8b9a5002022c2ff06c9010e26183f3225a12e47ac8453026101067dd8514800b000c0308cbb051a13448c68163124210bc1f6939e8007000c250884b09a6126403785cd24e9000e0358299000a12740014011917e11a2001c06b05fe001424990d10086001403580450082000c114806d03720042036c06b1b82077c21140478d561b82021d0d10086000c0528045008208c41148593037201b44138f470f521c347b28d23018e077c4384043800a01ac0228041000608a40dc80cf002301bc4079223281d00160238043000a01ac08683150e510016023806b0022001406b831903261ca6355836e808f0bfc0354043a1a201ac02280430082333c4378119094605f40c9800310d21f4c118859300da209c31a865b1f0a1ea4269870d008e44eca37880e80db01ac02280431a52488c03683230e5221f2667d0d100d601140208ccf000621a43e982291a2a06e470b880e9a2b01ac356831523cd333e356831920310b2666782c8808f011c0218e3a9a0318a48dd40c780d601140208293018d33ee21b91e499e313048a94ceb8cda17f2667c62108d121c643885c126dd21e60eb8fc08feb0c949fc8f4280d701ac17887f4907f0c7c13547f580d6000c3fa830510f11fd60358ccf0006209c3fa85ab008a010441f903890a706e4824483f80d6000c41387f5042a3b4a3fac00310e21fd431a8853000620fc43ac3250d7e021ca7747f58006214c02380450082164c2ca8875245a162c43e85c31f5606e40e0822d052a1fd2667c2f91a4532ee18f916490d71a8498a43458646422a063c1d7045101b60238045008622fc8a5406b80d6214c03683451976033c1a280a521a2010468a886b10de446c0638d1903063444042851490d734548688345014a000c24b8d4310d532ee0368345014a01ac8688d231976391468a4cbb90a6348c036806b21a232ec43783450006011c02180c909263464435818320b2390c2398e8099770d140528003091e21ac86c883e80db01ac868885302fa000c036804500860b64a2c83230006011c022834f24221cc42c987ab2826197c318887480db01b4413478989a6422a1a2c04300820462036c00321ce20fa035c06b0b5e462a035c5af00da01ac7c1834510a63e0c02380450006209c43e83290d4a1e2433486451c0621d251bc5292609213621b922a8f13011402194d88e9f496430e912c8847005417f8041008a127424f849300de488c0018d2321a2209c4389049250a06e4a2f87f4802b0bfc3148315199e37043a78fd50f92188430d861f0556005499f806d297601b4035903b290e0d1a00ac2ff0f92333c310861f062a1d3c51b884d06fe11a400a87890846105c94047898cda0bfc14c83670f123e2c2dc484d85fe1f2466786210c3e186c314828084f750f413d482f905e364c7998f368e9f0c54067874e850316dc2de8281297520be417884d1b112fc62e089b0946f0aa4667489d8746133444e46d1855e1b420d4c537035215724a8c33b19f5253ea03943d2431252e0bc9207067d24fe4b1895909b625ca499c66b0bed24860288d328efb4b8c3be8a80922737740a18e8691d31aac2fc48af9d3a01ec6f3489b848e36f2441c0ad04e52156a2d80af0571210e08f9336902b01941a148138c66545a408cf4508d11fee9888e008fd710ec5ba47e98c461f9e229845100451f661d981248f9f150411f85b88f930c6c6e24585859e1f9c2c247b580a632ea3cecacb15f20ecc571457da0f615f449247898cea0db46f6836e8efb2a4426d8a768ec34acc61f475789ae13545e0471f8a7e1504a6546fb9f121bc6981912c8dd3210c32d46e18c5242ba35ecf471e9a3a62359d1670b75144630b85b8895f3c4c8658ebe87730ee4a19410b821632aa232c4c90866071a22fc69f291110fe30d861f0b11071e20884650819)))) (q (q (ReplayFast.packedGroup 6 0x1ba46f3869f0dc202b426685cd1ba61f3c2e48fc10d9a0c245e78bc721ca2ef2184c27d22920c22366d20510e21ea43d984350e421cd423495c10c2e43ec1918faf0d9a51b2374c29f0d3e43243ea8de70dc2385c49e80ad127618cc7a4843b0dd2538c3d44e158d3e432448a8b230306379c3708b21015a37b458f4d938d3e432451a88eb1bce1b8452e80ad023e41da41ac4eb1069339e49c80b70d3e2c94530829f1b26339c37085cd1b7a2f341908bc50192124c5dd900f0c663d2421d84d5023637b43d487b10f3605f43b4877f0a4e056cab884010b6d364e34f80b7219242bc6c98493016d364e4a08bcd030642ac2698d9292731a7c05b8e1516d6170449c86e09c2b385485790cb016e43442e089db136236f424989d913ae439608f90eaa1a31a7c2669008a19738548578bcd164a060c86590d0a1b3081c08c50d1964a02dc6de8493178a047c7fd50cb816e033c34f831b27322f1408f9079028a2b32857c49d016d42ae5e69059177542962e685f6a12300042c9864d0d3e173490e867708be1a4c72091249c2b02dc84889410b823852848c69f1fb1423e17f952c802b033c00a5085887653d283ec0a30593374401141d1863611a41648449088e078c0e880228d37192c2ee869aa0f713e403b41218666048479b507794be296c8758a5ca0730e347d381b9014a4062818c70d0a9a0ad2817c103206540ae73982dea033463493e8cbaa01b40345324271863e09c20bac1750919403e7fd8bd68887187422143898c3a18841c4500d838227827ecc4cf0c523f627fbc6a31fed401e2f68704929f4c9c4a74ffb979a2eec8758bc49fef0a44750935290230a5465d4003800620423dac0030f6909ee001827a8fd3000c3f447e780061f9a3fdc0030ff51c7e001871e9fd7000ca404fc18006532a7ddc003200d33f60018cfc9f73000caa64fa9800641da7d0c00328810e0e00183829f3f000c9dc4099800602627c2c00322091f5e00187d6877b000c1de4f7d80064b527bdc0032149253e001894e9b1f000c6c74f6f8006403a3cac0030f293db6001948e99ff000c67f4d59800635627b2c003276d3d4600191189193000c4644f4d800653027a2c00328893cde001943c9e67000c8174ea78006403229dc0030a753a8600191089d2b000c74a44ef800613ba395c0030e553a7600193c49ce7000c9de4e6f80064cfa732c003224d398e00191f89cbf000c8d14cd78006335a72ec00322193956001907c9c87000c7b64e41800642aa71dc00321090a4600182909c73000c7b741d58006075203bc00300ed008e00180229c6b000c7a24e2d91a649344c34e178b26165497389429c2b1a7c711886911a5380610c85fc9be314fc9894deda6321dec31990e4816f489405b44e5886e18f429491e4816f02dc2728de7800617346e983f322ea36f4a9d823d2a7937160808dbd8b9a0fcc8ba9259036a185c6ddc27f21f513d67b9859089cb02dc27280030632131434f8dd30cee183c27a943d21f536b62e6869f21161a4c30c86170c9e12dc8c994869b27173434f908b0d260c8c32791ad1599350e5eb8bbb1056350a272c0b70d3e55fc03784a282bb18ac7ec406f8b9a1394037815d2116186432794872326529a6c8c3f3097136360018061231a33549c0900d02c536263198437054a36242a2854b23c9362631984370cb61ea43aa95210a8e3e026c1c34d046a0a248f74d29a0222882693c1b91aa124e618d89c2906b000c3e884330d3e13b48868e1c8fef16bc98d40b7a44a02da245c529064a4a3c39682e5869a021c1a74197a4f22b3205bc835016e122c5d740b7906a1fdc05b883506d6065c172893914b2558c659c5c1130d0b9600182f70d3e0b9400783150b9a17245ea8f7d058a032c05d853b01ae06aca434bd58c36187c1548ba9a1f63e2ca434a598b82234a49cca6110563fa20cbc8350fee02dc41a819710fb2f5c425c5c113c1065e21c869f1c46065c2e0898726824cec4ce419780061a7c26883190cee183c7ab8873032e1734a4390fb0d2616dc6938337084201da1b5cbf11649065e001869f0632134433b860f0866430c0cb8cb309da0a44a59836a906b02dc174c00310120a5c2e68d210ee63dec21783fb287a212c2db40b7816e2ebc174848b8b822752174c0b716c62c7408089391756047c5d98841175a060c4348a59202643ac191921d175102de1748ce710fa122c3fb8bd5106a1a7c2e088d313b6173408f80b709a61354349864d13ad345e1f28eb297ab1a7c5b58bcd1282047c05b84d309aa2eec326910a891721f424587f7978a17044ec448b85d221f46738bd508721a7c71184d10b8227843fb89db130e1734694829f1c8a275c052864d243a345c34986731a660d5c97b89df133a37d429c93cb0672122ca5d4d338aa2152c71b4bd580061a7c4398bd7179a17346948bbb0c9a4c9c90e869302f2134c83b845f0bfa16942158bd50c623e1a694c4391e9213543d487b10eaa1da43bf8d2386a60e44ab84d178006173434f86770c1e184487d8693290e16dc0bc827f08423a54750815e90fb339c1748d1710d2040443e8bc914ba493449e487d80061a7c2e68dd31a4221f414a85fd07f640042db8d9d047a185c6ac817921f521f633b80ad10fa291c5b4892716ca02bc08f8ffb07ca38e243ec87d14ca) (q (ReplayFast.packedGroup 6 0x2fc4a281832ab2051426c84d702362efc5e4844b295102fe06e80c717a202dc5ef8b6f16522b445eb80bf14ca034c5d985c113c243240e88bc9088a0fcc896939f083622920e8c4d7030a12f2069c32b0b822784268831f00c208e45e483f31d662f6c2458435086e403c89640bf81ba031c5e880b717be2dbc5948bd715a221ec05f8bb3099e034c2e089e103a20e941ce8e9d10f102fe18e832b10f617044f084d102ba018411c8bc907e602fc9cf85eb0bea1f3c2e48cbb03c6008a11cd05509ae046c77f84bc818f037411c8a65091a2ca424e89451766031c2308fe907222f241f9932c891b08e406e80b717be2ca419f8ad117ae0cac2e089e1091a323c28f448d886629943548b6f15a20654aa984d302224cac8c6900c847303745eb86a9023b170442089e081bb2fc411c8863158a047406e41a38b82068a237c4d7053a50ec3dd90310f7d068e9218986823b02dc7e487a90f4e1c8408e81a3065652dc6c9811f0dd2005485741a39f921ec43bf87a71e962c940d18b230b8226c49548b2128764564191817d2921068e26386290d5617047bc89b0823b3f243d3891519c612746c994b081bb2b14431863504722fc47e487a90f4e1c847a5871714b22d9c19582a519c63d3c6d982d109a640d472c80d9023a137424681a30c6a1704add85c50e0614a436b952108de0372246c7211cb208d481a85c3179a1ba4abb8bbb089637d428886b3091913767e487a90e42396411a9035023e046c15287a70e2e18d419582d119c6134c7a5850919ce137425f84b7086a1804a9044dd975617046c495bb09ba1dd43844ce78e1a2ebc374946f097e4d8c5304b6797e208e44318ac514b23f243d8877f0f521da43aa870d0d562c9458e946f146a17044d8917d1646490c5908acda1d2549c8ac4a59816e250448a832b19c63d3c2e18a5927362b342c98ce729612b362198d2e958b218c11c8bf1016e2cac5ec8acd15892c2e2e089e2959b18a435585c113c613347bc4ac5816e251c5ec86350d562ed432f87a90e1a1d54a378a6724862f2c490c439124124e618a94d6808b0664022486384722fc405b8ad3159a24e456280b710c62b4a562cbf1047202dc5698acd1272131c3148acd0b8248044ce493992022a843558ac512723f247fd87a90b821c344ce94431a5124e64808ac515421aac7e487a90b821c344ce944309924024510423997e202dc0a4823912723ed424e8fc91fbe2c2c3d487a70f661c846c98735296e52c408f8b6709e62f0a7dac0b7093a432a49cc0b715a62a844808ab32ae6060c24e8aca84732fc405b8149217618d4855865f0f521e9c390871721962c2c15290351cb2478416881a3218e24e45b185c11b1208e47da94bc96172c2c48a90cd1645432e4a38b711a722f4a855d0bb016e05248658fc91fbe1ea42698721215640d486389390236249c5b1811f16ce36242708b64a18f25045b5817f218d42ae8558b0aa19702dc5958bd9176a362424b8bc0a17702dc0a48ad3154224045598fdf2ae6134c0be818324fe2b2a857c32b1f921ea43908a5d292a4a1484e81b91c2a2762431cacd1ff64aa44314ffb95963f243d38f4b0c5e2b2426b8fb30b823e1c2e1899d085634ba70ac235295d2fc6a5180b7029238545f88ffb215e42ec49c8b691f92338c3d384d71b262d9a5dcc57f09ae136c5dc50bb893a2fc2857c0b7029238545f88ffb215e2c8c8948493163d42be5858fdf09a642ae863907782fa49fa7fdc0b716562f645b884cf1e8e439c3d4817d0e4252dc064811b02be41fc18e89e3250a299a5f8ce150c6a02dc0a48ffb17e241dc49c8b6919c6197c89484d309ae1ea45b28b670e4213149059170a12313148b8507797e202dc0a48e151ff6065470b8ce2a01f134c72b4bf1816e052470a8ffb164a2c745858bf1298a28d48638e4502fa02948c64ffb816e2cac5ec8b711e8e439c3d4817d0e421704a5b89e302360c7c7b5c06109a2058270ac0b702920cfc5698acd15422acc70a81950b82267428f918d0222323a70bc4d324fd3856565958b0dfe44a42698ac9158e0fcc9e04d9386563d2c3c78fb709a652dc08d87e29b03131c9004d198d5a479a673d0570f521c845e2d0351cb224f608d8235295924e67a390e70f661cd444cc08720c5210626490088fab134468c46e9a30e2f12366c3ab06fe3daa0a4c149156605249918b0a82930524192889915a513d627a90da86ab43ec19a83370c5213341aa8d58816f489405b456b8b9a20d493a40b7816e2f5c49e884a816f1b3434f80b70dd217042b589391b7a27622b5c6cd0dd2170405b869f28fe2104314893d136213349a0811f0ad626744c38ce713b643ac3ea89d699cf17349ab493d8d9a02dc34f8939862e1b82438c323211d210617488d28dd31b3434f80b70c522c9485786e914c251fc4a084cd2682379c5668bc5023e3fec3ead21d21220c8c3c546e98d9a005405b46cd8d9a2f5c34f80b7165242bc5e886e914ca0a7c2e089e121921b846f38945015a2f245df8309087651c45ed876b0a523602374c6cd17ae170443489e08d9b1a7c05b86cd16d62c2c2e086e113860c7c05688411bce249c5b28b6906122d9ca388b6d21761daa366c939016e339c2e090af0d9a261c4d88dbd053e276424989d7061210ec1ab89de8d9b1a7c8648d931c2a) (ReplayFast.packedGroup 6 0x415642085c30d7940c64cf85c115b540362e088cc9b0b18cc31a8ae69aef02bc2444cdba4be4de20eac44903a908de11b8cdb1aee0f4c6c25009a79a35841e88f008bab170c2ea4ffb8c5e1a027ecca7320922b7a7e6d049130d3ed61fc85fa9a3f1f9c09790de8e3302bc38c48278d523f323cac59b01b90ea6315831d1ea50e862c992e681331f5c04c41ff80e24b6206dc0db03fe347c32786270002164c1d4882707424ab473987951c6a3f040738623285e028c2ab833b19e23cd409a4f7d863e443a68fc1ff1a3e1a840ae864f000236cc86180769a3f347c7bcc6590945209e41385d91b660bc432780010b26157430f80771afb0cec6be4f51806a00e40b24eff9d2a0592732c53124520df496748278d3e00042c9882682ef05dc1714df388ca17fa68fcd1f01b536ce19c85db289d347e32a86270002164c29990f32172353c68f92ad1b323db41c082809b3307840e780228a6f14d429b80c29b1b0c8489f41ff81b6164ca1480db03fe19649bc85930d52189c7e684c9053243cc89881df064136260c781189a9f189c29993ae9a8f28f41938a4e9a8703ac16c47958c4e00042c98f510f2a156a694c0231ea215861cf855a877b15841cf8e6483ff196406d81ff077a128a614c4d5188520a666880010b261ba69cd91031f7243ba2a5c4d91f8d0ef6000859307420e8c44e855b0a6e3f020ffc49301b607fc1de865926f200042c9854b073e0e9c73992ad26020bc401181fb226a113c374937f272d1ba68b38f5f26a2486c2fb82950cda071a2a5c0db0b2642e2232c42f00ed0ef62c990b9074e0e7c2c98465085e1d9a0ffc65901b638c46a383bd007a14c432980010b26128c1d092cf03fe21ea26ec073033511960008e7305da03bc89a8fbb08b9036e2a580da82bb193c19d84ed0d2d03fe7e487b30e6a1ea43908327292a3b3483140db81b6127426e40db89ba1aa441486e91852224407f8599175e2eec23284cb02ba10dc2cc82cd14c23d243d3875f1c8a02c405480db28aa2c92232c6e901fe16645d78c2909ba19642328d4281ff30a441480ff0dd2339c26e85931892306c6a78f490f4e3d2c6944d4f97fe25d46a78a9308cb20dc35984649a5318bc35488411f9a10cc2e182890cfe4d847974ce7973a16645b546e9905216542cd8bb118521ba45de4465886611941f8806307563d9a614c49709bb13742a5c69f0002164c2e6882689bb152c614854b19ce13742cc8bd899cf339c26e85990a962fb45924ce789ba16642a580ff16d530a626e8599179913762a5882916ae152c4148c4909ba20a407f8b9d18760c9c8948493183513762a5882901fe2e746248c3b064e18bc5ff84dd152633144ba81832b8a46148c48c2f09a647fc60d44dd973a0c9c15891c309ba1bfc8948fdf023630bc60d84d321212f3e26c818323092c9e2e089f88a9720a42ca859b17ba20a42cd8595179e03fc5b68b27064e44a45de84931762152c043957297e3015c1374b67932249344f540ffa4d21aac2c980ff065e0cc414c8b6697b73664456c10d26c903fe93482990f460bb42c98365115a537c14280fe96cf17fc0008f32915b00042c98f3311592b162cc8c4894b31d84613418983120da2456c6ab21260d9a452c5cb0bed21ee3148e351ec921e68aa87be81ab39042fb40c381aa030a2c5c50502e612ea2c4c58b0b121094a244863881a4e0c208484b8866550499648418d5249ea3bac62f09ae3e1a2ebc66d0bf1175614485f8887f00f497a43bd83fa194c000859301de0bc498083bd273a175421f804d0ba6175c1179385007204622eac2eb0b260a6426f8df3005e07f432980010a5e1dd43d187d7065e175403b48298b261eae32981fd197d1dd617881fd0ca600042c9904f2a560b6421f842701d6175c03b454b869a1cbc39887550f56152c9a347098b82274a381c4db24a51ba67a487a90eaa152c7c040c38186008a2b2c65303fa0bc4297862b0d663df2297c2af285514b6821918f20c5036e2b2852f0a5a22b435b8f7501b51b5e060800288bb0cc403b42b9886e02bc15c845c8d67077461446879ce61fea288d3bb09eb06c4a6a44dd952649344ba448d9d324a7c9ad448b886632ec9cf8cd5007a337204cc099255508e617f8d1883a313446c641a38b8606e47d5411d816e03745ef8bd715a22ca405f81d1128a04745e881a30916078e195943b09ae047c9f041a381ba02dc5ef8bd715a22ca405f81d1128a04745e88bb30346299419582a504722f2405b8bdf06562ecc4148bbf089651bc3858f4b2a163eda0d1c32b054a08e45e486ab0562068c3559010823b02dc5ef8bd7165204744a281e309172f24954884a83c70cac08f848f266e2efa08ec9451766212c0f18bc9097e0c5c35586770c22183c309811d14ca0a94195863b28de1c2c38a8f4b0e2e1e3c168903503d6046c27084b7177e134c21b94270d0e2f6c2e184f4823b1aac08e41e3854a18ec08f8439206a1c8c39287810eda14a40f190e283a302fc06e8ad1165207445e880b717be2f5c2458a6510960a5c05b8bdf065647bc65d82350372426a245c6ab09163f645d9448b854a0cac11c8bc9098a057211cc63b2876135c21c87bf23aa1da42948e0f03c7345c5ed41d1817e034e18c94f2818f10e499c9050817f03745948ad1016e2f7c5b780c717a2))) (q (ReplayFast.packedGroup 6 0x112406182c70c460734737852716be39fc2d8885b020633dc051485b8232435c072885b204e0a3c23281c690b713f40dc83910b260824736842b080e179c42d916d26ce25ec17e8f2aa2db1ea43d787850e8a154c1ed910592b60ecc4ba4e6d89fa380473685c305fa0d1c97483412522307c2e089fc8b630fe42d88e00a1ab03dc9838118a1430b0c18d8e6a9e4f50d47934e8f9bc601ec747506783be33e430f82c6a0b7077c76950278bf2552c23d4f2d9e5a35a41e88f149e5b0f5c1e48d6a9e4b3c948504f27889211a2792c3ab0c2e339a73fc3f3225a347c9f981c69cdb0b147928f1f043e0f347944aa5954a37a23ecc57d029221fc3ec88509a2334447368e7e9d974fb41144ec580ea45e26bacf2d1e460f446ba4e9f8ad2159c7624de99bd23a7c78a83d31e3937a67908ecb1e4d35ce29f8ce7a2fe175a5cdcb5517360c9457e4aa5843e027243fc87f23920cac5528b0e86df2f745ef8595088d0d1e1b78346904b339c4124d498cfe15fc52c8de90b2e14a42a94ce787b236546c3489397f6224c5f984d718111af62cc859b19ce312435e8afe95472ff45f592d717e9224e5fd895316fa3024aac8adc8a7735cc79383cf1e410b166b88f1f079e3c92161c2c31a92075c14a82c522f60aa43e48d4b047a3acc100810f0451103e29f8e528597224c9c7832706522a8a162c1dd238109de1198277045d0b0e16181dd03be0734813862b1cd6352c729861f0c2e14fc16293a30a76014c02780670b76103c10085e70bda505a161c2cb0586188430d861f019618ac6a582809c0338042fb5027819e0b1430f94a503ba07346a58e529e2f19147e74f078c3a539c71a4edb989a310426c8c209d970f1c78d4e9f879a0f2478b4e6d87963a021e0c3c12436459c03a8cb89cd716946fa85391d66172c74f4e53a79216da6e0c01f09820fdca8a4d8f80e2090c6fa85b9040243541144bdb8b7206c41144939a0ce30ca2ebc3f10b7905a60b484b684773ca47298ecb1cda08ec76d436f9bd230dc26a8c22868f37a462143159ede16da17ed3b5233a53b426a8c2485eb2814084c5c11861005617a9365002a0c5408482fd05950a0e0c9836e802b0c5417a80150532346200acbdb002909ee35585d6802b0c5435582f505320dbc00a827b05060d9c0b588e91b8244146c785c884f70bd413d4283862a542213dce6b0505005673586ab24860bd400a831526ca24e40b58f0704f6409c2814283a6ca0a6449c85a5033e05ac1188283068d3ee67258eef059e3aea783c10d058a188430d905a991717fc2fc842f050e428c6458076813b3c1c04e83cb07aa3c72783cf171ad20f3c78a4edda2ce486c8974237881a459c11b4ed5803e0eaa04ecd6b078e35ba00ac01501393b060b583468dd31ba466842fd843e0bf26a5c05507e244125dccbb90ad215b47834bb99d6e159c76048ad9ee645c21b4cead049a3b5217bc5b90b76015406b403b80760eaa04ec31505ee2ee404e8d4b05fb0bdc3558315042e45b41b783671faa063473582fd0bf60a1c750834685fb3ee48a3409d977222b417b86ab062a0b1430d82fd2a0a0bdc18a809d06d11ba640486e89a970b2c084900297730c54a7985af094520be76f8edd0796352a1c7d1b9071d1d5e329904e8aff2ee42bf875717a50276162809d023108de11b882ea2fb08149675177983a30c426d8c4aa01340248bb5171a47645c49388d60a2ef359478683cf1e091e1e3c38752a2e348fc1e38d5aa04f01d4813516f809e01542074897912e3c2a8b6c10923b10bee32282fb258d45ae219883519951f5e1f78e7282df05bc3eb8f64a2d302dc53351658c9e518a8a9c64f03fa09f42e985a50b1144eeabe958f20a144d655a92dd11fe196c05787a90eaa2ad47ed8ab6a2670a1434a5127a0862a9a39ec25706a1075639e80cf03a924863aa89208fab06e441147cb8f960d4c05287d4994f014c0278ca704dd1b7e36f8076a24b3f1c8998d12a02b0c94869813d29dd1fae7d485fc8a6f4d643f543838706077c30f8cf883ab0e8c29b841f03aa0f82236c7b10efe1ebc3a2850d08da0f6a259c4b302e6405288dccd50e564e7a711c69f1c45351e6a38a90a0f713ec83d51198796359288bc69f0bf9443e05b8bb484ef09dc100510d8b822682885c69f21913e7e1d18cee8a6f44e439e853710453d36219926a97b30bb47a64005863e00122b0c6392af1006600c8f9e8a6b10cc7b343ef89860fba223c0b717b10576350815c85af14d42b0409d85ae027220fc44726850e161c2841e9e9b1aac7a651098b3e557a67ec44b19f9092614482489f3f002c7cf4e9d8b4256a48244e9b80be3a6a27ccf211ae60f2c78d44498c4211242238e6f058d09ee27c827a902b019c40a40c38c424d0c15480c31ba23a723f5c7eb16e5441617c8e9d22091f561c887d4a20b14ec00e806c84f7193413d51038cde09aa6e0c1dd019637020a3c11b028d43fe18b8293047143de03884fea1cb493448550d18c6618d457250cb8f963f6c6094a59a2ee29623d6c4fb0f59431e39a94d2a17718d43188afea0eb410c1c68aaa957f0c7c02d8e9a90a3214455f4d858c6236126f4d07509ae37a2857c0db1606165458350ab8d5e4e32474c299046608c424a828511d1426e2698f84a12317044cc45d78bae0db42ff8fb906dd) (q (ReplayFast.packedGroup 6 0x12741634cc7851247d2278c4c309e219da5edcdbb01c52ea674a94228fbb350462540e38d3e173407190fa8f9303aca1742c78f922f543ee82c68bc716f42db85e323692e6e3d68fa8827f36a409f8caa955b0804a989132954b13b419e4aa38d3e4714665493d82d61a5a459c5cd222d22c62e6869f0bfa22461fe85b690d34fa409c81730d31216e09a817102e61a5a3d5c21322e1004e009883710d2103a297c5cd0d3e43eca4394cf0d25038e85886928027416c009406d82163812009c2f900da16942e580e3033e1eac00942a988ca103207cc8bf0146554416c406d81f207740e682a900da036c17c8015198a1154448885b019e12742668fd51e4e19bc2df865b0f521ebc3d387850f1a3d2c459893d0ba214bc3a688b129cd14be073852f2842504249ece0107f2394c2dd8f8b1c0d22ce1c8866f037207ac1018209036e424c2e183f91a92394c29385530ae6312242dc2a900da03e417c8659017707740e6801510b6224c16080bb1a961d3472988b1902a381a449cfd50cea006c3a680e70a5e504416c861702e23e2c447cf7b0b71216e22a87db8406082441384a288ab0a9c00a888f1b9203bc22a81fb0176113c37ad09901451ace0979080836f080c80540f980da42f433a82f9227a029415386f50552036c00a862b0d66033c05d80f908aa224400d80d70e9a07dc0db8241006610ac2328063086603ac79282d90826196c19183e50f521d543ed87bb27222964941857e8fb7432c55140338cea00cc79284148037006c1d594348e9b035c673802288ab1acc15380150c56223c6e4881503ee035c3fd43f78a0e390c6a1438b821a332a07cc3b901ae1d3430c87db07ee0fd401181f7036e09041c582d901f203ac7d48228871742649bf84b6855301b415382f90c56193c2e6869f1ba643ec34982a9039a0774700838b1c82117c104852e85530be403681b5a17a19d489e864f21f6374c2e68db3054e005431586b3019e02ec17b838b036252e40da80211fde0aa422a406d881e1a7c2e682f910b601b40678bd5058e07347008dbd1035216e20780151ba61a7c2e682f90c56193499392190f5a1a4c7d4833d08be17f413f8e230b92331c80083fb0cee0ce410f8e6f05824f0a19cc40f0b9a486400a869f0f5a0cf413f94870a820ce2036c40f05f201b432c87dd8fba103a40dc69f0b9a10cc217881b290e185c87d94d10d25206e8da8f8b00e21fa627f908a8fbb173434f8e0109ef10cc25142a99ba636b41fa84f700ed01b69bb8dd30b9a0ce4005801d00420aa417b806d058e06c433a810f045208bc01985f300b2105219cc5cd06720b1c065810f01760bdc0d88eca8673186c30f8ba885b7193c19c81fb05b51d363f481f7116206da1c5c0d700460e2c2db85bd0bc6090a2dfc0fb088a370401184c10926127473f45918c6618c460d40998132394a27ac64b0bba14e473d886b09ea1e4c2768591067a3dcc13f85be8d7b434c49e8f428ca3192c2ee90db1ee634522d8c4331036210227cc5292a41121610e821508bd11262e089aa881f0be400943c197362ab46834383995a27121b9cceb08190c763e291be85f74f7c9aa872f0b861c84714948a858704b406b42bf89a6170c3a742bd8b8227c2155d1670f7216da0fccb5f0a7503a603a820081873dcc86d4099803a5452009c01301321f441c140998586004c33a831d0636030c04c802d009a10cc7b38cdd038d02fe8dc8dfd0bed026616180c30026128485080990cae005419f80bf06362d7c219831b0c560bf404e80e901ee077415e8f2481d318ac15f93a28133125c009408d9ef61faa009c0991f9e186c07482c703ba073400a82c3063a0c6c33782fb1ec2030c24c8b5f0c2e16bc19f862b05fa05043f782751e4a3dfc10085b903f23a8c673857f00463c647158f1f1d8e3b64794808d00560dcc2b6801283f337a403185ed204e044c0fc82ab07923baa155ce8b00f6377a074c2c3063a0c6c337809905f6030c2d78675058202ec065810f04ee409c117806300323d0417b85ed0829026600a82c3063a0c6c061809920ce2d7c05f833f0cea19bc3158e6b05fa03dc0e681dd057a3c94a1a8aa500c6104c66f83f1004603a410f82170bf2170c05f833f02260aac44983c112ee2d645808c4b1862078c61e43c1872e3b9c0438e8885571af40fccde300fa3ba2074c4a301d2113c9e180a31ec63a9a07bc62b058e188430d861f05520aac67394e70502008c1f6804d1b1e3ea41148f412806080204cc10f05860b0404c80f70b564ab413b40f7802a0b0c18d80c305820f0406580bb057e0cfc33a862b017e3c94a1a80f70945026616180c30582032c05d82bf0cea18ac2d2874d045e07e42518651274650d404c43c19da62d7a17ed167078208ee010840e81ef035c2428f2d013a13e42f385f317b5030e24f849d0586033c8338493002a0cfc18d831d0cde16c406182c7043e085c10385f90bfe107417e805100a6019400080f701f64c1c27f8b5f0476369c45987dc85fb033c16186750926428433785b1002a0c7406182c7043e085c2fc85c3039a3c9c18d802d20ce02fc1d2841f067e1124737811316be3a3c73f84fd0d7a0bf4746807b1bc1030e30f94e7018516c600a82c3019e419c05f86751e4e0e9420f8493067e0c6c18e866f0c5642849b4865721aa) (ReplayFast.packedGroup 6 0x22a650589a513ea42144ff43599ae6237c2a1884d0c6a170432e90230f5e15443a2829919960bfc24980dd14320f0c4fe83b311520f7a153c49d03bd06460ef8191054e379c1aa864d0b82232c4c1898d023e22c2153c8df06b1064600788df03210a4670288e2832306441ac41df91be077c148800f11be150c4c086351c521704702894f0ca212fc32d89b3054e1ea2714c8df1bce1704702d24d13e126062e08ac4909b17044d6429191be003c148863506b2253c32885c110990d662e08996852317044c041dfa01a381431a85c10cba233c46a88d912421ea20c8c4330522077c0c883591fed0a4693f84330992077c5ed84eb0521388e21987d387e61f4a702c5c11bce238a700c5c32501206e7d9881b23e137c648d9325122d237e00988de9b5b23344d2899f159a268a46fcccb11bd2b1646684bf133d237e46f8dad158a1aac18b8dcd0dc20a5c6d690570f4e3d2c3d487550e421c341a48df1204606e42a894af046a3964278886f165e51bc48d4df1a0ae1e9c7a58de910de15dc25f8ad89bd32b5c9268906958b1aac18b8dcd0dc20a5c82b87a71e962b14536886f14d52b1635583171b9a0a5c82b87a71e961ea43aa87850cf22b144378de3a64a297a562c317150a297429483970aa606e4a55933d158a52ba6e6cfa50c2618446e048df8b821aac6d690570f4e3d2c3d4870d0c5e0a6446f8dcd1bc6408c14e946f0a921e6c21a8de91be2124c700886f087627d2700c9ff136e55dc4f94df193ce21bc4f44de98d56415c3d487210cf252a4896811b02e640d428284931365378e3558679134a49344cf886f13460fcc22291112952377e0b984930a09373614c86ab20ae1e9c7a587a90eaa26044c7898710de26346e68435088a4a644c44dcda0ae1ea439094a9023640d44c148df85321aac6d690570f4e3d2c3d4872111b6237c46688cb0a524a3c437843511b252a408d9035119d37262228dc1a4b244b42e193a69b5b1f4421992810b8636b470b87a49b77060c82f4db589b2255a6d6c1911ef5369e2d286e89b370f948f84d8f89a636061919164839b07346fa4d7d8f521ecc38687210e6a44ea6a5c7a70f663d2c39a86810baa0d326a4ce6924a2418a6a1c0ad06411e4e2e687929a830cec7d44d1f815e0aec2a88fca9a3314e47b24d15846a4e4a34dc4d306461a6a683c01314c533ae2939478911f01c413f888e99cf2d1c6788b3084b309640a54cdd892627da665c5a529312b1611e8ec08a3b0e5c931443190121ab469784311e6e1a6428e949082431dcc218812086df19641b7859b15892f6e350943e97ab13248b5485b8012216a0e8c31f03a1175e29f85d6965b179ca494aa5883e41f24f6d2df1dfd1ef600987bc93d700a46da485b80ca347a1aacdd306a9108e42d84228b4f02bc2d349938c7255aa4c5d2031971252e17f95749163263c4c590eb131921364c089831326262c4c482a50a522132449c6291b0121be7d9926d0ee921ae2e18dcc90b7014402a84b8906f1df492944e389c60fd4888481b8b8651e23fbc7f716e5205689d894c8fef1ecc39a87a90e421c345f58a69129244ec59647db887651523abc3531f0229d425f89568c832ce45398bf5216a25522eed53f14ad174e18c82ed050516fe17590ee89f30a6427c4589823203bc25145058a0a4fcc21485fc8acb0bb468c44f98332366a278cb4706a62cc2274d3c713d112fe05784e91c7e196a22ac5cd2915103e1c893fc87171ab47fb943f09da401a0c7c4ed031e14921c4c87f02920ecc428434582e601da1a1c18f1ef50ce620e81c6861727944f389d513da3cf421d8fd708563ffa17cc4bf096d0b9e612895f1686078c57442dba2ce486c2dd42c7883a106c34c42a793d6279c4f692a109f1077e2e6877283bb18d415291d683ab0a3413f826f081217f20e6c2350ee105160c18144838b2adca388a9e81f310ec99840f781ee2ba431e8b0481ef18fc3208c2081d730f44bb8183173d033e7e3818309a60d141a740bb8b9a40042db861717b500ce0e287e28027004c05d904b081e00cc00940bb8026005431580bb019e004c07585a510dd03ae009864b002a169413e871d0ba64f5c2c440cf881e0a9c32981fd250e1d5c07588150686159403a82870711032e35085dd29ba4824435823d154902ee00982e7081e00ce00a85a50e3a1a7c2e9894b226e0cf2009c01324f2004c3fb840e8027004c0198cc5081d00ce711801381ee103c22a801301ee103c17388370066077c05d4033819e004c07b840f106e0a9c31590bd1da6032c27b8032819f004c07b840f05ce20dc89e9067039a07743ed88928027033c07b840f05ce20dc89e81cd03ba16fc07b840f05ce44f40e681dd1e0e075441b82a7002603e4185874c81f34204073813502ce436407c41d7a7fe2f7a07bc2f901ee075c18d917b052a187c4588272836b1a7c2e68dd308ca1faa07bc2f9036a03da160c64f1af906d615382db0c9e43ec19d81b50d3e17346e984651c0103de34f82f90c560b1c27880f7002a19345ed869f0c5617340719001051e17f41fd926105820ce207bc2f9058e193434f885b002a19345ed862b01ee374c5ea8df1290e39bc30e940a858f0b1c2518dbd05f2033c34f80f70b9a073440d8e00858f0be43e8843309921a7c163838b09da13ac7d48e1c858f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f40c1853f0c6a408c14e94ef0cba152419287a90f362d34390849308761e4a29fc18315ea2ac46f6811f0a7e404a2bec00f0afa24440c294ee89e32e4c56189371636047c875853f0f150d6657e83c112e62d541ac8c2c88df003c31790570f4e1ec47a5877f08de13c49d288df0afa1eec89484d70926255a278d0570f621dfc3d38f4b001e13c42ee864122b202243ba4641962255dc2498b808bbb415c3d4876927b62ae454f87bb28e214fe249887e89e315f4496943b11fd11be82b87b30e6a003c1e082e516262aec4978b8d06b3047c3c542a799d219743d987350f4e3d2c3d487210a7e0a9c1ac8a89148a23ec3728a3086b32334279940d1b750a9e54083c1145223cca948a3c84cf0a44034800f09e2204c32e87a90e421d5446482670c820a9c2ee8359110a553c59c4267801e204c32e87b30e6a099c46a89251f5e11bc894877512ad235640983c126fa1eec7f29391015e24fa464c00f102619743d8877f0f521c843be853f11ca235454844f1801e0a44034803b124213c43208635110a1974ac1953f0f521ecc192878b054e1cd472444f1815a003c13384f1124a11bc4644925859649342be446fa0ae1ecc39a87bb0a160d3a133d0570f521c34007826708de249426b924d0afa1eea492cabb28de24ba237c2cb16ee11bc55a4921801e01a41488ce90cba1ea4390853f12422a445448a4511f61bbc518492180d20a44472cce9001e19743d487210a7e1e9c7a593a50f621dfc4728a8114da28a44908a3c91cb233446fcdbb0cfa3f1a466c57d11ca50ec47848c98a86037482b87a90e1a1d5446490570f621dfc3d48755015a13c428a8775030637a4adc8df089e3415c3d987350f521d54386937d056a34cc0dc8d4909e123260078267264a1dd45bb4069801e0a4401d8543098601a41f98eb325d219743d487b10dce1c843bf88c9088a4444a5480dd09a6046c0b987f727e63dec20885bb00ae08d446690f111be2c6c49290ed16a9237e3dd83c1085a4a72466c8cd1522295c46acfc711f523363dd938d078243b42be48c980760a447bc87f787e6130c034844b24264234896817311923decad545dd96fe17747ed8b8a8fd73a6415f8ccc85231274148479390fe2d14a9489608eaf14a49754291807613a4974803b09d20a42246c65d0f4e1ea40078537091a44d481185510a924dca29fd0ab14ad13a621986a90b963862148c497001e1aa4219803b025e19740c887b30e6a1e9c3af8f4b0f521d54264854301ba0a4499282cb0fee10ec246834d069e0a240be85fd0a4a170c26992d11fae301a246cb7b29ea2ad2148c65d0f661cd43d38f4b0f521c84386800f04ce0a44246835917e90a4657a8aa72276241a133cb75157251bc49641918f661cd43d38f4b0f521d540c88267264a299c510848d148d099e3d987350f4e3d2c5398a49091a288a0c8c7b30e6a1e9c7a58a89144e1234526412f8fa210cc35484c907e6077c7c48411006e099c13185fd295a3e840978f7a8077003c148869f11be00ec1488de70a8602dc2e086610f521d540378ac5204618d42a180b70cc21ea43aa806f1ba617342a8854909d23f840c887572542279a0c8c69f0c9a4c9c3d6869309a63e1c21587ea80df2624992898c80770a44007803b0642340201dc291001e1e4c1c1819100de150c2e085cd10821e4c05b865b0f521ebc3d387550e8a1d7c01d43839ba6067a148c00f109a0e0c32e87b10efe0a442e08a0f11c6274c0c189e308a310b428a42918522003c42683830b8214fc007865d0f661cd43d8877f119a114446a88f7a6b6021c8f548d59392272c0c09158919b2694466899b257e268a29fc445225a134c4cc87ba88a3234446d88d911960ca423742918522003c42683830cba1ecc39a87b10efe1ea43b487550b8211446d6853f138a27a495288d48a7f38b429f8329195914fe1cb9325195a13a46dd88d888a3150c26183f311ee3e242088037075614fc2288dc091ef003c2a1832116be37343dd85eb11df134c3a7484d8c5e18d442643838706003c6c648df86421b82458c8df1162267246fc8df091a27244e793ad138d237e4d189a9275a26821c1c4330d52237c1c188e78b4a229246fc4330d52003c32e87a70f663d2c39a85c1133a278c458c48d13850e0e00788b10cba0a443d488df0eaa170442088270b860a243d284d324fe05f4797838285231704148899691bf415c3d3875f0f5e1d143d487550b821f442a184970076170c3d284d306170d0c93f403b8fa210cc35484c90b9217f42d883c3044a45c40e3839100760fb43ab8fa90616040c6c448b1886613241f981c6801f003c1aac59b0a860372007c013001d0ba632e87a90b8227c44d689c11242281a0c8c6330c6a4432007c1910c52003c2668d4c8323003c0c882e9062e1aac40481df11be190431a83548c83244425f8ade86ab237c32e87a906aa0d6625f82a686ab1c8438693a10c8206e470a42a7924a2554488892112d5077e26183f31f4a184c30884b521be49640b98f7a8323003c18b88df0d560ba46748a3114e619743d48a450e420a944908a891f4a184c30894a91d46046c11a831281f3239c47288f111ee23bc15280f8801f077c0c882a7001e0d641aa85cd0c32185c31685b707da3cdc84584d30b824a0421583f907c202947c390211371) (ReplayFast.packedGroup 6 0x64607381c919ee046201fc05f019a0e9401f418b873a17241f8838e82bf008c44790990391055634f85cd1c3a43ec349817908c9037631087fa80d3014cad74027801e009c030831f09a2150c0098295194e32ec8f7823d00d210bc06e859b02aa3a5429f89ec82ab425410e8c8d00df01f46334069804e003c03082951976072c0dc91ef157e004c18f84d10a8633549cf911b07220f941f983f10b6a17ec2c985a50cc24a5c3d480c10f0a1da40b185530236181c30485290962492c54240278a861e5415f80271cd610cc32c80690cc21ec43bf87a90e42003c268806f07720fcc0aa815f0ba23dec277938b088a128a0afc3f309a20ee492c8cb90b7618741478f4121be04b406b805d087e337a0aac3f3086610ac2a185e724b21d3c2dd861d09a608d486f811b0b822d7c2868311137101be01382bf1cd601a419f84330cc21e9c009815f00de124c27e815503f204547468f29044e02046b8406f857e009c2a180dd086619843d48755109a0ba42e0846f0bba4c9465695b9134501a615f8169004e02ec1fe8dbd07f210cc2a180b70b9a1a7c217842b001e196479a806f00d21eb425141698c321874297406f8cc21ebc3a287a90eaa1c3400985c100de11bc821855107c601e40418dce82ab0afc19f87a709fa07e40af8ef080d336f48d2921d0fd1009e0078543004e1aa43e880690b26166c2ca8841285a061c45285c30b9e3e14269814d215e28649428d0680ab062c02a40699cd6009c0078195057e1344354955302aa213432d87b30e6a1e9c3af8f4b0f521d5424b849d0a8635cc06e87d30b8211bc458870900d226b20aac6a91c3a2f6c275828f0369009e2a18795001e009c95a80130cb2150c0648493083e05540c386610f4e39ac1e18657032205a427e81f91e723cec08b8d9501b9064632c86610f4e003c32b816909fa07e478841878d3e42920aac027001e032424992b50c52134432c85430b4a055432b8191030e015433b85f102d2045433087a7002613f40fc8f0b01163b8a0c8c5a50cb2009c00784930a860afc06481550cae19843d3841f07864ad4009833f01ba05a427e819102be07e411382c483f31df42e084f1277d05a631484d107720fcc222938b05020b0c0b4419189fa0afc33087a7067e057c73e8ef11dde1df428585c11151057e15f909082ab1a7c70e85cd1ba602dc1478225044632e437283ed08022ea204ec03107550236386872106b1009e0078027030e0154735809c80ab19bc0aa8def00aa0fb4046409d8cb2003c251879f022604340c384d125be0274004805d176e37bc1f98138813b3dec2e4800f09a2150c1d594310139009e2a18795004e057c08b8e8701123c320afc027057e1964251879f0a86057c33788a505fa0cfc0fc80dc82bf1964251800f0a86031443a879f1cd620d2013c2bf0cb2128c3cf86610f4e3d2c42685430b4a0644113804d044a043c08280270cde17f46b985c307563e241748b5f1aa5009e00784d10a86009c0af835d080208ec1d5435d801e13447c48cf522ce1b6c1ae86770bca0afc4268543067e037417485c11b8e0e5c2ee41918b4a0afc32c84a30f3e19843d487550e42004c0078543115a19bc6b982fd01ba02741d5805d287237bc08d83f3032217045af946d08dd22b600780c50b4a1964251879f0a8620d443acd73075520d60078cf522ce027615f8543067e2d7c04e80dc8f3f1a7c70e85cd264e374c5cd479389a2017469e4707847a47ba372c8ad19e91b8e2db87b50b791ae60e581d90dae3faa357c10f02264632345c629088a0fcc06894a9225a04b406b92590d160a02320d1df1ac9108e262873f084517764f4899f1366338c19584d704ce279a20ec07507da32e41f6841d19e904c671a81308afb022c0418d608a7f0444743807b1bb90316062933489e34224454448d99be04e2237c9b3264a26da141c31905fe0a0a1acd051266651b21aac337066a1aac79b8d590c2e1f8219ec5c113650afea51800e854f047c87442918d560c5c0ef426786820afc3dd400f8026003a0e2c11f224503e6790856f1d91003e1aa800e80d318d443a403b810e1afa007c00f00d2379c34f85cd007634841228267067a0c246c280f9052219743d487b10f661c343bf8735038a0a9c14e8fa72046070c0de80cf0cba1e9c38b87a90e420d642a4879b012610ec22089190d723d0ca2687072b750d6648d8f4321a65134add80910dc50a9e6f383091b0a173434f82910cba1ecc39a87b10efe1e9c06788fd120a241c486843b054d07160078de704ce348419e83091b0a173434f82910cba1ec43bf87a90ed21c3424684cd038a0a7481185490f360a547e88e1d08560fe428684d31b39071655c81c511fd0a466c2800f26fa0a4432e8fe50f521e9c390835908de40545a38b3d210a2d42237c96312de42144ac435995522be496d82a78a525152148cb13157624bc5c68b971706047c294843b0f3e3e5c3b684d309620f946ce40f9801e01a46f3803b04ce348419e83091b0a0a44153865d0f521ec43d980f90efe1cd4067433d8d3e1734056921d0f5a49840ea833c854f293450f86af146618d4875865d14961ea490e87212a490a465408a2911e6293c51e8635023e19747cd90d284cf1a7c5ea88350866422c8d88e1c80d3003c1488069054e099c237835909e2)) (q (ReplayFast.packedGroup 6 0x16542cc8a608217004c17f820504220bc4879862f0cba1e9c38b81eb004e2944515944d147d01b6085806c83df0eb42b38225041a085c5dc8eaf1d7e07bc78945679ace159c2b78d65041e34d2292c4a509f9141eac488cc89f31f440cc90ff09f20cc419783330d5a0bac33e829912e632e4384849d0a4a125c2148507251608ec71147099e6632e233ec4f906620a640cc82eb12e61ab419783331ede149424b842107e6141a2e3c70913290cb6196867d0b8d24960dc95348d7f3b3435f48ad8c8a2492168c63b05a24e1c7db48778a62167c322917c90431d543868d1e818721dc0618b6512722eec3558821053250042d5928b255a22b2410c9392b122eea061c0c31782173449c8bbb291614cc0618bc10d3e54dc49c8bbb0b5620e476940c3963e030c410829f064e262c72d868103721efc3e287210e6a20bc9c99063127608d41448247107e275a4c5c9391776170c299948b046a39dc0dc855d22c6164c7348bbe9273030c5de8543016e2f044108b1f127200ec5df86a51316070472d852d0b860a2480f498b93ae030c5de8543016e2f044108b1f127200ec5df9279012a2b1c2e18fab1d3206e43df87c50e421cd441794d3063e24ea01dc3270b2a00ec3674939963e0a7c0618543016e2f044108bbd16ca24e45df811d0b2a19749bd85c10f5206e44eb82eb0e420c5c81d90ad295d24e62e089d70dd30c042d786e88347068c04a48778026296a061c5cb018637e473540c381860d7408e40c38a72030c70f482f8e6a1c54393913a8f27299c8218b2a8db71c343b482b52086182c5918b2123e22caa2f1c65d20ae178a35ccbdf16de0c9c59445e38c622f722d9c4d924611566a9189aa8aab46dc2fc435b9412060c4e6415982b2054c16441af8c52034468c41398a72539c2e58eb3099e169473582950bf60fc465d83f90d7100e67a58700806b24e452c8c1e805f1b6c2468877035613441ad85b30012003401e802f007200d43c98cdf085e17cc104821d197a06bc87a8138835f00d401c8009275104e666f8053048601c409c939d0aa904e609c815b094606bc2aac11d131601f4417435b89a21b6c246887703564de42ac8cdb0aaa1a7c2e685e306b643d43f08243243a43dc38246db891a10cc3c986da891b21dc0d58013048646dc41c80710ba244dc9fb866d26f216cca508cc1001212349904921a43643142fb48778d4a16bc41cc1ab048646dc43b46db8b5616ce0d5801303d1112641c8ac515f628bc6f38b0907e61124580884d213e16cc511801d0db62352224c449107328bc6f38b09121e2b1457d83f31d662c1441c82910fee2b048de892115d128be6e2813b15fa1aac5608a2f153d2bf609d883915fa2a7e54f89aa95fb02cc0ef4ac5825e2b144d58dbd153d178e1f993810bc51b6e222844b15ba2ba426c92930db61f0c1c8877f222a3e22562c3f3098610cc09781c68c03182468a8600945f243c0808b0900260a545178cbb23de06e47b48aae953f17049bc8b0094670bfc8e94a238b86213250fcf731bfa4da42064a0b8382004c517481b8f521e9c3b48f4b103526b632a864f0a0d24e652c893887f70fec33b49a987b20f346b5499b80123b524ccc077210605ac819498b9bae32dc1e58dd4912f225c6b149818a66142a4b9c66d239d24de00e800903d124be06d8340924b167c33449218c6e2f3a48cc347076615fa488d56f0045243633a8269082523fe26b8db491fb130c889469d8c4a1a747ae43bd80c6002401a83bc85930abc16448d791b2235c26d88e28bc714cc67783f30bc51b962ce86e491cb16ac95692f31a51237e2d592ad1da6353c9ee8f6d2171235626183f32a2923362d588c9a55a22c614c86ab280222b494548a98b5622a2153c0af22420a9a456c533165916ce2d985b527a5209641293ce90f314cc43c85a1276521e6249887891530e8c85c48798a660e8c2668f9f257a078471a800310eb062c7e0484d8a66496241ad24f26d2156a395c02f020a40aa1d3c9790e562a5a1cfc39f074e39ca395c0af18051b363958410818b0c7c24e819500c210cc06286cd0a691fa67bd85f68f5b1f14822476b853e18e408f843b235651c42e1876b0ede1e04393852728f51e5660280af12f51c264f780af11c11b963298df5036232fa1b3ccd5273e0e441f28dfe84a702dc5b840a189860282085ccab0216094c708418983120c641b3832f03650ce608f8a8682970ce4a9981b904e609ac02b8235029643e484e43398e161c4c3c786eb213a052c11a8bf0855b0fb419c8cb881e703cc0b69033229506ce03b8f7b131506b69b6868282470ab4091418986320cc40c440df855a07dc0d681b301bd1b6e43c929289bf169426f435d8ca607f41ae4657886e18f48f245dd8c6e0ecc26c8f948af3046c2618d908a7f3dcc2bc84128a7b047c2d3946c84cb0994117452f8cda41aa091c1cb0245142e89692591d4652a40b987b489e3075c62644ef83fa4a1a275c13d20d111be01c81e8835f0434081841f05b240cc0fd81f71ba207240d78076889f0fb465c441d883a01da21fc3e5038d0ee61568f30871f18bc91b435d8b4a32fa1acd0b708210ba688d85eb0b9108fe11f84228593113cad242c58c2a3d7205cc0b913d90b0e19d84648037013401f4007800e006a0fcc629088a0fbc29e8fc10591) (q (ReplayFast.packedGroup 6 0x192456c801314da2ff45bb80950b863a643df87c50e1a1c8439a8b3120722052099c01314da33e40dc90230b322eb2051c329246501fe24a8285036d0196318856e8097380c779402b80ca05cc0518022804b07bc69a83b51d6a00941eb83d51d7e3aec2f980831d61009601589391c1a07bc69a802504be367c560402b84be24e41db8ebb0056012c35d8ebc80570edc75d825f08320efc1c383c5076a3ad40f78d35005639c449c83d71d7e148c1f08482809724e470681ef1a6a0094025807f1d72097c20c83bf003e0ed475a8375127238340f78d35004a00ac73886c70d921cdc39c839b07d246a42a184a51cc202dc0b38133032a15fa20cc1ef1a6a097c20c8a58876b07bc1da43b783de24ea12fc02b1ce2040c0f7825f076b34d44bd8a5884bf24e47068d35004a391c047807f1d723adc0158e711d6a438435a825f1d7a11ac0428ebb0df21294839874b0d96012a12fc741214d07be563802b946e2a6421281ef0056115c03f8eb9076a3ad41ba8c8504be0edc56044258b423ada12fc1e7070e007c204825f02a64f6212fc25f0cee1a9425141ef80fe3ae41da8eb506ea07bc49c8e0d09023982015c9391c1a0ed475a802b03de01fc75c858b1cc2024409e84a7016b109405a45a1876a3ad40f789391c1a02040438d351d6204141128e471d7e023c1e486b48b17321403d8dc3081202040438d351d6242dc14a81530059120e2d184a2884b17bc9ca43b78daa1d2403f889283df28dc0f78ebd084a3adc1da8eb507923afc2f980871d6107be75e8a3703de0ed62038a9883df01fc75c84251d6e0de475a83b5076e28dc04080871d6217b40f743b5876a01fc75c84251d6e0de439d84830a2e28da241c7390e9224e4706802b00fe3ae41f4839b094a150c05b84fc876b109475b807f1d7224e4706846b09060ed43a08e4688ff162c27e4425a33211fc21283bf12721aec65a807f083e16842518645081a19b496346bb88fe109428b83bf23322b1426187a11e2e128a03fc6dd1ce21aec6e18a9f00fd1aee1fe8ebb0dba1aea3a0cf7727cd1b7636e8dc307fa3aec0428a5a8dbb044c50b46b58d6a11cc36e8741214d01fe03f8eba958f044c7384ac5a33210948a484fe958324e4706846b090e4f9c7234a9f87fa2a6603d8dc28d77022473845a18d760df454c803107564da496685a110812a6649d8eba94b7044c69a46bb9ee61aea52cc0851d7528de0448eba945f10a403b4a1780f234d24c5c5a9028125ee20380791b8524ee0428d349273043c69a810d010239c2460c69f0bfd224e1f38eb890e30c9482686bc8bab217c2ea8faa8f6f189c7aa46ad87e649642dd861d047a1ab4a54416382c608d481b46c5863e415c36783270f521ecc0be87210e6a3dac1a6828902361b148f74795802629ba384d0510e161e3c14f831f04e232ec11a8289062636dc08d817d1ed508fe06d87ba825b04b422994a880b70c7c139826b00b608fa356c4d1273e38ec25a45a7887202bc3db443183061cd43768351198e38ba0f2c5ab217100ce5ae84311746004c54c86ad006607945828361864a092a019c43117460794582832500262a644bd83611882060c0a2834f0236047c3978733186a1c343bf905100661e521b0c5a70d59092e12580a520a21c2c386878f0e5e360c84e424b89a2018418f918d02c605f41b041e583ca1ab41258101189907960f283230496313432786ad08622e8c4bd85a70d3e1734620869303063efa0f2c24b03ca3132356ca170d5a092c62688c111ca16ac00e913704861152125c24b0e111c9622288d48a5b135c08f8ff0849710c45d1852d0e4a410c73b870d0e5e092c4498c408e4b0ac433c88710e4a4dac49c472588622e8c1938725213a1c84397824b0b4e3102392c1b90e4921c615888708a5b10c45d18327069a14b439781b90e424274392c235049e285c158827110e1092e2188ba320c613cc4bd824b1cee09543924939a6f2311a125c4311746418c1258725942e0c7c392487188622e8c1938a9912f620bc3e2887120a20bbc385870d03061e3c3978c41213a418c449c24b0b4e285a438c6790f2a124c0d6849d1db51e0619380610e4a1cbc386872120a23a4ca364725a7be418c0be82891ed632ec08d8d248b4f1c942d3843117462d7419385cd18991c962d383230d5210c45d18b5d064a0c9c58292171899169e35485a709963df406245a7893a30144bd801315322d7405794430e161c4c3c7875b28da046c08f8c3509c23f6c610443196ba528c49d8c3513162c14152897b023e224c60284390862313431d832b206a1c8c39287270f021db43e2852721c60f947cc85b6886325ec2d389390b9a10c22d3c893180a24ec61a811f1272262c5828c4103c6313400986a31532169c438946c912724ec61a8939062e262c58288931882078c62686a30dc1288e0dc8ed2813314cc26183f308960262436c86d2875262e4c5819305da0c6480149d78b8651ca4c5c01316ba2a6449c8317127630d435586e1180a1e547f4493b9272230414849398a0e46ba384c01315311ab62e08c468cfb00bc6fa456f8c7e18dc58442e189b20b8494940a38c3a187c051456788c60eaa108c631146e4812085c0130216084454b82f1004d0846102821121e5042e00982050216526c06d8567004e2a4a2b3c0132936) (ReplayFast.packedGroup 6 0x7e47ca43b7a1720fe42ff4271805e2a3c1828271149e00bc547931d152249e4514806b0a6616dc2e18e990f821d1c3df875521720e440a08a5f03ca2a347e7864714ee4eb454091110c9109c6464806a83f3142c3be41e5805e2a3c04cc5cb0c8a1a9466185a324c901ae54585c1131d00be4c781f9013201ac017809906420626313869f0b9a115492f912f07f60ffc45991b719dd00be04c8189151a18c44c785c11516173422a884d0a6600bc54091390abe526c0998391117102664c781f9013207920c4c98f031207e62e08a8a8313205c7a28e31013305bc1c88a910c5e0e8c09980991fea502204cc09907e629dc9ee83b682df19649bc4137826e1704a46898e826f036c40b8ff30f521d542e0898f0d560c5c14886e11502378c09940cd8d560bac14c8188814f029c09b80bd16a604cc591816f16a216640098a3d097e24749bc85ab03f24c9c89b80cd108e408c554895100ed07e605e84a282df02f409b80cd0266029c4238f451c624de41c8891d1a361ad209bc0a70b5204dc3318b50826f03340099279147a2aa41c6870b014e16a435284992612489430c86170bdd03360dc8ed3014d02f624f8b53014e2c8c0098a3d017a2aa431a80cd16a2166432d87a90e1a487c76940cd80263a7451e40bd814e551c24f8b5301b6029c5918b510b56124c59e883507660bc478240a780262d3c2ea8b531646166c51e86c9123a029c055c4bf0265029e0538013169e28f42ea8b53004e2c8c2cd85c1137202ac249841f167a18cc32d87a91c1206e4178951d16a20f0c92240ab819a2d3c2ea8b53004e2c8c2cd8847137219843d480ab024638d2055c8470e3e26e405e80cd0c52029c0098b4f147a17545a980270e1a0adc14d8cd902de048c43a40a7814e1aec58940a796462d3c2ea8b530b36004c0138a3d0d9224740578133099a02942498b3d0c66196c3d3875f0f521da438680a701560b3409b8391072a3f446738cf11a660a8435b8f7503f209c45a841f9967a3acc18483e523022d5209bcb23169e004c51e85d516a6009c2cd86c90d9624740578133014a124c59e85c11372107c42386e516a214e4091887b00120e9402f81f9026e36a2372c59b0c66196c3d7874507663cf404283de8d97166c364891d015e04cc0528493167a18cc32d87a90f661cd43d7878d0f0a107c423817d06a2484414483230d9606e417886dd074a39cc93b8b510766044ca868d048dbb40bc1f046cb9c6e182414d855307220f8430c81152a011b2636580a50d922c4c2e0866113721ea43d9918d0f0a1cd40be901906a206e41448e3723de182411e855307220742364c193231a1b22365cfe30b8206e440889b88d772d3c35d86c98b8226e235dcb4f0baa2d4c01382eb0d562c8c2cd8847291a474ca968b5502d60c8c19784651c020d022eacb4f24f21752324cf810265175635d8649162616bc3528013147a2aa498e8b5507820cfc36489b903821752364c5af012a172c5918b510b2e1b1e1828ef28d77009c5a946b5802628f2331c6450d4a19a4718910906fa12644568877244d192624c83030c92198c7e74649967a127c0998b230606433c7d88f8316a2186430b85ef0ea635547c08e51169d17be5aa8b3d16461d7c9d6850b168d16866318531994a0f2c6504495892a26aa179c5310b3e19148b18e310d4a399410288ac80ff0bcc03f458b802629922b7d3eb0ab9155619f80c310fe10621afc6370c7a30920c3c6a908664a2c14a81870992189c1af86a9086619dc00980550641061e31384c90d5219dc219927f0aaa004c14a85ab0532061c0a093790641155621986a9251514ee2aa948a895f26fc50d832713a1129e5dc84ae892b282c5804483974e31140c1897e890318e421b91da8893112457944258026289220cc53b13523c741e88d6e87d351f428a43bf823e060c87e43b7a936498a1dac32704cd0b8e21c881a81af11140968dc901a2035a161cdb30d3e17f41619216855336cca27833b0551042ea0f810b05c5090609683f30a424e7c67e805d01ae1d341208ea28737257c1d98944870f18742ab846884e30ecc843847883d302bc4b641b788721f2a0b1c4d1063e01840b18270801b008400681e882670e6c09985af070d04ce1c38305026627a4334931d036d0e6e3528387870e2fdc099958913d10e1e5fd81b3004d07be193892e83672fec0d98b77026627a444381ef17fa09d63278db304bf0a540aa41ef81b62cc436783272b6e415a0d9cb3117f6036c09989e9291a2ff482b87a904be1c84386813313d20a7c82181b9295e08d418683230b7d04ce0f78ad9070e2ddc6658bf903662fec15f8bf70a6604ca0d9c38716ee332c5fc81ef05321aac122888723da0c042d786170c8e23a413a87e117c6043c1e28bad03660ecca5181132aea05c44a6802d02490e1e0f78ad9048a17045fb838717f616a48ae86a5263a42e49ee8bfd07f218ec2ff828907350e1e2e08bf703de2b6432c863507360a242d5838708be2ff21cdcad916620c946fd834d10e208d4396845529163d2c5fe85c327490e1e0098a6d03de2fec56c85c117ee14cc769813303722fe442f85cb070e3aca0f7c1ef16610e1e14485ab1f6a483a0f7d27917f607bc12fc01314d907be06d8245053e17045fb86e517f218c432e87a90e1a288c15a41b78dd2)))) (q (q (ReplayFast.packedGroup 6 0xc140098a89093e49e424c8f1717ea2bd46098c37072e0a7427243958932304c18280131512127c93c8fcf17ea2bd430b8437241e33e41c881b90cb509360098a89049a036c2cc859b15ea30dc74e8c32849b1abc1ca8a07049a20e21cac0131512196445385c118664de44b5924d10f22fd2126c6af059a004c54486610f5e1e343d4870d049a25ac92682a317ea124cac48c1318660ecc2c08d0507320e540d2905c849b0a5435782f10cb24de4619824d0b022fd41c880c92702463466a91ef082e398c36e46af80262a2432c8af50d5e408c5118c328b0309345fa8581093e2bd41268bf51872124c60986e510730d7461b4581859a1604357c02718711606126849f17e909362c081b9049a2f2c1cb801324f216bc5448af503820a745038295060a08cc3578d7712d516062c0824d849a30e22c0c01324f22a2457a838d17961c4c3ad8d550932304a126c4570cb21604009824c8b03009c06d8581185a17045038661063e01843d48e910f0a1c343aa86030c1620e454486490aa2409241cccc5004d160622b85c1140e0a5422a424d97ea25ac54480af1c8a30e2124c7c704920934752452f8b0208021c5cf110ada3c0a163c38b2aea3a8446182c70bf90e2e0cc83650a5e0e2a1a2c41b06890e162e6869f0b560e121b3c0a502c5097612e83670ef2445241ad37911f520ae2cc80b6902f1ab41f985eb1bdd20567e290628f9f170403647cb89aa3cfc21d863d07664b0a3dec01304791eb639387ac8f4314cc41c8ea28847004c524405b8f9e0c7c262805b1ea2108a2b0c59b0a3914ee82b87a70ebe4b2c2b0853b275a0ebc90a474b80ea113a3a0c42b1f5222ca22ec32f08b91b2636481368e770b8453243398672290a343c0ad0026329a16ac0db1b1508b611682d50465155e00f8009002e007431385570d0d0e7e313839f0aae1fea1a5cedf1dda0d2c740473998e219da0b6c16d145d1afe235893f09b21afa074c3ab006e09ca010c3c3078a00840744737802629ea37cc97d015e301a36dca2b015e242a365cc1f167e0c9c5c246c9a0a2029a35fc4d512d51aee2228cf1080212ea35bc6a109da24f45ed46b59d4201dc34a82790bf91ace01e87bc8cfb1a942d791e88ccb410c0534663a8da04f482844eb89d64c6232dd15b08b519267e580a5000a06e4a7e45ef81b619822f1c5af0bbf0a5441345d587e611fc89645b18c8a199441a90088b4709fc0f245678c66196c3d8877f0abf450c26c80890a1911f623e8fa68aa7374c4a7445388a61aca1c0c3810acd14ee319919481e705ac079429190120a42157c2af26e9019e033888e86bf18c41af43b985e20ee207bcd8501ed123600e885a8917177c6bc4429802e322a1fbc42907ed075614381d485f718ec17d4455a86e122a223c6a90b6110c6218875c87ff47543df854722a90b860cb806d030e16ac93c937921e6141c1ae81b903b64f7446f83e501860a0c06d85e30f520fcc36d428397a22f7c59489451aae2dba13dd24d1639065e0368ad30b56065c4808aa1030e2b2c87990b90372076c9ee90430e1a1cbc1fc84f30ece2aca0cbc5ab15a64de48799161199e06e4246867d1566522c56785c30c6e396c550406d80da2c920c0c29905050336204827280db0ffc066819700da0334312887303022dac18c85af05320c0413d911c830303340c08447059a01b43df87c50e1a1c8439a90751e86418c0dc87f508a9060622384a1179a55dc0c0406d819a111c4a0806d16d620bc3e28447094212645e6946101850ae67fc8e9880db0334036829f093e25045d782b903031264061406d8d4a0ac422381b924f21ba44ee8cb10b5e47b414c8301228e17fca4b88e90c8e170c215810f005a030c170806d179a127441540cd8562111c5eb811d0c5e036c32e8e670f621dfc06689411056124c24e80c3179a06048a140cd888e2f5c317811d01b619743d4872126f606e4439853b16d603341dbc6ab295e08d484e8323076d14ee2238bd70c5e047406d865d0f661cd43d4872126f606e41938e6920c61afc22ac235051220fc4ee43ff802629821dbc2eb2a590e1629d90f2826f0c24547823d005e5624a5182ff1516003c6d38136861308f4374802e84fb047c053425d8eaa1da40db423d84ba2a340178817076e0e14547823d01b60ffa11ec5390b9649646fa823d04fa41ec18443ff84ba2a341db8385151e14e42e59259150237d411a802f014e293c5488d470d8a415c47987a9023e1c8418843858ca63acc2e585390c4a330c2d186a51c3e19a416a8384876f097454685cb005e37e45458027012a2a3a138d573014d0976035802f2b122a2c2cb8a5e831322649ef406b8ac606240358a8f1fe61ecc39a8a910c6e293c6a395b5220d062693c849f0266293c0358a911452297c01780950b863a643df95890eaa2a2c6aa849914ed01ae9128a8f0c6219743d48785005e205c0c49437063e13440308a8b052a09cc2948027037201aa0c4ca4f151e18c401788170cba1ecc39a8271151614cc2e68455031209742db826107f233ba154c4d3248d09c600781f98c9e36cc0f2d0fb1fba0552035cdb30c9e154c1c885cd21f60554154833b07da3972017c02f151e16bc03590b9072214cc52f81e5151a00bc547931d152218dc3528271076e1a3c7e786190c8e29dc1d9849f0266) (ReplayFast.packedGroup 6 0xe241d6809680ff16a4352866900fe1fbc472409781ca10642f68d7501f20d1c04b40e58afe14f204bcd7107a23ca203fc017009616a435286690c2e458c10b861900fe3ea404b83eb2985025e00b804b051e16a435286690c2e458c10b807f08ca342c1d6927905e60a640c38555123220940a48ef080ff03940bd80970231012e35285a9030e17fc21592790b060124087889d09320c1498e93090226041416b82f303ce1fe430c861b0c2e23948b1920f085201fc1c883f9080a12d402583650696049c29b845b0eb21d141ee857f1e05012e1b28187004a16740f9857f068e0ecc43f804a83e73bc4726838b03e5167670980871bed160e2ce85a90d4a4ab42fc92790b060c14118459d8b521a942d683050b3916b688488ac8b3b1a94118807f046515ae35f893f11fe258229ecde100f235c21a2c1170e5505ce1a281731c71035634f85f90d2a035434944fb8cca04da22ac3fb0bf905de327833b02ee1a5a1f4c5f30bce0b0a1dfc0db0f4a04dc26b8a4d03de28ea1d8c5ef0f661cd43d4870d0dce0e541d8813714ae29141df88fa8763410cad14197832e2882151c6eb0efe449207bc0f70546306a07bc4fb0a7a00cc2f787a90e1a004c53d8455052a03dc1d88cba81ef13ec29e80330bde1ea40098a7b12ba20845f384fb0a7a00cc2f787b30e6a1ec43bf80f7170e127460b818307d114f693c84fb89f6308c2b58027006603dc5c38c17002629ec22a869d12ba127c29e456b89f6308c22a859d001e15ac019459d89f6308c22a869d004e00ca27dc4fb182e009c25080328b2b0ca42adc73505c913ee573801314f613ec07b8b8708aa1efc3e2870d0e6a40e4952895c89f703dc5c383290fd650ec607445593f21154151c2a301ee2e1c0098a7b2ace308c18285ad24f23f3c5738617053a0ca42ae81b910be021c38740f789f627e407b84558b82306a07bc59512ba11540098a7b01ee47dc2d686172766156c2ae8be7072206e442a459581ee1a9c18c85950f6e306a2cacb2709f71ba407b4455802629ec14f8b4081ef0a8c60d80f7182e170487f89f8854700cc00982a314f503de39b80330b2a306c27d80f708aa197a2cac0330b82009c4fc85ef01b60c5c2ce8be7002629ec2ca895d00c23a44301860b1a4e40922cec7370b8227e418b8027291a0a4c6118b41004e17bc3d4872101b617044fc8e6726f602940dc826b099a32ec11a827312ba43c408d811f0d76303a29ecbe70b3a308c2ca86430276379c87d8c0f064614f45a0459d830602bc1778b408b2b493401942a385462b9c27dc5ef08ab1ea43868ed3076306e48218b408547288c8244211870a4de207cce9f01f1049e1088b790546049c0098a490382271414a885707622df401384239b66193c0aa43b1a44a049a108c385024f084427d8b7b16fe049c5be83b1251a14cc21180131da616ac95681e1241e292422a859916c511560dc8b750a6604cc42b90572046206c55a839f0a6d108e1d8928d1da60fcc9ee43b1842204cc5bf83b109b22dcc26b87f716e90ec60938b7d09f62dec5bf8637042204cc1d88b7320b202247c343b1824e004c524829516fa13ec5bd8b7f0c6e08440998fc91fbe05347c387a90f620c8c2e1842b0e1a1dfc2fd850f161a0b2c0be905105e24e7405282130b11049e27d8b7b16fe18dc10881330762049c33e8e1b0129049e0099279156a049c0dc8a49138a07048ae8b7887632dfc108813309b212645b9412785462de4108813316fe12645b985a90d4a2924093927285470a8c55a8211004e2df49128b7f0d4a189409985c1138a3d7449483b11492404458681e316e90ec627d8b7b0a5208441518ab5004e2df49128b7f0b82271431f8133071a1c2c7a5928f086a16bc04a81410b8644b433f84d716e90a8e151927916f90a8e2f787a90e1a2c348218422842313ec5bd818716f212845be8013149208449fd829f161908462508b7d030e2de4013818716f2004c52481bd038616745b1829509f62dec2508b7d0b2a18c429482cd0bde1ea43d7870d0f1a39e422a85c3125208442b882a3076241722cec187251913ee04c8eb30b962df427d8b790b3a38c49f78fb489f70d74013417589f605d4a644893830e128a2edc07100ea0cd42ed88c291173b4461f4833867a2cca3ffd1e30ffd1bc693c89b10026260c4df80db097e233c41983970fe2029c36088810cc226d421a84390f6226dc3bf86f1048120ce06d851d092e26d228ec51d1361129e215879e890b12140ed81cf11622df40098c09037229c425382351cee2cda253d37912a630240c38df52916170c019863716fa04cc0c18133112620cc5f944858b560b5c445869f033e2ecc49088a7090a222c0cf803308be080c2f684a6914f16ac4608217042a4022449c88b039e07843f389808f27261c3c9937b1361223e77d91191e09221e1d28e348b73397c2dc86111eb921ee7628ea887ff0cac152863b086e13641ff90448f5b1eb484e4877a58251c243ac3970bba2b82439d2bb15091a463488aa28e331c64a3748718b82272242dc395108f0e1405b4839a49a23622c0c58117dd1b964f385c117dd1b7661385c113fd1abe1c691268cb719743d4870d2086246c9268b2e8b0349344b2416382c63f1480c43998b822a0a1cacbcb049b093461c8399072a30ca1ccc24d1872)) (q (ReplayFast.packedGroup 6 0x12c04b40b7905e1f1204bc197023a065c05b87cf012e071412980c50506234c49384e908660c2a141c19705061f3c04b81c504a617bc06287b3002610cc1718987138620bc1b542e3850617bc3d48013016e0b8c274830b8d52386414185ef0f4e3d2c06d85c324b60d04269880506150b8e0368a47104209ee24e8126818b01b414185ef0f66004c17180c5026e2da441780a6818b0a0c2f787b30e6a1ec43bf8013018a13cc0c18a3504f6124c8a180c2818b0a0c2f787a901b6004c5238821018a049a171c01311d6249c48a82c58c5e17bc3d4870d01b6410c73481ef007606f42e24253832e02dc1418097128e01b42f787a9002645a4410910f0926071412987b10efe036c24e80c30c662f4c0c18da3011614520e2c1c503bf0a5c40482ed0f4643bc1978f7b08ca4a020e2c283032e02dc03687cf09f2025c2f787a901b6004c4c389e313b6234c41089d5018b124c2b380c2812f0a0c0cb87cf00da02dc06284d1038a001c17181df012e0b141d183f30d5a17ac9cf42c5850617bc3d487690eaa06dc162910e874717bc3d487550e1a1e1406d801314ba2eac5e182499c8a092422c8648858b0a0c2f787a90ed21d540db81270366135c28941df850617bc3d8877f0f521da43aa80b713c627544ed89c303be276421c84d71a45077e14180db076a0daa04bc4d1063e01841628f5b051a077c14a8d970c2247bc65d87e1223e3a543e4809685c70a0c2f780db0d563d5c7ac84a713c627544ed8dc105c627620e2d1cd027213440e2831f00c2432418ed1f305c20a36146870685c303244f641c580da02dc14189e313be0dac4e1862f007503163e7806d093a065435485ef0f4e3d2c06d80b7092e49fc06280c309a6278c4ea86330d0614741918327108a270a0cbc2830a86004c0cb82cd063a0e149bc82e1038909ee13d8914838b09142f787a90ed223ac7698187026e0e1453393dd146a0f941f981c514b90c761c28283032e17bc3d4870d01b6004cac48ed303721e4a0cbc31d0026150c1c2819714460a0cac48fcc863b0a0c0098543070a065c9bc81870a6616ac2ae831d03724124141813714ce4334475431d8506004c1c282450a86065c18e88c9148d0c7629988530ab907862689139074607840e786d71b310a0e594840508322784ac4841913c20a0c05b8bdf063a113c05989451652004c53284d10f022dbc35584a7852e174a227cbd1002629945948bc9054e2ecc249876b01850c7605b844f0d722dbc5ef801314ca10644f08b2909d2092c0198e79128a170c417831c889f10644f0831708530a5c2b244198f9e10a416680130a861062214cb29080b0a0c5e48ad1023a061c5e8838517be4de40f189448507162c14189e10f9e08442148ad1080a2514227870b1f4e51bc1c680a50faa2eca227cb2908522b443c7844f178a2f7a227c2831b7910a6202854305620b3420cc3850e75101643e8283908e0a445b7812f1652130c5ef83dd0186004c1418a6507d70c7c3c043dda2ae1fda1dec155244a30020aac04505e608e4090815504f10e2e09b80ab12d909e6009869f0b9a43ec071869304f2019c13f8611200211541f98d4303fd05560908db321f6374c0aa833b052a0b1c7d443898306484434d925486db2b6c36d8e44868f565c50e42f384720bcc013804502421a7c2e690fb1ba6035434981790b26134c1c280e3234a01d413f88b31bea400421590bb07ca19743d487b10ed21dfc1a385b90a1a04cc86086dc868f0114179812121f6038c13f9174866704dc84e80a685e70bcc090869f0b9a1a4c26990fb067636cc2f787b10efe1ea4386823900261e24215841b0a1a1b7c0dc84fa85e7011411c812121f60cec34f85cd0d26374c6d985ef0f661cd43d8877f0f521da417981e5024d0bce2e68cb908420f941c284d3218236f426984ff0dba129c28642c78bc2113a124c0db1ff908e609081f3a186374c0f9415da18636cc0ae81b483e713243508433031f1adc35a417b824e14dc22d41618ee21fd4379412181d21a8430b85cd0b6e132421983ed280a063c0da4107a1fe049a074c6430c9a128a072c7c70492226c6e5409782c248340b2407fa52e03a2022c29908be0a6417f804500fe0ccc4638bd906da179c24d407f80fe541c2ed82ff05321a8c03f82c7066e119494085d900ed011614c823921fe0664022867502421a34348407f9bce1a8c0c0404b9316126402582990026458435285a90c4e01fc04b82150cd2041c7d288e50e7e0c8204bc04b0b52025c956828f24f20bcc1008305045d025e35285a9042e088485f407faace012c14c9279067e559c352927905e616a405f807f255a012c14782010532061c04b849f2612185c8b1920f042e0e4407281579b0e020474b40e58afe055c21585ed02f60b2c43f83c1225603920abc55502ae106204bc5a90d4a012c956828f24f20bcc1008097042a19a430b920f03ce085cab380bf00fe061c78185b10afd079e2f695be82f73c8c78f80f9068d055e0a482cb10a20f0441285dd01cb135412640978b52506a03fc5a9255a012c147927905e6080403f941b0b521a948b087a100960a6493c85a90d4a01fc10a8f8302ae085c956828f05e608048b0818701ca025a0abc16b26bd0396313804f02ae0ef203fc07f00960a6493c9567067d01fe182807e812f) (q (ReplayFast.packedGroup 6 0x43c2518113020a1ce42358c7918ea4f9c36a874900f6319c1fe8c9506ea0f9a070c0790c4e18a4a72408b88660064646808b192d031617882dc80f301e4062811501c200640418c7681c3020403c40c580f200640418c8c81473dcc759407998b6006462c8115010e314a032c6db15b50066032806d00f2028c0628019084e43740708c5d0bda05d2070c019023a088464b806501460064110842721ba0314070806c8033031405180790bda03b462f8ca3042e059400c40ed814603142f6807900da0f340a18c60818b01e40a440a380f2028c106820b18b5028e07680650cd6028c11280bf01da031403686270c4a065c64482950066166c5084197814608841128c98814703b403c86110b6e065c0518c62832f01e40328f7318be01b41e6819707f23182076c07901da4a5430880651ee616da03cc0790ce2019429f8ce51ee60714206407980f2088c6498079044601b41e78c970be601e20b1cc91080e319a03cc04900da068c03c81632a0501e603683d907a2328c203807918d5068e02481a30a61031603680650c4e184430786290c560914062800d042e4a5c10c8203259e0f0c0d340c5818a071631480650c4a13da0d3c5a10347065c3698c5e832f0f241e88c5c823b083411280650c22183c6878dfc818b031408e81438442325a08ec0c5023a050c036819718c2328c1e88ca90446325a062c11d028601b40b2819719c204740a18165044603120cbc0650ce2065a0b2c0650ce205940cbcf7319ca10320b2c22119260884112806d079a32620a1c06d00ca19c4313862918da050c634853f082231ac1bf83cf075600c4627414380da0f4c1ea8c6f044a313a08ec057048a0194338814302ca047429f801882eb0f5c1e98c608033164c03686710c4e18a465183d307b2327400c8c5e823b01943128629023a14d425141658286015c032867102ca14fc65241658286088c02b80650ce214fc649414380f2050c0a4c0ed18c6088464c414380ae01b433886270c52164c1e483cd0286327c63080199336006401886cc828701b41e48593075a015c03286710c4e184430786730c4a18a4315811d18ba320410684a3021e148c2c68c8718e6059463d856d0286405a08ec61103cd03b6111822518b503861e98c90819b0cac51f406580ca183c2d280cd041632fa066c0650b4a183c3358c991d6632fc452806d041a316c1eb83f9192103160428c5a80cb1844a7380c500ca1844335828f1ef60c543f44065844a0192062c065044a0194062862905320884066811d02aa4ba40128c99029203b42358c750c5232640aa86270cd601b41b785991f922e740708d4a8293166c036411d818a019411080cd042e01cc3128033052a189c3128c7f004a32642b685691926326c2f68c97092a121c63a82cf191e335c0448c78819b183c30a92ec814708641118671045e316c2f98c9700da0f541e78c911926459c672841080cb0a64066811d29d201942f680c5052a0a3c0518215014605246318115010231f20b1c40700f231ba0a4c06d0c22058cadf814882c7183c06a846b0c4e19ac31283d708ca315462b8c6501da06742a7856918a22bfc6248b9d0066161431a8d4b1f910526036861118ba0f440a48c9c814701b431386290c5608bc64c8c5b001a0f5c1e890c5252e3bd2032c11d019a0a240b1862502ea00cc03289330b86028c0368597032d028e3138625173e2c040518c4a82eb24cc2e18627004e01b40ba8197aa06318c65487b907aa32820bac06d06de16647a78aff06522e720b1c11d0c5205540b19327126619ac338860f0c261ad40ba87b9046e01b20b1c2950c4e18943158001095252fc6414149a2ce16da08ec5f300da088c2f486110b6e459c62d8c97079e324a066c0c50c2a4c02062c20d0416083c0368c5b19320f5c1ec83d11922325c7af8c928187135c12e4097814a058a036c11d00da026404b406d81862b3c0a48b6d018a01b4423801314c617044ef80c317ba025c0d180cc8293031403680c3159e05240618bb1002a298c04b81971286170405789df08fa23f45e34197999e025a0a4c49f012d030e061811da4f2025a061c149108e2b4c0e28b71023a025c0098a67032e02b418f80c3128e19f424f84a108562ed40d38bd2832f0524423863f032e01b4294801314ce025c31286a522be13447d284cd128e216c2d38bb4838b0524423811d002a299c04b8317199e23f4a6d894710b62ed40578fe91655065e08e9161012d05260cb81b9012e1a9408e88470c4a004c37485af012a49e40a085c3038a05248df87bf0e423d742f1822b11d604dc5108a3503c61af452e422b8e423eac5658aa1120214b414f93f50af22b220e2c1970372025c08e86e924f22acc0098a47012a170c4238149265246fa0cbc11d0ac6033604b9279052a16bc066819704da3d04182822a832f19f42d786a504c60ff4ab285bc819b0a5433e80cd22bd047604b804b00da211c585806d032e047404b87cf0d4a16bc93c8141133a07142e185f910821d3c14489db1b5e27620e2c329053a18dc29491bf1f561efc3e081c3037a1534386879b0e361d8c2b88fa7012645041bd8471212d065e0098cb2823b025c0cb86a7108e04744f186370932127c25080c313aa276c21b80c500da14a42d7927924e62674a9089b0832f270c08ec7cf018b) (ReplayFast.packedGroup 6 0x2f605e8b4b017a04740a5813d0bde1ecc39a87b10efe246c0c1924d165e124c59d80cf22860e520a5c11d017a0e1429983951236060c9268b2f1da606e47e490490f521ec4553870d0efe0ad48a1829b19b22cea0a1c7f91a9e239208ec0bd002628ea05ec013017a23c45438183023a04f42f780db0f621ecc367877f0e6a033c1ca411d80260e141ca86cf05f6036c51340bd853e02f40dc90430e261c343bf872f023a25a40c184f30e1e0e54191832515e6519c8b2411da0861c543d985ef027a0e14a4a8394817b0a7c08e90430e2a1ecc05e85ef027a526c71b40bd823a410c386872f053e25a40c184f30e1e0e541918325017a43ea08ec11d12d2060c0a58c31038228140a182950306228c1ca85cd11660b0c2158af3064a01020a5c96902960e141ca414b8306050eab482ef182202bc2498bf2823b050c08e949b02aa0e540a4c1850d9d050e09e814312ca05242e08155058a0e520a4c13d0bde1e9c7a587df12ca170446c8493052a255ca30839510b6454c16189670b861d5a0a1c5ef0f661cd43d8877f1afa3f1c7d78d8f072904f60188001001e2bba08ed49b299a208a05ec64f15e501ae16a800e80630474018806b13fe17044668c26806313e4018406b80d60c5c214803080d7047444f8031017a01ac2f787a71e9601141ca85bf06460cc41978ffb0b861194697411d803204f418b81430a1200c405e806b0bde1ea43868045072a004c0a4877d023a44742668be0829304f401880bd00d617bc3d8877f008a0e5406d823f0f4a0c8c2e188b4827b141c0a180bd00d601141ca80310026052409e908913e608fc82c832302fa451209ec143006202f403585ef0f621dfc3d48721008a0e5406d85c116922594606829f1cce4dec8a1813d049e0c4a0a4c3991319050e24985070296052405e806b02861b942e08838829700640a48031017a01ac02283950c5e036c18b84931012196c0dc86ab052e19dc6a8840b080610241b985cf05d6117481d41498a0e004c0188a830b82077c4c64143817a1604035411d8cf215ac26c9443167503b677c8d6307963c0a05ed279006101ae035803100262a1c4b48b4b052e1aac18b82ed21de3344191817d017a1b845f940bd815e052a035d34f0a0e30c2018c50700d600c405e80ed12d22bcc6188bf3053a01b41cb8d7681db02f4283806b001e1602070d24d17dd02f6283806b017a003c57780e1199601be0378c2e81c301141ca902320ae03b40dc87a9295e1c8411a80e081db280402283952046415c3d4824f0e42038672c8b48817b141c0188c31017a032e18b8046817b00c49a7406b802600c4543800f0a0e2a0a018c4a100da004c24f8303093200c40358a7514d6012c9628a83150a48941cb85dd049901ae025806b017a12646068aef0e32259205ec49f00962fba035c49f00d6170437489e680d700c4912839509320c0c036839700d635dc832829d154d01ae4ab85dd258a259a018c49f0932004c184896315da04cc38c8c0a8003004c166800f000200c45c2893114a234ec093806b172a3d242c787a90f4e1ec43b4877f09d62e3c58a8d931bce2e82035c2cd0002003c4988a511a7609ea018c001059a003c0098a51126249342498126800318d4166800f000200c4415865d0f661cd43d8877f02aa004c05e88f5019e127403540bd803200c40aa84cd059a00044158885204600a431a800f0cba49843d987350f621dfc3d48721019610cc0b080bd019e247a065c01311660a541904031802600c43d48f46806300c4166800f152e25e400085630c6a1c343908d2b16b60dbc045c663220d000601882cd001e022c2c98001019625e40708a150c6a172c4208c3f0306004c54b944b20910386166800f0062032c4bc808b00023acc27483f316b630fc377839481ab004c54b40cb8116164c018800102aa124ca9c8f730b0d00060008593059a003c62485cd01aa117c30b8289290e08d46fd8b5681170b3400786350cba1ea4390808b110a032c4ba901516ad032e31a865d0f661cd406594d50c9642a42d1871c81970b344428635001e19743d48721006225e480a8b5a81170b340188013001e2a5c47a8a9301160e2409b408b819613d2018c635065200c403cc65d2b6e441a018c2cd00f219e42c980e1051203b404581eb023a170c2e58fab037200c4036411d86520b3400785f90d52050c894811d12ea306c926849317fd050e61d811d8a724dc475940ed859a003c03c801301c20a2447a8a9305a61aa486687bc81c34d6c880873080f30b3403c83290c6a01b42cc87bb220e134c83b407980de01e2045c32925e21b0c81e4079801e0ca431a865d0f761e9c3d98f4b0e6a01e495284d70fd6259203cc6350cba1ecc39a896d02fe47aa037c59900d900c6a4d8593001e16641b78aff12ea2e741948d3920aa30ea00cc031003219ac2fc806f011600c4308889080df01e4113806f00323232045c031003219ac2fe40318062045c03c4031811619c40708c990bce00c464987510af6459c2064031992e189403680790c52128c082846b18ea00c41e38c90806301e433886270ce619ac314803107560dc4087821f04261ce463f802500520674047909681c301b403c80e119260f241e68c97022631e403d816281c3022c312806d00f219c4339866b0c52038464883d3192e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2c39a80cd220e05f41a682890296016c54b808d16b5016e7db834109a6136c2e1805b0061052e53c808d167d033600a8d2a81430054036801302aa02840938abd14a22e8414e80650b1e1ea43d380a901621c343aa87171a564bc47ef8f4f23c2069426985c3019a0d4c26d8393212d03363a780308143055469580650ab61eca032cfc91a11005600a849d00ca005422284c30142528c02280cd0baa01d603a82ac819b124c00ac015057e528c0668045029605340b187150f663f24ac04163a3220d1c67183a6829b134c03286ab053204020a5c015057e528c1b680cc8203130c1f98043097205c44a54065808a0afc066814b29460194ac081010062135c3ba89d70299019624b819929460afc0a580450062005405080cd1026058c1d380652092197c3d487a70e1a1c847a58347206a3964a8c811f049e235a0b1c4c900620afc219927f09a6071c1f28caf0b1e2b6a0a5c49d0926011415f80312946028406688130296242c5818aab15ca1dac57b414b806a00c4036858f0cbe1ea43d387b10ed21d7c3bf814b087611d47d681631cd644120b1c4eb04f9052e60f8ce3167d028600c94a321fe0c5c06682bf008a0a4c17f80cb2b0218bc08086ab19a220a4877817d031a0c8c8c2834109a6135c2e1803108aa0282080c2bf15ee25b469d8132819b005415f82990d56011454b8a2b00da03346658a930b320402066c13705321aac0228a9719962a4c2cc8fed0f4e3d2c066811d90de00c2066c0cd04cd0406823886b147d02f60d495908117085c804406f8a6615bc87987f905ae0fcc4268ea303561f9c011912d091a1ed2018c06f009602f4018806f011602d624f8126811701bc05e8031171e48941ca808b157212845c68b1107fe0472018c34900de02d4912839502020b3419480310b820cfc1828fcf094212647b889ff23ba27ca018c03109a201bcaad8030820301bc93c80b500de48941ca830502962bb478b849f093201b4578887515ad02d605a849f00dd02d6037804b020202d40378bef0296309c24c806d251230320a5c4a100dd04061ca922500dd02d6045816500dd022e93c806f811602d40378395070a040457785ef0f661cd43278db3017a2e3c45081e4820301bc0458031072a0bcc88580bd10e20404037885b011618c42cc865d0f661cd405a8031072a0bcc88585c10ffa07e44d14101806201bc1ca808b05e6442c08081390b82280a080c0b5006201bc1ca808b05e6442c1c28013017a2a0c5c78aef140230bc2f7871d0f521ecc191870d0e421cd41a68ecf169102d60378395070a374c080814b016a0e84617414b820200c4037839501160bcc885801310b6166c09c887320462a12080c06f01160b3442d8599004e02d6018806f072a022c17980bd0c6a442c22b8385002604ec5418b8f14022d2414f9023064a07747f281bf0f16441c04780b480df022c018867902c64de40a5905700de022c0b180bd020200c433c937915de2d241528b8f065237d411a8d2d0619058e08080270115040604585ef0f661cd406d80bd0202058c4e480e1136d058e04585ef006219e49bc85c1029702f45c78189169104060188101027b006403084cf063e0c7433b4101803200c4080851f2b122d24009808b0bde1ea43aa870d0f0a036c0188a3b014e09245974101827a004c080413d8062022c2f787a902131c3482190510372029400241018116036c05e80310d8a2932070c8990d9d02f6a518030811700c40458679017a4de461840bd803200c42688f8d1696022c5c8832700621704502824b00262a1a04bc0970e11022e1ca803102020e545028385021100c605e808b094200c40b140bd803200c4045801301c22a1c5a5829f027a02f46188f53015a304400c80330c7a3d4c056852900da39e42cb83b30b861e6424e929a827b13a404540e18942022a01dc39700d900c60cb8155027a05d401885ef072a00ec6be80bd01c217bc0a587a8807702f409e8031032e05541ca808b0a1222344b285c111b213a44b3803b123500c606d8175032e00c449684bf024d04f60458187027905d6045801302ea004c0cb8031149a05541ca808b001e17bc3d387b31e961cd421984c914764f7c92e9252832f127404541898f661cd40c44175830e2a0a0b2c04b15dd058e05e82f48297208459740bd830e022e036808b0026058c91280bd144e0e540a5813711e205945359183092229d20b2c08b0026058c91280bd144e0e5409b814b2512126453a41638296022c025816312ca309c93c8aef244a0e547199559015e00d42498bee82c7022c93c81630e1a1cbc0459225072a052c47b839502962bb448384f3154d058e0459225072a058c48386af0a9a2a9ca21816482c7022c9128395071a15340b1946f02cb127c2d78499060a20f49c88f1082c7022c2d78499060a20f42b58f108297022c24f8031024e00c405e8ab9006224b40098a4d015e022c71e811d89322e0205ed279011700c4009808b149a24b45c68b91249a049c05e8b8f027a17bc06d87a90f4e124c3868b810c662c4482185510a925154036842d08d902f60188013149a0e141ca8ed303725254588408b817a30ac4468963002604dc036811d072a0e142e68c27027a166c2f7944f014e1ea4191870d0e42022a08ec0bd1856223432f8013017a04dc4b18d7d014d) (ReplayFast.packedGroup 6 0x15c82882a30e2505e60ee8977098608840098a95180202bc0a68321015a3074a3b8b58812f00c41108c3d00262a545ac809712ee03ac7c88c01092630740a0d1cb28e1025e5ac8031044230f40098a95173e05e404b81b920861c4c3bf81a7028230020d3c0c9231a05f4136417980262a545ac829f006230f42e6817909263074328806d00661f2c67581d282f300c41108c3d11763004090843921f601940bc84d3034e40041f284210e8241b20d3c12121f6069c7c581690772203a110c6a30b9a0a641699281006601b42a98c1d0442185c09085b7290a0f942198de7187a1f2c01842218b9a4a0487d8065066e0cd420d81b483c30d2462581dd16b21f740f08c1d044230f40759568844318e40ee897700262a5441787c50d06134c11b82f90236088211bc1dd12ee2a5441787c5053e10d4222860d1802510c385878f0c0107861a487dd16b2312c0ee897703c230f4270811b036e0886124849d180107860ee897709e61cbc39687211e9608da0eec2210896004c54a827b03ba547c0f094a916b21f7408d825283bb088413d8b9f063e077434f8c4b011a09d2110c2211b8a312a110cc1d16b218e413d8b9f00262a54193829f04fa1a0c3df87c50e421cd4187834f02fa088213ec013152a0a7c13d8b9f064e1314269827d0e420c3c08d8d9084fb09ec5cf83270e5e0b9213dc4c50499015e4bb80af1802015c24e8c3c80af25dc0c180570e261dfc0a3426da6324a9a0a3c515085a01b202bc97704f602bc60080a5254e060c5ac829f208655a40dc8c4b00ae1e0c28784d30fc6046c0a290131b022c0202bcb590982111439a86ed0e4e0d3c1a88323064a0a24580805704e609b43378235242e0c4c2da955c80af130402b81470d7509ee4bb80af1802060c0188b59023e410c0dc8493183a51c426a843b0ede3e8c39a872700ae0d448fd90f081a7034c5cf427596b209746bd824b198a2a5212ecb0116b2004c6bd8c3d02762a5412e84d7287648d499587bf0f8a06e412a8721142602cc863425d952a11ac6bd83490062395c262844b09a612dc54a811b16b2094e5cf8227049640a412a8a12849b0c640f34249815e35b211bc44b295244b408d84d31df9089e40a957c84432d64386905120861314052811b20fe284c390829f049e4e4c0f0cdbd189506de0098a948283025c0dc90430e161c4c7ce875b036d02d60dc8430813304742d78099263a2e2a04cc11d24f22adc0098a4b0b5e1a940f08b850b82271c04c85e3012a068c07b8b830282170c495852904421c2ca3780b4844318ec7a5928f0cfe10d489692d283c3012c08ecb89011621641108b850b82271c13a801314962e2404580db171604747338b0e823b08845c28b8901160474294835d01ed04760f080a5083e2e2c5c4838f0026292c04585ef0f5208845c285c1138e1e9c7a5872110b2089c0dc82b30f360bc414a8435093a37445c1812300462c3c07381c9023651b48788323046a507c75191030239089e5c480131496022c2f787a90e1a410c587422183c2216443c41e18026292c0f0892b04422e220f0c1e1044e4de45c24227846e1ea4390870d0026089c52541e1846e1ea4390870d0026292c5c4885903c22e14113c5c1044e271a0f0c1550192107c2688ed3070e078211bcb89045717bc0454227961e088e821905103720d9a110d24d024d087e32c8210803300643594131803204c210ac01907f5037e00c80de841700641ac41e7803244720f2c01910c5077600c8f92839b006414041c580321fea0e0c0191ea506fe00c914e8353006489841a7803252e20d1c0191eb9067e00c93aa832f006485b4175803242520b2c0190ced058e00c862282c335b4053414d8032498206ec0190c3a03720a5ca7312aa42d459c40cd90de028626180308117016c299953700b616ac02d90f30142016c85c8533019a004c155814b0116170c0aa92e921e606e485c8391030e01bc32f80310f521e9c3aa8f4b0299022e29990f300da17ec347808a829b05541a981331f663f620a5d0b921e60fe49ee40cd9152016a050c1db1cd5023600c851e80b7009c00ac0150142016c04684931709023600a805b157a18d4036808d172a197c3d3875f0f521da400080a1019a00c458a8d931742442c6de40cd89aa10ec79f8fd707ca3acc5ce405b814212740668aab00da028402d80cd029a058c33081610295058e2c985990a222bfa0b0c0a1099e0054009805b019a28ac0a689a702d202ec14f88310cc2492471b87b3014a1cd4234819f080242ec12a85cd069a3cbc191817d243a1c1481f815a829b124c868865f2216052e3d987350f621dfc57b80cf1215033631a80cd064a197cadb90e6819b033400a800100b6028488589ba819b023431a80150002016c05082450926032432f87a90e421da46e980bb02d20f9479a8401019a2cfc0538f3f0d1600c2066c32521ce4be4a5b40658b9a1a2202dc01300b6033454b80652092163c3d487b300521c8439a816116b50336066805a811b1274050405b8026016c58189a7145603fc555405b802a004c02d8001121628ac5818aab1afa3f2202dc019002a028424980650f4e3d2c02d8b0315ca023428f8af6811b34ac822405b80b60234066c0650b2a1eca046cb5b039a0dba02dc0a10926204c18f84cf002619743d487a70f66)) (q (ReplayFast.packedGroup 6 0x1142f780910b8213e414c82eb0c5e1e9c7a587a309261414021816d0cfe3ab411f8ee30b860c8c03e85512502376c2038dc6812f14ec4da40918b82004c00782bf05d617bc3d7878d0f521c8438687a701b601144cb89c120a2410c66594a31432238c31885292886024403689f103d6124c2ba83b313f9024601482cd004a406c878909d0236024419186fd162e14aca549455088200c2049c4b5006102063f1803080d718cc3ed400f8026020400785ef0f661cd40bc85c10642024c04b84cd029a01ac4c2811d132d01ae0408093001e025c19084cd029a170403588d1058a238a035c081001e17bc3d4870d012e410c0bc809300da1ebc3a285c101b61544035835d0926273c04c842d1e7901ae0c1842d00d5025e04980810642025c34f86e0812f020400785ef02f217044d788cf0306024c3d8877f1382450c04b40938102003c2f787a90eaa1c342e0815d0126233c68f89828127020400785c10bde1ea40aa815d0e1a024c4719443132d024e040800f02f217042f7815d0f661cd40498985023b13cc46540938102003c2f787a90b8220840c488d08103170401385ef0f661cd4040811d012627040fc89ae823b374c403409381021704013809313a6035e34f85cd1b66485c163833b0369024e2a180270126170404080d70bde1ecc39a81f9023a04e401883f31d66286400985290c6204b41f984d10b8217bc3d8877f0f4e150c4cb9455086a037c89681cd0e9a134c30f80d1222a079209cccc5132e0a7c1ae8a1906ae10e421d89f1092627f208ec6190c2e195428589fd006206146f640d78bde1ecc39a89cb0ffe07e444540818126170401380db00da020405387f10de226cc06b80310a76025e24989b48103004c04985c1004e036c040823d02922612040c06d0126170401385ef0f621dfc3d7874501b606343aa81890fe6272c1ae89cf0a52025c093811d072e10ac28a808107c5025e3f9829f012d047632c8127264a158401882410239025e24980d70132074c0184093804e17bc3d38f4b0d52067c036843302721704049862f031201541ae927f05fa273c269867f0b8617dc2fe820f088e0894444808128a5024e01380970b8204e42198d7300da0ea42f787af0f1a1e9c06d82cd031a1d543868997208641440e181bd06ba2864318852928aa024c0cd848f13fa0ecc21e905d0ae9066e03685430fa627c499280308273009c2e087d1012e01b42f787a70ebe036c4e086f1136604e406b89bd00624eb424789b4831b150c3d485ef00b505e60bc8013064207020bcc00f02f2004c0cc41798b82236c4e580a7001e17bc3d987350f521c8438684cd002600bc190913b029a283a0b6c031277e135c9a240f3882a00b48b840ab892e01de0bc805b00ee0bc40fe939d200a044c26f407781d601dc0bc805b0026124c2f787b10efe1ea4386817d02da00c405581b909f645641d840ab82f201dc02d80eb1ec64e1407782f10caa0b7426e80ab015a066c079811322ce14040c6829500da220c204857d22e50636206841302ca06fc2fa822c82db03ac03b84c3290501de02d83b9015601dc0ec829300be220a03bc05b05da06dc07780eb00ee007c67f845d021a0b249098a2c80ef016c0db80ab004611340c692e500ee0eec8a6816d1caa34ba0dbc6870157004c249817900b617bc3d486e701d605f432c80ab09a647fc01881b7031e077426b8137036625b4057825883bb560454b41b78bde1ea43aa85c10332135c47189970e2227c20ccc5c10bde1ea43aa870d0cb204dc0d98d1f11b502ae0be80eb00b6124c055418f96ce2372055c0db24aa04dc055949d071505e62498154828f23bc01840eb80b6051c075415d824e05544c489f1058a0cf2075ccc5032a04dc05384930bde1ea4390870d032605540be815d0b82088c075415d832a051c0be84930326055406941478bde1ec43bf817d028d03ae50782711395034e5ca8271187d027e0258c3a80af015c04f80eb01a5027e04f849d00ad027e02b80eb173e06dc0cc89771802027c87f815c813f015c1f78e2280af015c61e81b716b2312c0bc8c1d013e00c40ee8c3d013e00c40c78c0101d647345cf418f96b206dc0758b9f00ae063c62541dd8ed625da04fcb59187a05e460e8057189606dc0758b9f0986079c18b8a1303c22c0417682210646027c3df92930b860fcc92c85bb0362381a04fcc3d183a07740f08b0101d62e7c5ac805712ee130c35581b70e1a510c8288c01014a0fcc22287250532444425d809f08a61412110d0450f5a1efc127883a83c32d6402b8c4b036e0cacabb87ad0f7e08d4390920b2959069e83094b682f330f45ac81b702f2124c02b8c4b006230f40db8b5901d62e7c600818f854e528c4bb417983ba112c4bb84931802510c230871307221dfc37d40eb81d606da0aec031086649fc26484d3087e41ba075c05703c20d246258b590fba0a7c0758c1d22ee18e4918868305121efc3e2870d0e4220bc821939312ee06e411a8247107e284a075cb5900ae078401883491896125c0ae897701d656ca0aec05703c2125c61e8b59053e0d243ee80311896097413a8a1306ba00cc38087bf0e1a1c84821824f2725025e327815c80af22ec02b86a10992127409084332186063a02bcc3d012e05e422281dd12ee130c0098a9504422e7c0a6832116b2) (q (ReplayFast.packedGroup 6 0x2160218091000e031405880a90bde1ea4386815500120654178806d01ba2e844e68b15208606ec04284970131021631780090bde1ebc3a287a701b60b3421b945501c22e740fe802503e21bdc3588377075e0f7c04283da81c317bc3d3875f1c2e491a06ec091000e01b40ca80090bde1e9c3af80dd06ba49fc24b8b5709a6491c59f40dd80860244003806d02aa06542f787a90e1a410c06a8009142a17bc3d3875f01b609541b1835d24fe125c36582a9189103562f787b30e6a036c07040c58bde1ea43868ced0085001e037805b014a0244268824d012213440038659018a128a066c009170a03fc59f40c59ae60bc40aa8659015603bc1dc8589009a037467f8e730e9a3eec37a40918086055400980090cb202440c781dd00de02940578dbf12da016c178802f0646042c06280ab07721b442c4804d0e9902460378043001202bc02d809109f224c2048c009008602bc0aa8013074e237407f891e80df3914021c04301aa01bc0048795019a004c47a806d002a17bc3d88101026e02440178e0b00620c8c53c844b0da22352080c013038213e419040cd801201bc009804311ea055402d8013020101be04585070ff214cc2f787b10efe1ea43aa80d50086004c0c385ab1da6239490781370aae01bc1c880cd02f64b847e388ec81ab055400480d50a664bcc0098a73103e16ac769920f255a0e443608a7f073e022a021c155001204740c380d50996004c1268a51147e022c354843300850476a51801302aa002408e816f147d047632c801302aa04ec004811d106a035208ec01302aa002408e816f14a104760098bed026d046603088170345042e06d85668203002454b85ef0f661cd40808a79021600c40978291147e04dc2798a50821717bc3d487690012136c7d6811f147d04060048a97092602b41ee8a6f038200c40488136819b0d4c22d8031086a142a062c95b015e2f9205cc4d70061025e82b87a90e42002400988f526f606e41db40919f921ec43bf87a90ed21d54566403f89a6009ea898030801f17bc3d3875f0f5e1e3406d82cd076615d423c81ed0db2421a004c00f004e17bc3d480db001200fc0dc8e09014a53fc1c8812303b2028c0aa8091052a01b41cb870d20860ac43d38f4b0cb2245cac18097038202e40d9866d0199025e0dc8317121a09a413083f30a6a025a05cc5ef0f621dfc32c81c103ce06cc586818308a1028e26694350005024614681d080d3028c1e1405f9d66172c2fd93f707fa09ca01fc09100da00241588027001e150c14a835d197601a421182f1007e10cc0e0812f1cf2209c05c8d4323720d0c02f8263093a49fc2eb83f707561eaa01fc02705e2003c14a8091001232ec1ae85ef0f661cd43d8877f0f5e1e343d4870d01b60b342a18659007e0404026810b03d6084c0628eaf038606f425181050aa211ac7278efb011e53dc84b410b804e0024048800f052a32ec03486590846036c2f787a90e4200fc03682f105621d541668245004a406c25183dd273a00c41919325066600bc0a5410185e217bc3d987350f621dfc3d7878d0f521c3406d82cd0cb208a40f580c5014a162403bc0770945031615890510d920adc7228917166a2c3430486051f8e15cc1968fae807f0bc414a8069084632ec1ae812309260314080803f1c6a042c7e0871f0315042e71a84cd083e008c07381c9023213740b385d5026904061788213009a043c08294571c6a107c0af82d8818b0bc41198ee50226021c74340b984e619bc0d04091801e009c18b8809052e35440f384090121025e0aa8031056217bc3d38f4b0f521da438684fb07623ecc15a85c30c16366c2dd40918ee61e8c7bd40438bde1ecc39a9063253e07ba004c0430026009c2f787b10efe003c0918091052a0d7404b842301720fcc09783dd047a0314004805f0e4a2354290806d086a10ac440850d14e6136453440c587e6130c3eb87e7295212d428590d71fa6185c08540b9801e009c14a80130086024404b8423017202b474d81c1047a124c0918101046a04741df802f0b860c8c2e48655004639cc07880c4823b17bc3d480310eaa1c841d8934b029504062eb80270026010c0488097001e0a5405c8493015a09bc0e0826b00be08f40dc8feb1ce60ec4078802f05e24f8a05cc04300260244018802706ba17bc3d3875f1e961ea43b480db02021aa411e811d017201b208ec8fb148a51c453f41018086004c0488031004e0d7400782950bde1e9c3af8f4b0f521da406d806d017223ec5228a9b14fe14a4a3892eb1e9a08f205cc031020202e452093ad1471040652993ad013102e692986cf09a641dc3be40978bde1e9c7a5800f0a8601440298ca71ba61f4440f880b101a52b46a188368123003c03081a3063e134401381230026150c1468ca723e602e414a8cbb157e068c1748fea8087009c0ef800e805f17bc3d38f4b01b624bc7f38db90b86051a007c543001e011415f80db0bde1e9c7a586ab0122004c175829909f2010c01787a310de00c413381010646141403b83648087003c15f85ef012213e414c82eb00261aac3d8877f0f4e3d2c06d804303020664437803109860fcc133832306ca05f428a842b038d010e0078045057e17bc3d480910b8213e414c86ab0e1a036c03687a30926047428281b90086410c0188097014d047600782bf0d56) (ReplayFast.packedGroup 6 0x8c00d8002804750d444a849b081e22da001c001099a022c2498045143e562402981f70046028c001820d041e010a011c001093a022c17885ef0f521c3406d806d002e001c0098009014a119c086810f1f821b248b8888f1a220fbc215907100621dd41f4905116b5000e0008053093a000404581f71c6a107c01181c91ce6028c0fd82f10006562406d80170926001c00480551be617fc67b81730582114c2038035115d0156000841f011607dc71a82130021014e000808b05e2133400185ef0f5e1d1406d806d000e014c7398295045201240878105117e0b6416f84690c9e0e441f1842b238e05c40918aa480a7000404582f1083e043cac94045aa3a022a021c08b01b601b41789009080e1902001c00100060e94ac4838108ce022c10d839d0cde036c14a913f04e610041788011022604140218e87010e3b92021c08b0bca084ca2b85b680230bc400b8007045207dc0c88022800719bc000808b0926133400881fd00063dcc03b840c8007004410d85a50005004610d866f0002022c249806d099a287c001817505e245c4109810f020a0042001c0010116036c03684cd05e2006c447810f020a11a4001802b83ee22fa00bc001008a0e7404580170c32185c327865510ca00ac004850b043e00d427e808b01b601b41788f11008e225c02181131d09011e1fc91508087022c17880891e1500ae00084cf0352005c015852300a900ae30c808b0ca61954327802b24fe022c30b86e307e60fb44d6402b8cde10cc8fe84d309ce00c410f800900da022c2f787a70ebe011c0218607183e3f5c6244017800201142318001027a00040458045074a0e74009821f01be528400b8e7302c6149c02e812d0062001c004807900d627340298085008e00aa042d001116643ec1f68d4080d700040458045074a0e74009821f01be528400b8e7302c6149c02e812d006217bc3d98735001207e4023802b1412285437f89ba805700041d2808b01be0e74009821f2942005c0d7805d1ce6058c03c82db025a030406d806d099e0024029802b025201ac6f2803505e2039ca2b8f110426225a035c503205a1d2a015c00101820e741d2808b099e01ac0ac8de501e21044210802b0a0501ae10f808b001213f401a82f1055e0da40a98dda808f087c000808b0bde1e9c2678009091e06a4021804716b601ac60f407980020e94009821f2942005c000808b074a0e74739807880a700041d28013043e528400b808b073a39cc06d83f9080e014c03cc1b11f16413a029c0790b75005e10f80010116036c267800900a6005c027880109360bdc03cc5ed0bce36aa022c0010926011202ec0df0e99011602280010116005479a881100ba45bc67a92b507ca38d40fb922100f245bc67a800101163cd495a8e3503ee021433784cf029902161f280011e6a188404580790b6a05dcaa4841c80bb005402280011e6a186404584cf00ba104c1f28079010a0cec87d408580023cd422284cf00ba104c1f28079082e186427f806480f3000479a8445006210d410f8009011617bc3d48769006a12aa02ec001099e50d440886210c32022c02e83fd1c6a07dc178904f24420b7c13f90a3197101de0ba81972a3501be2228030808b000424e8044808f087c04585ef0f4e3d2c00380130012294453c8a970e0628fa022c1b9008a00c4003821f001200042679435011617bc3d987350f521c3400984fb008e294451f81f90dfe2a5a023c0130002022c2f787a90e1a13ec0188007043e002426794350f661cd43d8877f0ed2410c15d8fd1162a0294ab881f91a7e00d2022c001088a3cd2021c00101160d74036831f0cde17bc3d3875f0f5e1d1406d804700de01dc1d993ad0062111407d84e709c601147d48391008610ac1ed40458cde000422280fb09ce138c7d48045008501de0458007001203545ce406f800e004c0048a79019a27da023c00101160d7403680090cde17bc3d3875f0f5e1d1406d8849167e2d5c9d68031088a139c2718fa9008610ac79e8391008b33c428b815105f1010e045835d0bde1e9c7a580070cb217f42e185d12136496a003d4a3000e00c40008445002a011435582992952377c896402f80021114009893711a9001e00a808b05d6001c022802f005a0a6428384df094a000400484cd00da124c01a84fd143e225c20380ec805f010c00380090a0e00bc46e4043802a022c2f787a90ed2001c0008009005e141c4dd8a0928e23372017c50701160bac14c84a5002a01140008009092600d427e8ee304ae376a00ac49d0001001e18b80470003001cac48015000e010c0aa800900020c7c02d85ef0f521c34390802f00de0294030918d044605f40c980eb01a655b459f402f800202340034001802a000402d8043249a036c00481550026001c0ee8097123d000600a8009005e00042f780771262062448f407781b612fc02140018002010c00490e4805f010c0aa80091a6d0056003958902aa00246018015005e2de469880db0c5e01e2017c007062e43fc7bc80ab2679001e04585ef0f521c3401780070086196429987f925e601dc0dc81cf056a0a6c0e284a280ef3b4c003402f830e001e02d85ef000e00240178b7902aa300c0c48832805f00bc27c805a805f016c004800702aa300c099865905d600bc14c832300ee0d92003c05b0122001c04282eb2849)))) (q (q (ReplayFast.packedGroup 6 0x8d46fa80330c6e03a42e186810f8a041e39a817f27bd03a62dd83e521c6448c03e848f026d038e042832706221c9c3e280e301d21a0c26b81c1026d03a6301867b01ad038e1938cf3237e180c0198d170961035e256876f0eda1c9c3e18efc81a3134c26b84d90062544c05440cf815e3f0a060c0a520f102ee354843311cd019e083807680cb025c26980cf09b2544c04c405990aa0062023c04701ae011c6d980591ba6097a02cc64f008f48940238dbd1ba61734091805905324a042ed842f036a0d544a54059808e17342e48dd3070a048c34f801301760fb403285fd0f3e0a3c7d480e30c2e03a4a4386e104860c8400e811110d2100402c93b080cb011c05d83e502d200c41c280571ba6048c34f801308560fe410a83210222193490e80e300ca019c269861f0a8204841f080d1018204c2090c5c100d6231403b411182d2048c79a812101c607fc0324047825a048c34f811d052a117c45981a304f2186430b80e9290e011c37084cd04c211a40878111045104d614f829d007904b61c18f410d3e521c30b8541155904a60b08136824708e426385cd0d3e10cc0f986170b6e50141f681b509da2f6c0b58698823b202414b86ab211e28cc0b5811d1ef617f208ec6ab211e28cc0b58317101205940ea8464821b170402b410b8f7e1a0a000c00129d5015e00080568203000417340ff8002121207dc001089103ce00093d481e3000419c40ef800212ba076c0010b8d03ae000839a81cf000424140e580021562019c0010065038600084f081bf00040eb40b3800202ca06ec00129c1036e0008d1c81ab000468140d380024f42067c0012711033600092b6818b00045f440b980022ba2058c001168502ae0008c188153000453e40a380022c6204bc00117310246000897081170004470408980022952042c001148501f60008a7080f3000456e4077800227ba035c0011419017600089d080b7000450d405580022bea029c001174d01460008b60809f0004612404d80023112024c001161101160008c08808700044df403d80022aba01ac001166d00be0008a9c805700044d54023800224d200dc00112450066000897e802f00044fd401580022652008c00111f1003e000895e8013000448740078002254a001c59700d90006000800f1f3e000400b800f01161334001800700260bc400a80090452006c1174009800200641d2839d002a004404582f104561ebc3a280db00da133400481fd03ee124c0118fc112210066000801701160bc400a80db00da133400180070026124c01581fd143e03cc00c888e8057000400b800f0926005404582f100da13340018229045e16942f98a1f01e50056000808b05e201340878105002a0f8401580a2802b0414000801701160bc4026810f083e12740178e7309de124c001802d0092004400a822b0f5e1d1406d806d000e00241c883df220a35141ad80351226010a01ac003002e00b4007808b000e084c11282d905be039432790b2805f004400a8017000e00243f2885d030622aa008c1130002005c00784cd0006022c1788007002600bc0088229003717c41908164802300bc2d28001001e022c26680ab00360e941ce822b0f5e1d1406d806d001207dc10780231f8212744438010805f000400b808b05e202ac001801b074a018c06d864080370004007808b05e21334089801b143e07f42d2822e8037005c00084cd286a022c178806d0006001c07987ed085e0434038899907c10056000801701160bc406d806d099a000c74385a50926287c00d80f31a2217cc01680148037005c04580db1d0e01b4001801b111200b411280148037022c06d8e870be6101c00a4019864205d200acdb100fa39d2007c0150036016c00d81b90032169410e820900da17bc3d4870d0012005c00980510bde1ea43d98735005e00943868009000200d415a81a50c12182c14d8605008a00f461d8493001e3052022c00300122844007930113ed00f62f787a90e1a069406d80070002002401e8b9d0926003c04c403d8516368a01ac5ef0f661cd43d8877f01b6001c00480170002004c52890710f7a2a4c1a7945d019e0c8c54b8e071b9202e2017c70d0dce001c0048003002e004c15d88f514a2264483887bd0e7a38ba00cc5ef0f521c34373801b01b6001c00481b90006005c0098019014a11bc15d82f1035623d452889910f7a3b5c1288e2e8033006c0018045002e00bc00d803d0702036c00d80030002002417884930032193c27e80351e21011600d80db0026000c0068001099a0f84a1a8d3f00da186422183c305e2223c10383448087036c1788e26803722a400040038036000424e80170116124c00181db03960bc40ec81b90bde1ea4386806d0026002427d8045083e010c739811b21ae13bc027805191ea410c48f404f8012164400985ef0f521c3427d87b30e6a1b9c027805120860ad459f8b570c12182c150800e80a3001c00480170026294483890fc809f001c00980090576344c52840458002022c2f787a90e1a1b9c00b8007002600240528fc105760fbc52888f5147e20740184043800607640e58001003638d4045841f03923faa00dc001093a022c178800303b606e42f787a90e1a005c00380130012014402787e510320aec9838da4800700042669589011617bc3d7874501b6124c0368009008a) (q (ReplayFast.packedGroup 6 0x39c020804c80bf164c032815300c2017a032c0350002124c04c800f052a209c39480aa80c3264c2ef804700020244421803e80bf00042c984930162264c14a8827014d0116000849300c20114058801b0242017c0194045808a018403380130022019405985a5006a0004249803326da048404c882f0f8a46fc34185c309a639e4066800880cb0114030806700260044000913f0b4a00d4000849300664db409080eb013202ac41781830f8a543c032868280cf011402380010926019a030c045008e0004249806100cf1694070406180c2000401a804509260c9c04c81210b4a00ca030c047000200d424980a301620144090803309d23acc0538007007e03cc1f2932e80bf011c01a80510002124c05886390146017c26d86830f861dfc274854b014d017e00080550012011c000849309663aca02ac00100de13340854045808e0eb401a80450066015402cc32301b60bc4a974055875a011401980551de6146c14a820500bd015601a8047067e14e49204045808e000424980df024203ac05880a9006a00042498099064e011c1af8563105e1f140d6868109a6170c004884102a100d66658034807f122c01c40358002127400080cb099a473403a8047092622a402b8035078600cc01c81510a4a00fc16682eb1e0604842e080dc807f000402380cb099a473403a8039007e00cc09084930a4a054401a83c305fe3c0a01fc0010926040201cc4cd092601bc083847f0013041c004403580020fc4065823a801301bc071400782d2029a000c05900ae011c01a80670072047401f80db008a004c00880610002015403c807f054e0022000c0070076031c4368097013e0002003c133024e078c04f800680c3004c0088045007e00e408e8067006a03ec0308133024e027c003955900ca0512030c05900ae041c75980330a5200fc07d80350026004414f80450072047402380db00ce00ec0308097013e0004240812900ca395a030c05900ae00ec01f80fb006a004c008829f008a00e408e807f07fe35dc05c80850045012608f80d6808b00e408e8035008e00fc02c8057008a012401d8013054a014c0088d7706c2006201fc039006a011c02c80570026004414f803f008a00ec6bb84890166006405284d10346018414691f313d900fe03b803f016f0d740194077806a004c008829f00720474033805900ae034c193803b012e01fc06a8488807f18dc0098011007204740338035007e019434187bf0f8a1c34084873520a203541a6808727bd019608d84d300ca046404f84d7023e024201fc637006a004c008829f007204740338047061e40a46b687230e4e06e40528f8f0f8a00140b590450e021a0c01f80c48073019c01a804700b2015c2e0807700b601ac01d80b51d6600cc29486370072028405b8cfb23ca005c21a80270222134c08d80130022030432a8489039a03b430f824d03ca03bcaab40c181ca00ac0d39316816f0a7c0ae40398c6e10e426b835323ca4c3c3a98307007102d61f28dff020d019e01a804700b2015c2e0806700ee016c6b9884b07ca041c21c80570076170473580330a5218dc6f591e5023e0a7c00883a90115019e02c8057038200d402385c1023a13a4056831b016600cc73c801106be170c14f80b500ce011406980b70d0102d601d8d77002100d6023805900ae02d40e080c109d202b401981531cf200d4058852906be04842e1803b1f021e1c2b840c180b2015c05ec5c1008502d602c80570b82010c023805900ae04740518051006a029c01d8013002201fc00d8161017a346ca2d80ad016901fe26880c30346018418f810702c6082c20985eb0b9201fa05ec0b100a218e40518035014e03cc0c19185019e3f0c06d80c1002102e604c80b906c2003a042d00f004d0166ac485071126050c449821101a2011c19f80db02ba04d410882b1030e39ac2998d731dba00cc67c85ab241e02140dc93dd017a03e41c8805907ca46fc3df870d0ed2383c0b540d18a660342062c0ab0162003c062804f2b0a02620a6c4d309ae009a068c0d1029905ae00086c882d3060c00d416781ee136c6144139827204bc0a48d60827304e46b2416381421042085c1070221035e26b80d71fe2180c0854161803602bc01a415f81d200c2054c01301510576009801082b300ec27240e381c6024a080c1010155055618088e882a700cc0018056827304e47864151819a013426a804e829b041c0508e530222024c00e94b482330284083811880db0f7c036414b87b601b20a4c3cd00d9051e1e5806c82730f3c036413187b201b2097c3d100d904b61e9806c82570f24036412387ae01b2090c3b300d900c625b8030823312e40184111897600c2083c3f3006103fe1fa803081e304ac01840e9898a00c2071c4c1006103462258030813f13441f54089813e00ca042c04b01fd01f6142852e805f1aa48234015877a300a008c0e9008e00bc008808900fa00542e08057030e04dc0688fc70efe1ccc279808480fb011c017801100fa04bc071407d8112004409b8183008e00bc04280e32ad20f7405440118022011c01780f100ae170400a808d051a02cc0d1806109a2046409b91f30062030c170807c81e3011c9bc801081c700c407880e301d3047400a85c10a0e015a071c0850112038c083876e81c704ec0428089064e210c0548d4301c6) (ReplayFast.packedGroup 6 0x2e82014c02b1749009e00085c10d4a00a401389e48053068c050804d1291009600080250d4a012c56d85c10346267a012c0491205008618280008033264c53440178d4a0002008c0250002008400b8499093e085c10c8d611e1a00440918ef726d20df400c9296804b3b842be808702263a0a010c017040e080c2be8ee0802f00840898e83002e021c1068ee0802f00040158021020a392c0878e25011e3aac01492790b5e011c2508499004a067401b8f09002e3c041bc89eb212e3bbc239887b1e15005e000802b004a008408285af1e1a49e478b8047094212648dc9199078a3c3c7858ec50ad23ee400b4021800216bc010822e806f000424c8f731e023c3409c80370226376403d8e82806f000424c84011ee63bdc0958f00804300046b08499093e213c78680110246008477b86450cce1e5c98480370cda14fa02bcf17000101568af800080a70004352804b187e014c2c980031886191498440538056000493c85af07820cfc3634049809200f401c8053005604cc09391830a961ddc7a592930b86000402580952061014e0238001060a01240028015802a0af4000846b0b5e025478b91b9180e014609080031e0901260248001009612645f2404d815a0592024c00100921284099404980920134027c499000101360238bea8093000493c8045009217044f240498056049c0c1802b024e17044cf814d097901160008045009249e456a4049805619e40938183029a3ef4000802b24f20b2a022c02b0002049c0c191eb0e5a3d2c15c402b80020c040154043853a18fc01d852919f500ae00085af00561d9a01ed279000100b60f48132805700ac016402f99a638840978e268057044c015402d805600040218cd11e2e012c2158047294600bc01186a70692043c016803926160a648f685af24f2126433a85f906ca18b48dc841306460a1c0839041008a53ecab0897d007a25e44aa815912c1011609f812502561f346d0404380023344025801300461a9c41694a1053247b42d79279254601f42fc4041827e04940a3923c807f18dc31c80f6807b0a7c14e8ab0806b15b40b3402fa9460004658811d008e000401a802f0026012c53c88f51526048400086a7060200ac2d79279053200b40878113017e451c1b28125050e410201cc4a1000100d6000802f0026008c2a18047006a00ec18184a1026e47b4015811d0b5e49e414c86190c5a043c01681130ece451c1b28973085635fc1438323208200c46b99561013a04fc47d40358002004c01a84a1026d00d60008023008e004c539802f14d20c0c9a48cd121de05f419191888067000478b80bf1e0900beaaa80008057000493c802a803b007449b82768057000465885af02a9008e24f8000803704e46ae8011827200447824019800219142cf8e651991005e07b8af909b22c1a008c1311e01003e0918d5c801316bc00040078cfa0002002c04b000300144548000800b005c0238007001e00240028019064e006a004c0010926013c19380b0800b00d4023800f000e000424980430012054400b800508760044026805101ce0502008c3270c72029c6af854a801f00042498043008e00240a88017000a00d404c802300a6025c051843b0c7221dc23a4007806a011c00480170002124c00380990046014c42180a2800f011c00b801300220004249804300120544007802b000e02c402480aa805700d402880e7023e404a003c8430c72029c0039184801f011c00b80130022000424980430012054402b800f0032006c048843b0c720a7ca3091d50f7e151c2a2854929fd00260ae8047000201bc01a8043002e1334004805300a2039c01590130236042a015c047006a036c0238043002e00d400480e7000213340028493020e3acc01c8a1f09ba0bc47404009806a005c0218001099a00142498009014e03cc00d80a30162001c2a586390ef21dec3c1870d0e861d1c39a847506a2041c7598fd102a60e44041806c801300d400b8047000201bc02184cd00120c8c06d8107007204442e790d70b6e0bc4a0f4009808e010c0008493001200fc9b640098002015408d946d0e4e1f1434184d30011005e0ae802b002e011c000802f0072173c3a5402f8002124c0158d7300d2005c00280470a4a05447818117022a055a00bc04700ae023400b85c100b5005e000803d0082124c046810d002e01141448639064e001402b80bb005e00cc0a985c30a524abc340404180ae023405e403d806a015c01585c100b900ae09e8000800b011c01a8001092600ac0ae8041000a010c0848779007a0264029855f012d00f6023802b02ba01040028043007a0004249809f06ba038201ec1090f7e00d409d80010926036c05c824b00a6411404b4005800a0d740008493016204840194005808e00ac01a80a30002124c028804102ba00f4064804301e64cac0dc800480871274000404180ae170401a80470002124c02e8043002e016c020849d00d50116918822709a6136c08d8080808355a404385b2805700ac020804700ae17040008493002e016c02281210c721ddc0198f4b1d6602ec3418151020d011600080350926017400b805b011604842a58033017601aa015c0350082000402380570926170402e801700b60ca409080b7005501061d68047006a01142c98153029201642c98035008e017c0298295104e))) (q (ReplayFast.packedGroup 5 0x2c416806300563c6a00fc009000a004c118822f052a003480e92971005001e2438006802b099411840118c7210dc26c8476800f0f0c1e2801f00e603d2000c005002a015c008804f007e00e40008067000e00cc034805f0086012a019c67909b200dc01d804d024251a43b287c300ee4112003c013026e017402d84d9024200ec7ca400180f6186400a8011009e00e400980330076001c09b8037084a0ca443680a1000202d40494037801200da003c015006600ec0088017009e00e402b804500923e043ac875d0b821d142ca89a515f21e7400380030856052a024c03b15c6170414e89f51aee068c4ac4045802200cc0278057002a002401d803701ee000c2e0807b0c2e005c00080b50b7a3d0402289a1052a068c12d9417120a044c686404580ae3d0400a801106525364436806d023100de00b88608067005402b8011009e00fc01c80230cf200cc5728aff15ee048426c8f9528d21d943e18075208900ce00a80570022013c01f8039002600cc09b8a9314f2048426c92b920a651a2019c011065201ec30c8009002a013c01c80230cf2015c0438027182a02240428761024200b4074808100c23bb2013c4d309ae02840838092802b013c01c8023002204cc0328009004a00643ca801517c9006603280130652009c00c842b000e4d22013c00900ca170404384d309ae1364013804513c9005626c80868023011c02c8011002a005c03d806b004600a65f58aeb00760a742e089fd034635dc4b04015809e307a008c023006e048431e803900222c0c56f803b0091004600a8059005200e471e80af053a00dc090863d08d6015c004807b0c32056445e8979006600440748081000201540188093029e03c407f80611f520d2a008c46b0a4a014c7818f951bfa04b40084033802e11ac0194059806e00e40098a97146218fc011804f14e629fc01d812100933e542698053020e01ec0508619012500de023805700262c1c6248a9b0046013c60380f7086e00ec71e845b0df21d7438a801724ce068c50c40298052019c035807a8053015c0098049008e00a402c8037053a14a401180650076195a024c0470091021e14e8329265648d449282d0810b2bdc71e8c1481073bec77a812f1ab502067b991970125014e26a84db00a501d603a803b00ed00ae01587d880031a14000407f80560f0203ec02b10fd01ee7e7800080f302540004077805634aa03ac02b059501be015851880db00ac8c9406b8c8e0002034c02b172d019e015809880cb00ac093406180560cfa02fc02b172901760158a5280b700ac52840598056295a026c02b1739012e0158aba809300ac56140378056) (q (ReplayFast.packedGroup 4 0x2400d842b00f618b430c802724710036000810500ae001c004801b085600e4011804f000a01940998025065200644c98be48017000407e8103009e026c0ad8009020a008c02b8005002620b413b918d1981000e01d80090002013c04d810301fa041401c802300ae001c00280d90026007c09b8015000608c41178295037240740069297008215dc3c88908800700540048001020603f40828039009e008c02b8007000a004c01b809b000a0a54147802b0402000c005882d12de018c020401580120004027809b020603f408280390046015c0038005008e056c00a803f051e0804037882d00fe3c546b4812f1e35005600080fd0206013c04d815b00f6186400481050072008c02b8007000a011c0098231045e0054147801d001a01bc2688867252e01fc0188f191e2a3b0c01a8f1a803f00ec0048001009e026c011810301fa041402b8005008e0364009801101ee000c00f815b008a08c41178015051e003403792970085011600080fd0206013c04d815b0012008c02b8005008e00fc147820100de20b4021c07d1e3500fe0048001020a015c002801308f608cc0fa828500f2330200fc0090002013c011810301fa041402b8007000a004c00f802b006f11ec1198071050a03d403c89368057002404d8005008e0a54147820100de) (ReplayFast.packedGroup 3 0x4200f402b8017008e000400980070046013c0048003000a002c028802914fd002e00280030012000408280fd00ae001c0178023008e004c54d8c070df200ec0058082800b000c0048001020a03f402b8007005e013c0118005008e004c60f8c49074e04840058f051aba048c0414003801200e40008105009e015c003800501b200340018019002a2b9457f8af7024200440078f0480330034001807b0c5a00e40278057000a019c019805e802b001401c800d00060024000810501fa015c003802f00f61864027809b0046011c0098015026e3054043802d09a6014c0af4015865200040828057000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36989 : (runProg 6 (evenMask 217) (s36989,get4 s36989 0) p36989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h76 h84 h93 h100 h102 h108 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36989 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4232,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5286,Z969,Z969⟩,⟨(R u102 Z1957 102),Z5777,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2939 57),Z7079,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z4558,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u71 Z1171 71),Z5390,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2221 108),Z6370,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4954 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1438 84),Z5497,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2450,(R Z6769 u28 28),Z2450,Z2450⟩,⟨Z3519,(R Z7749 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u8 Z773 8),Z5193,(R u8 Z773 8),(R u8 Z773 8)⟩,⟨(R u65 Z1694 65),Z5617,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6862,Z2657,Z2657⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),(R Z5315 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2018 71),Z5809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7130 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R Z5419 u93 93) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6622,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u126 Z3293 126),Z7503,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4974 u93 93),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1547 u93 93),(R (R Z5524 u93 93) u100 100),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2497 108),Z6792,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3591,Z7780,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z821 1),Z5213,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1746,Z5642,Z1746,Z1746⟩,⟨(R u84 Z2696 84),Z6899,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5335 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2100 57),Z5845,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),(R Z7178 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,Z4704,Z473,Z473⟩,⟨Z1331,Z5441,Z1331,Z1331⟩,⟨(R u126 Z2380 126),Z6726,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,(R Z7596 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4996 u100 100),Z657,Z657⟩,⟨(R Z1602 u93 93),(R Z5554 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6820,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3651⟩,⟨⟨Z882,(R Z5234 u93 93),Z882,Z882⟩,⟨(R Z1814 u100 100),(R Z5679 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6957,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4452,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1107,(R Z5357 u100 100),Z1107,Z1107⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6010,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4935,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1392,Z5473,Z1392,Z1392⟩,⟨Z2428,Z6748,Z2428,Z2428⟩,⟨Z3445,(R Z7692 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z702,Z5028,Z702,Z702⟩,⟨Z1650,(R Z5586 u93 93),Z1650,Z1650⟩,⟨(R Z2612 u118 118),(R Z6843 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3718⟩,⟨⟨(R u84 Z906 84),(R Z5256 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1843 u44 44),Z5753,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2865 117),Z7006,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1000 84),Z5292,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z1965 102),Z5788,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2946 57),Z7088,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z4570,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨(R u108 Z2225 108),Z6422,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3247,Z7453,Z3247,Z3247⟩⟩,⟨⟨(R u76 Z583 76),Z4959,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z5508,Z1461,Z1461⟩,⟨Z2454,Z6776,Z2454,Z2454⟩,⟨Z3525,(R Z7754 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z787,Z5198,Z787,Z787⟩,⟨(R u65 Z1701 65),Z5623,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z6867,Z2661,Z2661⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z5320,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2023 71),Z5818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z450,Z4650,Z450,Z450⟩,⟨(R u121 Z1270 121),(R Z5424 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z6682,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7520,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z626,Z4981,Z626,Z626⟩,⟨Z1560,(R (R Z5530 u93 93) u100 100),Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6798,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3612,Z7794,Z3612,Z3612⟩⟩,⟨⟨(R u65 Z840 65),Z5217,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5663 u100 100),Z1758,Z1758⟩,⟨(R u120 Z2703 120),Z6924,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4400 u93 93),Z141,Z141⟩,⟨Z1079,Z5342,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7240,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4732,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1339,(R Z5446 u100 100),Z1339,Z1339⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6731,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3352,Z7603,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5012,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R Z5560 u93 93),Z1606,Z1606⟩,⟨(R u54 Z2567 54),Z6826,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3663⟩,⟨⟨(R Z890 u20 20),Z5239,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1821,(R Z5685 u100 100),Z1821,Z1821⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),Z6980,(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩,Z4060⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4474 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,Z5373,Z1119,Z1119⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z3119,(R Z7357 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z523 76),Z4939,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1423 76),Z5479,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2433,(R Z6754 u28 28),Z2433,Z2433⟩,⟨Z3454,Z7703,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z5591 u100 100),Z1655,Z1655⟩,⟨Z2620,Z6848,Z2620,Z2620⟩,Z3735⟩,⟨⟨Z915,Z5270,Z915,Z915⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),Z5759,(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,⟨(R u120 Z2911 120),Z7048,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),Z5298,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5794,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z2951 121),Z7107,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4594,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),Z5402,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2271 108),(R Z6538 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3257,Z7461,Z3257,Z3257⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4965,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6783 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,(R Z7766 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z794,Z5202,Z794,Z794⟩,⟨Z1712,Z5630,Z1712,Z1712⟩,⟨Z2665,Z6875,Z2665,Z2665⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),Z5326,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u120 Z2064 120),Z5826,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),Z7150,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,Z4670,Z460,Z460⟩,⟨Z1288,(R Z5430 u93 93),Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),Z6716,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),Z4985,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,(R Z5544 u93 93),Z1585,Z1585⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7801,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5223 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5667 u100 100),Z1768,Z1768⟩,⟨(R u117 Z2757 117),(R Z6936 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4420 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1086 54),Z5346,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z7270,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z484,Z4924,Z484,Z484⟩,⟨(R Z1363 u28 28),(R Z5452 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6737,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3413,Z7641,Z3413,Z3413⟩⟩,⟨⟨Z684,Z5016,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5567 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2579 54),Z6832,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3670⟩,⟨⟨Z895,Z5245,Z895,Z895⟩,⟨Z1828,(R Z5691 u100 100),Z1828,Z1828⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6990,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z4072⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4490 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),Z5380,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2204,(R Z6130 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3205 126),(R Z7413 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,Z4944,Z535,Z535⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5483,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2439,Z6758,Z2439,Z2439⟩,⟨Z3489,(R Z7738 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5597 u100 100),Z1659,Z1659⟩,⟨Z2634,Z6853,Z2634,Z2634⟩,Z3754⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5276,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5763,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u120 Z2922 120),Z7060,(R u120 Z2922 120),(R u120 Z2922 120)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4292,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1009 84),Z5306,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2010 71),Z5800,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z7126,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4618,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5410,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6562 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3261 u125 125),Z7472,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4970 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1542 126),(R Z5519 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2486 108),Z6787,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3574,Z7773,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z803 76),(R Z5208 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1728,Z5636,Z1728,Z1728⟩,⟨Z2674,Z6886,Z2674,Z2674⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z5331 u93 93),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨(R u57 Z2089 57),Z5837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z7161,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4686,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5435,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6722,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3325,(R Z7591 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u93 93),(R Z4992 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1597,(R Z5550 u93 93),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6811,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z7830,Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z5228 u93 93),Z864,Z864⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5673 u100 100),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6940,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4436,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u54 Z1095 54),(R Z5353 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2145,Z5986,Z2145,Z2145⟩,⟨Z3071,Z7299,Z3071,Z3071⟩⟩,⟨⟨Z493,Z4929,Z493,Z493⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨Z2407,Z6742,Z2407,Z2407⟩,⟨Z3427,Z7657,Z3427,Z3427⟩⟩,⟨⟨Z695,Z5022,Z695,Z695⟩,⟨Z1640,(R Z5575 u93 93),Z1640,Z1640⟩,⟨Z2602,(R Z6839 u28 28),Z2602,Z2602⟩,Z3712⟩,⟨⟨(R u84 Z902 84),(R Z5250 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R Z5697 u100 100),Z1837,Z1837⟩,⟨(R u120 Z2859 120),(R Z6996 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4084⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4506 u100 100),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u71 Z1163 71),Z5384,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R Z6310 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3211,Z7437,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z574 76),Z4950,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5489,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2444,Z6764,Z2444,Z2444⟩,⟨Z3501,(R Z7745 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),Z5046,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z6857,Z2642,Z2642⟩,Z3759⟩,⟨⟨(R u84 Z947 84),Z5280,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1951 102),Z5769,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z7073,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4246,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z997 84),Z5287,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1959 102),Z5778,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2940 57),Z7080,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z4560,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u71 Z1172 71),Z5391,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2222 108),Z6394,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4956,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u76 Z1439 76),Z5498,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2451,Z6770,Z2451,Z2451⟩,⟨Z3521,(R Z7751 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z5194 u93 93),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5618,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6863,Z2658,Z2658⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1014 84),Z5317,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2019 71),Z5810,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7131 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z436,Z4644,Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5421 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6634,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u126 Z3294 126),Z7510,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4977 u93 93),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1553,(R (R Z5525 u93 93) u100 100),Z1553,Z1553⟩,⟨(R u108 Z2498 108),Z6795,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3593,Z7781,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),Z5214,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1755 102),Z5645,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2697 120),Z6902,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5338 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2112 121),Z5846,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3045 121),(R Z7192 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z476,Z4706,Z476,Z476⟩,⟨Z1336,Z5442,Z1336,Z1336⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6728,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3339,Z7597,Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4997 u100 100),Z663,Z663⟩,⟨(R Z1603 u93 93),(R Z5557 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2560,Z6822,Z2560,Z2560⟩,Z3654⟩,⟨⟨Z884,(R Z5235 u100 100),Z884,Z884⟩,⟨(R Z1815 u100 100),(R Z5680 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩,Z3885⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4464,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1110,(R Z5358 u100 100),Z1110,Z1110⟩,⟨(R u108 Z2164 108),Z6022,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3105 108),(R Z7333 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4936,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2429,Z6749,Z2429,Z2429⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z703,Z5029,Z703,Z703⟩,⟨Z1652,(R Z5588 u100 100),Z1652,Z1652⟩,⟨Z2613,(R Z6845 u28 28),Z2613,Z2613⟩,Z3719⟩,⟨⟨Z907,(R Z5257 u100 100),Z907,Z907⟩,⟨(R Z1844 u44 44),Z5754,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2866 117),Z7007,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4260 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),Z5293,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1968 102),Z5789,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2947 57),Z7096,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4584,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u8 Z1196 8),Z5397,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2226,Z6446,Z2226,Z2226⟩,⟨Z3254,Z7454,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z584 76),Z4960,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1464,(R (R Z5509 u93 93) u100 100),Z1464,Z1464⟩,⟨Z2463,Z6779,Z2463,Z2463⟩,⟨Z3563,(R Z7760 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z788,Z5199,Z788,Z788⟩,⟨(R u65 Z1703 65),Z5624,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z6868,Z2662,Z2662⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),Z5321,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7142,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z457,Z4652,Z457,Z457⟩,⟨(R u121 Z1271 121),(R Z5425 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6713,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7526 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z629,Z4982,Z629,Z629⟩,⟨Z1566,(R (R Z5531 u93 93) u100 100),Z1566,Z1566⟩,⟨(R u57 Z2515 57),Z6800,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z7795,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),(R Z5664 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6925,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4402 u93 93),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u54 Z1080 54),Z5343,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2121 121),Z5862,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3055 121),(R Z7252 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4921,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1340,(R Z5447 u100 100),Z1340,Z1340⟩,⟨(R u126 Z2390 126),Z6732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z7630,Z3353,Z3353⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5013,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z5564 u93 93),Z1614,Z1614⟩,⟨(R u54 Z2572 54),(R Z6829 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3665⟩,⟨⟨(R u84 Z891 84),Z5240,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R Z5686 u100 100),Z1822,Z1822⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6982 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4478 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),Z5374,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u126 Z3200 126),(R Z7359 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4940 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1425 84),Z5480,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2435,Z6755,Z2435,Z2435⟩,⟨Z3456,(R Z7733 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),Z5035,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,(R Z5592 u100 100),Z1656,Z1656⟩,⟨Z2621,Z6849,Z2621,Z2621⟩,Z3737⟩,⟨⟨Z917,Z5271,Z917,Z917⟩,⟨(R u102 Z1899 102),Z5760,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2912 120),Z7051,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4282,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1006 84),Z5301,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5795,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2952 121),(R Z7118 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4596,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z5403,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6542 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3258 u125 125),Z7466,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4966 u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6784,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3569,(R Z7768 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z796 76),Z5203,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1714,Z5631,Z1714,Z1714⟩,⟨Z2666,Z6876,Z2666,Z2666⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),(R Z5327 u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5827,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u57 Z3021 57),Z7153,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4672,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1296,(R Z5431 u100 100),Z1296,Z1296⟩,⟨Z2336,Z6718,Z2336,Z2336⟩,⟨Z3321,(R Z7588 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨Z1586,(R Z5545 u93 93),Z1586,Z1586⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6807,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R Z5225 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z5670 u100 100),Z1773,Z1773⟩,⟨(R u117 Z2758 117),Z6937,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5347,Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z5970,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7290,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z485,(R Z4925 u100 100),Z485,Z485⟩,⟨(R Z1364 u28 28),(R Z5453 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,⟨Z3415,(R Z7645 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z686,Z5019,Z686,Z686⟩,⟨Z1633,(R Z5570 u93 93),Z1633,Z1633⟩,⟨(R Z2584 u58 58),Z6833,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3707⟩,⟨⟨Z897,Z5246,Z897,Z897⟩,⟨Z1830,(R Z5692 u100 100),Z1830,Z1830⟩,⟨(R u120 Z2856 120),(R Z6992 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4492 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),Z5381,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R u126 Z3206 126),(R Z7424 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z538,Z4945,Z538,Z538⟩,⟨(R u84 Z1429 84),Z5486,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2440,Z6759,Z2440,Z2440⟩,⟨Z3491,(R Z7739 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),Z5041,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6854,Z2635,Z2635⟩,Z3756⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5277,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5766,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u120 Z2923 120),Z7061,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),Z5312,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2012 71),Z5802,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z7127,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4620,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5411,Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R Z6566 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3263 u125 125),Z7481,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z599,(R Z4971 u93 93),Z599,Z599⟩,⟨(R u126 Z1544 126),(R Z5520 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2487 108),Z6788,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3575,Z7774,Z3575,Z3575⟩⟩,⟨⟨(R Z808 u72 72),Z5209,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R Z1735 u38 38),Z5637,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2680,(R Z6891 u28 28),Z2680,Z2680⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R Z5332 u93 93),(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,⟨(R u57 Z2095 57),Z5838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z7164,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4688,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5436,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),Z6723,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,(R Z7592 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4993 u100 100),Z652,Z652⟩,⟨Z1598,(R Z5551 u93 93),Z1598,Z1598⟩,⟨(R u121 Z2547 121),Z6813,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7846,Z3644,Z3644⟩⟩,⟨⟨Z869,(R Z5229 u93 93),Z869,Z869⟩,⟨Z1802,(R Z5674 u100 100),Z1802,Z1802⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6944,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨Z290,Z4440,Z290,Z290⟩,⟨Z1103,(R Z5354 u100 100),Z1103,Z1103⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5990 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7300,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4930,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨Z2413,Z6743,Z2413,Z2413⟩,⟨Z3428,Z7685,Z3428,Z3428⟩⟩,⟨⟨Z699,Z5023,Z699,Z699⟩,⟨Z1641,(R Z5576 u93 93),Z1641,Z1641⟩,⟨(R Z2607 u118 118),(R Z6840 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3713⟩,⟨⟨(R u84 Z903 84),(R Z5251 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1839 u44 44),(R Z5700 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2860 120),(R Z6998 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4086⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z4508 u100 100),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u71 Z1165 71),Z5385,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2217 108),Z6318,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3228,Z7439,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z575 76),Z4951,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1435 84),Z5492,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2446,Z6766,Z2446,Z2446⟩,⟨Z3503,(R Z7746 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z754,Z5049,Z754,Z754⟩,⟨(R u1 Z1674 1),Z5612,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,Z6858,Z2645,Z2645⟩,Z3760⟩,⟨⟨(R u84 Z948 84),Z5283,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1952 102),Z5772,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7074,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),Z5290,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1961 102),Z5781,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2941 57),Z7083,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z4562,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u71 Z1174 71),Z5392,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2223 108),(R Z6410 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4957,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5501,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2452,Z6773,Z2452,Z2452⟩,⟨Z3522,(R Z7752 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u8 Z778 8),Z5195,(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R u65 Z1698 65),Z5619,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6864,Z2659,Z2659⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1015 84),Z5318,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2021 71),Z5816,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4646,Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5422 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7512 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z4978 u93 93),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1554,(R (R Z5526 u93 93) u100 100),Z1554,Z1554⟩,⟨Z2504,(R Z6796 u28 28),Z2504,Z2504⟩,⟨Z3595,Z7788,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z825 1),Z5215,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1756 102),Z5646,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6922 u28 28),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5339 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7197,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4708,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1337,(R Z5444 u100 100),Z1337,Z1337⟩,⟨(R u126 Z2384 126),Z6729,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,Z7598,Z3341,Z3341⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5000 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1604,(R Z5558 u93 93),Z1604,Z1604⟩,⟨(R u54 Z2561 54),Z6823,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3656⟩,⟨⟨(R Z885 u20 20),Z5237,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1816 u100 100),(R Z5681 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),(R Z6972 u28 28),(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4466,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z5361 u100 100),Z1114,Z1114⟩,⟨(R u108 Z2173 108),Z6026,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3107 108),(R Z7353 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z520 76),Z4937,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1421,Z5475,Z1421,Z1421⟩,⟨Z2430,Z6752,Z2430,Z2430⟩,⟨Z3451,(R Z7695 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z704,Z5030,Z704,Z704⟩,⟨Z1653,(R Z5589 u100 100),Z1653,Z1653⟩,⟨Z2616,(R Z6846 u28 28),Z2616,Z2616⟩,Z3722⟩,⟨⟨Z909,Z5268,Z909,Z909⟩,⟨Z1871,Z5755,Z1871,Z1871⟩,⟨(R u120 Z2909 120),Z7014,(R u120 Z2909 120),(R u120 Z2909 120)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4264,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z5296,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5790,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7097 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z4590,Z387,Z387⟩,⟨(R u120 Z1212 120),Z5398,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2241,(R Z6494 u28 28),Z2241,Z2241⟩,⟨Z3255,Z7458,Z3255,Z3255⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4961,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6780,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3564,(R Z7761 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z790 76),Z5200,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z6869,Z2663,Z2663⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1019 84),Z5322,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u8 Z2048 8),Z5822,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3018,Z7145,Z3018,Z3018⟩⟩,⟨⟨Z458,Z4654,Z458,Z458⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6714,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),(R Z7528 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,Z4983,Z632,Z632⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5542 u93 93),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 Z2521 57),Z6801,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,Z7796,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),Z5221,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5665 u100 100),Z1765,Z1765⟩,⟨(R u84 Z2707 84),Z6930,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4404 u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1082,Z5344,Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3056 121),(R Z7254 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4922,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,(R Z5448 u100 100),Z1341,Z1341⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6733,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3355,(R Z7633 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z679,Z5014,Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5565 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2573 54),Z6830,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3666⟩,⟨⟨(R u84 Z892 84),Z5241,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1824,(R Z5687 u100 100),Z1824,Z1824⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6983,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4482 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z5375,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2200,Z6082,Z2200,Z2200⟩,⟨(R u126 Z3202 126),Z7395,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4942,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1426 76),Z5481,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2437,Z6756,Z2437,Z2437⟩,⟨Z3458,(R Z7734 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,(R Z5593 u100 100),Z1657,Z1657⟩,⟨Z2623,Z6850,Z2623,Z2623⟩,Z3739⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5272,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5761,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u120 Z2914 120),(R Z7058 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4284,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),Z5302,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5796,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u121 Z2953 121),Z7120,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4600,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5406,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2274 108),(R Z6546 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3259 u125 125),Z7469,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4967 u93 93) u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1539 126),(R Z5515 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6785,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7769,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z797 76),Z5206,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1715,Z5632,Z1715,Z1715⟩,⟨Z2668,Z6881,Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5328 u93 93) u100 100),Z1023,Z1023⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7155,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4674,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5433,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z6720,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z649 u93 93),Z4989,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1588,(R Z5546 u93 93),Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z7824,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R Z5226 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5671 u100 100),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u117 Z2761 117),Z6938,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4430,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1089 54),Z5350,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2131,Z5974,Z2131,Z2131⟩,⟨(R u121 Z3060 121),(R Z7297 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z486,Z4927,Z486,Z486⟩,⟨Z1369,Z5464,Z1369,Z1369⟩,⟨Z2402,Z6740,Z2402,Z2402⟩,⟨Z3424,(R Z7649 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z692,Z5020,Z692,Z692⟩,⟨Z1634,(R Z5571 u93 93),Z1634,Z1634⟩,⟨Z2590,Z6834,Z2590,Z2590⟩,Z3708⟩,⟨⟨Z899,(R Z5248 u100 100),Z899,Z899⟩,⟨Z1831,(R Z5693 u100 100),Z1831,Z1831⟩,⟨(R u120 Z2857 120),(R Z6993 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4494 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),(R Z6194 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3209 126),(R Z7434 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z545,Z4946,Z545,Z545⟩,⟨(R u84 Z1431 84),Z5487,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2441,Z6761,Z2441,Z2441⟩,⟨Z3495,(R Z7741 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5609,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,Z6855,Z2637,Z2637⟩,Z3757⟩,⟨⟨(R u84 Z944 84),Z5278,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1911 117),Z5767,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2924 120),Z7066,(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1011 84),(R Z5313 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2013 71),Z5805,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z7128 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4622,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6602,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u126 Z3291 126),Z7486,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z605,(R Z4972 u93 93),Z605,Z605⟩,⟨(R u126 Z1545 126),(R (R Z5522 u93 93) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2489,Z6790,Z2489,Z2489⟩,⟨Z3579,Z7777,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z5210 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),Z5638,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2693 120),Z6892,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4372 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R Z5333 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2097 57),Z5841,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7165,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4692,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1319,Z5437,Z1319,Z1319⟩,⟨(R Z2347 u125 125),Z6724,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3327,(R Z7594 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z653,(R Z4994 u100 100),Z653,Z653⟩,⟨(R Z1600 u93 93),(R Z5552 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2548 121),Z6816,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨Z873,(R Z5230 u93 93),Z873,Z873⟩,⟨Z1805,(R Z5675 u100 100),Z1805,Z1805⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6949 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4448,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1104,(R Z5355 u100 100),Z1104,Z1104⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5998,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7305,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4931,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨(R (R Z2423 u15 15) u39 39),Z6745,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3430,(R Z7689 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z700,Z5024,Z700,Z700⟩,⟨Z1643,(R Z5579 u93 93),Z1643,Z1643⟩,⟨(R Z2608 u118 118),(R Z6841 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3715⟩,⟨⟨(R u84 Z904 84),(R Z5252 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1840 u44 44),(R Z5701 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u117 Z2862 117),(R Z6999 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4088⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4510 u100 100),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u71 Z1167 71),Z5388,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2219 108),Z6342,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3231,(R Z7444 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4952 u93 93),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u76 Z1436 76),Z5493,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2448,Z6767,Z2448,Z2448⟩,⟨Z3505,(R Z7747 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z758,Z5050,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6860,Z2647,Z2647⟩,Z3761⟩,⟨⟨(R u84 Z952 84),Z5284,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1954 102),Z5773,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7075,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),Z5291,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1963 102),Z5782,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2945 57),Z7084,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4564,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u71 Z1175 71),Z5395,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2224 108),Z6418,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3237 u61 61),(R Z7451 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4958,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1459,Z5502,Z1459,Z1459⟩,⟨Z2453,Z6774,Z2453,Z2453⟩,⟨Z3524,(R Z7753 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z785 76),(R Z5196 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z5620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6866,Z2660,Z2660⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4322 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),Z5319,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7135 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z446,Z4648,Z446,Z446⟩,⟨(R u121 Z1265 121),(R Z5423 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6650,Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z7513,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4979 u100 100),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1557,(R (R Z5527 u93 93) u100 100),Z1557,Z1557⟩,⟨Z2507,Z6797,Z2507,Z2507⟩,⟨Z3596,Z7789,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),Z5216,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1757 102),Z5652,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2701 84),Z6923,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5340 u100 100),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R Z7217 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4730,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1338,(R Z5445 u100 100),Z1338,Z1338⟩,⟨(R u126 Z2386 126),Z6730,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z7602,Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5001 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1605 u93 93),(R Z5559 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u54 Z2566 54),Z6824,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3661⟩,⟨⟨(R Z887 u20 20),Z5238,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z5682 u100 100),Z1819,Z1819⟩,⟨(R (R (R (R Z2849 u23 23) u39 39) u53 53) u56 56),Z6973,(R (R (R (R Z2849 u23 23) u39 39) u53 53) u56 56),(R (R (R (R Z2849 u23 23) u39 39) u53 53) u56 56)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4468,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,(R Z5362 u100 100),Z1116,Z1116⟩,⟨(R u108 Z2177 108),(R Z6062 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3117 108),(R Z7355 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4938 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1422 84),Z5476,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2431,Z6753,Z2431,Z2431⟩,⟨Z3452,Z7697,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R Z5590 u100 100),Z1654,Z1654⟩,⟨Z2619,(R Z6847 u28 28),Z2619,Z2619⟩,Z3733⟩,⟨⟨Z910,Z5269,Z910,Z910⟩,⟨(R (R (R (R Z1894 u5 5) u38 38) u39 39) u53 53),Z5756,(R (R (R (R Z1894 u5 5) u38 38) u39 39) u53 53),(R (R (R (R Z1894 u5 5) u38 38) u39 39) u53 53)⟩,⟨(R u120 Z2910 120),Z7034,(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4266 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1003 84),Z5297,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5791,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z2949 121),Z7105,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4592,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5401,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2269 108),(R Z6534 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3256,Z7459,Z3256,Z3256⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4964,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6782,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3566,(R Z7762 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z791 76),Z5201,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨Z2664,Z6871,Z2664,Z2664⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),Z5325,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5823,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u57 Z3019 57),Z7147,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5429 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6715,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,(R Z7529 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z638,Z4984,Z638,Z638⟩,⟨Z1584,(R Z5543 u93 93),Z1584,Z1584⟩,⟨(R u57 Z2522 57),Z6804,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,Z7798,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R Z5222 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R Z5666 u100 100),Z1767,Z1767⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6935,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1083 54),Z5345,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3057 121),(R Z7255 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4923 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1358,(R Z5449 u100 100),Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z6735,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,Z7634,Z3412,Z3412⟩⟩,⟨⟨Z681,Z5015,Z681,Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5566 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6831,Z2576,Z2576⟩,Z3668⟩,⟨⟨(R u84 Z894 84),Z5242,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R Z5688 u100 100),Z1825,Z1825⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6984,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4486 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z5376,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2202,Z6094,Z2202,Z2202⟩,⟨(R u126 Z3203 126),(R Z7401 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4943,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1427,Z5482,Z1427,Z1427⟩,⟨Z2438,Z6757,Z2438,Z2438⟩,⟨Z3488,(R Z7736 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,(R Z5596 u100 100),Z1658,Z1658⟩,⟨Z2632,Z6851,Z2632,Z2632⟩,Z3741⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5275,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1902 102),Z5762,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2921 120),Z7059,(R u120 Z2921 120),(R u120 Z2921 120)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4288,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z5305,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2007 71),Z5797,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z7123,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1223 120),Z5407,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6550 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3260 u125 125),Z7471,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4969 u93 93),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1541 126),(R Z5516 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2485 108),Z6786,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3572,Z7771,Z3572,Z3572⟩⟩,⟨⟨Z800,Z5207,Z800,Z800⟩,⟨Z1726,Z5633,Z1726,Z1726⟩,⟨Z2669,Z6883,Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5330 u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2086 57),Z5831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7156,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4676,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R Z6721 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3323,(R Z7590 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u93 93),Z4990,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1589,(R Z5549 u93 93),Z1589,Z1589⟩,⟨(R u121 Z2542 121),Z6809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7825,Z3620,Z3620⟩⟩,⟨⟨Z859,(R Z5227 u93 93),Z859,Z859⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5672 u100 100),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6939,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨Z247,Z4432,Z247,Z247⟩,⟨(R u54 Z1092 54),Z5351,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3069,Z7298,Z3069,Z3069⟩⟩,⟨⟨Z491,Z4928,Z491,Z491⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨Z2404,Z6741,Z2404,Z2404⟩,⟨Z3425,(R Z7650 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z693,Z5021,Z693,Z693⟩,⟨Z1635,(R Z5572 u93 93),Z1635,Z1635⟩,⟨Z2596,Z6837,Z2596,Z2596⟩,Z3710⟩,⟨⟨(R u84 Z901 84),(R Z5249 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z5696 u100 100),Z1834,Z1834⟩,⟨(R u120 Z2858 120),(R Z6994 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4082⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z4496 u100 100),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1161 71),Z5383,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),Z6306,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7436,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4947,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1432 76),Z5488,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2443,Z6762,Z2443,Z2443⟩,⟨Z3500,(R Z7743 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1669 1),Z5610,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2639,Z6856,Z2639,Z2639⟩,Z3758⟩,⟨⟨(R u84 Z945 84),Z5279,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1914 117),Z5768,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R Z2925 u118 118) 120),(R Z7072 u28 28),(R u120 (R Z2925 u118 118) 120),(R u120 (R Z2925 u118 118) 120)⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1012 84),Z5314,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2016 71),Z5806,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7129 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5418 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6610,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7502 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z609,(R Z4973 u93 93),Z609,Z609⟩,⟨(R u126 Z1546 126),(R (R Z5523 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2491 108),Z6791,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3589,Z7779,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),Z5641,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2694,Z6894,Z2694,Z2694⟩,Z3839⟩⟩,⟨⟨⟨Z87,(R (R Z4374 u93 93) u100 100),Z87,Z87⟩,⟨(R u117 Z1056 117),(R Z5334 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2099 57),Z5842,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z7172,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z472,Z4702,Z472,Z472⟩,⟨Z1320,Z5438,Z1320,Z1320⟩,⟨(R u126 Z2377 126),Z6725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,(R Z7595 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z654,(R Z4995 u100 100),Z654,Z654⟩,⟨(R Z1601 u93 93),(R Z5553 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6819 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3649⟩,⟨⟨Z881,(R Z5233 u93 93),Z881,Z881⟩,⟨(R Z1813 u100 100),(R Z5678 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6950,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4450,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1105,(R Z5356 u100 100),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z6002,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7310 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4932,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨(R (R Z2427 u15 15) u39 39),Z6746,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z701,Z5027,Z701,Z701⟩,⟨Z1646,(R Z5580 u93 93),Z1646,Z1646⟩,⟨(R Z2611 u118 118),(R Z6842 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3716⟩,⟨⟨(R u84 Z905 84),(R Z5253 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1842 u44 44),(R Z5707 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u117 Z2863 117),Z7002,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4092⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R Z4512 u100 100),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u71 Z1169 71),Z5389,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2220 108),(R Z6362 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4953,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5494,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2449,Z6768,Z2449,Z2449⟩,⟨Z3517,(R Z7748 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u8 Z772 8),Z5056,(R u8 Z772 8),(R u8 Z772 8)⟩,⟨(R u65 Z1692 65),Z5616,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6861,Z2655,Z2655⟩,Z3762⟩,⟨⟨Z958,Z5285,Z958,Z958⟩,⟨(R u102 Z1955 102),Z5774,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 (R Z2930 u118 118) 120),Z7077,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩,Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36989 ok36989)
