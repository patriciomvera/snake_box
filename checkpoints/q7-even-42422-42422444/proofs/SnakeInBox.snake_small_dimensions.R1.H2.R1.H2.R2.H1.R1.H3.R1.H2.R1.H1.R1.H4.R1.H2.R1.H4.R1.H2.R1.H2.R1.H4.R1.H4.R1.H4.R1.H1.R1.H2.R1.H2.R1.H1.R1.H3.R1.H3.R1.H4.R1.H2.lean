import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s34777 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080971915) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 1053958872312397908) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7969741112153366380552) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857656139946)) (node (node (lf 92919001391241) (lf 131948912115719) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 8486529189186280128556) (lf 11342749833) (lf 11342749833)) (node (lf 16040714443) (lf 7969759128750899150860) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 11879456905) (lf 102266796441658) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 1035947773143072858) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415303) (lf 7674566193072293806102) (lf 135804250415303) (lf 135804250415303)) (lf 3490077)) (node (node (lf 119307817394325) (lf 8043735265026314502172) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341791) (lf 1053965465221333064) (lf 4228341791) (lf 4228341791)) (node (lf 123709622460577) (lf 7969876233336327274528) (lf 123709622460577) (lf 123709622460577)) (lf 3440987))) (node (node (node (lf 1204359) (lf 1035922481624170540) (lf 1204359) (lf 1204359)) (node (lf 1315106069726666786) (lf 918833291573428268) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1663051) (lf 8781623031379431981064) (lf 1663051) (lf 1663051)) (lf 69826572574827)) (node (node (lf 80999653353768227677749252) (lf 1080989264223535204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 128655075737706) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 7969669061156398088212) (lf 132506252353741) (lf 132506252353741)) (lf 25233899608)) (node (node (lf 14161207443) (lf 963886878691082324) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1144042960293183594) (lf 12550840499) (lf 12550840499)) (node (lf 6510288983) (lf 7674728322658879438870) (lf 6510288983) (lf 6510288983)) (lf 3195179)) (node (node (lf 85232590957989897410068490) (lf 1026915284315570220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926021586976) (lf 8855491109851092566092) (lf 175926021586976) (lf 175926021586976)) (node (lf 6778806309) (lf 7969930278730879074340) (lf 6778806309) (lf 6778806309)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 119858848161882) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 1053942379906416684) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 6051207673089068548108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735727)) (node (node (lf 647185) (lf 12080971928) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 123157382692936) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7969714097152671875092) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 117108257235077) (lf 1080992563630833770) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 1144030865799495764) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7969714100451206758426) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 1279039888305586188) (lf 131953476305008) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 8486529212276024311894) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 7231979457584931782704) (lf 16577847527) (lf 16577847527)) (lf 3408255))) (node (node (node (lf 73735) (lf 123157517230176) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 7822338316140471222316) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968260748) (lf 7969687071156861091852) (lf 114362968260748) (lf 114362968260748)) (lf 16175194321)) (node (node (lf 1187857) (lf 1035922482496585772) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 981901279079645268) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 7674737328758622568468) (lf 118761551708308) (lf 118761551708308)) (lf 3293455)) (node (node (lf 100615582834835) (lf 954862087518715932) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325107) (lf 1026932871938015304) (lf 12819325107) (lf 12819325107)) (node (lf 17114554575) (lf 8781623041275036631066) (lf 17114554575) (lf 17114554575)) (lf 3178833)) (node (node (lf 4228112411) (lf 116559507521608) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 6051162634893771505672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175112361) (lf 8781532989073698357310) (lf 16175112361) (lf 16175112361)) (lf 117657945825366)))) (node (node (node (node (lf 155659) (lf 117659019599958) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1053959971824025686) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 7674638242969750470664) (lf 44535120453701) (lf 44535120453701)) (lf 925803)) (node (node (lf 756688309476966532) (lf 1080976070084001868) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 58827831877675) (lf 8855473077860397006892) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 7674638245168773726220) (lf 1712209) (lf 1712209)) (lf 974951)) (node (node (lf 14027202705) (lf 139650191786110) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1035951071677956192) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134423) (lf 6494019608349008805910) (lf 14430134423) (lf 14430134423)) (lf 3244321)) (node (node (lf 7969714099905612644488) (lf 8634103132980131954716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551866551) (lf 1080989262411497544) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181492323) (lf 8781541979780278698016) (lf 7181492323) (lf 7181492323)) (lf 3408225))) (node (node (node (lf 1335435) (lf 12215287947) (lf 1335435) (lf 1335435)) (node (lf 95119098552483) (lf 1008905284121002028) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291233317385855918090) (lf 6051198665889813790732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 69826438324303)) (node (node (lf 112709673787525) (lf 1080990361923141643) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 918836590645182522) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670284) (lf 7231817312605183361044) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 210015244697662)) (node (node (lf 1220629) (lf 1008923974476496982) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1008908583326974010) (lf 12282388643) (lf 12282388643)) (node (lf 5973385289) (lf 8781541974282720559126) (lf 5973385289) (lf 5973385289)) (lf 3326251)) (node (node (lf 981870491076804746) (lf 1144008874627416108) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6644342851) (lf 8634040113371674230868) (lf 6644342851) (lf 6644342851)) (node (lf 125909316706469) (lf 7969885243834116915238) (lf 125909316706469) (lf 125909316706469)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 126455917895782) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8412553061706957799468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 7305586270103599759372) (lf 44535388921925) (lf 44535388921925)) (lf 140203773485263)) (node (node (lf 647215) (lf 116559508078676) (lf 647215) (lf 647215)) (node (lf 11879686285) (lf 131953475846216) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 7305676346494193844244) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 1026913084487008284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855784546461073558) (lf 1080989267109216356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558295504352788506) (lf 6494019610548032061466) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211591)) (node (node (lf 86322065875085) (lf 112162401222732) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692805) (lf 8855473100950141190230) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 7674728336952530599984) (lf 15503777959) (lf 15503777959)) (lf 9060286475))) (node (node (node (lf 1122439) (lf 126456051843083) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 9371864818334892130348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465227) (lf 7231844329804901122060) (lf 5436465227) (lf 5436465227)) (lf 132507124760752)) (node (node (lf 5435957261) (lf 102266662223930) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1053958873117704276) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 7969903248337021779988) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 819738705199775878) (lf 1035926880811532316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550758555) (lf 1008922871206674504) (lf 12550758555) (lf 12550758555)) (node (lf 139653010899150) (lf 7969759139746015428640) (lf 139653010899150) (lf 139653010899150)) (lf 3342673)) (node (node (lf 6509830173) (lf 125355600674888) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 5682263782215928414216) (lf 1630279) (lf 1630279)) (node (lf 15436906664) (lf 8781587032269226901566) (lf 15436906664) (lf 15436906664)) (lf 125354527252580)))) (node (node (node (node (lf 548883) (lf 131952670539787) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1026943871617892448) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 7674701293364533772296) (lf 44535120453641) (lf 44535120453641)) (lf 925797)) (node (node (lf 352267) (lf 1008922874092453972) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 12215287880) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192777) (lf 7969849200743446724620) (lf 62128917192777) (lf 62128917192777)) (lf 7986798679)) (node (node (lf 1812111379) (lf 116558433779784) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 1035953270701211748) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16577650839) (lf 7674638250666331865110) (lf 16577650839) (lf 16577650839)) (lf 3309861)) (node (node (lf 972865490711117960) (lf 98967590600748) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139650796044470) (lf 8855392030659290234956) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369789603) (lf 8781623044573571514400) (lf 15369789603) (lf 15369789603)) (lf 3391845))) (node (node (node (lf 1597603) (lf 12080734280) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1080962878159061036) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509478091) (lf 7010429357724455305228) (lf 129206509478091) (lf 129206509478091)) (lf 110621361574202983892762670)) (node (node (lf 112711552835717) (lf 774704908015599644) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251173) (lf 1026922981702271034) (lf 3020251173) (lf 3020251173)) (node (lf 1080987069898653840) (lf 7969687075554907602964) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114718399)) (node (node (lf 86321931657363) (lf 1026943870544150624) (lf 86321931657363) (lf 86321931657363)) (node (lf 6863008549520194945170) (lf 123157516910664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509721) (lf 6125039693076896153626) (lf 123709622509721) (lf 123709622509721)) (lf 3359035)) (node (node (lf 1286173) (lf 112162267005004) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 8634103163766457532500) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7674638261661448142890) (lf 61029808136231) (lf 61029808136231)) (lf 3473785))) (node (node (node (lf 10000375941) (lf 128654941184106) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368157466630) (lf 954857684640268332) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5167996941) (lf 8781325796003048243212) (lf 5167996941) (lf 5167996941)) (lf 9372026984762366017710)) (node (node (lf 1433745) (lf 128654135984234) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 981896881033134156) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 7305703368091958116372) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 7822194192156302082076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 1144046258962284656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410617757850) (lf 7674638252865355120666) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 10805813397) (lf 125356540756068) (lf 10805813397) (lf 10805813397)) (node (lf 125907840311491) (lf 8634112179761805312100) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 7969885249331675054128) (lf 135805726941383) (lf 135805726941383)) (lf 12080840839))) (node (node (node (lf 1122313) (lf 102263910105146) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 8634031084182186917932) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731147) (lf 7969714092754625363980) (lf 7449731147) (lf 7449731147)) (lf 811091)) (node (node (lf 3288604689) (lf 117659825012822) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1008923976355545174) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 6493947550754970746902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293463)) (node (node (lf 963870385950048390) (lf 837769596718497820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1532077) (lf 1144030862041055304) (lf 1532077) (lf 1532077)) (node (lf 53332287299617) (lf 7969786161343779700768) (lf 53332287299617) (lf 53332287299617)) (lf 3490133)) (node (node (lf 123705863938193) (lf 963882481718313036) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 6493947543058389352456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 7969903274725300846660) (lf 7449960491) (lf 7449960491)) (lf 98966516588572)))) (node (node (node (node (lf 1138821) (lf 918828891312324652) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 1144042959487877226) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (lf 827437)) (node (node (lf 1400971) (lf 1035945568885194763) (lf 1400971) (lf 1400971)) (node (lf 129204361715875) (lf 119858982715482) (lf 129204361715875) (lf 129204361715875)) (node (lf 101553901350691461298454544) (lf 7969885229540465754124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16577781975)) (node (node (lf 12013707411) (lf 954875281389813836) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1053968768722354278) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 7674701301061115166742) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 50031738724379) (lf 918828893258481708) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 8634103159368411021388) (lf 516145) (lf 516145)) (node (lf 15772442819) (lf 7969786163542802956324) (lf 15772442819) (lf 15772442819)) (lf 3244399))) (node (node (node (lf 2483101701) (lf 116560313278548) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 918834391085056044) (lf 125906229469349) (lf 125906229469349)) (node (lf 129206509461699) (lf 7674512144379207122956) (lf 129206509461699) (lf 129206509461699)) (lf 132507192090799)) (node (node (lf 7527046286980976582794) (lf 1053928084913078300) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 112162266251336) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 7231844334202947633172) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 86321931657349) (lf 1144037460855996512) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517749035156) (lf 963886880704348244) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008925627905638552) (lf 7231844337501482516506) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277119)) (node (node (lf 18143888187405) (lf 123157383282784) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 8855491114249139077204) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 7969885246033140170794) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 112162400952396) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707747) (lf 1026915279751938092) (lf 100616656707747) (lf 100616656707747)) (node (lf 112713566560397) (lf 7231817308207136849932) (lf 112713566560397) (lf 112713566560397)) (lf 9372022478413690945710)) (node (node (lf 1433735) (lf 94568201125932) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1053954475071193164) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 7231979442191768993812) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 100067639001116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 8486529196882861523002) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114603735) (lf 7453376403172240179226) (lf 17114603735) (lf 17114603735)) (lf 3195211)) (node (node (lf 2214846491) (lf 918836589839876154) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 9372026979807314968678) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 8781623053369664536624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10201653320))) (node (node (node (lf 1188989884648439812) (lf 119856096297032) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879653543) (lf 8634040091381441675308) (lf 11879653543) (lf 11879653543)) (node (lf 1712335) (lf 7969732107153134878732) (lf 1712335) (lf 1712335)) (lf 2023635)) (node (node (lf 10805715085) (lf 126455918035046) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1080981570393604182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 6493974572352735019030) (lf 119311441748119) (lf 119311441748119)) (lf 3277083)) (node (node (lf 88520954929289) (lf 1026906483658915868) (lf 88520954929289) (lf 88520954929289)) (node (lf 1417373) (lf 1080981565829988424) (lf 1417373) (lf 1417373)) (node (lf 1585320401054597152) (lf 7674701306558673305632) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473751)) (node (node (lf 123156108116120) (lf 1053954474265886796) (lf 123156108116120) (lf 123156108116120)) (node (lf 118211393151171) (lf 7969714090555602108424) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407411962027) (lf 7969930297422576746566) (lf 131407411962027) (lf 131407411962027)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 155653) (lf 12215189639) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1144030864859971668) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 6494019600652427411464) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130857655943338)) (node (node (lf 6198790635083801870468) (lf 1026932874555457612) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653513) (lf 8634103141776224976940) (lf 11879653513) (lf 11879653513)) (node (lf 1695943) (lf 8781415867995595816972) (lf 1695943) (lf 1695943)) (lf 135255098540210)) (node (node (lf 14026940553) (lf 12215058504) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1053962171652587610) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 7969714098252183502870) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 119307280490633) (lf 9371900838335818137628) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341883) (lf 1144037459110920264) (lf 8523341883) (lf 8523341883)) (node (lf 123709555343520) (lf 8781532972581023940640) (lf 123709555343520) (lf 123709555343520)) (lf 3490139))) (node (node (node (lf 1335431) (lf 1053936880133685292) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 954862088592457772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 5534689831825006821388) (lf 58829979623499) (lf 58829979623499)) (lf 69826572574823)) (node (node (lf 81000833945388945089052676) (lf 1144039659006836836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 131953610621040) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556881) (lf 5903651739295679725588) (lf 123709085556881) (lf 123709085556881)) (lf 2089087)) (node (node (lf 12013756563) (lf 1008922874964869204) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1144046258828066928) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 7969876227838769135638) (lf 5973401673) (lf 5973401673)) (lf 3244331)) (node (node (lf 120407060603027) (lf 1035922483570327596) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7231979452087373643814) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 123157383012448) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 1080963977670688812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634058124478226456714) (lf 6272568601973985820684) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140203773485287)) (node (node (lf 253963) (lf 12215189656) (lf 253963) (lf 253963)) (node (lf 11611234445) (lf 125356405981256) (lf 11611234445) (lf 11611234445)) (node (lf 14698602707) (lf 7969732111551181389844) (lf 14698602707) (lf 14698602707)) (lf 3482023)) (node (node (lf 117110136316053) (lf 774711505353801756) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 1035945574254035030) (lf 135802505322663) (lf 135802505322663)) (node (lf 190221619183690) (lf 6493992588950267789338) (lf 190221619183690) (lf 190221619183690)) (lf 3178821)) (node (node (lf 88521223397525) (lf 139650057699454) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 8634103164865969160278) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 7305766433879904206896) (lf 16040911047) (lf 16040911047)) (lf 3441023))) (node (node (node (lf 188423) (lf 125356540485732) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 8412634126500250615852) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713499443340) (lf 6272613637970259607564) (lf 112713499443340) (lf 112713499443340)) (lf 16175194289)) (node (node (lf 1140957193) (lf 1053936881006100524) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1008922876843917396) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 7969885233938512265236) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326223)) (node (node (lf 118207768879251) (lf 981883685282988060) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325099) (lf 1053954470104891464) (lf 12819325099) (lf 12819325099)) (node (lf 17114521807) (lf 7969732118148251156512) (lf 17114521807) (lf 17114521807)) (lf 3211601)) (node (node (lf 4228112407) (lf 117659019165768) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 6272523563778688778248) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16108011748) (lf 7674737351848366751806) (lf 16108011748) (lf 16108011748)) (lf 117657945858134)))) (node (node (node (node (lf 286731) (lf 125355600994404) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1144031964371599446) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 7969786148149640167432) (lf 48933166964805) (lf 48933166964805)) (lf 876645)) (node (node (lf 756688309946753158) (lf 963886877550231636) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 90067113590792198824411146) (lf 8855491092258906521644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 7969786150348663422988) (lf 62128917192783) (lf 62128917192783)) (lf 974935)) (node (node (lf 7674638256168252833928) (lf 918836588766134330) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 1053965470187470944) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 8781415873493153955862) (lf 118211661586583) (lf 118211661586583)) (lf 3178789)) (node (node (lf 972865490711134356) (lf 8855464061865049227292) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551866543) (lf 1080992560946430024) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504023779) (lf 7969903254934091546656) (lf 15504023779) (lf 15504023779)) (lf 3440993))) (node (node (node (lf 1597579) (lf 102266662084666) (lf 1597579) (lf 1597579)) (node (lf 99517145063587) (lf 1026919682630516780) (lf 99517145063587) (lf 99517145063587)) (node (lf 99740291233317385788735498) (lf 6124985642184786214924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110620845065368920025317422)) (node (node (lf 112710479126669) (lf 1144040757645852683) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 954865387664212026) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 7305604288900155785236) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783983)) (node (node (lf 46731190509587) (lf 1026938372986011734) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 1026922981836488762) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 7674755344256643710998) (lf 6510288969) (lf 6510288969)) (lf 3178801)) (node (node (lf 981886983818403978) (lf 12215287976) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5033746499) (lf 8855401042256591503444) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 7010555475006696325162) (lf 15369543845) (lf 15369543845)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 126455917625355) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8633913990591875072044) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (lf 140203773485231)) (node (node (lf 81605370723245044590002182) (lf 117659019706454) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611185293) (lf 139650057355336) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 7969759133148945661972) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 7822122132367603810436) (lf 810742501396021276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161190) (lf 1144039661892517988) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698569931) (lf 7305676349792728727578) (lf 14698569931) (lf 14698569931)) (lf 3227975)) (node (node (lf 10537361557) (lf 116560447733844) (lf 10537361557) (lf 10537361557)) (node (lf 55531042086981) (lf 9371981935014948159574) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 7969876242132420296752) (lf 131407143526599) (lf 131407143526599)) (lf 85772108652572))) (node (node (node (lf 1237127) (lf 128655075401834) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 7896161321232462676012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 7305631306099873546252) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 2214731785) (lf 12080840776) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1080980470881976404) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 7969930269934786052116) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 963853893275631750) (lf 1053941279321047068) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 1026937269984591944) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010866382) (lf 8781415878990712094752) (lf 139653010866382) (lf 139653010866382)) (lf 3375445)) (node (node (lf 10625756950164884652048) (lf 128654135607368) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 5903624711100845686792) (lf 47833655337027) (lf 47833655337027)) (node (lf 16108011688) (lf 7674737355146901635140) (lf 16108011688) (lf 16108011688)) (lf 128653062135914)))) (node (node (node (node (lf 548899) (lf 98967590363180) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1080989266169692260) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 7969849198544423469064) (lf 48933166964745) (lf 48933166964745)) (lf 925773)) (node (node (lf 614411) (lf 1035944469373550603) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 112162401321036) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750363153) (lf 7305793435686459179020) (lf 53331750363153) (lf 53331750363153)) (lf 17114783975)) (node (node (lf 1812127763) (lf 117657945423944) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1053967669210726500) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 7969786155846221561878) (lf 135804116066455) (lf 135804116066455)) (lf 3162407)) (node (node (lf 1269787) (lf 100067102228524) (lf 1269787) (lf 1269787)) (node (lf 139650796044462) (lf 8486466156383682871372) (lf 139650796044462) (lf 139650796044462)) (node (lf 15772475619) (lf 6494019616045590200356) (lf 15772475619) (lf 15772475619)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 112162266734668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 1144013272942362668) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410282221763) (lf 7231790286609372577804) (lf 120410282221763) (lf 120410282221763)) (lf 132507192090855)) (node (node (lf 6346382602072256233604) (lf 98966516727836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1035930180957028410) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 6272613642368306118676) (lf 1728595) (lf 1728595)) (lf 140204243271870)) (node (node (lf 99516071190675) (lf 1035951069798908000) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170917) (lf 125356540198984) (lf 12148170917) (lf 12148170917)) (node (lf 123709622493337) (lf 6272613645666841002010) (lf 123709622493337) (lf 123709622493337)) (lf 3391803)) (node (node (lf 18143888236565) (lf 116560313516116) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8855464092651374805076) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 7969786166841337839658) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 139650057429118) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368627269638) (lf 963864884029227052) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535388872717) (lf 5903651734897633214476) (lf 44535388872717) (lf 44535388872717)) (lf 8855513644349823500462)) (node (node (lf 1695889) (lf 139649252262014) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1008918478797406284) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 7674638249566820237332) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178765)) (node (node (lf 7822230220957885309060) (lf 8412490002516081475612) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 1026922976333332538) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101288663) (lf 7969786158045244817434) (lf 15101288663) (lf 15101288663)) (lf 3408201)) (node (node (lf 10805813389) (lf 128655075639402) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182403) (lf 8855473108646722584676) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 8781541988576371720240) (lf 135805726941351) (lf 135805726941351)) (lf 12080840843))) (node (node (node (lf 1188959098322862084) (lf 1035930175722176523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92919941079177) (lf 8855392013067104190508) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 8781370831999322030092) (lf 7449731143) (lf 7449731143)) (lf 679987)) (node (node (lf 5436088337) (lf 119858848268378) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1026938374865059926) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419557713690646) (lf 7010456384819777716246) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3326231)) (node (node (lf 88520954929301) (lf 954863187030343708) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532061) (lf 1008923970718318664) (lf 1532061) (lf 1532061)) (node (lf 193520556769360) (lf 8781442900588476366880) (lf 193520556769360) (lf 193520556769360)) (lf 3539285)) (node (node (lf 123705863905425) (lf 981896880227827788) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821732469624815622) (lf 7231844327605877866504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 7969930296323065118788) (lf 7181262891) (lf 7181262891)) (lf 98966516621340)))) (node (node (node (node (lf 1204357) (lf 963864887586111532) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 100067639132204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 7674737322161552801800) (lf 48933703852041) (lf 48933703852041)) (lf 630829)) (node (node (lf 1663115) (lf 1035947767908483083) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 123157517598816) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573325) (lf 8781541968785162420236) (lf 123709085573325) (lf 123709085573325)) (lf 16577781943)) (node (node (lf 14161191059) (lf 1008918476918358092) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1080990366486626406) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 7969849206241004863510) (lf 48934106603593) (lf 48934106603593)) (lf 3309863)) (node (node (lf 50031738740763) (lf 954857690277511212) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 8855464088253328293964) (lf 516129) (lf 516129)) (node (lf 15772442787) (lf 7231979450987862016036) (lf 15772442787) (lf 15772442787)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 117659824873558) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 954863188104085548) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314800843) (lf 7969660049559096819724) (lf 129207314800843) (lf 129207314800843)) (lf 140203907735783)) (node (node (lf 7527046286980775231620) (lf 1080949682677350428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686315) (lf 116560312827976) (lf 11879686315) (lf 11879686315)) (node (lf 14430150867) (lf 7305631310497920057364) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 99516339658901) (lf 1053967667331678308) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 1008922876978135124) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311374647448) (lf 7305631313796454940698) (lf 119311374647448) (lf 119311374647448)) (lf 3350935)) (node (node (lf 1279039888305635348) (lf 125356406538340) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 8412697199984778100822) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 8781541985277836836906) (lf 16040911075) (lf 16040911075)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 116560447463508) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774371) (lf 1053936877918814252) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 7305604284502109274124) (lf 114912724033677) (lf 114912724033677)) (lf 1974385)) (node (node (lf 1695879) (lf 918828892184739884) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1080976072835465292) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 7969849205141493235732) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 1252047976952643590) (lf 837768497206870044) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1414164371814629402) (lf 8634103149472806371386) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17114603727) (lf 7674737332057157451802) (lf 17114603727) (lf 17114603727)) (lf 3244363)) (node (node (lf 2214846487) (lf 954865386858905658) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 5460866824533992112136) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175128805) (lf 7305793463174249873470) (lf 16175128805) (lf 16175128805)) (lf 10201686088))) (node (node (node (lf 1188989885118226438) (lf 125353654517832) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11342766217) (lf 8855401020266358947884) (lf 11342766217) (lf 11342766217)) (node (lf 16040730831) (lf 7969741114352389636108) (lf 16040730831) (lf 16040730831)) (lf 2023603)) (node (node (lf 11879456909) (lf 128654941290602) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1144031965176905814) (lf 1450033) (lf 1450033)) (node (lf 14564384967) (lf 7010483406417541988374) (lf 14564384967) (lf 14564384967)) (lf 3375389)) (node (node (lf 119307817394327) (lf 8412634117704157593628) (lf 119307817394327) (lf 119307817394327)) (node (lf 102266662387868) (lf 1144031961552699464) (lf 102266662387868) (lf 102266662387868)) (node (lf 15101272273) (lf 7969849211738563002400) (lf 15101272273) (lf 15101272273)) (lf 3490135)) (node (node (lf 123156108116112) (lf 963886879764824148) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023044291) (lf 6272631650169745866760) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 8781587036667273412678) (lf 131407411765419) (lf 131407411765419)) (lf 1053928084040663068))))) (node (node (node (node (node (lf 286725) (lf 102265856811066) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 981902377785966678) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 7231916385199915925512) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129207784521898)) (node (node (lf 684626317392527492) (lf 1035940071326973963) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792726454291169416) (lf 8855464070661142249516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714439) (lf 7231916387398939181068) (lf 16040714439) (lf 16040714439)) (lf 2023543)) (node (node (lf 11879587985) (lf 125356540624996) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 1080983769416859738) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415255) (lf 6272631657866327261206) (lf 135804250415255) (lf 135804250415255)) (lf 3178785)) (node (node (lf 119307817394313) (lf 8043744272225569259548) (lf 119307817394313) (lf 119307817394313)) (node (lf 11732696719070832476190) (lf 1035953265466703944) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859683) (lf 7674737335355692335136) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1080958477897957420) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 963869287847215148) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99739700883462732043010058) (lf 5682263784414951669772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438324327)) (node (node (lf 81000834017446539126980612) (lf 1053968763756265483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 139650192015486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 6272586620770541846548) (lf 132505178579089) (lf 132505178579089)) (lf 210015244697710)) (node (node (lf 14161240211) (lf 1026937273474383956) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 102266795786298) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 8781532967083465801750) (lf 53332287332425) (lf 53332287332425)) (lf 3260715)) (node (node (lf 120409073868947) (lf 1053936882079842348) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8412679184486756958292) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 7674701309857208188966) (lf 15369789637) (lf 15369789637)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 123157383045216) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1144014372453990444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634058124478159274122) (lf 6493929530858903093260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411994831)) (node (node (lf 385055) (lf 11275534408) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 126455917625416) (lf 11879686309) (lf 11879686309)) (node (lf 14430134467) (lf 8781397857995132813332) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 117108525670533) (lf 98967322066972) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 1144037462869262432) (lf 135802505322647) (lf 135802505322647)) (node (lf 190221619183642) (lf 7969732114849716273178) (lf 190221619183642) (lf 190221619183642)) (lf 3227973)) (node (node (lf 88521223397517) (lf 102266796572730) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 8855464093750886432854) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 7969849220534656024624) (lf 16040911015) (lf 16040911015)) (lf 3506559))) (node (node (node (lf 319495) (lf 125356540518500) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 8633995055385167888428) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968211596) (lf 6493974566855176880140) (lf 114362968211596) (lf 114362968211596)) (lf 132507191877809)) (node (node (lf 2214731789) (lf 1080958478770372652) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1026937275353432148) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8781541973183208931348) (lf 117112082825364) (lf 117112082825364)) (lf 3227925)) (node (node (lf 118209782161559) (lf 1008905283047260188) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325083) (lf 1080976068271767624) (lf 12819325083) (lf 12819325083)) (node (lf 123159933796558) (lf 7969741125347505913888) (lf 123159933796558) (lf 123159933796558)) (lf 3244369)) (node (node (lf 1318945) (lf 119858042454088) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 6493884492663606050824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956832239784) (lf 7969885257028256448574) (lf 131956832239784) (lf 131956832239784)) (lf 119856969113690)))) (node (node (node (node (lf 548875) (lf 126455112622182) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 1053962170847281242) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 7231979435594699227144) (lf 40136939708425) (lf 40136939708425)) (lf 876621)) (node (node (lf 106507) (lf 963886877818667092) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 9371999926323713490988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 8781442889593360089100) (lf 53331750395977) (lf 53331750395977)) (lf 8523800679)) (node (node (lf 1204243) (lf 1026922979823222842) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 1080987067951743072) (lf 132503030800529) (lf 132503030800529)) (node (lf 16577650887) (lf 7231916392896497319958) (lf 16577650887) (lf 16577650887)) (lf 3195173)) (node (node (lf 972861642219094152) (lf 9371972895929856196636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833775) (lf 7896161338824648720460) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772459235) (lf 7969930276531855818784) (lf 15772459235) (lf 15772459235)) (lf 3490145))) (node (node (node (lf 1335443) (lf 102266662117434) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 1035926881885274156) (lf 125905424130211) (lf 125905424130211)) (node (lf 113813212455107) (lf 6272559594774731063308) (lf 113813212455107) (lf 113813212455107)) (lf 110621361578709332567638062)) (node (node (lf 112711552868493) (lf 1080992562758418538) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 981886985428484154) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360118928) (lf 7453178241490100633620) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 140204310388927)) (node (node (lf 46731190509573) (lf 1053959970750283862) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824099) (lf 1053944579600760890) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 8781587010278994346006) (lf 123709622509781) (lf 123709622509781)) (lf 3211569)) (node (node (lf 8043618171440365453450) (lf 102266662355002) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 8634085149367948017748) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 7231916403891613597738) (lf 125909249589412) (lf 125909249589412)) (lf 3424633))) (node (node (node (lf 11074084997) (lf 126455917928550) (lf 11074084997) (lf 11074084997)) (node (lf 1324083581831888902) (lf 8855274919476792344620) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5167996997) (lf 7674521151578461880332) (lf 5167996997) (lf 5167996997)) (lf 140203773452463)) (node (node (lf 1187979) (lf 123156577845344) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 954875283268862028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043744303020015894674) (lf 8781415872393642328084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260681)) (node (node (lf 7822230220957885309074) (lf 774704902646890524) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161174) (lf 1144040761404145766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698569883) (lf 7969759136447480545306) (lf 14698569883) (lf 14698569883)) (lf 3260743)) (node (node (lf 10537361549) (lf 117659959361622) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 9372026971011221946454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 8781532981377116962864) (lf 131407143526567) (lf 131407143526567)) (lf 11275534471))) (node (node (node (lf 1368199) (lf 131953610252400) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 8265096202707324796972) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449747535) (lf 7453205258689818394636) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 3288473609) (lf 112162266873932) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1144030865665278036) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557713788998) (lf 8781623037976501747732) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227927)) (node (node (lf 7896026202252887867526) (lf 1080962877085319196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 1053958868151468104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139652608213198) (lf 7231916398394055458848) (lf 139652608213198) (lf 139652608213198)) (lf 3391829)) (node (node (lf 88521223381137) (lf 139649252048968) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630687899719) (lf 7969660047360073564168) (lf 56630687899719) (lf 56630687899719)) (node (lf 16107995304) (lf 7969885260326791331908) (lf 16107995304) (lf 16107995304)) (lf 92369446854684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100067101990956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1144039660952993892) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 7305793433487435923464) (lf 48933703852101) (lf 48933703852101)) (lf 925741)) (node (node (lf 1155211) (lf 1008923973335646294) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 116560447832148) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553310987325458780586000) (lf 7969876222341210996748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114783959)) (node (node (lf 10134659219) (lf 123155503644744) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1080989266974998628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 8781442895090918227990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 32437673631771) (lf 837764099965665324) (lf 32437673631771) (lf 32437673631771)) (node (lf 139650796011694) (lf 8855401037858544992332) (lf 139650796011694) (lf 139650796011694)) (node (lf 15504007363) (lf 7010528450110397169700) (lf 15504007363) (lf 15504007363)) (lf 3457383))) (node (node (node (lf 1089541) (lf 112162266767436) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 837769597792239660) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206375243971) (lf 7305577262904345001996) (lf 129206375243971) (lf 129206375243971)) (lf 140203907735787)) (node (node (lf 7526974222789667537028) (lf 100066028355612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288703013) (lf 1053944579466543162) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 6493974571253223391252) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 117108257235091) (lf 1053965468308422752) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170901) (lf 139650191573064) (lf 12148170901) (lf 12148170901)) (node (lf 123159866687700) (lf 6493974574551758274586) (lf 123159866687700) (lf 123159866687700)) (lf 3440955)) (node (node (lf 18143888236557) (lf 117659825143894) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8855473099850629562452) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 7231979454286396899370) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 102266796302394) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 981879282807144492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 6272586616372495335436) (lf 114912724082885) (lf 114912724082885)) (lf 9372026984762365821102)) (node (node (lf 1433739) (lf 98967590469676) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1026932877306921036) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 7969786154746709934100) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195149)) (node (node (lf 1237015) (lf 8633850931400998748188) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7896125300132025040954) (lf 1531963) (lf 1531963)) (node (lf 17114603739) (lf 7231979445490303877146) (lf 17114603739) (lf 17114603739)) (lf 3457353)) (node (node (lf 10537312397) (lf 131953610522736) (lf 10537312397) (lf 10537312397)) (node (lf 125908377247941) (lf 8855491123045232099428) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 7969930285327948841008) (lf 131407143297191) (lf 131407143297191)) (lf 12215058567))) (node (node (node (lf 9740205138888510980100) (lf 1053944576715079738) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11342766245) (lf 8412679162496524402732) (lf 11342766245) (lf 11342766245)) (node (lf 14027448523) (lf 6493992581253686394892) (lf 14027448523) (lf 14027448523)) (lf 1666396739890462770)) (node (node (lf 5436219409) (lf 123157383151712) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1035945574119817302) (lf 16040452263) (lf 16040452263)) (node (lf 14564384979) (lf 7674539171474529533974) (lf 14564384979) (lf 14564384979)) (lf 3195163)) (node (node (lf 84122774184073) (lf 1026920781068402716) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482925) (lf 1026938369496236104) (lf 1482925) (lf 1482925)) (node (lf 193520556769312) (lf 7231979448788838760480) (lf 193520556769312) (lf 193520556769312)) (lf 3359063)) (node (node (lf 88521156264080) (lf 1026932876501614668) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768226848774) (lf 7305631303900850290696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 8781587035567761784900) (lf 61030076604459) (lf 61030076604459)) (lf 100066028216348)))) (node (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 837768498280611884) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095364) (lf 7969885227341442498568) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1957999)) (node (node (lf 1155085) (lf 1035951066443415563) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 125356540854372) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178595533) (lf 7969930265536739541004) (lf 132505178595533) (lf 132505178595533)) (lf 16577650871)) (node (node (lf 10403111059) (lf 1026932875427872844) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 1144040761269928038) (lf 3959840803) (lf 3959840803)) (node (lf 5973401685) (lf 7305793441184017317910) (lf 5973401685) (lf 5973401685)) (lf 3326247)) (node (node (lf 50031738707987) (lf 963864889532268588) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228259873) (lf 9371972922318135263308) (lf 4228259873) (lf 4228259873)) (node (lf 8634112179769926238370) (lf 7969849213937586257956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 117659824906326) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 981884785868357676) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314768067) (lf 8781316788803793485836) (lf 129207314768067) (lf 129207314768067)) (lf 132507192058031)) (node (node (lf 253969) (lf 1144000077460652060) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 117659824472136) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 7453205263087864905748) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 117108525703317) (lf 1080989265095950436) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841239) (lf 1026937275487649876) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687640) (lf 7453205266386399789082) (lf 123159866687640) (lf 123159866687640)) (lf 3506497)) (node (node (lf 1279039888305635340) (lf 126455918166118) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 9371927891819419615318) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 7674755355251759988778) (lf 15504007367) (lf 15504007367)) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 117659959091286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 1080958476085690412) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260804) (lf 7453178237092054122508) (lf 114362968260804) (lf 114362968260804)) (lf 62129856716849)) (node (node (lf 1695919) (lf 1008900884732313644) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1144026467618766924) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 7305793440084505690132) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 1252047977422446598) (lf 98966516072476) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1414164371814563866) (lf 8855464078357723643962) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698602703) (lf 7969885237237047148570) (lf 14698602703) (lf 14698602703)) (lf 3293515)) (node (node (lf 4228128799) (lf 963872586113663034) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839618) (lf 5682227753418909384712) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504023721) (lf 7674728344649111994430) (lf 15504023721) (lf 15504023721)) (lf 112160387719244))) (node (node (node (lf 92918464454789) (lf 126450682888203) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 8412697176895033917484) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893198023) (lf 6494019602851450667020) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 14026940557) (lf 131953476173936) (lf 14026940557) (lf 14026940557)) (node (lf 3288719405) (lf 1008926175378800730) (lf 3288719405) (lf 3288719405)) (node (lf 16577667287) (lf 7231844335302459260950) (lf 16577667287) (lf 16577667287)) (lf 3391773)) (node (node (lf 119307280507017) (lf 9371864809538799108124) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 1026940568519524424) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7305793446681575456800) (lf 15101272225) (lf 15101272225)) (lf 3359067)) (node (node (lf 123156108083344) (lf 981901278274338900) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 6493992579054663139336) (lf 127008023109831) (lf 127008023109831)) (node (lf 129207851638955) (lf 7969930299621600002122) (lf 129207851638955) (lf 129207851638955)) (lf 94569275416620))))) (node (node (node (node (node (lf 548869) (lf 11275427912) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 1026938374059753558) (lf 6644129827) (lf 6644129827)) (node (lf 8486466157489704943750) (lf 7305703361494888349704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071985919098699946)) (node (node (lf 756683911430455428) (lf 1053954472319729740) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 9371972904725949218860) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 7305703363693911605260) (lf 1958095) (lf 1958095)) (lf 1040503)) (node (node (lf 14027071633) (lf 131953610391664) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 1026943872423198816) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134471) (lf 6493992586751244533782) (lf 14430134471) (lf 14430134471)) (lf 3211553)) (node (node (lf 720660063086346376) (lf 9371909845535072895004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309487) (lf 1053967664244621384) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 7969885240535582031904) (lf 6913040483) (lf 6913040483)) (lf 3375457))) (node (node (node (lf 1204363) (lf 12215287943) (lf 1204363) (lf 1204363)) (node (lf 1315106069726666756) (lf 981883686356729900) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 99740291179273090748661770) (lf 5903624713299868942348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076833839)) (node (node (lf 81000834017453136398098442) (lf 1053968765970890854) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913991695749628042) (lf 102266661568570) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 7010456383720266088468) (lf 132506252353681) (lf 132506252353681)) (lf 1720444884563640382)) (node (node (lf 7748434236364146507923) (lf 1053958871238656084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 954865387798429754) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 7674737329858134196246) (lf 6510288981) (lf 6510288981)) (lf 3309867)) (node (node (lf 837755303000948874) (lf 1080958479844114476) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033730115) (lf 8486466160781729382484) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 7969876236634862157862) (lf 15369789605) (lf 15369789605)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 125356406300772) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 837764093523214380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 7231799293808627335180) (lf 1679437) (lf 1679437)) (lf 131407411994799)) (node (node (lf 647199) (lf 112161461567564) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 128654940913736) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 6494019607249497178132) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 117110136283269) (lf 963862689703706652) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1053967669344944228) (lf 135801968320663) (lf 135801968320663)) (node (lf 190221619118106) (lf 7969741122048971030554) (lf 190221619118106) (lf 190221619118106)) (lf 3162439)) (node (node (lf 10805813403) (lf 12215189576) (lf 10805813403) (lf 10805813403)) (node (lf 55531042054213) (lf 8634112172065223917654) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 7305793455477668479024) (lf 16577781959) (lf 16577781959)) (lf 12080701451))) (node (node (node (lf 581639) (lf 126456052113510) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 8855355984270085161004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 7010483400919983849484) (lf 1695823) (lf 1695823)) (lf 16174948529)) (node (node (lf 3288473613) (lf 12215287960) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1035944474608189524) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 7674755343157132083220) (lf 118761551593620) (lf 118761551593620)) (lf 3277077)) (node (node (lf 118209782145171) (lf 1026919681556774940) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824107) (lf 963886874261880904) (lf 12550824107) (lf 12550824107)) (node (lf 139653010899158) (lf 6494019613846566944800) (lf 139653010899158) (lf 139653010899158)) (lf 3293521)) (node (node (lf 2214846493) (lf 123156577386568) (lf 2214846493) (lf 2214846493)) (node (lf 1026937276964839556) (lf 7969624018563054534664) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131956832239784) (lf 7969930293024530235454) (lf 131956832239784) (lf 131956832239784)) (lf 123155503997024)))) (node (node (node (node (lf 286739) (lf 128654135877738) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1144034163394855002) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 7305766411889671651336) (lf 48933703852103) (lf 48933703852103)) (lf 876589)) (node (node (lf 221195) (lf 1008922873824018516) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 102266796671034) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 7231979437793722482700) (lf 62127843418185) (lf 62127843418185)) (lf 8523800663)) (node (node (lf 1543675923) (lf 1053944577587494970) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 1144037462735044704) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430036119) (lf 7305703369191469744150) (lf 14430036119) (lf 14430036119)) (lf 3227941)) (node (node (lf 972865490711134344) (lf 9371981903129110954012) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015844192430) (lf 8634031101774372962380) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789635) (lf 8781587015776552484896) (lf 15369789635) (lf 15369789635)) (lf 3514795))) (node (node (node (lf 1597587) (lf 12080701512) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1053941280394788908) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 6493920523659648335884) (lf 120410416455883) (lf 120410416455883)) (lf 110621361578709332299202606)) (node (node (lf 112710479093893) (lf 92369446961180) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 1008908583192756282) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 7674539170375017906196) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114783935)) (node (node (lf 1243008891726479364) (lf 1053962169773539418) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12550824083) (lf 116560447045704) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 6051252716781923729434) (lf 119311441764505) (lf 119311441764505)) (lf 3309873)) (node (node (lf 981886983751221386) (lf 12080971848) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 9371954912317672259668) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7305703380186586021930) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 128654941151338) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 918828887084433452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 7969669056758351577100) (lf 42336231399437) (lf 42336231399437)) (lf 9372026984762366017742)) (node (node (lf 1187975) (lf 125355601100900) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 963882482523619404) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 7231916391796985692180) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 7822230218758660702340) (lf 7527046286976412385308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 1080992565644099690) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698504347) (lf 7305703371390492999706) (lf 14698504347) (lf 14698504347)) (lf 3293511)) (node (node (lf 88521223348365) (lf 119858982617178) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 8855464095949909688410) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 7674737344151785357360) (lf 127008828350631) (lf 127008828350631)) (lf 94568201674796))) (node (node (node (lf 1630343) (lf 139650191646846) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 8412670155297269645356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 7674566187574735667212) (lf 5302214727) (lf 5302214727)) (lf 974899)) (node (node (lf 5435957257) (lf 116560313385044) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 981902378591273046) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 5903651740395191353366) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277079)) (node (node (lf 963870386017198214) (lf 1144013271868620828) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1532085) (lf 1080980466318344264) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 7305703374689027883040) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 123705863938201) (lf 954875282463555660) (lf 123705863938201) (lf 123705863938201)) (node (lf 98530627489893313900199942) (lf 5903651732698609958920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 8781541999571487998020) (lf 1925227) (lf 1925227)) (lf 774704907143184412)))) (node (node (node (node (lf 1106053) (lf 94567328710700) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1144040760464621670) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 7674728314962298044424) (lf 44535120437257) (lf 44535120437257)) (lf 827469)) (node (node (lf 1269899) (lf 1008923973604081750) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 117659959459926) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901283135817486237712) (lf 7674737324360576057356) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114783927)) (node (node (lf 10403094675) (lf 125354526933064) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 1144039661758300260) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777753) (lf 7231979443291280621590) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 32437539397651) (lf 94569274867756) (lf 32437539397651) (lf 32437539397651)) (node (lf 1144019321196298414) (lf 8855419052257054507084) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15504007331) (lf 7969759141945038684196) (lf 15504007331) (lf 15504007331)) (lf 3162479))) (node (node (node (lf 872488965) (lf 116560313245780) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 100067101442092) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314784459) (lf 7453151215494289850380) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090831)) (node (node (lf 7527046280383705464964) (lf 1026906487148806172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 1080966177230815290) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 7010483405318030360596) (lf 6107603027) (lf 6107603027)) (lf 3187075)) (node (node (lf 117110136283283) (lf 1080987066072694880) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 1080976072969683020) (lf 12148056213) (lf 12148056213)) (node (lf 1008925627905638552) (lf 7010483408616565243930) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3506491)) (node (node (lf 15944730714125) (lf 119858848399450) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 9371981933915436531796) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 7674737340853250474026) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 12214919240) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196643) (lf 1008900880974020652) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082829) (lf 7010456379322219577356) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762097385646)) (node (node (lf 1695883) (lf 100067102097452) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1035940076561678412) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 8781442893991406600212) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 1252017190627065862) (lf 8855211860285916020764) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 34638576050203) (lf 8412679170193105797178) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101255887) (lf 7969849208440028119066) (lf 15101255887) (lf 15101255887)) (lf 3162443)) (node (node (lf 720662262378037388) (lf 139650191917182) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289221) (lf 9371999957110039068772) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 8781587024572645507120) (lf 135805189808295) (lf 135805189808295)) (lf 102264783069242))) (node (node (node (lf 9740205138888510980100) (lf 112159514787912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318121824393) (lf 8486466138791496826924) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448519) (lf 7010501415318493364236) (lf 14027448519) (lf 14027448519)) (lf 2023651)) (node (node (lf 9731940489) (lf 125356406407268) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1053959972629332054) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748167) (lf 7969687076654419230742) (lf 119311441748167) (lf 119311441748167)) (lf 3244315)) (node (node (lf 119307280507029) (lf 1144014371380248604) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482909) (lf 1053959967663112264) (lf 1482909) (lf 1482909)) (node (lf 1585320401054597152) (lf 7305766425083811184672) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424599)) (node (node (lf 1008894837687255184) (lf 1035940075756372044) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821735768159698950) (lf 7674566185375712411656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 7674755370644922777670) (lf 131407411962059) (lf 131407411962059)) (lf 85771235688476)))) (node (node (node (node (lf 1597573) (lf 1035922479140667403) (lf 1597573) (lf 1597573)) (node (lf 1315075282931302404) (lf 98967589814316) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12101460469257547055112) (lf 7969930263337716285448) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 62129856929895)) (node (node (lf 42334217805837) (lf 1035953265466703883) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 126456052482150) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353743) (lf 6493929535256949604372) (lf 132506252353743) (lf 132506252353743)) (lf 1144050110474928310)) (node (node (lf 12013723795) (lf 1080976070956417100) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1080992565509881962) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 7453367393773962166294) (lf 53332287348809) (lf 53332287348809)) (lf 3162411)) (node (node (lf 85232590831888008332066826) (lf 981879288041783340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 401441) (lf 8855473095452583051340) (lf 401441) (lf 401441)) (node (lf 1876069) (lf 7969885242734605287460) (lf 1876069) (lf 1876069)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 119858848129114) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 1026920782142144556) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 5903633720499123699724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203907735759)) (node (node (lf 385041) (lf 94569275523116) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 119858847760456) (lf 11611234469) (lf 11611234469)) (node (lf 14295916739) (lf 7674566191972782178324) (lf 14295916739) (lf 14295916739)) (lf 3293443)) (node (node (lf 99516071190661) (lf 1144039659879252068) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 1080980471016194132) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866671256) (lf 7674566195271317061658) (lf 123159866671256) (lf 123159866671256)) (lf 3522881)) (node (node (lf 1279038238836817932) (lf 128654941421674) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 9371954913417183887446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 8781623050071129653290) (lf 15504007335) (lf 15504007335)) (lf 3383707))) (node (node (node (lf 1105927) (lf 119858982346842) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 1144008871808401452) (lf 127005338443943) (lf 127005338443943)) (node (lf 936861435992506508) (lf 7674539165976971395084) (lf 936861435992506508) (lf 936861435992506508)) (lf 1657386792661942320)) (node (node (lf 927837190414745734) (lf 1026915283241828396) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228243495) (lf 963886880570130516) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 7969876226739257507860) (lf 118761551708356) (lf 118761551708356)) (lf 3260687)) (node (node (lf 10256777031044682629126) (lf 918833290499686428) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 9371972912422530613306) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17114554583) (lf 7969903251635556663322) (lf 17114554583) (lf 17114554583)) (lf 3342667)) (node (node (lf 2080595991) (lf 112161460944968) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 5903588682303826657288) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175128745) (lf 7969876249829001691198) (lf 16175128745) (lf 16175128745)) (lf 116558434197588))) (node (node (node (lf 92919001325701) (lf 128652189450312) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653541) (lf 8855419034664868462636) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 7453250294686092181516) (lf 1695947) (lf 1695947)) (lf 1859763)) (node (node (lf 10805715081) (lf 139650057568382) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 1026940573888315482) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384919) (lf 7305631311597431685142) (lf 14564384919) (lf 14564384919)) (lf 3440925)) (node (node (lf 88520954912905) (lf 7896161312436369653788) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341807) (lf 1026943867054456904) (lf 4228341807) (lf 4228341807)) (node (lf 15101206689) (lf 7674728328156437577760) (lf 15101206689) (lf 15101206689)) (lf 3391835)) (node (node (lf 1335331) (lf 1026937274548125780) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 7969732104954111623176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130857656139978) (lf 8781587038866296668234) (lf 130857656139978) (lf 130857656139978)) (lf 12080971911))))))
set_option maxRecDepth 524288 in
private def p34777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc7624f718b3200ca7b7c0f903e932f607c8095059602ca636cc6d036a06cc61b4c6d98da06dc65e4f6d804200bc200440780de101a7b5c5690ad63bde26185509d8f03b4761475f8e761d7a38dc47b08c11afe00a86bf0e351b6607880931dee15c476386d89ed3043c0ab4f67805e0f927b2c0971ead021e034808684fb013413e4f6382ea14527b0c161024d3d7e10482448e431c841474e15813238527aec04f1c391b7e178865884ab019412a40cb8dbe032a77bc4691ded3d6e0848f5988ee037a7abc1091eab11e406f47138e2602923cdc283010d1b9e3cd86e69ea701847564f518cba125a7a7c995070626a27a6c57d0a293d2e048815e9e931d1c3634eb387563aca76aced501953abe16c8eae9e8f04247a14f458e921d663dc87589e87026417280de8887026c2214f418616037a3a5c4ff069d1b7606586d90dba1edc3d386c70e9601d400383ee888b026c2224f3f80da0b9c06f4f3d8ade126279dc11302bd3ce601b80a49e6b11a403083ab1e693cde0308f3588220fc203bc07701953cce3b084969d773aec06540778dba1b2c03b46e38dc6032a798c06102b13ace2fa842a8f4b1b64065424f9d66093a33ac7bb0f4a19d24e2c38313893cbe33383169e5b018401c80729e5703ac1698ec380c23b843c2871b049a003c0028ec29dc3018436786f11dc13b5676a82528e731e6c39c4f298cce0c4a793c2a9061d3b2676c86f68d7300540658ec90d711c9e3c287269e4b01ac27f816a8e8b1e9c3a247518e761d42791c663062d1c4e38980ca9e43014c1608f1f8416090a36dc6db01953c7607d830e9e3708241214f198d961b5a145c35705153c5e25c85449d4f01b47534f1585d20e4a789c09105151cce3dd87329de7025407d82c71de53c462948ac68d7f1e1435f4f0f85ce09a2362c6c50ee13a9e1738ea6896312c42ba477f8f761dfa3d6c7af0f591b8637080ca9e1b1dec3c787c48edb1eec3b64f0b84ba0d2a784c26106953c1e25086689e0b1a3c3544eab81f23aaa3dec7bf0f7a3a2a781c17901113c0623d80de9dff121c2b44efd80960222360c0f70d813bee07f81f48e43032c76487208e3f1edc38f4e4f809a393a77cc57b0a293b5e10285b104a91c5e3d387168d971e9c365415f80c6032c76b815e9def03d406547318f7e1cc277ac1070b0207f2396c7210e5a0bfa36ac7b90da91cae39582fe9de7014c0594ee5812201941028ee5051a1c54778c7b90e413b5676a87169da3019477247138db21edc36946c1812a012405946b78e261c6c35b86c10d8e1d3c7684eef8dba032a768ced100ed3bb606583f10dba3bae3d3874a9dd31c6c3c2874e9dcf11fc2b64ee5840a093a722c04b1c893b8e0898ed28ddb018c07686bb81961b6436e86b70d761b1c3768ee180e6000c0ab4e2b809a38aa396c7b90e593b7e04d8edd88ea037a76dced701953b4e76980ca9db31e9c3764ed78dda3b563d386dc9da71b7c72181568e5f1b043974ed1800e0fc2755c095039e3aaa374c7b70dd13b3e031803901d63ab603980cb1d5a1b1a37cc79b0df13afe75f87129d9b077c0ab408580d20212765c7b70e25020e03480828deb1ee437a47478f6e1d1a764c7b90db53b1e35b870503d53aee75d86e08357025c0d54ec5822a05a2377c6ef0f361c62761c15700e63b063748ebf8f6e1b1a758c0991d6138e604d8e389d7b010c10f4ebb849a3ae6360871a9d6f0e4c75ac2f3069d3ace38d80cb0d821b82758c2ef05453abe102824c8e57032c3958ead8f6e1b62755c05101653aa603682f31d4f0824134408980d202223d0c06d05e6082413546c38d861e82752c6870d4e3a8e70786a09d43007c01882429d3f013c7104e9d891211720d7c097035d3a6e241856c9d3318ec3594e978a56124472e4e958426085434146c58d8a1eca749c165069d3a4605584649d1f1a243504e8d833206ea745c6870d513a2621b84609d0f041c0fd4e858d220fb42764e83872603742b54e81841a00ca73fc575096a1e2c73ec76f09a539ee25d852f1cf304f42704e77894a19a23b7c7af0edd39d609186829ce71dac3bec7bf0ef939c63be87bf0f5139be082830e9cdb13b43b587758f7e1dd2735c6831cd300b4017859c9ccf086417882a09ccb0bbc14f4e6385da0a82730c3d508b9397e21b845c9cbb1a8472dc57309631eb43d7878a895312a406984b09cb3146c72bc4b509a1395600d802f07bd394e10582bf053d39462878507024d393e03482810111389e1da8e269c9b026c23e83b50889392e0b98e49822a0522723c7130f6e1caa0fbc0d303ed391603480ff02fe0212721c79b0ddd3906037847d1c7f10042e3c5bd0b8e1a0a71ec0d701b600ca106c20d041e1a0a71dc06f08fa0ffa71cc47f088938de07f817903e938d624380de9c67046c2664e3181fe01a40c280849c5f033c0fd4e2d8afe11e4257427d80d2040413e80869c5701a414080869c53041418a4e27813611f421f4e1b81360ebc70d4e2588ee388e03783ad080138860348103010d387e2bf84790ad1387603481030109386e22a8475087d386623b83fe9c2f090411880329c2b0bc41514e1384220a7a3c8c7bb0f2138462ea8e069c1f1ea4706c7bf0f79382e09281a89c1312fc26080329c0f0844176826e9c0b12e42a14e038a3e1234700c3ed0839) (ReplayFast.packedGroup 6 0x1fe444d80930efa1524339835f06de21ca3fcc129011e02343fc84b3097a130c44988990a3a134c3b98703037d1fe6094878311561a1c3fc87c10d52406c1c18872a0531dbc39a501b8f0622ac34387f90f821a9430e901b0a9e40a244fc6190c1e227c452902b8b1a17fa814d01f06d2207c301860f1149406e2a8901f103e186c3078885086e22923fcc08f011a1bf40dfc1bf20361fe2813c7890ae540963c590238f5a1a8273ec4b71cfa1e02810c6870d4140761778392828b0514272489d8b22163c0194869886a00ca3c1c783113a1564434889886070c0c7a0486990d21e043d6868b0d42148c43e50178c36207a454c64101bd07c60f880de90d321a444d87830aaa2272434c08f0126151a3c1c869011e024480d87f9203a21cc3c1889f0c16184445288a90c6a1acc1be835d0e6e1c0480b4783a03a21cc3c1881f203f0dd4425478390d2023c04980910c36183c30a8885114a22a42c686350bfe1e0c359501d90d2407444f8371103e183c30a88a51152163431a860106c61aca80ec61906e2207a3c1c37d086e0d7444d87370f06151a80dc3771095406610582a0a02f023c046901690d31a5c434501783d206f280ac479094e037a809c4b70a914046032874f1dd63ae4777800b04a9403e04a80f901bd403600d8242a017015405a438586ae0e12804c443088a401e1d784649f77041c7dd50058daa1d22801c0ef01c603b464450018906141c7f6854d03e215927ffc1071ea93fee01e806301ca3fec3d38ffd8dd21b4a7fdc1b901413fe62c985fe9fef00ec2068ff587e23d267a480749fe7012405a4ff185d6199423d86529fdf04740d34fed8a9a382a7f5c6950d653ca613f8f289f5b02847d681ea9fd3048c19081a69f8304040278fc09fcf16ac1f04fe582d205c427f81908387045c0e181a69ee303a4020845301491cb615582030e593aee047806505be078475d45d18b363dc22e5c5cb0ba21a0a7f1c59d0d053f8608281f4876f0ee41db86829fbf0ddc0a5472181220b6c1ab87209fbb3bc41474fdb821e3abc37781569fb33cc41ef4fd788ee10027eac4bb09bd3f4e25b85429fa308047968fcf9d7e09327e6c48508013cbe0848f2e9f9715fc0fe4fc98032021a7e3c379061d3f1631a86029f870b64102809100ca3aea7e0c283010d3efe03580de9efb3df424c4fbd81ba12aa7ddc57f03f53ee61748f569dcb080c1468ee504453ede32b86551f6b164c302421f807a087a7d9c73b0e393ec608a81709f5f07ac0518fad8daa1c1a7d5c04d010d087e157821e9f533cc41f14f89890e3e227d3c3ad07fd3e961a2833d0d0538d617b8e349f3f120c7cf4fa38b1a1812372c0a1025e1b9436b4ecd9d9a3e8637782529f3f143c2024f898d623e222f3c65b0bcd3e7622980a29f37143c1ff4f998ae207aa00ace4300293e5e23b84aa9f2b1e0c2a14f93875a13ec1ff4f9180620f827c7c41b00f53e3610682449f1701d400383ee9e671e3c7994f8985ee195a373c6e700293e1e1d684069f0b1ac42b64f83841a09227c0c6cb00e93dfe2428e229efb15bc0fe4f7b874a0fc27bcc2f701bd1cb6168872d05193dde0e980b29ed303dc0434f5b8226076436b8ed902ad3ce61aa838e9e6f03f422d80b69e630ecc1d886829e5701cc7608ecc843f080c146821f1dcb1c3c3914ed78f1a15ca76ac10709553b3e0268084997b014c0e98cbc86a305ac34e834a86930d2433d83509d673ba41f84713811a1c4a127c065049d39060328ed49c7f01bc71f47bf8096021235bc0670d6d1eee0ed8ece8f730ed4720428b81220a2a3dbc0931d651ebe0338ed68f4f076c7b4479b80de1e6a3d2c06f1eb51e8e0ed8f308f3f076c795479d88d63cda3cbc08d1e711e5616c8ee480e70184039407980c201e203ac06100e901ee030807a849b019412640a5811a0292146c0910519067e047819e8343023c0d043f380ce0fca1f8c06707e1028604680a0884f024c21343ef80ce0fba1fbc06707ed0fd603383f484a30194128425380ca094a0acc06302b1056e031815a82bb018c0ae415780c6055a212c093084910a604984288147023405140a7811a029a147c091051d10ae049842a8eef1ebc3bb46fd8f761bf2387c7a70e1d1b963d386e48f1f1edc3d246b58f6e1ad23abc7b70f2d1d063db87568e7f1d0439f47038e821c0a3c6c78f0f191e0e3c787828ef71e3c3bd47718f1e1dc2380c78f0e011e4e3d187948eab1e8c3aa47858f7e1e4a39dc73b0f3d1da639d87688e231e143ce470d8f0a1c4235ec7b90e19005635e80148d6b1ad400a4eaf80ca3aba766c11300c63b32787c06d1e1d399e04c8e669cc702647314e6581323992729c0991ca538660378e189c5b041c716443f813610fa05dc095017502de04a80b69c2301b4708426980da09a2220c09b088109be036826e84d701b4135426d80da09b2153c099054d0a7e04c829e8543026415042a381320a8a709c0991c250a9604c82a4880301bc200416980d605a20b7c06b02dd05c60358170811701a404540b5812a02d2059c095016502e604a80b882db01ac0b6416b80d605aa705c0971c1506a604b81a8834f025c0d341ad812e06b2201c06f08051016037840487ff01bc1ff4e3b876a38ea7bac1031c5538c60278e309c0f01b47034f73809203dc0424ec580d6)) (q (ReplayFast.packedGroup 6 0x451e1d38449084945162e18fcc9cc70844731514385be3902050c0e3014201ca8a0c0ff011544fe0758072a27b11fc2a785689f8f166421a85fe8ca304147e381f48c9f193c06e8650a27719dc33e82791d2a0b9c1354ec99d92068289cc201049a089435e8714857b0af4876c055016522560278084911f0404876488b912a223c290888a912b149c28e8894a1c716c487151378dae1c3c1115135896e1342899c7ab096e44a25fbc03d17ed44c62bd85410ac944be2a781a8a25b076c078815ea2573c4c393907ea2531db42685127899a1a0a892c1b9036631825efc0db0a8e2f7c2b451238a6607d2890c2c9061d3ebe0dc80e501450d4e34e8352838f00840e38365034d2fde0dc8fae97eb19f42724bf397e62fdc2048bf4a23f0acc052511d84020932362c6c50d41446e07682d30f1e057c363800300e54466010801706ea0de40a45117840a093a768c2d91da144561708fd0a10f1a74843511380220fda878c69721e144466be84111afd443e3d5876d09a944363a68eeb1c863bbc0048158a21719f433b8514a21317b42f591078b1616b2882c7590e29440e16f8ec2a203309c0ed8c22a1ff00341fb4c5b98b634ec0db8c6a98b706e40d98c5aa1fb1ba40ab5035897640d287dc6870d493cee21b85fe97d70e0c7454be983be3cea5efc69521ed2f765ee8beb17b606d45f44bdd97ba2f7c0db8bee97bb06e40d98bdc9feb004c0028ff4a1f312d4742413b831e063409d8e2e9fef0e947fb50f581b601bc035856b21ea15a287bc06f00d612ec28a50f589861452879c2550dde056276bc6a91dae1f12878c06d00d60e241938352a1df01b4035831f069d091e1238375048943b6141808a9f171b343a684111f1543ae169824e8d6f1adc12a50e9854e0dc415050e7874a102c1f750e58402438e1708254a1c33e043b250df809e02223a2c7450eb5437671e8400a1b7172483e50d981a603443588658a1af0ebc21f50d58d2e1aca869c54d035d434674a82688ebb109c31587110eb9433e0ef811302b1433626290cb877a1a0a864c17302d5431e2a78e26a18b0b6412a50c380b20f82860c1e302b13e560e5815297432e8430d8a8a8e6f12042fb83bd088119b62c9866f0cda3fe43008421050e0d647ca8736a17f402423050bd82d60d4a85dc06b02d6009c06f50b980da09ac01480dea16f12ec85ac69d0d0522162c68fa3110a17fa859c43708c542c62c682930c013d9e00d8f66a15f14cc2a350ad80aa02ea7dac09b01323ed2855c52b1d1d42a63b590a78eea13ba74cc6931d3142968528c4d0892311a852c44b089e3482851c3ab0d71428604d80991f46025401580192141220e30d8882a1430f8c23148238136026430b860d103a3e8c4114cb38a5a40c2631c09b012a128423048a7851202644538c63036a06dc6594c63914e025404c8c2d0366318a441c09b0132183c30c8882a13f12dc269509d8136025c25e8550a12712ec29784e0994b00dc03945bb8b761a0a453c0950132025c62a8d3303723292443c09b0132182430986111107221c7d188829043229c307882098cf026c04c8fc490d721ac4568615104521ae304860f10492196435886498af336c0db8c9090d7424c65b81b718cd219662b8d36902b219440a83751051219604d80990c1e1864432886aa13712bc23050999aae35ec0da8c90a12f026c04b8ef690cb3e8c4324c5f837206cc62f5095813602542304ca78c6a19a262bcca70372315a849c1b3036a30c2848c1b718e1423e176821104d542367608156a1170b9c104827104d5422602a80b68cd719ac33884eca10f059425d84df0a2a42162418e22a107085c10c8682a1031dfc3c48574a0ff024416886e0a0fb082413a826aa0f7207c1bc80b49e8b11bc1d583f71e8a10aa83cc57d0ad541de0e682c3017541d623883ab0b620fda839c0e701e22f7a838c36b034d41be34686a6a0db041406f506b890a1012834c66708ee12b2833c2e505724196105829ea0c700bc8248e090295418607f804d0105417e3de87a8a0bb112c2248c329e933d241f7505b820e03e461c4cc585a60b5c66247298e761ca282cc42318b9415e2ea826e81433c64050505581de11a40af505381320bbc06f50518c023932827c10f02263092826c05b0065412e2ac8390a0931654823c69b0d05411606980d10d621952821c2d104060aac146504181ba034c135801d010d40fe08e8170a07b13ec80fc48308090f9e23e83e69db7076c76d815ca02f0dac177838e86330dac7324311863203441884e0f9c1e1aa2729c4b50a32134a452c4b5114922ae78285750f1a1f12452c5191e0a134c3b787c282a7045c0d3414d82a6006c0a6489f8dfa1e2244dc4bd09bd22161788e5287cf0ed420043dd87ba007c1f3481f81fa02da3c1c05508b20ebc1ef4547897a13820dfc1bf0f561dfc80b88850f5238343c188ab0d0e023c049901f103e183c45286a50a8e187444d8437113d40ee25e84e4a02f407c80b50398cc217fa81bc4bd206b0f54272503384720ce244cc31f2035224e34e834c90fb12ec27141bf8f0622ac343887d0d4206fc28b85290a46224c44c903189761382817c31f067140b621b85508ff30f542d641bf8252023c04687f9037d212e25085828ff31fe4425501b8d3a21ce0b2834c8ff31bec398808f0122) (ReplayFast.packedGroup 6 0x429c3d4526d845608dc019526b8d3a3a4a934c4c52091394e0948e52a2570b44895472b81ea197416b872a94e318643058a70a4cf1dd43d44a8395061824307860b1509499623f8564a4c700c42665259a4b249426f8c3b7080d32561e18df31be2112c64a526181a615aa92fc4c51c2d497626291e69d3b108474e444388fe110a92dc4c50d0549663c092578ede44d292ac47f0881480e34586c51cb11b9e1e18e58825f1b9c0974b8f971e186c3068a70971f2e3c3078a60a3ff47fc901435382ca0d4a929c01d00620f7a823c58b208d494625b8544a49f149c294891497732ee4304860f14e5463e2c8822d0b5902be057918ea49b2ebc2958b70a36f493429391b6a49b2b042948ae296772cec2948b30a13711fc2b54ba3812a026c06680d721352da6034806b031d2d9e5b4852716cd2dce9238b6996e62e8c2918b6896e714742948b72969b1a1c3448b4ca49705ac1a452498a422af2919c4df24661392923c5210a56244a494c9150a4624a2922c0d30ac90cbe196832f006541560499054a487164410d51dda3ba118a920c3af088148fe19685910d05409e8138e0494cb2994306860f0c12299a771c0631dc548f6307860914853c2634d8f089cff16442c590dc97ab12141ff4ba18a423a8a545c5191cfd29965d086130c2a2992541ca8b0c2a18445414a8b97aa1864545523b86e228ba91cc1e90ae9262630b8b1292ab262430c8954a46f0c14142523584c60e1c1a45233827a14f2918c69b245f165c341522d80a203ec05952278cfa19e4913522b891a15ca914c327216d489e13285d8a18712f486152258d321a0a911c25b0b2e086a910c60b0c1e254a861c4df0a8e0ebc861521f897a016c02b84e49cb7396c810521d864e0db290dc67b06d947968f286a0a43314941e384d0a42b11d490a52178c4a1a3435251fb84c247ea90ac4a10885484e07c80b2a4231ec43c985b2a41f1a2454f51a18b1218948d051b78a562aea3bdc78d0ef61dc434784b5236d483634d834ea30715d48c1878aa417043c89651f9a3f2482651786191625481e186830501bd47e6305860f14552e668fc8b98a40b014c05d50cb8776432a901cad92403186c51751f98c1647e21dec031003e0ef28ffc60f0c1a28828fec48101bd47ee34d917297332e6430c861714c92e66541861b173147e6307860d14c547de1b9896a877b0ef41d785ad0bc2090a8fac3df0b5947ce07e80b4a3e30ef42ce50ab8f5a42aa8d3c475234d2dde28e852916ed47be1939048a3db379c6f284091bbd47ae17b8668a3d3148c35051e78d2a1a0a8f2c7ab0efe38128e2c0d101a647128f1c1e91261478634c85d8a3bf19a418485e8a3bb111423a8464a3b704d47b05025a04a15d20a2c3d70289409e3bf9026a3b300b40d751d7898a00ca8eac5ad046a17aa8e9c3bd088947461818668a39f1a4c2c585d8a39b120417891c4a3971a4c2ec51c98cde1a828e3c69b06954716153803108892e0e293852917052e0629385291701470e3118ea4a38304740d451bf820e12ba8ded0cd088939f673e8fd2a3771a3431186a4a373124456346218c42189458d4b678a4214ac5b34e71896e150c2938e71204146de26884ed081215ca8dace330d0546ce019832f2363131c34151af896e404c73984d0a35b016c1f15129878e44a28d5c0f51e6546a673886a08f0f1df43c351a7890219a28d2c52709a93ec67d8818ea3470aec33451a187da16ca8cfd0210d421a2c57d519d878e39628cdc7710f6640828ccc3ff0bb1465e2448668a32b0554277519387b2464611f85aca0df188c837518f87b2119276dc0631db546360358069030e1f428c5c7ab0d4146260f481ba913f07a42bc889f037532de10882ed054d32d665a8399196d461e06882a7005a069a8c2c3490d3d19561788654a3071eb48105181a2d22c4c3048b14a2d318443058b1e8ebb11c43ae4fe780b63f9a7d6c0e51f591c860f08720a24b10348b44bf781ca2fda7c5c0ef1f15421e2979086870b0b6c1c24fdb83c63f6a763c2d31d8d1efe08187bea23f1a2c8924f9d807e447a074c0e91f3941a60849068a2ff0ba48364f2982123ca28bec1e302ad0a2e16d828a8f6f11bc3db47af85ba1eba78dc2731e35453e02d914ea28f11a48a35141830a450215ec0fb05792f7e6598bde9f5f00f47d7507381da41ca82bc2f520ad41ee07e907a8f4f018c3d3479b82021e6a3cbc0e30f2d44ee2df913a9047186c4114f6980923da2733c5f91ccd384e1768e12a2f7177c20051798b621ada8bbc48722eb0bc406f4f9389063e4a8b9c327069545c634586a0a2df0b9c136516d8dba00040068f48a24303ec8904f7781f23dda7facff504a145ae07686b6a2d30e9401d80790d8e1d1c76583f10192094a8b3c2531d7e01ca8b2c681069d3c6e0268f1a9d4f09c47535163874a0fca7d8c16f1f6206428b0c0fd0171457e24082f10bf6194a35bcff50d6d457624386b10ad1456e02b8150977329c430a8bb8a24b147425a84f098af315c6ab5091a24a42446a051598d3a143c1a740a1806e028274dc5071d35434e09290d2a2af0324063824d22ab1bbc0ae515384020b7c1264ff381ee3fca8a8c04b022a05d40a54951929e254c1e58950a29f09fc15c85ab229b082c122514b8d063cc48a4c59700653a8e3438ea30d49))) (q (q (ReplayFast.packedGroup 6 0x19ec09340f78bc2053a05bc0f7016d4c1e6cb8550a52b4a546e2839f1af54c163f3852b0fb54c0e33f867706994c062c8822d25ff096410d52fd84ba0e4a977c39306954b062e9868292030e0c480414f86f2053a92dc4bd098206ba59dc591167524b6193926a877b1a7492d41c58d1624b20a7c5db06ee053c0e289ab25ee0f5423183bd2582139409e88c0a5830f5423286790cfa1a0425e91dd0cc20dcc300908f2549482e09e81ef0a66075c86984e0829f176c1bb814f136614a44d7414f9356270c0e292ef06e62f2c97b84a1015e0dcc90592c10c3a053c33452ef9386071497b8373241626cc4dc89c325de108421b8e71136d4bee12192f9841249aa97bc9910c3626c2975c31f2091072e0e58550a59b18e49738668a29718e43004d998976452a0a7c4a108c210c421b90a106ee0dcc2c692e70cc607c43008d990b060a7c0eb856d005a14c40a752bd87a612fc27251f58c6618028ecc66f0d5146c634c91b09b3310dc2c6860125d60b948ec829e990316b402c8c809b2f026c9664c81a57a47d263ccc791b66322c1578d9898f331e415582b3190131e663c82ad1b2d28d61c18a34a5eb0e0c1ad52f3a55642d2978c4790ad54bbe81592ed8cc21182975c4370b1a19a422a85ad201a06ba974c0cd01aa0c3a85ac4c321694b7e06e92dea5cf0b941758600a5cb0b9414f52e3a56e4b86174830ea5bf034c18740e9808203a296ec4ab0cd14b6e2c692d58cc61802806c02d20194b361d78032a5930ebc8d3843ea57b0ebc2d64b3b803a00c48fa41d58bea0a320e4c3bb087d07161bb8373038a072404a8b3b13562f2c0ea84e50cfa16b4029924b89ca32cc27386790d021304704853304123c860b5834e967707140e485db1372270c59d85ad0cfa1634272813d25912cee4d58bcb038a072404a80531e424af42c683792596180412183bd0c6e18e459d924b087d4af64e189b9038a07242ed92c9027a139434092bca59323ac295920aa57b014c4d58bcb138607140e4809509ca139c33c84bb1c12145c104834b06fa1a1c95e4b3b897a139426f813d252214f20e2c37303892cbe59d852b165d497e6e481cda55e497a0e2c377038a0de47b492c90a2e07344758529136507360f78583032204e40e652c98392176c4e192c90b5a163490552c98bb6270c1bc805304863c842c88ea32416187430041cd8942207a0e2c1c506ee46da0e2c37725920de40e48f69012a26ac5e592d50b1a16b402992cb04863c84955802d0412180431b8639038a492c96641c5886e02dc95b834b06a2073433c869d03894b660b2926b11264b5e179826aa5ab176c96a41c5838a426e84d8550a5ab482c4e152d385ee1962968c77521f14b3e2418400a59b02dc069843ea5971634815860504164222964c379039200c400f858f0b5a0ddc1214dc9863e42d21a8c351069128663078a18981330246e4840d1b9d4b1e92a8550a4174b044df862513792cc6049847124151ef61c187bc83930dcc0e44b2f965e149c59841c98bb60722962c69b25561a0a961c2170d052c961c18b24a58326b41c18ea4a48f3f940c34929a48e24a295fc6590cd14af635087a91c1a3c144da52bb869e4ae60908682a56f03441c952b58c6e18e406f529189ea13f410641cd8a6a0d4c29f41c986f201540e480fb016e116418782e705ca037406c83d1012a16942d58377039a26ac955821b00664a44957c69d236142263028639053d141652b852714a107261bc850500aa02542d281c90f060ebc22c9089019e034c07c8377138626ac95590b70ad6160c33485172543187475141c986ee072210bc323064a00ca0e4d2af042e16ac2d283790a0a015404a92b50ff20f444d58bcb255607243348f770b064adc243853b0cb24a8417a821a83934ae40e681c8a57314143344e0f8d0e40841be8e0ea56f1a7434185091d6e224a955c32925552f2e03680d917954ad610b83790a0a422479bd2b10cd1141602a8f3689f3141427c8682a5234a442b652b382c6061a958c0d101a61962957c21706f2015415180d105e202dc22d8668842f16941bc80952056181431b8639053e008c10b924b8156037a83bd2671d09085e14f8217006200b484780551ed242241ef80f907260ddc83b81d513560d2c85b924b0cf206442a885330acd4a8695392a10cb238f4956c16117514a8606c82f7254200ca955c32b00654aa623c84aaa54f0bd413549159222149c48a41c9890e3daa0e2c1c50392064288dc06522354a9680e834aa54712342bc52a182c20d2294fc69d098e0cac341524d89723a125c1cb8324994a760b28348a5371a041a55299810a0a1294bc48f1c014a561cc839b1ae145b6033916ca5271a7c341529189961542947c11902361a0a946c2050e414a2e1c1906e8a4b12342924bcb80d62ea61c98348925b1a245e54525878614946f94927924e14744964a6b88c240242168e38924314a44904a5394d614a428e8a5294d729ac2918a5096ef2ddc5b6852317514a260b48514979b1a1c3458bcc96a31a1c5a85287875a100a942c3ed09e14a0e3478f0d0d494a06069856ca4ff128c24d80dea4fb1a6434191498b2a452293dd231006549e65788523158149de1e784e4a4eb12ec272927380b60f8401882449e1b3c34277514b8d32452a938c6730a8949be0aa8348a14f) (ReplayFast.packedGroup 6 0x4fb62358571081e12629f5c01f08014fa60878ed2a7cf059429a53e580a205429f1c44926a617d43b18759084d4f8602c8150a6a711249a953df809e021a9eec3af07c54e160af910d00220fba594c38316514c3646681e9115d48965fe80dea123048c0d34c7f8c2e293a636c365256d229e25d922491234f24435488d819a07ea43ac8750a3a149c44b4875911a148444847fda7ae19f498c44d3896a147426947ed812a025c0eb87ed0ffa229c63642898512026c04a8099012e027c63f8c550846066443a4c5d90821fcc41a885108463172656d091270931b640793c91015317604d8095012e31b46568d3d03723172656c09b012a025c6368caca1470f5498d4cab82d60d3262dc67d0c092ff606b930c8d7331940db8d34832f11bc8514195832a065c35c4be398b632aa5f0cbe317fa2f841558be497fb0ab41578bfca7b703541c74fc9819a3f229ecc099012e0e2490e53d78136026430253d5897614b428a53d3836a07aa5fdc4dd07c52f8e5f18bfb0566300a9e8c63523461d4a5fac3d517ea1fe2917c693245d4f3e01784c9279b069c2a853cb879e10cc23153c98132026c7d1519187b646429e3c591045e1fe29e2d08f2276180278cc5d91c7617fa3cbcf190f2d4f0e21885fea783153c2b24251840209429dfc45701fa11d425653bd8d8e01ca3a1c7470e85402e22d900aa77709bc14253b9894e4ee24f1c52913c54ee60f98582a76f164c30053b58b264ece3218600a1a31764868833b0d054ec627d8e3aa1a30bcc86853af8776152c22253ada51e00ca9d5c34f257642dc0b553a9871247ea9d2c4bd09c24e8e0a985509f234e8c29493a48cbf187432f4935803a3e4246ec05101751f9e9d489310fce210c30c86170c16184446e891b126a24dc2c9864327221d4c74c843120a60c0c73b53a98bba23329d3c3d509bd4e9626f8922a6234c440194b81890e2e029d1c529125212ec49153a1890e11fc7fc539f883a1cfc89a51db897a0c9c0d291daa73b12ec34e81650a2939763458e5c9e1b1a3c78686a88e8b0e9c2138745079902de02480b6921f0d5c2fa890ea73732cc296805909bd39b672b84b51cd94e660b2818ca72f0c3413591f58b2647d29cac45700a2207a9c9c4a108b94e463198ff8a71f0b7c129529b8cf24a6a9c6c27304120d041798268a2f311cc8bc538b890e194a9c4c2f1054d4e1e23b840498b331640db81b318d1316662c81b91a7132ae6558c34a70b30ec65881b519814e0e65481b5197132ae65d81b519554e066198c2b186a11cc10083a508163aca89bc5f510fd3e7601f82b3226e3e729bfc03900e94df601583e0a6f74a3c0a453798c8e0a643005377a1060a7a9bac47f21ad4dce2e2826a87670ecc1f05371a1063992679c1dd19e54dbe30a861114b14db60908170a48311d4920536980364da29b5c46d08e6325a9b4c02f07c14d9e018802f06623cc29b2c20104a94d8e081808a9f3303cc7cc536184220bb4134535f82024d761738316a6b704740b54e498096392249cc47d076a101a127c00d0026093a45ec93903d222f29acd13b211616b20b6c11502d94d5e17a826ca6ab05940c7535388d2125a9a8c05b04914d3e25a851d2336134a97cc31f25f24b629a6c55f269711fc21f53499c12137a9a3c465095e10c42315345a34e18dc2ff534380b6365a8b5c2d322d53b7604b81071db93d4607a8f5080ef018403b533f8132025416687fca67317247114ffd84860dbc7324faf88d613ac8734f55820601a47aa4e5381fe160a707c09905da037a5efc46f07560fba10cc2a3053e08642ff4b69823a44ba445cfaf1ffa1e9a419c1030af64aa232ac5fb0ca91ffe07e847508ae02d400f843e8f6b163430047538c6a18022bbc8270aee1ffa39fc76d0ea515de41d88430fa21a2c29087df00da01ac1a7868106920df435087ab0f661ed43b6878d0e7e222c417884300da01a400b80230aee123441992390fe204f41bc84e5231a0f540f2824926720e822bbc06b00d248e42bb87f103ca4cfa445c83b0fa2210c03580690a6a20dc729818c8fc303b403a47df9086383c290883b0fc238bc4218e0f0a4e145c010801716d205245ef87de8fc3383c33c93431086148428b888b1cf21f829a1c8431c1e149c34e885b1cf61f52707c06d00d6209c34b83491c1e214a9a0c47304023aca99fc13d030d4cf60cc8f16a67717bc329533985f60a1299bc5b11d454cd629584b11d1d4cce0a8818ca66301b403588618cfe19dc1a7484390862184997c0d900da01ac18f836f06920d3c34b8392a65b061c0a18534a42b2fd42d65009a42a402235fc2010d7e454a1c2c1e1070947362fd91cc9f3b039c7ce50c9822a4322831c03120c53b4e0318ed2a21b018c8864eb38b623acc871532b882e00ec03a53298e321b340398f8b800a09527a4cf8b0822390c3d1801100063d225f4c08f17d14c9e0558a6aa64b016472a814aa6470dd4473464d8d261934359532180b20f7a98fc08101bd2eb60838f00915314cc270463f8c7e22a25c0c2eb20d92db65bb855317022db42958baca0bf417c810531d8c02384c2ec531b812a026c2315319812e026c2a8531787ce3f5c22e531587260d32989c167259e1452988d2ab255d4c3e34e88e6a61b025c04d8f6aa61705841a75309869e4bf41a6414f8cf2)) (q (ReplayFast.packedGroup 6 0x40ca0f8c38a84738ec61b5421a0b6507e235846908da30d461b8c3d0b8624e2a0ec0c10192119c209846f08e630dc61e809b01be0bc461682052827093475f807aa7f70e6c61353f982f63c92826cf3120994d4e0368f2d00e630a401a8209007600cc7988c32a227444c9a9537383b607646118c2502fa13fc9ad5353a7ee12242108fc108be417414189dea2af0b3c16882d305ae30b46158c3d042209ec9b9511388124fe27bec17d187538766178e1d1856503c7814e1da7fa30bc07a803900ea1b3c39786c70e8e38742d78ee91e07121c61e4ee9985e03d416b93ff0cba423c17f82ab1859387679a8c37090218b461e4cc5a7ee309a447c20904e609aa008c88f1856387400882cf017e031406482d105aa0b5c0ae8c2d186230f472182110d9a3cb45ed8cc51872103c5ef83f5186e16bc2fd848104de4b4c1c48cb69c3b1d343a88e430da24fbc0ad815d184e000c05e807304da2f6a008c88f185638745ed80ed08263cb436386e902b6057400880c707dd387670e846b081e03d41f7800d1db609b46134e1d987233142398c3d05ea5022662d0e7186609ec74f488f85a63ba4100911d187a455c38c871d1d96390c3a886c7219e4fbc0ad815d184a309c0088003017a078c04b83ef00e630c49fe8bdb05ee3d5461c453784da30ac07f914127be30ec61982d30a6e30a47ba8c391f5e1d343a78e431d72056c007824c8a6f080488e91570e3a1d44873426d85f6112461e80ff00d20bd42e2827b211e09ac136907d228230b400e8029065230a41668c3b01063c0c1558c2309d6267471a901a8893187429b888f184638746178ee9185609ec29b861d111e308c70e8c2f198a3ba46158185187611cc07f93df1866102c873874d1dd6390c3b2806902b6057482781e3012e30c41798f5501be30e423f84491ea13ba616b84730b62094c38c871d1c861d44889815a9c3b14dc2398fc1050630cc8a08c3b0816439c3a6874f1dd6390c75c87651c3a30ac17085b104aa003c0ad4e1d9f8230cc14180ff219e057461280bd012e3cfc23f847926be30dc61c865b26a5331607f889518660e946628e1d01064fec61c4cc581fe22546198537009a30a46628c2b04f6022a662d24f0b621d3c75c90e4911f30f429b80ff02f22254619888f18723dd4614808b050609ec6178c2b198a493c774911c911f05e47be888f185d42ee79f93809efb30f4239853701fe05e444a8c33074a4ff41f78eeb0eca197407a8f7c8a6f03fc2748537184605e485d8895074a30ca29bc4eb0a6e30ec0c2888f08f230bca098c38a17703fc0bc816b003638740418c3927f60a0c6174e3189d2121c29b90bb184514de27484eb18760614718857d0aca40ec29b50bb81fe05e40b5935b2176006c61282eb05ee0bc417a8e1d185e30c46168c2b187203d41028ebaa83703bc03a541985aa30c2a0bc2f501bd50561048246a82738c461983a527f645029fec411081e10245ed8c3b1c6230ca9fdd3fb27fa2f6a395c2ab05fd18b6208879d1e6a18b43958c368e530b7414687290c554ebe23f93aea7e738ec61a511788fe30da81fc091222d153602d81dd03b607646188c23184a11e42bd84ff00d6025c08e856b0aca40fc357854d067a08349f953bd84a63904765800127795046a078bdb1c5603fc9f8540f81ea0b84a06c41122f1490622a9240a8170aac3ca540988de11ac61b8c3901363d52a03c455186550162a78e4ca8070de49bb47678e221d9a763cec718453f7617b8fb3873230c25b4cb6918491e662238799186207840f18c2518462da62a78b69023a0dcc0d7479988fe02f406286b11f124b4c1c9865b0bde17ec1aa8497185a3f743b1472b88d63ecc3cc87571dd61d841f88f510746004c1d284470e5630ca7d9c2d70cba03d4235862b0c5e17bc351940307e23bac3b284990ade44f47d95403874638e42a78fb3984a07840ef8c3118460bcc1a083948e5711fc04d82d70cba11ac9ba92550a9e17bc6128fe703c207640ef8c291862309c611872b185616c43158fb304a91cae035865d01ea0bcc1a080df01fe2f6c9fe872d26c230b2316c3ab186e0e946198011001a0e8c16b865d01ea11ac03386e301961b8479987690e761be43938447093215bc306862b0c5a16c43518c2b26ea44f42a08c251fce06846148355208630b470982a90e5550061398f5ea7ff30bc9fec2d701ea10448bc8c2b0cba11ac13a8c29007201d436786d10e5e1da417f861b1ea14fee13d8281185630a49a08409081e30cc61d8e3127e14fd69fa816f02d213fc00d8c3b081e104c61c8e1d17b54fd60c993f517b605f40bc8c3b184e102c9fccc331f824fde1cf8c2ea7eb01c4209840d082230ec6198c3902f613fc23c857b1fca15ac2b2801b005e047c09086af0d0616941f084550aa14fce7988032a7e30e7c613524f8b620e9423983f68b830d8c1bc8e648b7717042dd4f919d3e44226f9c4e11cf2054a595c0df0c7e11e43344923924630642088df2924710242068c1e922b2454927852b124529a62958f90923b186c48e4a458c32185c534450187062caa27bc50109ee1a0a51aca351489341e283850d1d29240648089089883310415782ab1889310662082ad1a0d339e9558892889f1124673844f187111262298449186d438607790e126a54fbe0ed84eb02b9) (q (ReplayFast.packedGroup 6 0x30b4703915f186e0eac5ef842b0a820044611907f86823eca008c4e9185e01b40088c3b1c1e15942be810aa0c300e42e28489090a388c8308c330bde105ca0d86c70e3e1d048218c2d22be30dc2278469074e109a830c2f5090a194a7d0c27b285d3c4e11193f09c630bcc0808223184e3f240349113186e4d7c187847f060538ae38c87171c861126777800902ad0aae11193fa802313ac008426d85d650a2111c0ff055630d42248223187a30c41368c2f050614de1758f22855703fc1558c2b04f650bc00f8086855738ac61882ab1c5630c412580ff22824f7c0458087187630cc0bc801f18460d248a281e3187a271c20a8c39286a3862136c449187a3c4c61d82ab04da11ac61c86611c5909b607f93df186609b46158449187a455c71890e70a6e1d3c6118eb91f413c4e15591408447112461e8f131856121c1114fa182f24184a194f1381fe3c4c13d80869e2709ec00e82f304d617242e28c35089230f273acfa102b938ae241822290370f9c61b42ab85060e64617422381fe38ac614820100d2414c61682d904460a0c61782cd0556093438a87191de2390c789835520fe30d42248c3d05ee502406f8e31012e00649ed881b184a02140b28e74a0ff01a407f9053185a38ac6148223050630bc16c8201049a1c5477890430bde41fc61e85f5186e38ec27483e70b5e143c61191ab280a3092111c06901fe414c61682d91c5630a4100824b22824f7c0438c3b1866006400f803501be45fc17b8c2f059a093461e82ab0e2a4e044cb86bd07fe088c43e83c7133541fe17b9145090a00ac06f5051873a309a0cfc357034103d661e865d08da03d42d782cf01ba13a4a1d8c2300c6078c8798c2b05da173c616907f0e2218ac2fa8c37033e4142879c1e300c643cc777815f0e2e50c2879c009001643ca723c65d01ea0b3c17982ef185630b4a088c291da2391c395543b87f63e6a0cfc28716da13a42878c230b5e153c612943d185e077c827854101220b3ca1d8c39225a056461386eb0dea067c0d88fbaa87b0b3c1738c2b040a46aaa1dc0f517d146ae12a86ef219d2e0e32e91aa96db30f42398471186a30dc27d8c3b276e13ec72690310aa6157c5c1862916d9502e61181df184a16bc2748205287a30c41748c2f05ee30f434c80dd01b2035428a83fb2876501461b85f5281630a41068033024638faa1ec2cf03c6455412a543b850e191c9db53658b5e30ec167804f00b62f6c61480ef08364dfc3638ecb287630b41769365185550ee61485af050e3cf461582e704be30bc16682ab132d4e5e0ed81dd2573308c1a08c30a18b0d040b88f49823e4ae279ec20321892f560848c3908d211ac2368c37186a30f41da850f17a93afe75f80748f7704045ed8039020a309c0848c3901c2076c3dd846908d630dc61a893909d201cc760815c8f7703840808bdb020a309c9cb8c2b03b600e404880d301a23cf461a943b04de01cc3dd86c705b61ba4618815d06760d0c2748df09e7b0414613810117b6076c0488061021230e407080d308223d249bf84e90d8e1b44365878f0ed2505c16e8c31187a3e24358865b1e7a15aaa1dc03101a61002a1cc46908d630dc61a8d0712714e5e0ed82d91d853ce616882ab1e723c4a86cc2f3005a048c86c8683255e1a6413750d9821a00bc016809709d20bcc03685cd04de50e40ad86f30ea23f3461a8e351f1243649cb85f7185e30dc1cf8bdf184e4ff482d543986760bcc108836b054e17e485a92af035d471637491c50682057461151c58b8a381a73ad0cf18451b661b590d300de120c82980e10db230bc0808bdb1cea461e7618c2a9ceb384c1839361211e1a6c19d85cf0d051b661b590d30906414c36c8c371c76153c8e2850d035e17f473a46d9a8720dac869848320a603841778063012611a4371875f0db230ec7c984fb186641741ff83a7084e00c42f782a68db3018c1b580990db206c48389187202e006c0178593258950e603183e7259e40f461b802f187641c40d886d8a86f10544ef543589d20b848aa8f75286744746145431801e0952a17c5c920821002a16c4111fea50ae2d786630cad50a6034810101bd509e1cd8c30a84310442098c39283f15ec61d541d8b5650528a3c109187203840698c3320ba4cac20b86c70da21d043b49147092a15042b78564a1d7077416a878e80e330bc0f2807102160644070913f1e5a00d40028c290a9a16ac8758c2b041209d4123541781220b6c77753f380d6119ca128bdb284e30eca1093f3186a11bc239941d186e30f4615809b282d4fce0b28467080a01ac0b29425284e0644a0f8c3917b6170c61e8471186e026c9f98fff04ce30aaa13d42517b60304064846702ca509c61c846b08d211b461a8c37187a3e9c49c8c330b5e17549958c2b0d8e3b2c1295427a84a2f6c06080c908ce05940359167186a11bc2398c37187a15eca13809b0ad6159461586970a960cfc17a868301be1cdc2fb85cd094a4e2a8b3cfa7270e0ffc61985af0d360edc01d833f22ce30aa9f9c16527e6509e2448161284e30c49fd806b27f2416ca0e8c3a9e8f0b4c16c8c2f1e8e30b2a13c16500d6119c2378473186e30f404d86b11c6a15ac2bd9420a84b05940bc942518724fec618833d068a509c61a847328120bdc61e5427876e3862a12c165283d50860b294210322) (ReplayFast.packedGroup 6 0x16c41fb801304a9194613b8c2b023a309404781e10c5200bc2018631986a16c48a14629823e04742398471186a30dc7288938870b30f413b8c2b00ca047401785af0c521a64349869b070a18c423684731872386461a46318bde16bc61e8c2503c2023c05f86e101961c4437c863127420784086856d0a820e0c0d04385823a309413b8c2b023e02fc01690e9070a30b2314cc3d023a30940f08277185601940478121023e02fc086802f005a1a0c2c990e9185a08141ab8629051e17d461b865101961be40d085411c71194608f811d005e11b42398c39186a394470c4629811e02fc08687251de21be436d81a108e611c42a08c351c9a30da1c2c1e106fa0194047828706ae3b441b68b2d0e321c5c39c8eef0c520e1213bcf8502c20d04618827704c20e641cd8c2f0ca2309a13bc021004e09dc2e7c0e101de515406f4277805a09ac2e78c35023a30947c283411862078404780bf27f630e42358399073630bc613908b04ee4ff46148bdb007201da9fdcf85068230c42e78c35005a09aca0c8c3d0042009c5d693faa833008401394191872515406f9457a0b60424662545588f230e2a0cc27b17b64abe13c93fe8b9f3e1408f8121068e1a0c0b3802f0b9e100a7c2c121023e00b41378f85186a175e2e785d70d053e16090811f005a09bc2e68c3d04d23e149ed8bdb08f230e495793fea7b7088c1418cc49f0b00b41349419004e008406f80e10242047c016826f0b9a30f4239806704d20474612808f017e3e147568039207f09d46144f85804e008406f81d9184e416c83693fe817f0b3c81f8c3d005a515405f85c504dd02fe81f8c3d28aa1714195903f187a3e14a2a80bf059e00b41358279185e0b4416a8c2d186217e41a083430d06308c0928c2527b6506613d8bdaa7b73cac01c907d185140fe7c29455059e00b430e82d7185e40fc7fc937f84f209aa81fc2d7185e5154167802d207e4abe13c8268a07f3e1416e8c2d0bfa0b5c61782e3186240fc61a94550192031405f82cf021a00b4195834106861a0c61184cb024a309495785af04c24dfc5ed8f911c6230e29bfcff702ae30cc7218e1b229e1b3461c8c2908224dfa957c26b211609dc6148bdb00723caa81fcf8528aa506461b9057187a0b8c81f8c30a0af00bc01690570baa17dc19592aea07f009c1678021283230dc23e80df1f0a5154017801b005a0b7416b903f185a30bc2fe917f27b609bc13485d7060e0a7c8d9836f218a061c47353dba83230dc23e8f8505ba30b42fe802f06564f6aa0ccf8528aa1084a0c832b28ae30c41a09459187a0b5c617913b0bfd5166611802f0baa457c26390d9024d515e1958f8528aa00bc17182db187a30b42ea85f9255f4abc8af545386d630927acc021004e040c7ac541988423e14a2a82cf005a09bc82b8ff89f0b51547c28c3d05ba30b465b82e328a53e162439455059e0084013802d01be3e141538c2d05a230bc2e292c18ca60c341354f85804e0b3c01080df28aa00bc00d802d065e3e142e6826f0ca609ac32c830d0712506461745cd8b9a4b027c2c02f004e008400d832f28aa132c09284c71f0a398e1b88e6306d9515661582df05b230c4616836318560b7c61882d9185a0b8461e86b12039514e1b18c309a0f341c0188402a8a30ca49139230a89f11b42398471187230d461b809b0f494fe61cd8105184d3aee032820501de3aec7578c250e2e505c0ee81e3184e308c08e93f928833e3c61d537385ca51023cdc48505d650a400c879a889330ac61a820121c61c64721871708e60b840328223184e512461c80ef289e30ec0be93730892308aa27c0ef185630d410090e30e3a1da41118c2727024fb432e8fc1185d3e461418f750cce3e42780c2eb1e013e0638e8ecb0ea21b1c1f8800700f13bd60bd8ef48e47434c86841d585ba0752189c0ef0b5e512c5ed8411289e30ac17382792116423c85c826b062630a4616848708fe07fc1548039187a30dc16e85f5051a3e04391544fa8962f6c2d7846b01de019c2d88c3d090e0bac3298f890bde30c4a278f4301be30b404b82050e423092a27c2df00d6513661181e31d85512e1118283184e3f248898c3708fe3cfca148c2b05d616c461e544988f2040ca248c3b0af612bc333943aa893040c23c86d9186a01a47ba8c291e2630bc1418fc11f9230cc06f8f3f074a102c1758c2b268230f2886d10d07dd1b6636c801f0f3650ea36cd2cf0db250d62e48c2aa07f0b3c16b903e8db34b3c1118c27286a30e4a2485c3187a0b8436c503fa85230ba36cd2cf0b5e120c1ff84e90a1e308c0ed9155186203bc81f8be9185a1b646125449a86a30e42369448a2ab45549c7543589060ffc28794352893451461e543f9d723b42a1ac223184e308c0ed943481df03bc079943ea88f09f461454459e262f6aa21cc3d186e0ed48a2544185723ca2332c665095d03b607880ed287f309c1118bdaa877088c6625433880a30d2a18c5c904d5509e01c8c28a6bf4d7c613517d8d8e1ba48be5411873a30c2a04c2b906254f6e95783fea6bf0e7461751ab9f4e30ca8afc485080d455e16e8c3d05a230bc2e287baa283088c873cc270682509a830c1051f7d0046244827b04f209d42e28bdb185e30a401c9061186a1044235941b0d8e1c7c3a38741002238749f84011985e0bd432985ef2086))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6a0d0c6f51e05047608e80ed019630ac38c8277186a01946118021004e119c23580df1872040c82d8bdb0f3e309a08ec0ed0dea30f40658c2b00ca064c0a78c2303be09dc61a80bf021a00bc06e82f705e230c46168357023a1c640d0846f08d6150461b8c39088a192c2b68eff098e3be237ac6f5185e03b439246f58e6e037413b8c35019630ac2d880651846077c08682e505d230b4618943d06ae13a427587af0e4a30ec38a80ef0dea30e489881a08e6f173c39240cb805a1cdc06580ed185e0b9c9bf47398af61592065c08f00ca308c0ef80bf00c61ce40658e43021a055a39cc277186a0084013847308d630f461c82f5175a3d5c6624737832609dc61a80650042009c016873705e6173c39c82690656049c26584c70e32119c23980df187a1ac494047398e6e0bcc2e780651846077c0478277186a018c05f85c5187a4f6c239827517b61e3c61486c71e59173e01080270b9d1cde0328193029e00b439b80ed185e09e4787832b06991cde2e28c3d0e4b09dc61a84730e330194611808f03be1bde08680bf1da51b6632d865d1f1230f2215c03b01de438424b8c37088e431a1c2c36b185909de2418065184602fc017801b07fe100427485af04ee30e41c28bdb04463d640818c27010e076c12f8e7518550e161c28c2f01da00bc20085af07fe02fc2158e43265250d21c2c277187200bc20083ff0042009c1c281091e023d0c5b64277805e10042d783ff017e03bc27d8c3b0db22f6c37b842b083630bc3788e4304ee3ae43668c2b1f1601d237bc02f07fe13ec61d80bf08561bc47218eb908361b34377863118551bbe076932b0d5b4ce46194277804e00b41c282e71e7e1e94a278277187118c63f08005049910ae0328c23021a13a40ad438580ca308c086802f070a0b9c17482e5185630c461683ff080213a42d790c10dde3b421c2c065184602fc086802f0042009c06f80e1020a309c0ed8ed3011e309409181251c7d09de2348c3d186e175482b92c0833f170c61e411f880e13a4867411d8dee1c5c102824c80cb00bc13b8c3d023e019439c8c3480cb067c13b8c3d05ea30ac1788c2d1d5e067c13b8c3d05ea30ac032811d184a0bdc61882f1185a0d5c10282eb185e03b421580dd011e02fc086802f0e2a1c5c77886f51dde0a3c0d0846f0bde0e1208fc277187a048408f85ba84ef067c13b8c2f05ca0b9c6168c2b0c621c5435685af1da11ab63188715033e09dc61782e718560b9461686ad0f5e30d2356c19f01ba3db2318c11d184a067c13b8c2f05d230c41728c2d06ae0b9c61582050856037405f810d005e3bc437a828f034217bc2fa83858a82111461b4277833e09dc61582f31f6509de017838508da11cc61c827718690e1603280ed0856067c08e8c25011e048408f80bf005e1b8475c8385186210ac08e8c25011e067c06e802f1f3618c21c2c0dd05de30b410290e3070a30d2215c19f01ba034408e8c250242047c05f802f0042009c05e81d903c2309c6188e35044645fc1798c3d17b630bc6158385186a45e4a07841318723bd461d43858a1e171c203419f805e0e140cf8f9b186909de2878e18833f067c61e802700420e1406f80e104ee30ac08e8c25017e16c4239842b184e076439b442b81c2088c82d8395a7fa45e45ed419f804e00841c280df01c2067c61882771856019408e8c25011e048408f80bf005e1c9472685ef1ca230dc59686ad0e321a0c2fc8395185a059c1028eaf0e2a1c5c77887591dde0a3c0cd842a8d5b067c3568c30965b047c090819f186239347288c370b5e172c5968c349ca317dc35686829c9b1c941c2819f1862048408f85bb25a52cb60138021070a037c07082771856047461280bf08de1cdc0ec8c270446416c9fe86b717b51cde0478e408e4b067c3588c30885717bc2c9842b22be0eac61a46ad8d5a0d141ca4721890630d21c2c38501de515237ccf91185d0e1623382771856047461280bf070a07646138487090611e41118c3d186a30e45ed85b127fa1ada1c2c46704ee30ac032811d184a023c05f801b0dc23bbc75c8eeb090e30f41c2847d08ea30d461c85b10df2004c87146f988ce034c1f8879d081e2f6c7be8084870b0474612808f017e119c13b8c2b00ca121c61e8eef1dd6034c0cf8c31003630dc2418479186a30e42d883ab1e6a0fc45ed93f502c202120cfc385090e0e14090811f0b76009c01080df0e4a1be41c28629023a30940f082771856048408f810d005e00b438c8721186e2cb48748e39185a15040cf4721805e0e1439c8c350c520474612808f017e078413b8c2b00ca047c09080270042037c38c86e30ebe1b84393802d07561cdc8748c2d040a0a2c30787208e6f01942f7842b0a82393434185f90e6d393635585110ad92cb603285ef0bf61cde9468c2c8e331ce461a846b18721c642378c368e331c6425284a724aa1cdc31a86830a2215aa39cc50f22bd1c961c28629023a30940f08277185601940478121023e02fc065872508d611a461a8c370a1e172c49c4725870a047461281e1011e02fc13b8c2b00ca18a406580270042119c06f8c3920b63d5c9af47198ca6195c2fb86518d561a0a314c021004e038407780df08f630e21c2c021004e173c61e811d184a078413b8c2b00ca023c05f83850c521b847778eb91dd61944274850f186a) (ReplayFast.packedGroup 6 0x173e03284e909d6308c1a081708b8303b4365807a884b30cc01d841b0db2438440d43f18da21da4363874108d2388c619905d007643841d38f51084e196c99d8c3c872f16342d6435780720b5c076917900ea30ac363806d0e3e0b5c8219179185a383c61541bf85ea171485c415982b212240df905b198906fe617866108f60d5c7ee83f101be02646168397185617140df865287e330ec034806b00de2f6c0c68c3508261f621cbcc3b01da3abc76586c7073e309c1118bdb00f610642098c33186a0e561d6914486af198423d84af185e16049f842ed9d8e2f6a0acc66108f604240ac85af1f2217142e18bdb185630d425684af283e104c8928c3308aa30dc23783ab07e23e043a88ed10da230b403c9373284d056623d81090cc205642bd84ae84ef09e485c415982b201a4035818d0f9a09fc3ea902f0fa105663308ff102b206fe9e485e283430b9c0d08c3504d616bc2e28c3d289e3fdc07781af9e5e30e20d0c2e7286103062e09070817f06bc61240bd97b6030406380c9017e032c05e815985d63d5a065c06500520064015809b186e11bc61a85c321b902fe0369186817b309c6179411184e2f6c0658c2b08ce02f40aa86b102b215ac8ae80bf227a30dc2378c3509f630ec0c48547122902fe23386b10ad613a405e80c100ca413c61280bf06aa1e8c1cb8e4306760d0c366935282b340542e28f888197030406380c91d8502fe35880c708ce15ac8ae84e90a823b243d140bd85ea1e7c6154065804e00840178065184609dc61a80cb184a048c09280bd08ce11cc237846b187a30dc61c854f088a10fc2fb86830d56387c89e8c2724fe0bd41758c2b185e51243cf8bda817b032c6128065184602fc0868021004e06fc05e8159187a068424380df05da30e482d8f65184e44b461742ed817a056461e81a10b9e06fc0328c23017e04341768c2703b6057a176c159187a0bb46158277186a02fc010802704462e049fe8bdb185e0d5c3a787511d721b44318435784ee30d41768c2b27fa009c0108159187a2e04617822317b645ac2d78065184602fc03181bf017a173c0d086dd090e032c612802f17be0fbc61b80130a9e1e6421f4159817a00840658c2502b230bc7b28c3904ee30d41768c2b0b62173c0df8065184602fc08e81db184e088c1ca415984ee30d41768c2b0b6202f42e781bf00ca308c05f8021004e04740ed8c2704463ffc5ed940f187102f60df82ed185609dc61a8065184602fc1ab80bd084a30f42d890f318620ba41778c2f185a391c7688c390e3a1d4483a924f186e386c61940bd837e0bb46158277186a0194611810d017a03b461782eb05ca056461e8c2d0de216c4a1f4425837e019461180bf021a0bdc1788c31185a078c7a54357837e032c6128065184602fc086854f186e024c1ab8425187a0bdc61881e302bd10961ab80cb184a153c61b8541037e0bb46158277186a019461180bf0b6243cc7a28c310bea0bbc6164357837e0194611810d017a03b461782eb05ca056461e8c2d0dd61d6421241bf85da30ac13b8c3500ca308c27484eb187606fc07780ed0b9e30e461780dd0af60bac1728565187a30b42d88ed1220a10920dfc277186a019461184eb187613a41768c2b0196309405f8021004e06fc0ed81e3184e30c4111862917b630f41ab8fff18724ff48bc43578afa034406e8565034607ea0dfc065184613a405f810d06ae06fc61e81a11da506fe1ab8065184602fc0868ed304ee30d41768c2b0b6218740658c25005e00840138091012606fc6168c3708fe153c22280df250217f48e5435785da30ac0658c2504ee30d401780dd06ae02440498c2d186e0bc42a78445187a15b42fe85b1239606fa1abc0650dee308a176c35705ce30bc1798c3105da4142212c0cb184a09dc61a85410a9e1edc61b42ed86ae0bb46168091017e0b9c61780ed00ca308c03182f31862078c371875f05ea30f406e80cb184a09dc61a842509d213ac61d857d0bf6159461b85410f6d10961ab82e7185e03b40328c2305e630c40f182ed185a024405f810d02bd0d5e0658c25024a019461180bf021a008401385cf084a0d5c61e81a1090e037c0af81e318621ac486c871925010d5e212835704ee30d40328c23021a1bd45ed84110db616bc1fa874d1c86056a392cc35082201ea36dc6f517b609dc61a802d0db510962128bdb0deb032c6128125005e006c0108027005a09ec134826b0b7e4b12212c277186a019461184eb187613a41ab85cf0196309405f810d084a3b4c0ed81e3184e30c42be86290dea159c38cc1a507251bd661e835701963094092812304ee30d401686af0d0616fc36dd2af04d518a624386b120f117ee23f93c0884b09dc61a8411019630940178093000230dc03a847f0a9e10fc3688565088e1da42b7849486af173c0658c2504ee30d40328c2300c602fc0178021004e30e47ff8479184e037c0ed810317b60d5c27484eb187615ec2b285410a9e30dc04983ab0db63d4c3ac803b007210946198c29088e3f9a1abc0cb184a09dc61a8065184602fc086815f22da024c2068c371866153c70d41a181963094017802d0122024c61681a1186d093e2d8811c834312042fd82a7034a111208ed011049e0fda065c0cb023a30ba065c6f5187a032c61580651846077c05f802705d618a40d094291d86)) (q (ReplayFast.packedGroup 6 0x6be03081ae84ef0044615820504ed06be3c781ae84ef022c5ed841101d6004461582d301da504a0d7c6c700f5004600882f318620e6407540ef85ca47d4920401180da004461c8edf186e06bc0778c34835f004461c806d08ee037c01585c91fad03be0088c3900da03ac21084791c1e037c6168159187a17d40778159187a11e4075808b17b612bca108357207e201a077c159185a03b432d872d0c0630a413a880e802303ac17d808b17b603bc61a80110b5e171461e93ff05ae19740d780ed01162f6c1898035000e00ec01c879d186630a43a785ab04121cbc12282a905fd06be0458bdb0d8e1d1c316401181de30d407582fb01162f6c83e8c2900720c4c367872f1dd2004478190b8802303bc61a80eb05f641f4614808b17b600e418986cf0e5e3ba461e80ed0022196c0df81af185906fe168872a835f01b407582fb01162f6c70793f71c3a309a077c08b17b6172408f40eb985e03ac0778c2b05ce172413b40ef837e30e461780eb00de06bc0458bdb01de30a41588c2d1da21c547658ef10d8e11f41458c370136037c17582e9187a30c42368eba851703bc61482b1185a30bc0d78ed10e2a3bc476586c708fa0a2c0df8c3901d601bc0458bdb084211a475d8c3105d2037c40685bd0b86181c61e85f5101d11f6102828b185e03ac06e847d090a30dc61e8f2703a90ac614581bf187230bc075806f01162f6c7a18653229e11f432d8c33186e00ec20b90e081df06fc61c8c2f01d601bc0d780ee851706fc61c8c2f01d601bc0d7827f04f230a461580ef81de1b1c7658f3d21ca30b461e84851e8503be0458bdb01de3cb20dfcc2f01d601bc0d7808b17b60564333847720d230f47a184af185a0b740df8c2b040a0a2c13f825518521c5476580391de21b1c89f8c270b0230ec03c84191866115461b82b103a90a2e0758477037e30ac0378f43185a08143338159187a06bc18b831105d20aa46188ed10e2a3bc40ea828b186e30941f393b7280906fe13c82e70b9242e2075c1bf0cce03ac615827926b903ae0df86670a6e30d40458bdb01d630dc1728c33081a30d429b81bf0cce03ac61b82e518660e940ac85fd18790b9622a84ac81d730d40df8159187a199c29b808b17b60eac17280eb184e179c2fec4731d664d041028c2926e630b22f3c08b17b6104c257858118750b960df8159187a0b8461a84730cce14dc0d7808b17b61adca1084ae837f14dc61a808b17b630e40778411037e30b404c8f3f1856179c17241bf850e17f461b8c3501162f6c61c84110a6e187c6158279227606fc79f8607226e30f230fc1af01162f6c79a943f0e9d17f661a8c3908d6022c5ed841101de14dc0d7809b1e7e30ac30f82e50d9a30b2172c1af01162f6c1728315057217f461446cd85b21ada329c2e52811187e29b809b1e7e30ac61c8c350bcf198c61e82e101162f6c077940c8a6f06bc61a85e725be0aa40d785e708ce037429b8317187a196c15d82c5185a30a410187290bea445a2f3c0dd01b6035c0458bdb04fe09e46148c2b0072121c61e90e51d961b1c1898f5718710c4e208941a835f06bc61585e7186a16c461e81590cc60c4c61c45e78b5e179c61c90691c4a0f9c23145e78906179a227c489082e113c87083a72836187c3638741084d179e0458bdb0bce09fc6148039035e30ac2d78e231866105ca0d86c71d96454c61882e90ca5179e0d78c2b0b5e14dc61e85b1186a0f9c2f38c3920d2389423145e78bce0b9415d830e8bcf03bc29b8c3d035e30ac2d88c350b5e0f9c61b808b17b630b42f390851865179e2fa848908e200ec20b844f074e1d149f1859f0bcd1ab638686ce8ca701bc06f802b080106be13c82e7035e16bc13c908f185a1ab461e82e72172194c61a808b17b644ec208847f0c0a30dc2fa827913d51ab613c82e71e45194e17382768bfb094401c8ebe88933a5413542aba18a30c2136c50f1845088e043904127d5022e1118c2701160a0c9fb400d88d6076c20784eb04da00349c2426d881e17f2045d43b0446309c7e49449187203bc3298c2303b6018c080826d187a11b413e8087011630a400f82ab186a50bc61582e11c564472155d44918720fa4155844884db512461c8223184e1e6c1368c35222630da329c223184e1ab43668f13185e0a0c7e081011f92194c1368c3d09fe11fc2878c3b2176511a329c6cd0446309c61b9113186a140c3298c3a84db120413646cd80ca05c40b586db1872088c3668c35184e444c61b86dd1e2630bc8a08c2b1f8230cc080809b01de5094a25847f080e50a416790108dbb309c0ec8b688db71b34032817102fa30ec1118c2727ee056461e8f7518523f048a093808d9b05f461d8223184e38ec32986ad98720e7c37c4653986e12247898c2f05063f04619845f20ba50da318c1a7184917f60ed84eb2219101e23584091ef50aae13d8f13185e0aac7188c3087e330d46158487187a503ca22427784f2341ca18411f8906047c17385fb04ed047e81e8c3b0836120c61783f1080e13a42878c230dde1b1c36886e90ed2047c612815d018e078c61886d908561ab21f8c3ad186600ec1da8c37207a30ec20d848301de01d4870865d187a0bd41f845fb8bf609e48b745fba11630a401c8105184e042461c806101c203449cb807304f21b2c135908f287230b4a0b87bb2571) (q (ReplayFast.packedGroup 6 0x416c82840c78016308c87e808b17b61b1c06540718016308c0f1808b17b601dc3768c2e8027082482640118016092c1a4400b81ea01c476580070026042461c801101c2034c068808b17b6031c34e80eb185603bc1838eaf01da30b4193800b05c20b7c61e8c311cce0e24341942d0a1630d2005c0eb185601c476580c71d5e30b4003801301da004434e80f5020a309c070808b17b60184126800b0f1e45cc0ec945281eb001c5ea801281df031c076801102ca0dbc46040ed81d630ac0388ecb1d5e30b4003801301c2022c5ed906718523f448a982e1186230f435892b681d7031c0038013020a439a063c0070026041404580651fc901c636380070026042461c801101c2022c5ed8f8f1876140c3924013802203d4617807118560b4c00884e9018e1b1c3a38ecb01d603b4145825500260fca076c01109d2031c363874701d630bc0388c2b05a63b2c61c846b07de004c12640eb8022022c5ed841309fe30ea063c08b17b6004400380e109fe30ec209807a80e330bc038806520fe05a2038c011000e03440b28071186a142c2898e950b9209ba038c01102ca001c07080d101162f6c03886c71e5a30a410480bf84ea09a2038c7470022059400884e9000e034404580650a1214447f28e9520b64ff4137846b0b5e0fd2008c06502e202fc617801120fe30aa008c0bf185e004461a806502e205ac9f9800701c2034c0458bdb00c2092c16980710b620a2c61e8c39021610440f981ed00f617043638ecb049a15ac00586b10d2e3bbc618917303c218c2038c0bf185e0b4c0458bdb002230d4032817102d64fcc00380e11fee1adc12993bd1866104476580c320b61b1c0388c26817f004461a806502e205ac9f9800701c2022c5ed81091872104403b8c31068230ac03d86c71d963fd400380d301a216c461e86b1285501de9fc8006802301940b8816b27e6001c069808b17b600441728fa700ee042c8a3942280ef01940b8800701c2034c067808b17b604248b38c2f1c324e1c7a382d50b2a1a6c1558c2a802301940b580070116004482d8190802301940b580070116004403b8c2e8023004461e808b091201940b5800701a60bec08581f30ad61ac47d94011987602fc61782d7002102fe045806502d6001c03bc105032100460458bdb08361224032817102d64fcc00380e101a60bec32e810b03e601ec36387570ad61a8c34b83990c5e30c42d7833d1be1001e0038c35090601dc05f8c39018e001c61a806f01d6004461582d301162f6c07686c71d963abc1268253185a00142d7809912723e1c06f8c3718660bc42278c3c81db01dc05f8c39000e30d40458bdb019646aa03bc0bf1872001c61a806f01162f6c0758011185603b40778c3120a630b40ac85af1da23b2c36380770a06510203bc08b17b6004461580bf1872001c61a806f01de30c48298c2d02b216bc7688ecb0d8e032c61980771846077c61280970a0e13ec06f9365281505660778c31017e30e40038c3501162f6c07584fb1876388c21240f58a1e30d2077c077000e30d40f1826c80ef02fc61c80c701d6004461582d301162f6c07680ef186600ec20b80cb00ee1b1c0058ecb049903be0038c35075a03bc6168099017e30e40038c3500de03ac0ac840120a6037c1ff8c3105e203d20acc0070e4103be06380eb002230ac0768fc2819700ec20b941a817f05640038c3501162f6c07580ed017e16bc7128c330076032c3ad86cb00e5032e0038c3508ee02fc2d7840107464e1c0658c37187a01bc0d780ef20a630b42fa80c7084e111c7cb850f0afe44020cdc1db184d02fe0658c37187a001c61a847700de06bc0779053185a17d40088c2b040a031c07582d300ca3b4438a871d1de21d6439d828f0c560d5432d84ad088e10a42a0819b017d06be0658c37012606bc075801118560b4c07680cb186e024c0458bdb00c2031c0038c350b5e3894619803b1d5906be06380eb002230ac16980ed1c8103be618847703c607746118c271f3e143c716857f1d3215aa065c007186a0f9c2d78011000e30d407580cb1862031c61582d301da38ec27490f304d9032e0038c3508ee01bc0458bdb01d600446159053185a0f9c2d780ef1da230cc765803b0d8e1f8420c93b11875031e0038c350196031c61e84711035031e0038c3500de032c61e8471186e119c075801118560b4c076808b17b6031ca268c3120a62db471d40cb81d6004461582d301da022c5ed80c7289a30c40038c3500de032c71a40c7800e30d403280c70a1e05aa063c007186a01949f9850f02e1001e0328007018e071c12784e902d64fcc0b84007802230ac0d78c390516022c5ed80eb05a6094c76586c70e3a1cec3a882b101da056461e86b7081a30cc2098c3b1fa201cc61480070a9a0fdc61384e908f238b483c865b0d4618ba172c17b02d50ac60088c2b035e30e414580eb05a6022c5ed80ed27790a2e2d88276849f093c237828b186d093e0d78c3901d6004461582d301da093c13b428b835e30e423c808b17b60a2c2069421280e12aa145c1af187203ac0088c2b05a6022c5ed80ed22f209de0ac8c3c838f03ac0088c2b01160bb20d7c3e901d6004461582d301162f6c076940f07e210442358c3d04ee30b404c82f101be01ac61181c70f9206ba0e3c1e318620bdc0ef81db184a309c04b81c701bd) (ReplayFast.packedGroup 6 0x22c6fc461f897a487c7c646078d020c9c19481a7260d17f62488e008bf710cc1e884628bcf11ec33245d58d3214522e9c56101bd173e3218ff88b831a5c790454d8bd2153446089ab0322063c9aa929b02c21a6c26f85d902a2007c70c454d8b26165c1534541886e4e8c265814b00b2014485945378c0a17fc17886568a33146429189208a33244428e89128a2701645fd436b86d631046214503a01a456a23ec515022a4a2223bc29d0435119e1a6834f05e61122227c2f304dd10ae18f925e8853059475080ef25564bea08fc37d023d109e28c88aa884b019433e902c87e70e0c78243f18ba218121f7d19325e501862c68065072e42cc1058053058201821f4c5c526ad0f2e348866b0b6d0ece74587c10e661dfc938835a870b429468f436b813a310468282b31a110d5e1db83fe86ab0074016814a867b03440fa42ff95862ae41e58aba85f701647d442ed80aa3ea2172c2f3071d065e23a843e8127024c0cb42df8236475a16cc52307da484474742b18286138434084bf098249b419c42ab863e4bac93d42a1a5560a3e297939d09760a2e2eb926a84ef054c77b427180a247ca0d4c117035109b607c8051016909561db840284a7132c2648e1684a31a641308e93253a059449686810cfe145495b848307f6037c96282e900fe03bc142424f8c6a3faa126d2a10bb108168408544840300c414f82a505e23f1a0fbc6930bd1071e21b8fc4837f166c03241af83061efa0d0c02d003609120cfc04d0111066e31a86b282d30f5c2724159863e04fc19c411f850e0d6207ac31f01da406a077c057009a0632076c36f072503ae18f926a81970b341b891cd08c1031e017801f0291030e04d806d05ea47f2060c09b08fe037a05fc1f70ad502f633c8681069902461f685b88117248c20b8c1c80f7164c2c685e280ef40ac1d985fe80eb156c9dc80de802701b4009407389764e9a038c53d09c1019621b860480c302cc06880fd1cbe0a8201dc45d006b118c008c0fd0165002e33f86770695001e3ef90f48007193c32b84810c09000604580110002001c0018c2f02160b5c13b4003807630ac000800b1846001c06780cd01162f6c03285fb00ee30c401a8c2d22ae0b746148c3d1d4e082413885d30676000a01ac077186200ec615800b1846022c5ed800701c2019410880c1184a3cac01a8039185209c415c8ffc8077002c611808b17b60004062800701c2034403282d305c20b7c16c8c2f187a30c46168ee11d7200ec612836b20e2419c614837904a20a8c2d783930c6a3e2201dc00b1846000416c8c2d000e0b4c617808b17b60384795803b007230cc8a78c28802300040038105185e0b5461882d1185a0b5c61e82d3185603140088c3500c21b1c8e284e90b9e18a461d406180f6001a008c00105aa30c41688c2d05ae30f41698c2b018a001c07080d3019a022c5ed80650baa384419d83431be213a49a991c50d8d00060008011186a0184615807108da11a4a2140718016308c003808b17b630e482d8109184e1e7c6174061800e0184a2b8c3880c3004461a808b17b611b461e85d5023d00460058c23000e022c23584731872416c05e8c3c8007004c0d08c328003002c61180610336018406186cf0e5e1b1c3a3871f0016308c0ef8c25000200446158073000630bc003806520b601d419d8343012230d405f8c29018e01c461640c7800e038482181bf0bde196c32e9045187902fe003905b0016308c06880cf019a022c5ed80650412004c6198417080e0e947d785af07de30ec13584e927fe18a461e4091800e416c0058c2303be30940458bdb023e40042eb4075800e018406186c70e3e002c61181df184a00040088c2b00e6000c61780d1202e30b403a8c2904ea3aa203ac2031e7101860008011185601cc0058c23000e03840458bdb00c21aea039c0650122023c6168c2500e308440604011802230a41008fcf002230a40458bdb0072001c07080728023004461780010016308c00380d101162f6c038807503be076c6128c2720b6030c36386d11d961da405f8c35281e30f435883931d5e0e1205fc0070016308c0ed8c2720b6077c612800101a6033c066808b17b6019480080bf018e30cc215865d033e1b62063c05b075a00cc0ff820d04aa14342d78f86817f001c0058c2303b6309c82d808b17b6105c20d80bf1865030e003800b1846076c613807ba0b603840458bdb265601ec61993fd083630d405fcf93187501d60088c2f0016308c00380e101a6022c5ed80610f1e3bbc756911b0d8e1c5c00284e900f609541f685af286501c60058c23000e03840458bdb01863b0a008c00b1846001c070808b17b6041461381db1d85000e0058c23000e041461381db021230e407080d301162f6c030878f1d5a1b1c001803b00f6057c619841109d23e9c61a4001800e03840458bdb0016308c61881e30002440c61540018022022c5ed8001007230a4104800701a202fa000c00b184630c40f1808b17b6018400380e11d5a30c40058c23000200248be800701c2022c0398bda8023002c6118c3103c6001c07080cf01162f6c0328011185601c40488093001230b461b821100ea30cc9a18c2902ae3b04796407580e20024000800b1846078c00380e101162f6c0638c2f021230e420b908d00e9031e03880090016308c0f18007018e)))) (q (q (ReplayFast.packedGroup 6 0xf745838ae50a4a2b0a39bc55d0aa61cb430b844709860de41ba837102a63fbc0d39091005e3d9c47b87370a1a2b0c0c581fb1daa03fc04547379c7e1452396c44706f20dd41b8872d0a8e1cbe86182768e5b14bc30b88f68a9b0e0c82f43fda3ea0a4c22383fd2722389c319837107f61cb4083810306ea0de49a692b70b9245ec27d90c3088e0f742a6472da3ea0a4c1fe8fb500de037a395c12303591ca625c84ec8e4b1a2c25c86a124ce13b2390c135028200ca368c1d90da11c7628d877a801b03cc006471981e64fb2352c68f0d491c5e21993ce8bcf04242f3471586820b92386c04d28011be60ba8e488def165c9bc46558a5e4e72240c4810ca909b60368e0e839f073c13646f589764e6a377c0fd20151bb60159062839b0c7c0e646e386564aea0e2c68703891b762c78e7e8db70ca491844858bfe181424291748db3015c74046d181ca4f4a173c2e720d91b3e0a4814d00b2226a329c055075e11641f046318a9e38e228fc67922c9022e04589230826103c2058c168117022c28f8419082a306a28fcdeb08363052045c08b1bd911e633b867f04a907c60a19092839711e457b868b03962c2c29081f1204911e60f881cb161611e45908653158e14ac55089bf0a3e2b64951878b0c2e1eb43188b128a3f147c58f8851109e158c903838d01be1294335c6b10cd119963d584b72251194e0e58b0b08f22c8428f8b1f1d322c640f89335158d11e6351847883e3194c58981cb161607a44b5837903e1194e28f8b1f0bc226fa2b9c5731d3a150a31ec161030d18c628f8b1f1d1e176c58c451f8a3e196c8c0451f8ca6072c585851f15d2149c7478ac70922185451787b30f1a15e40f4866a8a3f147c57b88fb0a5e18c432d80732301147e0e58b0b0a421a2c35087b30f1a147c367896a8a3f072c585852103d2147a318c61315b1147e8dc857889df14d494a447996421a1c0e58b0b08f2147c55081cb08f213a42b38b210cca1aa43e2878d0f861ddc3d687c10e6618c455a8e830d7618f41a4815509de15ac339847f25ea064c2a8463d937e098431e46bb8966465405e466596420df41c18aa1156a18c43c587ad137e47ec31ece8f163118c60e58b0b247247da28fc51f158d18ae3a8840688f32bdc56381cb16162c84295905f06fa2a841c1869d156a23ec1938872860b099410d41cb91f61aec590868703962c7c23c8ae9060a145c33285310f522bdc70684b520be26fc31891bb06fa2a840aa862a860b11e457486bb1642072c58f884f10a218f457b89bf1542094458c8623060918f623c8ae90a3a26fc35d8b2103962c7c75186232302177458c4631954226fc35d8b2103962c7c9418f0d0c4618c223cc1cb0a6611e40a084e707b6460223cc6d115ee11e4299863d154226fc35d81cb163e213c42890c90a8e13842b68e0901ba096494d861524760e4a368caa1137e14cc35d884f10a2155c25d82510db64e7231ecaa1137e1aec59081cb163e2b1c291905f1d460df4311862b8692098458c44798a6618ac09e86d115424d5435d81cb163e160c23c856d097a226c92085510c7a054a368c62b028214cc36c86d115411b6671085828da31b4431581750a661aec5638b21109e214436c852315ee1a7425d851504a21b6e71184de8db3417c1be929504f20d22368c53308f2160a315c5330d762c840e58b1f109e21442a38cb309ce13840c8818b15ee0ec4260804f26da00cc2b68e9b090e489c58c86230c563a8a367c3790c2a28ba366d0a70d411b2e2998e788d771aec1bc8a2f0396185458f46bb95421a5c2aa86bb064e0e241a5834d2382398a35dc555160625ac2ac8af709721a2c55a81990a8a1e0456387ad23d11ade2c587f88cd70de44b546658a2e1a8231ec615247518c61be8383156a47ec58c41d1897e031c93b41cb83a2128456c81cb15d22b1c1e186310c7a2c0c2aa855316422bdc34386171cda2c4c1f68653963217744df463d83a2128456c8ac703962ba41e18631226a1dc43d9863d20422c8231ec1cb15d207442508ad9158e0f0c31891350ed61dd425b855915ee3a1458c85df137d072e31881d109422b642bf857b093e072c900896b109e21441b88303156a18f458181ab033235041cf8d528c7b226c2a384bd24823e542a841cb8c7a0744250857b093e129c4278851202a072c31f8aa1071a43520e5c0f70ada151c25e90c3039518f60e884a115b2154c2ac8cb3164218f407b89888c7b07442508ad9160618c42bf857b093e213c428896b0352186c517837106062ad40cc8d531a820e741d9463183a22b1c2508ad90a4614a457b88fb15d2154c2ac8e7b16062c844b5861b145e0dc455a862983320e0c1d941d183a219a44df85e1061248220f8c619145d074630e81d10a2e07c47518b2083e3074428b85550ab218ec5818af7163212e431441d18c3a07c457b855903a22c8457483059e223a8a0f8c61d0c563a8c3188b2083a3214442785830aa615642ab84bb19664e6c59084df060a19a430e90fb0f821bf40e886990b8618f47a681f11c9507460948b0303ca388c96986df03a225ac0d48e4b1d1a145490d8ab48c63213c42885550ab218ec3208b0315ee2c6425c863100ea23ea318c5170c5318a483b8ac6860b41b418289be8c5b02b4535462b8a462b1a314d021164215648b88af68117) (ReplayFast.packedGroup 6 0xdc41bc81ab06ea053435188e911e606646ae8043067a403c3d2839318ad010e1b8837506f223a447981990fa606ac0a68583195a1ffc16182cb059203f406f82cf1a82357c6a98d4d1a8a03c4021820300ce23bc0f3812b0125057e1b8800706f206ac1ba814d0e5e1a8c22b876909d21afc95b8393203a0ba40fa82cf05ee160c65687ff0c06057c47487a3033206cc4978d691b2217d46c5415f998232c46508cd519da33a404781d9022603c4238815e8d7f0dc400383790356155c1ba814d0e5e1a8c22b87690d7e160c0fa80f918ae1e961c188e888d3111c22990d719bd112e22584688d7f0dc4003837903560dd40a684e91c3e32b404a87ff05860b2c16486ef01fa1f4406f82cf0d7e0bd430187a51962336c6768ce9121e332a3d2c7a3036635ec6c58d69121e36423d1cd4119ee357c6a98b311ac11afe3d186bf19ee355c6a68fdb1a8d1afe04781b30222340c6bd8d8b1ac636046b28063074e010c35f47a39982336c1ce8cd48b9711bc2388d871b22172c712446988d21c4a3cec3991aa51da61bc837511661cbc1ba852d000e0dc447988ef11d223ac1c188c10b8644d41e388f70bba178447c91c311f91cde3b6909e8e5f0dd427d45c383321dac3b887310f6615368e4835a89f7156447f445786f20dd445943fda3b24bd21f7d01d05990a460f1915485170e0c4bb424da12239ac0d340238c222b6a003c55d0aa60dc41bc872f0abe1a7401184c326320dd412680070522059428a83fd1dee0ed4145867f08ae11041f78375236e0dd41b881cb0c162ac42a68b1688af1cbc34e84c3049a0a440b2851506e20de41fe8ef707ce170c2e4855f276e407494e428b87ce130c14543fd8aba1a742619091076e38fa148c37511820dd41fe88ed06f20dc4397845709f617742ef829088af0de41b887170aa60dd4397824d0aba008c34e84c3080214547f78ef703f224540a688eb08ae32b445944579ee6115c3c1808a8e5b3dcc86f936308c913ee2618593205a424485a424d86e20de427f85170aba154c397855f0d3a0ff4261931906ea093427d8bcb0e5a1da48488ef70f460dc45e583790e2e10dc95586cf016208cc16644fb849a1e742f4424d89f60dc41bc84ff0e5e157c34e83fd09864c641ba87a5049a164c94f93cd086e26c2126c37109864c64397869d0abe13fc27d85530f4a1e7428b855d06ea1d6c4dc89c3137e2f2c3058b150606093433f8eb72605093612685c50e6d1e961308bcb06920d3c95b8e350cfe17623cec37106f213fc28b872f0abe1a741fe84c326320dd45e5879d0cfe424477b87a5075e0fbc3d147a58cfe0dc4397855f07fa130c98c83750b5a0b2c11f92ab0bf61e8e554854d15b91e76823872c8f3719fc39647818c1626fa3bdcb0703d2259a3adc60903951d1e28b905e8e5f0dd42a98a9b06e20dd4011872f152a2a3c1c1852720bd1cbe1ba855f15491b3e80e8cb706910e562488e5a85230a4449e860b1281008e1ca80230e5d0a4630886091275008e2ae837906e21c5c261931906ea1b3c47389ab0a5e424c3ad822909be154c13b802308b2157c3b482cd04220a4498f82848d9f15741bc83710e2e130c1ba869d0ef61d6c46086cf09fe1d1c2a893cd0abe048c94f872d0ebf16fc1a7474786e20de41ba87170aba1dec3ad86cf09fe14b434e84c3263210dc3c0855f0e8e0cac5e5816900651d1e1b8837909861a7427f84370abe157438b93190a2644643af874700661b6405884650f320d2414292b7061212ba3ccc279196e0b323c0c683069e16fc8f847478d3a046494f834f0b7e39a2367c4c30a8e1d1c367827702321ee23bdc69d09861b6c1948e9508020d3c27f87468e5f0dc41bc837507fa0e5439747478a8e130c34e86550a2a0454367472f91da14bc3979092872b130c98c837906ea0dc43bd83db07a60f542af87810a5e424c3ad855304ee008c2c8822f24aa4bcc2ae83950a2205d474a89ab0ed20a121cac2970f6a0e5428a85d50cf61d1a3c0c77b07aa0dd41fe88ec8ef7226c27e84c309ca226c29784ff0f02157c3bd478186f20dd48c8937a8ef70dc433f858b26461cb61a7872d06991da6180830724491d7e0d78f7308c91d6e26193190a5e424c2a987210fbe43da396c39304ba119a1fec37106ea0ff4396855f09864c643ad84e5257a424c1ed85a511ce2f2c979475b86e20dd41bc83fd0e5a111c261931904ee1d6c2979119018e239c92a858d23224bca3adc4c306ea0ff4396855f0c264c6426f855307b616941e9800725e61d6655185e113551d5e703826f05ea1ed23a3c5a50b560a5c10d87b505ea4d5c2f086568e5b1cb41ba8553236d1cee95b81fa8e5b0ff430683750396163430984c326320de41b8872d13564a7c9e6843b1382157c4e18bcb0aa63a8c4dc83030c3a1cde8cb8e5a8e5b0dd41b885dd0bc22adc58d8e8f0f52157c7068beb16450ff630b837507fa1cb429888f68e5b0ff428b861706ea0dc4558855f1586185c58b8b07091a0e0c3438ed687fb0ff41ba86170e5a059447b472d86ea2a72280c50116950ff61ba86170c262c5430681cb0aba130c98c83750aa6157c00383030e6e3bdc396843d0e761454200863307fa19a239dc375000e0c0c30b84470cee1a6434e873b0cd218042f484ab057e381c3a0c10305091cee1ba8661088e)) (q (ReplayFast.packedGroup 6 0x10a1f7d2ab216e22741dac1ab05150ece145889c823f190c86a811f276d0a46094829121260dc41ba88e885230a441b8837506f2001c00a8aaf12b62ab455584b707660f041da84d087670dd41b883b3156e0fbc55885e113590fbe1b8837506f22aac0038aad096e256c00a8aaf05222a9c90c83b58eda1e2491c43b386ea0dc41d9861115610ece1ba8371151e0dd41b8882d1056182430981cb1552163494f85ad232608bc4348884874f13441e0839685230dc41ba80150252145c8188aab0a4e2aba021c8e721262a5200ac375002a0dc41bc8007151e156455283831532010c4ac42878bc2230208cc0b5069103c604a82cc816b0e4c17491ea80930bdc1c94015802a145c05a80491faa19541d685570802012425d80b50d3a19542ac8371196604d400a85171faa0eb487b86f50db600cc06a83930caa155c08c8fd480930dc405a80150a2e0de41ba804901e1057e304860d15b503c6148832b050d01261b880b5002a145c2ac855703e603c41438165031a1a741b886810a2a012401580d507263e841a4404982ca1a7434085150cfe06341bc8fbb06e2057c02480de816b0dd427d80b506ea0de400383831166010c47942e78706066474686fb1c1a1cc41fe42db805e007c0a8428b8cfe19f40b3812683270de477d40b5802a145c1bc837506e220b44748165032602d400b802100d24cca05ac0150a2e0dc41ba88e905160de4416819302ca1a7414386810cfe0cac28a85590aae037c1488fbb01e20634024c049003e0ed41d680b4852305940c5935500960542145c1f30b06040c9aa4287a03649ac17985590725064e0b2869d09761bd465985591faa43dc09a819322921e6a0c9d29f216e05240c992aa83cf4b3c8854193875a1952050c6471ff1010e0cc83b2802b0dc402185310ab2028400a815f82ca1a74036806f01b214541c9868106a500560218531002a160c2ac855703e602841b8815f01e2059434e818d0326079c28a826d817a0bcc28f41e781aa05941b883790092007c1da83ad077202d6242845d010e1b3c05a8301032b0a04166404982ca0dc405380ef00924b3c13383491e2a0fba0c9c1650d3a07cc1c980df017a4a740158fa11e99057e0b2869d0a621bd47ea90f70caa0eb4053839302334ce494e40a781aa4aac05340f186e22f2c1bc837501e23c541c9901d05e649ac19593e522b60b32078c16506f20dd4981929d253e09b40a893e522b6006417382cc8143001c1bc837506e22a640508a8f03322562071c28b12e10286021853106e2412c00383790356355c05082c50f390286021853106e2412c00383790356355c0508d4d05761e72050c0430a620dc400383790356412c6ab80a118c20b243ce40a1808614c41b8904b000e0de40d58d5705b60a1c6a2837513560aa404e803f059a0c240788aa2802b0dc40038379008606ac00a80e3014103c630886091dc9038e7dd85310ab2350478a80f08143010c298801506e2001c1bc81ab1aa60e7c7dd8d40808f08a41198032802b038c02185310ab215fc0508015008e04641cf8c8a82330dc478a81e6808f010c29880e30afe155c2ac837906ea0dc404a82c901fa057c034804901be04649f2818b02ca011a08cc02f02c6062c08c80a7008f0e4494a4015811e001c274837906ea0aa463887ff05860b2c3778d8b1ad2358c6c08203008e0e9c0af819327ca1be40868d0300c600548674193811e062c660850f02223af46c3870b00ce1ad20afc18f0322058c9f240a18afe155c2ac80e3008614c42b780a081cb39549f040a186f20dd4050818b031e01a4025810302a2009c017811901be029c1b8839106ea03944d540a78d3a3ad467340a186ea0274003837103260de4154816502c60e4440a8a9513562a6405380a1036e32b473e93e1084211442318a92814301ac15480a117f2040c06f80e586024a52053c1b503b203943688fad0e0e00f436a8e7d08a2029a071c0430a62001c1bc837506e212ec6598fd5026a1bbc071806b02ca144440a93670e421b6484182cd1eae0c044d540e38a623f542bf8cb302a604d42ac84bb09d2063c74f80e319ee35040ed844b0a1a38942d7815f1a8e0a446ab81951ce9112e32a839101e30e6c6ab40e38a623f5465985590afe063c74f86ef026a12ec0718c71189e03c432a839103cf0e6c64840f189d2143471285af02be31ec1488ecd032a3242071c5311faa3a7c65980691c3615fc09a8559097615bc27480f10a1a38942d7815f03ce038c1a4825105ab03541c941e7a19e1bc476c8eb90e121b446b2938f1d9a35ec0cac2cf0725057e74a85d704c20cc2078c5311faa3a7c2bf8559097615bc27493d50caa19ec07190cf0de63b643a887090da2362c6c385cb07560fdc552933704f63592071c3911a360e6c681409381c63292021c04319660de41ba86f50292046408a8769012612ec45385bd0ba9024e2ab8cb30dea052408a8fd51c464c3c9ea40438e5e1a8c22b8769000e0de41ba8371055205342ab81ab02be01ac28780431962338c04780670126160c6568cc10ffe0b0c16582c90dde07646748ccb1986335466f846f07560b44101804701e20654895409380ce0dc41bc81ab196201ac154833d0afe07d471b900f072633ac070810517da315c000846b19aa00dc0f082d508961c4c2348ce88087) (q (ReplayFast.packedGroup 6 0x35bc6a78c870ae21b4227dc00d1ba5133e26784eb073a373a267cd1909d6378a24cc46d0cba1262258c11502d5121626d8e3288df456c9f085ac88af17742c691d488a302040f9810a889f129c334441d84b20a1208ec5b108e604721f7c59b052e18020f0c1e103be076c0f18d3683c30fbc0ec81e119f50fbe6798cee87670e6c1be83990d7232d21d0ce131d620d2a1c0c4cb024d088e13d8fa10b9200c411180d104d50dfe04c917686bb14a42938a5684d3021c0688268868301a402593ac866319a408192a8826304c40eb431d8682113a17fc46d1705044608881b70dc90a8608484ae8523434c0a984e0851b1184876845c8517146c72c873f0839084e14b859b25fd0816040828483830a5c10d41bd86ae17620ddd3a70cfa1fe20cac32b1ec1056e30e86a482570a5c2cd821a823f1a34354409d8c222a8a021c2c3059616b43c1860480431cdc3d540158976424c29786550e420eb426f4007823e0054003837506f2010c2748371055200840fc88e911ce1f4c47988f50fa21a740cc81e923121bfc37d87010ede1df4398873d040a23bc25d812b013a006c02c804b035a137c69c8bef11d6145c20b889e825706ac651409d818e0524955810d022a045c1a68cef06fa056c1d0835b06ba1bac1688673063a3bc42a485f30519008608f8015000e0dd41bc804306e2008404e809701320064013809b108a2234416884103d206644148d33194634f42f9815103963ed48434021802e0084034806b1c5e061c0c7852f02a102761ba8371013a26b45538371002a0dd4557811f03d204ac99a8ab282570dc41ba85dd156218442ef8ab6813b047c00a800706ea010c04e8a99033204ac8db8a950376427a095c11f06ea001c04e8a990332005454d8043212604d42978141025646245488a9f21561bfa095c4bb09be0dc40038379035a0dd44d5801515360aa42d786991b321774198821321062a4454e852b0c16351c3ca8d4c813b04ac08f8015000e0dd402191b7037a2bf45708abf03d226dc0ca8b011d1e1eac3d986fd0eda1e340e091a50af24a8c04e83c10912119456841bd802a0dd48db811f008606640dd909f15c60a2c55d889f2312122424886ff15d61eb40de8e8f15cd06ee3b587730ee21cc438187b303760e6c2a642058a4e427a08fc01506ea0de44b2811f0a56257208fc37506f225141bc837512b20de41ba801512ca0dc44ad811f12ba12c417f411f86f20dd445987f10fe6047c4b0812b8976424c0a086550a5e120c26f83ad0542100208fc37906ea0054459800712c60dc44ad8043213e1dac3b887310f663a3c4b485dd04c21dec935860b063640840e5811f12dd010e00a800706f20dd41b881290522010c10291b7025625844b288b30fe6258c3f884b702ca06ac4a2895d06fe07940c3807f070225a474787ab0eda44d490c83c112ce08d41d9438186ea0de400a8043040a46dc09589450522001c4b0896512c625741bf85dd0ef6177c308896c86ff0dfc17fc37906ea408417f896e86ff12dc1bc83750f561ecc3b6878d243215e44b384910bc225b217fc37506f23a3c35089690cde0bfc2ef896c8257010c00a800706ea0de4148812b036607a41cd8ae313722bf4560837f0f563a3c3508b090cde17741ad877b0e6a0f1c92b437f896e0d7e3bf854485ff0dd424885790c121e240e58733023d06f631d8e990ac619a41c68f40825700540038375052204ac0cc8afd136e2afc0ca9335160104ae0218015000e0dd40958afd136e2afc0ca8b011d1e1eac3d986fd0f1a06f49518579013a2b44244849108c2119458283af0612178433483e300b6032a0cac3750bba2bfc30885df160904ae0218015000e0de41b8812b03f206ac29f8d40825b49443c39238825708140218015000e0dd41bc829106e20aa40b281ab025a07ec102837506f20054003804302ca0d7c71783710356065406983070102041c07c812b05fe2b342328461075e11141bf83e300b60a1406582610cd2178a1bfc23507b21634142929f04b200ca17fc61715ca17843098aea8257010c1ba812b06fe44d41e0846505fe2ae411a860d072e072a1bfc76b0ee61df43819013037a10842288461157104ae095801506ea0a4427483ef08ae44d48d785c307320e041bf8bf119e241546a8445787820f0c2328ad287df12dc1ba837107de44d490c83c10786119456a8235050a0e5c3cc43ef8ed61db42e1877d0f120e641c0837f202615e45f8905519e10d7e4d981fb020e03e44d7925907820f0c23289b0840703fc7d5412d825213a46778187021e056c37586f10daa1af475c83ef137226cc4d78f69096e04b462982031a5e3eac7ba80e11a7e123405242039d7a089c18e8203243240a41af43ef850609ec1408d351a6234bc169911c832b0814094801506f20dd404c8095111a1f4c0b28801030e0a0c0ca43b3876616b2145c62915d908161ba8007153200541bc895915360a440218a9503d2066429384b70409010e1ba8129099e010c1b8837506f2001c00a812907de115c0d5909303f2463414581cb0c1623da145c4bb02d213941e790930fa64aac234828b216d11a695580330b3642da22bc12906e2001c1bc8375002a0fbc84988f70897185c47643fd80324df21f7d09303f2463425d84e5257a40d41ed83fd07de4f2462e43fd899e) (ReplayFast.packedGroup 6 0x223c12385db01460774020865d1a1e4e346e140a384e6013404380d1111e01a4066820904d216fc34d80d3040633fc9c6833f05ad010600780e9009a09cc7b48087283a040c0ee80411a3a4e346ed4041882a114c2328b64801f02340748517009a09cc1048269033e09f404380d1111e1a6c03485bf283a0314070820300c605540078d891ade35f4236865d082a114c02084971e66044c3b181e31a761b546bb80a3067606c40d4818a801f03a4139827d018a080c007839f09f5003e1398f69009a021c07080c504fa507416e80e90ae2076c0aa8063011a11b4769808f0f1e1b84086800f0da61c143b087271f3206c40ab8cdd19a2105424c4157809a09cc13e941d02ae0b441548f71073e371a0abc0e90a2e01341398209010e01a4066941d02ae4d248ad415784e603a428b804d010e03444478069041209a42df869b04fa080c7b4831f0be606a40ae8d4b0a1a356415681d481d309cc0cf827d0406055c07481831ba20e7c6c340e98372055c074804d04e63da4104827d010e034444780c50206038410182470bb60bf46358c9b190e00040ed936b0cba043c4088ed285fb06e40ab80e9018a09cc026808701a2223c10482690b7e1a6c0708203011a0d0465d8d89021e11b476981df03c634ec17e8d76868306e40ab80e900c601341398f6904fa021ca0e80c501c2076c16e8ce519ba3344236845300821c4c15482ad05a2332216ec1db011a043c4458ed308da1afa0dcc15701d209cc0268087033e040c13e82031ed2373c64b8df91b0a060c6708ffb05520ab41688db682af09cc02680871ed2080c13e8103283a055c0dc8c89073e31ba0dcc273009a021c068888f033e0824134820304fa0384081869b0b7e0314a0e80e902ae06e404682dd197e363c08784731da6077c1dd82fd1a7d0b760468273009a021c08180e104fa076c1cf8dd719a611cc9f441b9830637541cf8d8c82af03a4062804d04e6021c068888f033e08242d780e104fa080c7b481b905ba0d04203874d0e9e390c388815703060e7c63841578b5e000408787a702ae31cc0f1905f0c5d0d0616e820904e63da4026819f040609f404380e101a2223c2d780c501d206e41cf8c6885bb08241398f69009a09a40cf820304fa021c07080d1111e16bc06280e9037211ac2df869b011a072416e8183073e32e40878ed303be078c69c8d7505fb43441b290d285bb0e7c6c041c9880e0d043a4859f0daa3d7c1548f70837301340dc81831bb235c46458dcb03b60234204866e8373091c2cf81b900023194642862b0f4d06e6235808d068235b466781db27d103a60268273010e0344447819f041216bc081827d04063da417e82dd039233e46228d111a26060c1238c9f0b5606e468680e9200a101a0e4c04d04e6021c068888f04120bf416e85af02063da4123859f0b5607246968c511a4a0d06229804108120e942038743079907260268273010e0b74081820303920e7c68041c985fa09cc026808701a2223c1048269048e16ac2ed82dd040619740e485f31592102467e839b1a2d0726034804d04e6021c068888f019a082413482470b56176c17e82dd0b7e1a6c08180d31ed20cec868854d077a12cc704846503920e145b28b91172e2e543458409215244d217ec27d04e6067c17e8d0f02fa374217ec27304060b741cf8cfe85bb09cc0cf827d04064e340be9294818b09f406286d9057e0b4216bc54d077a143a0aec209009a09cc134808701a2223c34d8203033e4e3419d83410315032606980cd064e15341de92810712143a062c6e50e1a031416887b501920572168cf1b06de384a0aec27d04e6067c0ae83ab02fa0b42062c069009a0824139808701a2223c0cf80cd04d216fc34d86e51e360c7c2a683770e1a16ac081827d04063da40aa85f321a210ac7048e0b0dd61ed406480c505ba0b5c6a48c7d1b62359c6d681b51eb603a2062c0c51ed20fdc16881830a6a15bc17e8c8d1bae35cc6e68cd708a62fda168cdd905a236fa375c273009a08247fe46e5857e1b92315c62b0de51b961548273009a021c068888f033e09f41018f69276e03241fb815d075605f46c8839f1bb10fde1fb82dd05ae359c63e8db31ff6060c66343f787ee0b446df8c831ad6060c7fd8ccc87ef37646468d7303063fec66b43ab84fa05741d540c984e6013404380d1111e16fc10482690d3616bc08180d3019a09f403480c902ba0e8c1d5cd0b05a234521d1c273009a021c068888f0b7e0824134869b01a603340cf8069271a0cfc0b2854d0a1d057613e82e305ba0b5c684938d1b55032606480c509d60574379875107ee0fd41d183ab081e4aac2a684451bfe0b746de46d98db2374c16e8dae8db30b4416b8dba8777076c0f18d78811f023c771434181361a0c1dd83408da31a0c367c54b08fe072235fcdef08a6326a35ccd8308a631ca0d4c0970a9a06a2089c46d00c6023c0ef811305fe3b4c0798d6e8d6b12643b3862f88da0b5c32e862e8d5337ec8b18df48d1b1a7428a910b0d020ef2339ce0909c919be1d285f4877b0ef498844fb89f635ca2fac06708e63bb22f9c69b0b95175e39084e28bab06ac09345cb863e0d322e1c02f225d153634184c989961324019411181ce00f601e81108a8b0eec9754385a14a0e1462584531a5514460ed81568a1f1acc2b6450d9ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc561412d825a07240ea81c705ae078c1ba81da838f005c31a8c67038e09cc1688293060639dc2e942d7825a07240ea8ac306ea0b44134c26914b10b4631a8437038e3cec10c8677054f0bbc0cd41d583aa0a9c30b8ab8854f0dd41114273802e037406985d28447186463f41d596c2186c0ea41dd863e0d5a0ebc129205d06e600b8c6309420c0c33486350c5a18fa0cec67b0cfe0c8c09dc19b1cca1d4a096c12d16d604ec30c8a5082770674096c1d7027606e40ee8223025a2df430c8a54825b09cc30c894d025a295a139cb7f12f204b60cc812c84d3183c5c341dd83720772111c35d0c32149c5bf41dd83ba0ddc103c619143d07761bb8ac2837304ec0eb837506f22afc0dc800716cd06e64ae8199025a2b020abc2a727120bbc359413b83ae072409d815703ba06e40f18ac283d70a340f580b2837307741bb81e3037107de250858314d603e47bb828d03d7007c71c41e38c32182c52d41dd802e318c25086351f8e1564334855b07fe481c2f481f703b3164c98e41b996fa25e40cc81d90a3a06e20ecc4b70ab22dd434586a106be1eaa0abc13b03920dd40ab81d903b7182c0e541d9894218d433483090bd2164c9e841d796a6075c30c8a4683af0dd455341d582ae29620e4c1c90c22186452e8375159107265c4815726dd06de00b855b202a47420aec2ef04321b3c9b8406f9f8a01bc3a9413b82762d8430c815d149d04ee09d861716f904ee30b81b702762dac0e4860d170d072625b8635039207545c293911d3210841be85430cda46a20e4c5270391075625b8e8f0f561db43bf9135089a150a0e4c51d16fe06e62ac8b74836f185c5a941b3a26a39cc2a141a9805a498a0cec375157505761ba8ab882af0dd4561413b82762d943088b608277184c30b8b8881d304ec33c80e8827710dc2c6860506d240b2097c0a908c1044e1b48550821f02ec8568053072d043621b80650c06164c7c440e9802e0dcc9e4858d00c201941ec829d06ce153206dc3630f69036634180cf802e1742064c017045649b42cc854c818b07ec7d840a38716192c359406f8b324d2a036c521204901ae1e784de80d33d240b54067881a361202fc68109c9009683d81d6802f005c037805f10ae200c0368863078e028c42d401780de017c03385170faa200c0368863004a028c42d83770c2e216400b812909aa1dc430887b310da3a3c2ef8866802f033c0358069002e061c1ba81fb0166160423240a380de1f54033805f0a6614bc051402580de017c03387d5100601b4067806b00d2009400b851307c6061c299837703f501b606c80cf00da01a411c82850bc20312037d32f00bd019e02f932f00d601a43ea818f03ca01bc02f806b00d206340f781290286019c2a9855906de1fd442f886f05ce2152033c12900ce215c42e885b0a461b14269406f80be01ac034806f02761f52037c0db00da01ac28f933121de372434b856a80bf01bc036806b105e209c28f805f019215dc3ef8514819301a403587d1031e0634036834906fa032441d852301d220ec291868b0fa207bc3f881e5025243c44158555107e3a3481186fe80bf01ac036882706920df402f851701d3417c429405f8a2e20bc037806d00d601a41a493310fa2017c42185770caa157c41b86b1107e472c4248e8f266a1eac0f2876d01d2061a02fc7d121e220ac3e3806d00d61a5c1a7831b06920df428b805f019214cc41d88370d1612d435087ab0e661db433a835b06b2081c0868555107d043625a84d109a60ea41e48199033a04ba074c129213d0326036892d0ab22f2a062c3750629028e067806b00d20ddc0fd932d031d023628e8e5680cf1a2c42e40638bfe18141789376808303fc0c293df09cd003e00781b7036a32fa007c001036631ba004c223009a09cc04380d1111e1714004400d87662192004c209009a09cc134808701a2223c34d85af0206038406980cd04fa080c7b480690b7e0314a0e80e90a2e0e8c346800900ce0104207846b001a003c0318d0d19fa311c32e8571011a1c6435a87610d4643ac2b68d1706761532031c40f080e07247758c45187e1d942b88498801f31440e48d24801b11ac207800d09d60fd47758765001e125435c8499092a35b42298c6480831a6c2d780e1008234046bf8c6f1b1e13ac1d2840b011a11cc2fa8be9077634fc86880c921a5010634d85af01c2032402084eb27de1bcc3a8806308e643fc76d40639bea102c35440418b5e34b46268d21011a102c33781dd03b234643918cf4801f15bc28b800e801301a4026820904e609a404380cd01d2145c1d1868d283a034c004856f001f159444d8b66801309cc0268087020600246fd82031b0a09f46e780d1111e03a428b85bf001e11c46fb815d073a378a007c069009a09cc04380d1111e082413480e90746040c0048d27040636140ed8f69192e023403180c50b7e1a6c070827d1db61e3c769808f0e0a043c6ad81eb19c206c4267833b035100260268273010e03a41d18f6904fa5074062810301c2080c0078c4918d6326c6438c9300c6076c2b8936b082a12643b287611db21e3c0048510801f01341398087033e03a41d1827d283a03140818203001e347420a845319fe34a4020808d0ae2028c32e82ff0cd22202051cd0f1b8e05d42298bf719a10106007804d04e6082413e808701a2) (ReplayFast.packedGroup 6 0x219e85193c70d8a4e9a3c1c58905b1010629984e710ce01043c148678a6613840c684c102e11f0e1ea877d109e1f0c2724863897a4b1a42fc60f0c1a236a42ec58b114d216e1e9821690b328ec84f8a3c90af2f441f68b8690ab0fb488f477d8ff2428c3be8bf483cf162c0f341818aaa0602394c68f0e511c96290872490a7148472e4485894211921d8c3b1090921460838fca909f12fc93b44fb865613ea424c51714d1073633e81cc908b496c6f9484384f24f12170c2e122f120fe18f92d88a0b478c45b435d8a0a0d742958a6c837b19e40de483b8d0e2d443088b4a906f18ac417c5290a462ce237fc05100961e6414244418de61bfc220482786ea209a415c05907c90f161e383c51231209e2ee882690531a0c79884db2641209e2ef8a8290371a0426084bf073a0ce2408c5010c3228d22cac59524b9203e06a80ec809301242ec480d8a2e138428c48078d0249dc191868d02d2085a3f3c52b0fcd200e25f868c852b096c14a47f5a13e2eea3f8c6930a291f8625f8272852b0a5410d409f813e066482c47c78d121f1a3efd1351cae2ef23ecc7d9147e182c52047d98c1e18645a347d5a44225523e8c0ef04911f365388a6f0c1e2ec23e4c60f13f11f1e3458b428f871304139426984d2293c3068a5a84d3183c30d8b6283c7078c13447c187a60c8c34647bb8a5e12ec035850d212501c60ea80708f731ee45c5860f14b91ee6304861514b51ede50c89a88d4f271435347af8a4614a45d247ad81a24aa23d3c20904d51e96320853300e91cd62d487348f474a3c0a5479d82420d320afc15f03951e6e263873c8c830e3432090d48ed30f4c3b4478f89821e22365c6cb24651e2611d822d00651e1e0ea87668f07064474f85828efb163c2c8868c8ee719dc33f867d0962119a3b7c67304e51da62c583db0ddd1d9e28688a88e871d0c2684765894e127c7df47638b1a4a7a3b0d08f254e1802326d35b0c991d4631b90d68e9f059c233474d93621d2630689be8e8712dc25a8aee8e7f4a3c0c6473d8d3a4c4a39bc60d03951cd626b86828e67013c0c6473184e6163c1d4472f826609ca393c18d0406062a391c71908c91c86297807283cf163c0f34719894a127406f471381a607ea012c373004919d633a892a8e23296430d8b608e1b39a494f4709a4c20a32383c89925fa03aa382c37d1d151c0e1cd85748e0300c400f82448dff11fc37946fda1920d2237dc2190c051be60c393df09c91bce25e93a28de312f434146ef83aa101a376c17b069d1bae1c680de8dcb06842664387870e037a1c2c01f07091b8629188ca8d1b051c34646d98d8a1b4e27084df079e1432362c4bf03aa14341eb84e68d7f165c33e85950a1a138216ec32722e60b7473142ed88ba0bb423046b996ea14745b5466d8dea19b235ace6f0b0519b61f08fd4835b12f43364117822e06b2354c1f308a51a3609b80328ceb1474492467386564c2a337c1a3070119b690f8f8285571324155464d822a32b231fc161006518be3718f20898b08dc0ac4499898a1262316c1d500d50ac629982b08c572ccc54883750c3228da303c52d1fa9175e21e85fe854b191432380de83932c9459a41c7a1060a920dcc63500dd06c612e82f882bb120c1ab412d825a0dbc1b88207038e04b609681c902ba186450f86170c162a444d786971062072c55c8309033618d41c68669094a10aa0c0c55b03710576561812d825a181c0a1815d036207240c083750c32088c0f18817146e265c0ce82d10d2e40bc11b822b03aa005c23681610ba906060968607028605740d8887b1666175c34b831f205e27a411b822b002e11b40b09369069e060400481868c0f245c1ba861911b1151e29e854682bb0ddc0ae42ff88da0ce20aec9790c320bfa037c19b02ba01ba2fad38b0d65174e2e9902e8baf21ec48b8ac31666050c81789e90ba708dc11585d183aa13822bbc143205d15c60b48032849b0c0418380de830305ec0c0902f063e0d3c65e82090a9a041c232846109ae0f5c0098247024e09840d58437049915be06881fa8ad7034c0fa454da24607ea18bc3170599116e1c6864c837b19f434081bc804b482c365813d0a6607bc273858300aa116c8698024817303ec05c4017802e19ca1bfc01706fd150e00b868c8a2b005c2a644c9802e13221dec0170779144600b85d6802b005c00a4469802e11a2023c017008d143600b8720814f005c0534429802e10a227dc0170c0d13ae00b920687e3005c1f842b1802e0ac2129c01704a5030600b80c085bf005c16f44cf802e452224cc01724f9094600b8250892f005c96142ab802e0aaa03ac01700e9125600b92b488e3005c76f446d802e4132235c0172685114e00b8f78889b005c673442b802e2caa203c01725890fde00b889c87eb005c8d943cd802e3b721ddc0170c7d0ece00b8d96839b005c0e643ab802e492a1d4c0170855085e00b8216874b005c93f43a3802e4aaa1cec01724d90cbe00b832e8717005c7a14385802e1bb21afc01720a50c0e00b830286b7005c8074359802e40521a0c0171ffd0cfe00b8e348637005c7dc4273802e385a06fc01701bd00ce00b803283ab005c704412d825a0754139861906e2287a17fc37706ea253217ec27f0cd10b9e2cc925c85bb4d6c1a642d7864e0e2480d427386de04b20eac12d038f)) (q (ReplayFast.packedGroup 6 0x240c09f8133020a2e8c067828525ce05c47148535031d0ee6930808485431b043df846480f31d6423880c5025207245d1836f07220dd41bb85010b3e0e5c1e083d907a220ec34c8133006607fc1508569165e367403c8c131c8a0a0c94a4079807201e2150c1c9174611c41b78375018a0ee4280839707b20f441bb8129078220ec34c813300661634082859f088e0e442b48b2f03fe367415086c1050632447ce8dc48543104455e82a1050915a60e480c508e20dbc1ba8501072e0f641bb869902662e8c1e880330b1a060c55e8537086e15a2082ce0702091a662c6839103f214fc48a835514764b9c94a4501818a178a238c0c503921df42f14105935a21e417a887e818b07241b7837506ee177423886990eb20e442ee862b025214042c98903018a1b0404093470402205a062c53516ce03147d88105020e262c20849038a82159a34cc36f06ea0ddc2b386f3086e2a0a238c36f0bba18ac19a812903920e441ba8377082a140423887588bcf48b414244718d32177417d862b0b261a0c26181170bce240c09f89d30dee096c48482850d820204232847108c52426916831502121192481c1f9122a1e8c0288a688bcf164c34c85dd05f614fc27b818303b2247c2f3891a882b0cd44538758881f47b420a8ddd081e376a20ac40b082a378a2fcc0cf0bf2026443c41c98eb2072419c8325064619fc33d868106de0dd424789e68b6305c40c3448f8bba0e5c3ab8a851476013c1fcd2e7050907263ac833503920fe42ee858d072e1a7c41443f986ea279a0e4c36f06ea2adc0e485e30b1a0e5c02c83df24a60ebc50c43b987ce29b41dc83f90a6d072655b81c906de0ddc0a181470bc60e5c1e984dd0bc625c40fc84a907222424042828304f6193c94a8903091e14ac6f18da51bd216c4499490989520e444848903091e378c2098c10957b0374069887f062a08441424ab786ea17744f341c9866a04a41b781c9156e04a42f18397078220ec0a18900956f17744538500956b042c06f4aab9b6a366c1578c8e94b34b9414249258c9e2aac52c82f50509089e3df858284431a044924005844200141134ab384720e5a557c599040308044f54a198a6e037451d464f81a2034c32b45f98c9e033c2fc80d514312ab62cc8a6695570bac18a48838502247a388c2810115088e1118710877f10f41df40c58a6a031241dc88303922aac5a6910f0d411406280888315560f1c26a87710f6620ec3504aab8a52220e5a08383164d208e33b8a669033220c41188189543186430b8a38951f181417885fe950b0e5c1d98062923b186448e4909a0be2422538c67d27ae0752491c865116910466f38c1308223792221c44312452906068826e92f325e460943218642085c1008a4094db10047e683e701ba1bea534d0991169299e84485fe94c70ecc844807694bb00bc51b4a5b982610346f24a59862a4eea52bc5c50c0129563008a519c260a12527c43d0de5291e30a861111bd290633f89eb042d28f638b8bfd006528ee14f887e946f10f49e64a2fa7ae0ef250cc59910f238f432b49eb886a18124f3c9e70c2a184c3088a6293cf279c542861b1735279e30b861914cd24f630a8619127927963f4860b0fd519b62968607075a19b24e9cfb5093126b65d180ce81f3129407c845e93171724142441b883632724c4c4fd0d0525e66f384171bbd25de4f089ed13ca39c44f3491f92ee247c20684171bc525de6ee8c0d0822376a24cc593093125ae118858b093106d65f18bdd081a3164000896b036a32a224cd1b1093200ca4b8c3e71f9a40aa4b7d0d70a6d25b620b84111b8d25ae65c840d1975229e2c988a692d3302c6ea84111ba10a8e151821a90f708c42d5887a92cf18cc0ec49378b2216b248fcc0f0812304248dc5c50509106e20d84111931123e48f8937091e246a4b2ce3b20d640aa1f4d36107d21ed24b1c0d50f4d247e2468491123d25861cb83b31f4525763da85e892b7453443c487f80061802178c2f1053d21e630086030136033a43bc0590f4521c65ff8da10822367a40bc05907c51fde43f887710e2205c3fb828910f11ab63568c0092ab41ac1df494d805e007c0a549459cae29ea4a0c4d517711ab66d3840d1b5101e603c86ad044924ee1ff808a92730edc71e8356925f1014045492b980a102460349258cfe0efa3c2c7850ed5248e81e83be85170f0c14547e387ee0e8c85b47db8fc6148c3ed49219c724e4a48ccbf521460f5495e91dd00a6005c9e380b301a603f42228e60922f3b9c9c9491390963dbc487491198c6190403a490f894229aa47dc98b03322f3a474cb5f16a62d5c8d08b5890c712f443183af0aa123661938717074522ae82484cf080d1e0e34587828eb31d6446c88ab06ea274c52085e10c2a2d3a46cc759168e236430c8a4091b30dd4455c7591541227e75580b30946160a3ecd0a317ea1fe409a814107ed1d663ac87d906ea183c91e85e113251f663ac83750fb11d6644f86090eb1223e4479214913f182c54e405f80be0ce23e1d0a302861f0a44ec5270af1223e11f801683d714c442584a10aa607cc0f58a6a90db14c4436488b860619a2440c84b1d5612123f8c58b0fe121ee120801690e721cc294852315bd21ce55e851d157521be5d5852316dd21b60f7884a8f5f183c51846b98f5e1ae2434c4eb0cd1) (ReplayFast.packedGroup 6 0xe4405042f58a6207ac63181638942160c0f98557024f125443440bb8c560f7405d40b98eb20dbc1bb83750006017c17a85e1102218ac05c84150722177c2478483045608dc19980792636220c0088463086a00cc14081050a6a058c26392b3024e15bc1e6448386721a0433d867f06460c9410093d700c600cc218807f09d60a14703914b04dd0bd602f836f082a0bd40c18e4507220a0c597929485eb000c2f083f906de0dd4001805f066e0bd420a813f02660cd405c83910c561d642478079020a4c6c241853485eb178440840b980060dd42f08b9905ea000c20a80b905020ce419283f9010201fc1b783750bc2017c315881107ba0e4424c80b9082a061428b836f06ea000c1bb839105ea178440886c10d0219ec33f8063106644f443282830cd218747528aa1131902e61b7837706ea000c17a85e100be18ac40883dd082a0e4440a85df017206440c681050e2615bc7439061091e4afa05cc37706ea0dbc1c8800300be0bd42f083dd0c5610542ef88110172205429a8b99091e247c74386610cce061c95984f7046e0ccc06784f889ef01741428e0710f10bd602f841500060dbc1c88375026604fc2f083dd0c560bd40c180810bbe20445cc8499891e103c25580d701ba11d431b821907e10bd61fc837500be000c1b7839107ba18ac40882f5020a2e64247c3e714da00c455642f586de0dd402f83f9102218ac1ee8415027e04cc19b833500060e4428b85351732120c04c809b05ea180a241c0cf09ee247c330866714a9017e20a800300be120c63182b08907000c20a81430bc2017c427909306ea0ddc1fc869f102a206c40383390d0608ac2ce87090acd01f698d807c80bf000c20a81430bc2424c1ba837706de017c1fe893526d2206c15884e11732177c34f82ff0cfe298c240804f0b611206389907880bf050c02f44718502061a209c4eb050902ee08283e7090610040188412817302e48b080bb0cd2247c00f8fcc80bf017c3ac44158006178420a4419929a205a20ac375120a186446b4413955a1d62205c1050af6247a17ac66308160a1417a821504dd102e330891f12f213dc83543f98bbe000a190c1f50b050c5649e8a4711c9017e02f84e5045608dc538425b820e3efa113d2e70629087e7148284820b087c0828a5a80f33ea434c83dc8007000c03c87fe843f376c60684131bbd08466ba839f1b81031666c8d9b191e087c6da40a1881615a2001c0c500061d6203dc3db10b5000e1ba836f0142163400183390d0219ec1918325091d000e050858d00f2000c8158055890e14da001c059066a02842c6807b00f201541ba837706de0ebc1ef8455086210dc0018e450b06060c29d84fd10ed000e2c6822706aa000c300821105320a141c58e290b0614c494040038902000c12b821a844f16343ab83f91475028603c85e280f701e402a837500f6178c9eb83d507b60f4c10b833909b602843468683157a1a7c2a9896e818b1d6403c8ab30bc501e603c87588143050c26e8e45044d01f640d84e480f301541b783751f6a164c2ee862b00f201f411582370666028424c8e3b13ce08041f1825b05020dbc1bb83750bba20441c883371106376c11b8011181a104c062425b80fa0a041b7839100aa1774315807900fa0ccc1158fb5046e12641ba80a11c760ddc4088593066e279c10083e31106004408280c5814210dc40881ab0189041620c840b181d03161c88471036a160462b407d8bba0dbc02a85931f6a0dd41bb825b06721a0433d8323064a018c55b8321086210dc395807d00fe491c0f982a501be03140ec407d8b2601f4082825f9c26295a082c9010b260e440828653009e0a149738e291245041631589010b263ed42f785af072204146d186c104be105203ec62b1202164c7da839107820414360807d12020e442c98fb504be1406152860084bf0a7c19e850084b7177403c836f00aa164c7da837506ee2adc100881704be04cc09f80330dee096c48482850d820e9423245699aee0e7c6e1425f8b260a842dd825f1c2624242b445bb85420fe4481441595561e546da407980aa3ed41b7837500f232cc40d84e5082a08ac050846b26d210c421b856c8143164c05090650c09105603c8fb51036139402a8cb306de0ac42c9839106ea0ddc19c867b06460c944038063215a0ecc71d804f03b2246c3238e291fd22404491407986de01547da82b106ea0ddc19a8337082a051c03c86f704b6279c7da82b10b26240c26d85bb1ff23cec492c4310ad9240e48482a1050901e62c98fb503aa16ec3008e13053e4b94068929880ab0dd402a823900f22a0a41dcfef21351a661f18677040101e602a80790d321ffe11c85e28e1310dc97887088d330ccc11b822b06de0dd44e98593151e10dc2b3407980f201520e4ca7109c901e61ba823913cd01563ac807906720c8c33f81c917460dd41bb836f06421a6402a8925147618049738a5080ab0ddc1ba81c9174601e419c83210d320dbc33d86810cfe018c21b872b06460c9424780548d331b04027807d268d0156315881117460e4408280550a0215bc14f8e290ad3246c300450190ca11c64ba84118c2218644ab4105886e10c402e80a90ffe247c06f80c5a5ce262a03cc75908e201e40e4836f07220ddc48180c51c8a060c1418b67252903160e480c506de0ddc1ba807908e2))) (q (q (ReplayFast.packedGroup 6 0x2843ac8077027605bc001863505fa08dc633818306ee3f1c25086ad094a00440fc839d07c618ac2478ecf0a7e1a54263847d035606d445a418382de08ac001806f0372060c33b875320ca419c73280d106ee14640fa929482df0cdc00182d10aaa157c0ce863505fa08dc63383770a9205bc1c0854f1f8a1eb410c413b80ee0284001875918ce18d41b7819d06720ddc09d8147026e21e40678e130bfe0b84191843109d60b92191ce130c6a0b94972803126950b9633487bf05090b8631a8c67028e04dc06785ff10f20dbc527843b0d1a0a6427580df0e8219a209dc7590c6a04ec7f5806f05ca0e3c91b8419054104ee094875902761464289416d8c6a0c8c0dc86690cee4b943a9413b82da25341aa8c670c6a15541688b7303f214e446e8561080613ac334862b0956290417040778142000c3ac8c670c6a103c09d836f0286206c0ce8377067208dc17e84e509061ab470d8076890708dc63382d126d21522207c0a100061d6463386350d2a158c2af836f09d606e433483771f8e3eec2078281073a0cdc959440f800618d47f5838f05de1d4c2cd867d0ac6157c34a81b91f8e319c275917b05ca0a14241840f1ec504ee35c883702751ae6050875906de000c31a82fd04560ddc0c182811f763ec2356c4a1093a15920c1c63505fa060c3568323155a10e439c46ad894214d2191c1b9032e208a0c1c5550a6904ee05080030eb218d41b781830276007401683230b3621e419c85ff1c260a6409482050a271f1c35087ab0eda144c59e84d30fe9144e30c8858840b319c21d84eb040a037a09dc37706de000c31a813b067204fc09988791cca4b943348fbb2529060e1bb836f0c6a103c00e802d00620c8c2cd8879067217fc7098183050a48b433385350a2611942aa934a881f0dbc31a813b067204fc0c1813310f2384c91b829e827719ec33f813a81430bd418f840f01411a66015859d216d194e40793d70a1705ac98140a181420bd418f85e30d36098490688270696164c34186530c5e142c2ec86430c8e03b2329c261063e49ac35c86110b6117e618f834b205e0dbc78a841a8b771c5c2ce90b48b6321bc28e852916f116be34b838d1e1515a608d873c8a9308ac2648a37073913e617b82ef0c0113de28a8259254a086a24cc0cf082a1a0c0188e3288370d3c20bd151050910560678033219617fc302864b053d028617a831f0142103e2f1869b04c2209c2c986832756050c7da881a881719dc98443f9a13a12f452e803303e20fe43849368866b06642ce80330d06136c98d41dd9036005c3418e6905fd06661e790cb0075047634586891781043634b80cf0d064eac12c81d48193427408e40a186ee0c541b782f5063e0664050869b04c2471c413926b101e4adc2c982a50726176406e81dc8143066417a84c501422a0c19a840b038a1a8408687aa8143066417a8707038a1a843d5876d1506279c06484370cf219dc0508a8e83330bd418f869703320984413864324d6075e2c98f1883330bd426281d7066a04343d5840e821b279c3b6877f021a066430a8bb3179e23ec20a419994de29f44a9913503320f048098421007504363bf876d0c2218640868a7314fe1056809913508420f0401d441180221172207ce8f081e2f4c30a8a80881f184430c8a88881b12443a241d785ea1a5c2af80c90ee21ecc74786a10d1629dc30a8bc88193279c54182f503ae103430a8bb3178a2284064440d85ea207453780c914e9075e308861914e629ec41280c989a603240eb440b898a0c7c07581ab04b228bc2fc867d02663d82086c4110c2218640cc8a7e819310dc1158a8f098a0c7c06484c902c24c0c9b8810c87f30ac40a180990136316c45443cd8332152219ac3350c2218645264335949218545ae42f585ea0cd21e2c61511ad076671d81d880df18d434a855f00dd0cd651f861516910bd6308861914850b861ee87bf0d5a241433383c50222372c60c879f1a450b4e5948b44859f145c48a82b3a1864e92141d2b1089d08465ce861b150d078623a85fe830b14142bc8930823b033c378411197f235c46c88d651b0e3604839840d05c1019e5f99111082e019a073c58d04362582062c4dd083102e61f38f7f0bfd028601693cc80bf106c5f340038006178400184150172017c1ba8377023a1b0403f8081014202ee250846527ba0a32050c75900be0f7408e828304f60a0420a807f06ea0ddc360800307f2028434f836f102218ac1c8848f018a19840f08339064a069c07381110c5620bc1c88c570175039e3608391030a219407341e1866a04cc43c8099019e1b442ff40c58bde1b041c88669081e18e40c1818506721a0419281a726ee219405d8da31b820b4c062411d80be000c20a80b907f2028434f836f072218ac1ba8811023a12843ac837506de123c48f81e1090608dc199807883c30cd417d411d8eb20dbc1c883750006017c05c88110c560fe41ee848f0815039e10880bb92a22a8430d897a81430ddc1b7839106ea000c20a80b905ea017c40883f90a6202ec03f828104f60a0c3ac86c107ba14c43158391091e103c33080e706723fa47dd9295014204466478d9b1b82355466c82b30221039e1ee862b0a620e4420786c109d204cc0ba8e4502a621e40f0929501320d6416780a1191e368c6e08ddb1bc2039c08e40a18c56) (ReplayFast.packedGroup 6 0x1a84747868b178e182c5e041858c1618645468a7907e6292a086c04b173103b6493860b0ce902fe34b85c11cd218ba03cc3931131012e1b7804b021a01dc03c8275035d01e605f80ed009608dc115810d00ee01e40e48137030907263298340830b0434025821d01da08ac11b807914e202fc406807d078206120cbc4b9079906160e286a10f561ea43c88e0d030a24fc5f5890c830b18642d1858711c101e608681c5017e03b40258077066e01e20a7d2b7016501e60508237063e01e40c2822b06ee053a0c2c4a11cbe245a0a7c27f07020d0429d851903f21a843d9878d029e198423280b3256e4a520a7c1f904ea0bf424480112166061430c814f0c9a22c20a7c51f0ba902fe1b7804b045608dc05f814f014102fe03b810d0096065c0d7836f017d06be11b822b063e1a74517834f069616640b3880f073902fe08680a10096065c076807704fe123c050822b0a7608dc1088281039208ac1bb853b0a3206bc05f86008393198417040bf80160df482f80be835f4194732833d2529053e19b81c907c24da40d740ed809608dc115810d014201dc1bb80ed029e0dbc0a1807d07f209d41508639255a0d0413b93d685430bf470d8a670c063994005414f81da043403b804b01420dbc11b822b04ea0cdc0a74277901e002a0a7c38106820584339814f069219dc63683190307125430040ed80ee0434076804b046e08ac050818306de050c0e483e126d20ecc55640ed913203ac12e80ec844713241df4183821a012c11b822b01420dbc0c18211091e0a0430e866104460c6c04542119ece0f940d7c46b1559065e13a804a830701dc025823704ea060c43c86010cee19ca0c1c077009608dc1b7827506ee0434115809920ca399406e834902c215242b6404b821a028403b831f205e0ddc0c1804b032e1a740d78147026e06642348099012a026c9768878835f1a7418f837706de40bc1aa82cf040a06bc33083550d3a084404d85f7077a21dc0288464835f09740d741978096060c03b831f06ee0dbc817810d0142065c0a381370ca6105c1a080cf04b2086c13b91cd0cc6198414286c108c109de172830d245a199c23284dd0642159a0cbc04b030601dc18f837706de40bc08680a106aa08140cb82cf0cee180433084190542179c232419786aa081412e81970cee06bc2fb86610423118422e80511f5106be301820101361c620cbc94d0a8238cc1aa82050c021a0c1a186610a761064440846503f22dcc9169294809701dc817831f0096065c0a38137216e2064067419780ee012c34e8183063e0ddc1b7902f021a02841aa894d040a0b3c0d781970cc218dc4a680b5112645448bd894d105608420cbc603032e08020d7d0b504ee15742fb81ae859f0ddc2fc41afa12e09741008393112613fc2a984eb10a20b3c94a404b830601dc1b7902f021a028418f804b028e04dc32980cf081e105c23e81af00620c8a0d7d3ab0cf2299c1d984df035e29641f1447d9c26198443c4417a05e04dc0a380cf063e0ddc1b784bd14ba1a3412c821b08270a64209440f80ee40bc0258137028e04340c18653019e0c7c1b780a1259a103c12c841387260d42207c077205e012c09b8147021a060c32980cf01424b341b78a710066299c14f83af10f2137c30e831b8a2e3a8c05f42118446247c05f891d11be185c1c1890a817f2914108404b830601dc18f837706de40bc08680a106aa2534102882b017e006c02583e304ba0c6c330860108170e4c28543e39e420a1433b92d4863708048af853b05c3022c11140bf80ee40bc1b7837703060d54102894d021a02840a58115017e0b840cb8a670c064c0c31c839285c3045408c8219040309e433440bf80ee40bc18f83770306052c08a836f06aa081408680a1017e19842058600817f01dc81783770306052c08a836f021a028408c8077205e0ddc0c1814b02360dbc9d1847f129a100c08a802710560d54102810d11ba028412e83932606180430e85190a763a8c05f83210b0613ac07f8c790116297a05fc0bf24c222f404280670445060e03b902f063e0ddc1b7810d014213140a1813303060c6c1708381019e0d04100825904360a6438c840f239a0f8c22e440f8cd248b403c8464870300ac1f1931a8683033c10080328637131418f889901d6203c12c80cf07790b86086836f014201dc18f902f06ee13140a1813303060b84018859b06350c8e0cb903886374d2c10c85fe85c304341b780a100ee0c7c8178377098a050c099820510f2060c10cc6370ad908167098e6525ca105c1a441838ffa033c27b8679274610f421d803304b2086c14c839306924544209416f806610f41f8413b90f2026406785d7006504360508077063e0dbc34b86410c6a319c0cd810d045608dc17e84151eaa0c6c1ac83410e320ddc9b4848f025a01bc40f82750ce60d3c424853d0c9a044428286170c32253a086c0a118ce01dc1b7831f205e0ddc09d816f028e04dc086416f8c6a319c3208355053e3f1423f80df09d6113c33489150a7e1c649ca8c7911be185c46d413ba05e1a5c0cd8c670c6a19041b7831f098a050c0998879082a384c9b88219006249ac10284cc80ef0dbc3ac80a1000618d409d82fd046e08ac03b8c6702de060c0ea82e10d5a0cdc34a8feb09ca4dc470d8fc485c301bc0b68aad075e10e439c84de8307)) (q (ReplayFast.packedGroup 6 0x52c08d8005078204a43418dc90d0a146401fc6a10f561db44a04037801a08e401c877d000a000c18f837706de40bc34b85af074200fc2f085ad231e4c6c48485f50cfa163c20d931704f60c7404293a3006e13140998032806f00dc29d8519014231e49df808b0f710286472860911c502168ee8051002202cc22e80d323a500fe00685e1001a08e4001902f000a00e41b7831f0d2e0e8401f813307a201643be8085014221ac1fb40a18d2e1a0c266855517464bfc0194085847240bc09980eb04b200cc03bc559174500fe11c902f0d2e1df41bb85a510ed00e600680050bc2299201bc1e70ab214fa01ac059026e136c341881907ed00160068239000640bc18f837706de4f24559858d0bc20164002877d07a200d434b869d006e04cc1a08259043600e40ba901d069100e614c8259157a0a1432b82271e764a0201bc3550a822494547403580b21a0c3d1928f06820964935841b0436133411382bd02123a22002c239205e2acc02c837706de00140a1813324a608144b04005863e08e48178ab30b1a20a434b80590bc24f241bb9325082e0f4c346896f01a6021455e400386de0ddc006875927922acc01a83d107b2085c11c877d0b1a000c050903302660d0403b855f23ce158c08b84f50ab20014040827b01ce0a6406f40058eb2157c1ec93c9068207fc223858d017217bc2cf80bb1c0e095c13c87b51f46115422c80051d8a042c061400589d2457406080e1018a001401c803717fe2f841ae403998ee0e6463a4005800a1c2c38786bd0e3e1b5c364904300720abc01f80a4807332245f28c8700720c4a062c0c51b260e646ca40c5800a1c2c35e86e90d9203147ce80931805031662a90cf188502ee2f080e70532142405d4037a00600dc04986c70d921ba436a80a506d60ab48678d42800b0894002803917c101de3ac800d156600d41ec93c901420f4410b903302660d0411c877d0b1a17840018077018a18042ff8e07053210c40768ec502ea3ec2076c0bb0102037a062c7590b1a031421b86ab00950316324864b0bc24f247d18e0701be02040b880bb843e063a03bc7c70eb20034559803507b24f241e88217206604a411c877d0782178400185170a6a155403b40a1801a1d649e48ab3006a0f441ec821704721df41e085e10b1a000c19c812910ee150434a85190d0a01de35087ab0eda216426a8615167d00d61b7803480c70f4c346404b9e62449a01ac00d0eb2163411c8ab32792000c1bb80350d2a012c03187c109b6479a031c0590b1a4f249298e5505be2a12025c69506721a042af80630ac6435a01ac00d04721d6455993c9006a01ec19c81430bc20f144834035801a08e43ac8ab30006494c72a8035067201644b083b3053e192c81540358eb2003411c8ab324a61d5c72a810f0bc2163400186810cf6018c54283af00b2013c14281a702e24b9c7148187269615545b9853d195a22d2006c0a10bbe0dbc0258077063e0284086800d006a02ec0148698817707c41bb869d063e03140a3813701761efc0c28033073a096414140bb818a04dc0a380bb06ee1a7418f80ed030b00c40c240ed8d3a0c7c0198259016a0d2a062c84f01d902ee1bb869d063e19042b1855f0e1a46f406f84eb0e32118422e86c101520f3c019839d083900d605080770096043400680bb06ee318c250831f03d600d40d780c5129a0d542dd892081770ddc006810d009601dc05d853f017e00d634e831f03ba40bc07681af046e4334798803483bb25341aa84190b7615a48ee8051029506be34e831f01da433417640eda05e1c341ce40bf80320e0205dc00d00ee03ac12e807900ee0c7c025810d001a03ac12c85bb098a1a740508563237a3ea41c0825d00fb1c6422e400d81420434025807701760ddc006851700fa318c05f884b056208440fa407d8a2e0ddc18f8929028640bc27085d30cf222340c880090696203c09685230a56225a006c0a1021a01dc05d8377009603b42508c63056202fc1088321001a051c06281e30909003603b83770142128402580bf04220a3463182b1205e01f413a82fd04fe116424392d30cb20d2419e935b001a1f5205fcc63056202fa076c0a1021a01dc05d804b01da14f405f81af213a159a0d7c31f0ba6051c09b83b9035e09647908677045648dc15141af828e18b434640bf86ee0c7c34b80bf04b2061413a902e830b051c09b833481db01dc05d810d0096028407681c50d421ea470681af030a208410e9217114506be0a1902f109e0ddc1ce816103ba12940d741dd85fa4ac40d7c1fb08e103b60a1884f009601dc817822b0b3a01f42628377063e1a5c0ee8683012e025444684d7195a1f5205dc0a1021a012c03b81af0a2e2d9c42580ed03de07cc26280b3017506be050810d0096095429d81af094207dc1088377064107de1bb855503ed0a0e333828484ab0284086804b00ee0c7c1bb84c5035e07240f180bb04230c3414141e3816603ec14141c989421a5c2ad8fa908ba432c2aa8444835f012c29a81e30f9a06bc3d587b10f521db43c98e0d0eea072410881c5043a183c4748a8707e629d210ecbd717860fcc5ad42118096078c0e48077063e1a5c1d082550422183c53a8a810f060fb42f88db884230c7c34b8bd117861a242698857096a13c40948155205e09d41a741c98c1618648ce8a78835f) (q (ReplayFast.packedGroup 6 0x14042867d01ce190434b831f00060cd2073c0850cfa00fc11593b31506021403482e5057a0c7411582e5007e021433e80692766039c15e8241122a07e416f8343005e04941ae8cad0166004406984450b5611721aec8b90c1222ea1a1c03f010a19f4034822b2766039c00282bd04821a5c18f84cd00961514208846300d10c765d1825285cb021416f8069000a15542ad803f0cfa08ac9d9845b275e095c07382e50057009c01584cc85cb0e94108835b0b0501a61ba803f010a01a49da82df06863fb41ae82e503f22dcc15e9205195a0c720aec63b02ba472a172c08500061554172435d800a02141a182df0cfa1a5c817831f000618bc7af805b09cd0d0e03485db007e01a419ed3b514c901a61ba80850cfa001434b831f000601a44f38641066b0af43d3862e8647266430689a485cb0af438086e485bf14f41ba82e5057a021416f83230a76000c380867d007e12f426b93b3124217b2191c2bd00060b7c0d08701010a0c8c2aa84cc86470af4902800500060b7c0d081a70d2e021433e82e50ab600fc18f84d72766067c1ab812d0afa06d418ec8b90c1622da16fc2e5007e0c6416f8005007e0b9418c85550006176c188855b057a1a5c18f8e4f0b5614ec1ab887b019a1fdc2a684ad00cd0c6632187b485cb0af404282e50a7501a604282bd000a1a5c33e8069046219f418f80030c5e09b413542e5800a1a5c18f8003098217a42f582310c8209ac790408586ea0b940028319057a0c7c00181a10b820c7438a8084864324ec096431d863e1a5c3af8682863749142b2830f01ae10aa18cc2e5057a0dd40028697063e000c0d085e50c821e9c79043138006173495342e5800a0c7c34b82e50d050bd695382efa5ae1aca172c5a705790b8663c933f1332266c4cb835919290b7e073853a857b40bc002403f86ea0dbc0028697063e384c01f82bd0cfa18ba01fc0050d2e00fa167c54b0b9d0af634b937126ee192c86a400586de0012158c66102160eea157c6350d26075a153c63502750a8e099813f00650a86389856485331ed414d80de841b08347f1424f8c96192406f40ed81da2e4430d8a7281db18543098a60800b0ddc3ac816d000a1a54076824f05320bbc8fa429982da001434a800301da093c31a82ef12b90a0e00189d482db0dd40b642559486186c59b400586ea00120ecc25512fe12e44c041858c2a18444d0407ba13a162c03d86f0800b1d64002869303b206148fa41d9800a190c34981d904af000c2f641d983b240aa002c3750009095625b84b51309067600189d081cf40dc48c4005800a1d64001819d0bd501069e4807b072d001600180050082039c3ac82d113a2185c4e440e785ea0106020800501ce08ac3ac822385a20a8a020c041032f050c1114005800617a412a822b01ce01040cb87590006163431a82a7000a0e5c3a984550a6a4b34334829f1cde3f047d88354832f039c0cb822a84ab08ac07380410006065c19b877d0bd1065e141875881cf09c43ac804104aa0a8419b85550266050c09f812900064f2424c839706821a141e083e90bd6039c2508635054e0a6433484211cde160c28b918b0eda1dfc26a825713fa276c0cb89fa8543010412a83370efa0d543ac877d000616341cb8a8f08aa17ac29d8583064218d47f0844e84ab1d64020822b0aaa0a9c9ba8337072d027e5028947141227c404f89dc8083088c19c804105420bd43ac8003034218d412a804d02e2061c2b78fbb1cde19a2112cfbb04490ab67b48f7703210a8619c804102da0a843ac86350b1a001479d82a2854305b419c824104621d6463385ab002d05b600182ac808309c419c822300060904115804105420abc2aa816d1c710abe01783af090a3da47bb9246854316ac9c940418aaa01043ac42258b5611920b6c58d044901060018041046218d42c6816d0f6a00bc15080d1259a3eac0b8857f030d0ab64ea861513250a9e31a8fc50bfe19dc0c242a38c6a16343da902b054210ec06884ab25990a868328b3b053d0a0e31a81b90cee49942ff4271800617a212bc9731cae44d44c242558342256a11cc4371109089e3348ef320ce119402d8878800b08c42c68227000a1592038c231048201c211bd2bd0e0108ae00185ea844f05b4112c6ad0ea64b3483242238006230a10fc6430275087625e8547213a48bc346406780ce0e7c604896d125508461d28460840b18d4633871910d107fe258834e83bb012c2d641cf874a29aa0d7c67f042e0f642d64185807e0a9c07641758cee13e41c94117947603744b7410d84b2097451d40ed871e066a070c55b09d6037c2538450818b088c01940bb8c0a17fc32590648143110486586f2810b1a5c655400198b24e0c0004051839e09c42c1403f9c2a3ac43594039853e399473380dd0a1d00de00f801d0c96192414f843f0c09003630086030b3210fa001c3750005001621c86490bfd000e00685dd001a08e4001831f205e0dbc1bb800500721df401b803f0bc216b498d867d0cee163c04293a3059e10bc12e935907260d3408a83f702b201442058f2508ca154c8df8915252900fe01b800d047200e43be800500060dbc817805907a2028405285e1007d02960b280a700f100fe05281290782071401f40a596ee18242d840a1801a178400685a5001a08e4001902f00721df402c831f06ee) (ReplayFast.packedGroup 6 0xdd400185ed000a08ac0dc81c7063e411c118824104a6132c10f886a80f7000c0a1861f00f640ea0e3c3750372071c0048005045600d42e28337039b435438a818d030e15f415041c7838e0cdc0dc41c7837208ac002831f0006071c0e68029003200ac8238246839b000c2f6822b000a0c7c01a8697069619cc0dc8273076e1ac48e741c7800a00d418f8003062206e41158697038e00a400c80cd01ae3ed412385ab0f860d5c3fb808709ce12b43768066838f000c0028035037208dc34b876f0bd906e6002803506ea0c7c1158159205e050c09982570d2e411c2c581dd0b5a0b3c7ec855507422e8c18287f083331b047559354822340bc0a186970006044438a86b3254e06a474a4111863e000c2e5846703524b5a064c0d504c60a8a050c21507ee0354135409787ee1452042c7ed1009020e2d4804a80ef4f2420a403f848e00a41d5853324e60ab40e7403586de0dd401a8005007e01dc0418e1323ea025c042855904ce1a5c18f80030b7e172485b8877025a3bf429f808b0192279438c4097800a00fc01a80770106157c0d5855903f2099c18f859500060af400485bf0bb6436c85b812d235a505402981b5115d020e1ba8005007e00d403b8083010a384c9da8a82810b1a5c18f858b10ba1e8c43b82410b59020e12b800500ee00d401f831f208e0dd47098319057a01f643581cc80ef0dd403b803f000a0c7c01a869700fa156431d80850cfa162c0fb805700b6020c48a853f0d2e18ec042858b0cfa07dc02d8053025a000c0cf85590c820c7c8ac81111e52022a041c6970e9621f203ec257007e00d403b807d000a1a5c18f82410b1625ac3d18097012a03340fa8199122a14fc65687ca80fb001434b831f0006217425d81f7028e028203bc375010601dc0028035007e1a5c18f8003057a0d540dc86410ac6156431d829f0abe47d48de812d122a14fc77e841922b201f404588dd0cce04420dcc00300ee17b2042cdc90a0e4782041c375000a00fc2ac8035063e42dc2cb84bb114e01dc2ca86970006071c15e8137028e1a3471e80950136033497480830b7a04b4042846309ba02543f3810998f24cfa042c0cd03f212ac1f0806680ef00fc002831f006a21742c5869705ca0af201ac005000600d403b82090f424a9c86a4077800a01dc01a869700060af41aa82f480ef000c01a803f000a1a5c18f90b70976085418982ee806b01dc19b837500ee00d40428005007e08ac2b186410d2e0c7c084855f237a01f618f834f02ce052c00c805900f9042601a8077045602140cc800503f223744a6803f0ac6190434b831f00060d3c0b391510296006402c80df0562245429f8401022204240458268822307e498681108237217c468403586ea09c4002803f0ab207e4042855f00ee051c09b831f216e158c34b80030efa0fdc06692e91dfa1b743fb84ab006a019a042c005007e08ac03b8697063e000c1738c67010a0a242f44085863e42dc2cd868c80ef0dd4002803f0d2e0c7c0018077057a0214380811b041a14241a7411b800a00fc00181a10c8201bc63386350e32089a042c03f000a06e42af81ab057a021408d80cd03ea15649e4809503fe245465641ff8ff6183c3f741b9810a14fc0ccc559007d01de18a82bd000a00fc2af811b00ee0af4002803f1032046e39883b5075102161ba803f0976001418f90b700060af41078085048a02860b49274810b00fc25d8005063e42dc2d484e4807f0dbc01f8337000a0214320803f0d2e000c050835503fe09ac2ed8375053e47d42df85c90f463bf429d812d0032032443b8719011503262ed8b98814300140428641007e1a5c18f8003026e051c050877d06ea06642e080c904e2087418d40c986ea001418f86970332000c631803304ca17a2050c03f028e04dc00280850c821a5c18f8003019202840dc863b070a046c1328cb70d1a38f404a80cd0aca0dd418786690fb615ec63c8322837300fc002831f0d2e021406480a10c82000c08d826b005200c474a84d909b60dd449b81b906350ac633182b083731904001855b1dfa0d64190411b800a0c7c34b803f026e3c82064c147026e03241ba81b8810b00fc19b8375000a1a5c01f808502360b7c18b831f150625342c98541236907fe00281ff007d0b7e1ba82df0236384c19e43178b160b9643b85ac85bf001408d803f063e0b1e258920c83ff1a5c18f81fe8513163443b83968237001401f808506aa1a5c18f800302364b5c258834c823700fc00180050d2e0c7c144811b022a119a144c0050d2e0c7c790408586ea0212073c099012a033406a8316810b095c0028085007e04dc18f82df01ce0e1482384bd09b60b1c17282730fba1f3c3f587cb0fca0a243eb42e5807e04dc002831f010a0b7c073904709b6441a16fd3a70376428c3f040e7807e051c09b80050d2e0c7c07380c90141039e01f8137000a1a5c18f800301ce1a0c25f82df04e6258c31742df807e001418f869701ce1a0c1d885ac81cf0014073803e858f4f24139839683ef000c7c640e780061dca042c005063e00fc26c8003010a411c2f64085807e000c09b800502d6136434b831f08cd00fe1b78375007d01a616380ad085500fe03482df010a19f401f80050d2e0c7c00180e70c821d4c0fb82e502ba4ebc13282bd06361bc438b85db048a46b4029846285cb))))) (q (q (q (ReplayFast.packedGroup 6 0x5c40c64147a7be03fc0c5403980722e5209bc32f06f5046e30a8a1e823310dc79d85370c9e11ec14640c98c2a02e672b8a24807303b430d8944806f0e5c2c692531caa00e43258037053e2582052c6830de229c44b7829d01ba21fa04fcaa30c262a4a03cc4d70a5a4a4a031c37506ee001404f831f00f21a6c2c585db00c640bc1b785ad208e3cc40508891054502861328305203a4a6a031c09f00c601e434d8317205d01e604f800500f216b405285910b1e000c817815902660a8c0508276814b01e41cb8003117e183c468407986de08ac05c83c1013e0014031811b026e40bc0ac81470a2e054c1e880a516ce1284425807902e6032408c40a582b20292053c0a70725054e04f8063078202e408d902f028e09a42948b8e828f04a400190210f561db426a899b0c1e280209bc063013e02e41158137028e145c28c89150aa6244a0a3c003023640843d5876d07820c7c0a381530b4a42d20a9d0210f561db44649135141a183c4cf4147917e183c5008e57141104de992902e8237000c00287b681730f0404f800300c616342f580b9026e0dbc2c683c100c6027c08d83d902a6051c81792cd02ba01e60028517032e01e45b341979096227c0f980c108c10576094800320421eac3d4876d1c1a13545f589da828f027c2c6800300c602240a385190d3a0a248174147800640843d5876d028e372425984d11191051e29d88c5028e22fa0a9c4550cc240aa0a3c871056a0adc4b4805f25ce3c7209bc31f000a000c50189ed142e14a474787ab0eda44d472b8a0f216a282a08dc09f0b1a018c9298a67190240ba031c063220e018c04f815d242a051c09b83970aee1df40028003011216b42c7859107ee1b740a98e3d019a0dbc407909d0fee201430384ab0706247a031c36f00c6027c34d858b0efa0c7c414902e80c7027c2bb877d00c6000c08d4063813e15dc001877d02ba0c7c00293c90b1a42dc817813700c6072430e8003032e1b844624197800a000c0cb8ea483931ed48478412833340ac083866925be435a0cbcf4f0c360e0c4ec415d813e15dc0884153863e000c33b83f70142203c85e4111800a000c46941078cc2386c815409f86de00d2046c5292269020e9e4875880fb185c30c8998806b01f40018035138a272c4e3852920bd00d6001803503e2230a03ec0050006275a03dd2e525b5016e4d0861b13e900d601a800300b501d671d896680b7274401fc619132500d601a803f000a000c3ac8397078227344eb89cb138e148c020d19b011900fe0208758806b00fc01a8338807f065c19c40398f6a40ac14f80dd21ad00d60948005000627344eb934f139500ae2c681dc800b0ddc1b78005006a01f4015803906ea03ac132831f0b2a176c2ac856302ca07c4001803f1ebe16fc07784f51b9100fe31d85db000640bc0ac8083054500e601a8005005601f42b1816501d607c4320831f0d2e000c41f92f9211e42e42338215205e130c1ba8753237a00e401f804d894a0bb201fc003000a00d403e802b03e203ac2b1883f25f2190418f90b902ca1a5c233902f06ea423c10a8753173200e62618b3b094a42fc27a819880570dd403e802b0c7600d42ed80050c821a5c001803f0e0200e42b0855500f604b48d683ff0a6a51441228019027e013406f8191020e022a01cc00300fa0014320831b00fa00ac00180350bb600fc38080050c8241948fa8e39063e06840d3863b0d2e156c01c84cd03ee006409f804d00a6016c06f81cd090a07cc90680750b8e04b40da81550a2e0764001809e807319040018038807f01f4015863b006a176c0028697063e000c8178159028604cc01f85610aaa0d5ca2882ab01070334974838125b900fe03e80350056176c002831f0d2e000c01f902f02860564320831b03922e6201fc59312ce17240ae402b86ea00aa01cc7a50286006401f402b84e2001401a807d0c821a5c18f800300721e9c1a586730056020c0888337000a00d418f8697048208c404b888d00064ba403e85ab2636064435883308223001434b831f069e05dc29a87352075020e015800500fa000c320831a80ef1984045402b80720cdc002831f00fa00e434b80350c82044403b80750aaa00ac2d3868280ef155401a80050d2e0c7c001807d0c8200e43d3834f0a2e04442ad81550462090433981a700ee020c0a992e91de609cc1fb900908c6110c259809e838f0f0c736409f8372027c4ce41b98d161b320a9c697063e156c1a587390cd5044601a8039021314cc2d584e6807301f400280350c82000c817814302a600e4847826b022200a459d856104461c6429a8b6703721b04a148108837300d4002902f02862d9c29a8697000601f484781b90e2a05cc3598663252906e601a8005205e050c5b3853500fa1904001818f1d5639bc084cc790cd218744d189a5133a1e0c4cb4039800a40bc099814302b21a5c18f8003069e05dc01c8223074204241fb821b0a2900e60028697063e000c0ee83f70b2200e4084c09525d221d40844153806a00140a985550221054e0028035063e40bc0a9814302b201f4320869700060d3c0bb80750aaa244402880990136319c9748fd90fee0b845298523013d01f61ba8257000a0c7c1158035037203ac70993b5208e01f42c580eb04ca0c7c2ca81f10d2e40bc0ac82a30b5a15645d18fd88373) (ReplayFast.packedGroup 6 0xcb414a408f83be023a073c2750f31029634582d88047185c011409f8a5648aa02dc07d00b500ae031809f0056162c2ed80510bba16b407380a500c600ac02885dd135e162c2d683c11366045c00389b4822f14a490140a582be162c8c883d3014a07343b44113a13a12f444d86db0ed1029684e84bd080d014601585db031100ae015837900c647fc04f802b0312014407b4097871a097494e40518b1a1a5c32081f50c6a066c2ff83890d9e500a015c063005623042f0804f91da184c47e40378a4623c2015c063006e057c01b80630056027c9e483970b1a17ac1ed83d30746013c34b868303aa07040f8404f806e0144031809f005609dc1cb83d307b60f042f5858d2792025c0c880c90d421ecc3c687a91c1a1ec43aa81d9042a013c14b80a51c060662052c1e115f1025e1d180a5022e19e4286803323b63d844b780dd06d221fa028c03700c6057c01593c9072e0f4c1ed8787013e0e8c01b85eb00c616340e0811706f500de0318037012e018c015809f04d20144064819127920e5c2f083db07a626d41d186a10f5238340898197019226e435087a91c1a26d44e18f0507364092089c58d097a1bc434b817513861a9430e87b5211e0a1a04bc09700c600da04bc09f064e0144031802b04d206449e483970bc20f6c1e989b51372148435087a91c1a025c10f829d14e2143401983691ec1025e1ed93c923b6025c0898697053a270c0ad87b480a300ac03181c9006e01441bd41c980c6027c0158269044e0dc41ed83d3039247fa04bc327012d0a864438888812f12f48ed86f1247e025c2c783db053509de9e483970ec609da113c5e10b5a19f426f8533044d0a6e44d903b0a1a14f2134c52f04d10a6625d852f0a21031e84380c6852f2b24553928b1589070612c81c0822f096423b4051872e0f4c1ed93c90f0e14cc14b8117043e0144857428790760d2210fc58d0c0a1d443da41c9a7921e1c299829d0f6a19840b885828057018c015815f00c600ac01bc5e10e9900ae031828710e6018c1438191013e00ac01b83970782072410f86a08393018c1438191013e00ac01b839707821a843d5876d1cae2be43098ace809f2c6c3098ad6806f0e5c027855f039100ae031802b06e20e5c1e08037050e064443986a10532087e3d8875510e6087c55d8aeb159a4a5c573429983221a843d587a91c1a1db472b8af903c22bea143c007005500de1cb83c100560dc42c693c9013e018c59d85e1118200dc111c761253a4adc0c1d01d0305087e5d586131719013e2c683970d2e2cec31a819b039217fc72a80e50aaa0a9c3678535050e013c11141e18c262e4c9458b5483332b4c91c895e822f1ed433182cc805700ac08b41918d161a2457a411780c647fa01cc1650a62063201bc873008100ae031802b050e07c2015c09f00c6045c015838906f500ae08b802b072e0f042c6809f00c6494c01b85e100721a740c88681064e4dc47c487b48323059434e926b216a09e413d896f0e26087a01bc58d27921d8401b869d24d61a041939371256e0cfc3da4117822e027c34b819b0313018c0f84117805616341cb809f00c6045c1e085eb05320c9c80d803996ce00e208bc02b072e0f042c680630bc22cec3b08037253a027a01bcb67008100ae1cb83c100c6027c015837b071200dc08b85e10556018c015837b006e045c2f0809f07120c9c1cb858d216a155c4b7411780c6230201bc02b072e018c07283c1013e0e2401b85e1053624b4298827b273100de04f8327072e494c03180e50bd600dc439809f072e018c0729253064e17ac01b802b07120a8201bc58d2792059485a83bd0a6206640278171031100ae2c6839700c6064446085e1005600dc92983c1022e154c155402b80c6027c0c888c10bc20e5c72a858d064e078434b8559005507861e081e10557146401c41e1864e1a7485a868312de15ac11b847b03c10646031819106f50a66086929d053506461cb806301ca0f042c6809f064e0a649738fc10556178413c8e29203645cc0c886970a2e00e2155c3970532163404f832724a6018c1e083110ec2198c1a990d502ba145c0204299813e0c9c1cb8e5500c60f0414c85e120360a6c34b802b8aaa00aa14dc8730073071435087ab0eda00e214cc09f0bd60a6431a90d4853317ac2c693450532027c193839724a61d841a993c90542145c2c184a706b20a6c0c142a1872e0f04031804085334f240b881f3053101064d989b50082270a05cc0b914450a26016835084ef0f6c1e987e284d312ec32a92cf04af0f4c26f4255a51e11ba123c19127ce061a11bc4f50b05089e2d687732429088e7d2818c818f32cc37a84bb0a5a031c39e8148843f061c142833b105108762d785f483cf059429881e6843709ec0c6421595962c7457d8add1c062c3a01bc555006d07fe0ff825483e307c4518861b15b5083e4f0852313f507fe30a8613147107d631a87b483e3184c30a8a2083b32c343098ad281db0c8c30d87c8814b0cbc05240c9a4f214ac924403981da032472b8038839f10dc02a8f3a824710dc79d8065052e00cc264855102461942049c7970125073614b83ef1f46191421f41c98c6a065c1d7902a813f018c04f89aa832f18d49a5902a813f018c2f0809e82e307cc24a415d8cce4b9c35a41599336186c4f7411382de0ecc264811282a7)) (q (ReplayFast.packedGroup 6 0x112c005c0030b3e002c06c869b04c2008c02380bf03b603e60eb86470c8a03e20c1c55b08b603e61d280df049a02b4228404780060aba011c0d90046177c0c1402381b2177c00180231746098434d81d70c8a011c07c824d050903e604082a4808f0364001800b0bbe008c130869b03ae19143238ba30ce60a048ad8047048e10d48df835b08c10366001800b0b3e178c18480d9043e03e413b818f0006076a0bcc4a106120dc405a834902c20674142817d02f2212a0cec0470596401c230418f833a086207cc0030016167c2f180d901f209d413d81db00060c2410f853506e207ec33c8347031e06340e1902d0acd07ee1b8825d00060c2410f822100060dc412c825d0612087c2cf80bf0e3207ec21b8a3d016211820fdc25d0e320964184800303f600cc05880cb040107ee16d8fc7048e18dc1ad80ca81f30dc4001800b10e6167c2f1830901b2087c0ed81910d421ea470687ab0eda02fc07c81611d060d2207cc30901f20a14040807f092a0fbc7e3803281f3000c11482330502456c0238a3d048e3f1c21a81fb0c3a03e41e0874321f62bb210fc59f017e04d6320830481b3000c157800b8006036434d85df04c204d4172821f0a6601ac0ad80990136035406b83711f6e0e4c1ff800b0bb1056e299806b04c21a6c33986bf008e0bd417b8393064e056c362868285ef037417b919885eb0984784929b06521d9a10fc59f2302032434d81d70c3a3a8c10f42e580060aac8b442c1897a1c5c36d850d0ae1060e0019168826b000c01140d98006167c2f1813501b2318c25082770a660dc43d28583090e1aa4172856d0cb242bc12e86fc81b304d42cf85e30006064406486a10f561dfc18782c1030609d413d825d04b203640ed42c186e20bd20c1c00306120b04142808100fe060c0ed42c180060a0430581cb03320dc4160430f80061a843d5877f061219041b882f5060b0adc0ed42f5a13a20f43f9882d267a2102153c3090c821a5c15b82a70ce610ac38c822904660b2c01980d3279642fa06cc05d06e2036202ec0b102820f5c02e40d983aa1b4c06c8677068e0bbc2868481030d0bbe1e78fc7086a255206cc0d904430cac0b0931481b3075401980d9079e3f1c21a906b0441060e1b88183065204aa0c1c1d50da605f41a4886103050b0611480470a1a05840c3873b069106660cc83cf086a0b0423142b78e32329a153c641050a020421541358b3e178c1848003006a08a41198275054e14cc1b882b303b614cc53882bf1152137c09a92c907fa0fc2153c59f056e1a5c09686730c2e182c5698acf03962b5c1f682a70e4a2b4215bc617056d02f61c980bc85b30e248b940f1813203c20e9c02d06520964790412783a6118404d8431024d068e653856318ce13aa067c67d019e068c816405580aa17fa14bc435006509a623a91be80db218c44d403f8b3e00fc175800500da2a6c134803f05d601b41778371000a2a6c14b8a970d160b64350409da59a0302036c03f05d6001403682ef03020272177c03f05d6001416742eb93ae000c552424f849e4f0a173c437274900fe01f8283800618641ba8992807f167c01f8a9b05061a1c170d0250736417a01fc03f0a2e0b82172cc63109605c41bd85df04ed0b8647389ab00da1d6430886191546286c2508c630612212c0b88668807f40843d5876d007e2a6403688e70eb2167c30886191546286c2508c63044e18ac13b805b02e22a5416fc5330b050a0e295862a807f00fc141836f13550a0e001803f06e20b3a071c283154500fe01f80e3000618444ea40e3813a00fe01f80e306ea26aa071c06d000600fc2cf8759086e4e4454f819d0d46001c31580c901c6417a16cc7b30f1a48e44ac403f86f6000c01f42d3886e4e442f442cf8c32286a071c0e305a607a499a42778942477a113c4a10c66468c8fa419d98c6128421b8461015a0b2424a86688173287c51183c7017102363088619146101b630b82870006272202dc3c7011900d6015803500b601b400189f480db00ac01a8ad500b7016c0ce82cf006a00ac5798b070ef61a2c036419d8c3600d4015819d06e228aa0cec61b033a00d401582d9044e28ac13b81b7162d0b66167803500562bcc55883831586148c82f419d805600d40ce8a9c859f016c01a802b0c36001c51542bd84b249aa14bc00706f500d601a805b86ea000c015805a806b0a5c30b80350192257c5698acf03d21a2c81242b78192257c56e8ad3053b07a48c14297800e07da01ac61711da0adc01a802b052e20d43d28226852f185c14b8add15722b3c34385230d420a743d487bd15510ade14b82af8c2e2b3455c8215159d0a5e30b88ed006a00ac1578617056e0a5c56642b78c2e154c2ac8acd15ba2b4455c8665204100860109020856b0e3412e90d505d60a12158c24f21aa156c37540f5913203d417980ea855f19b432a42ab8d2e190c13081d6836f18d463381b6853b0dc40fb42978a522ae20dbc641036d0a568fa9361055d00d614a89ab06de0dd401a429580060a1e30b8a9284ef1cdc56a42698a5604b2113c02303c1087e3088b22842b0f1c08b41f78c32185c51041e1962a184c56a41df820612b207ac00501e9056e2cb815a83b300bc3cd41c99cf61b2a0e0c5e108ad06662cc89ea80d712fc035419780ae1bfa0c4c1f71f05010e2c6804282b7) (q (ReplayFast.packedGroup 6 0xdf40fd83ca8443002c4dd80558052178402a415f8f1a062202ac0290bbe01520a0c09f15a9015629581c500160b8458b4029849e087401485dd044100a6295821d179a1a843d98af900522bac38e8b228053091410e88fd04420504028823b045a057c2c68055087a0e8c019850d23b600a41bd4245843a2be4110852b179a1a843d9878d0f521dd4122809f04a2097457590f904b1097610e88fd002e183c0e5425997922ed438e8bd884a32e7c5ca924d172d091653f8a7b249a2a22110c00b16290406320856301be0b5c34b81008393183c4df4141897a01ac1ea853d231e40ec0e4829b02820882080c06f056e09140809354848b07d427a93768467177439080168453015c884421d843a185451440178b1a0f543ec918f0476075400b82ef0a19087610e82328173002c47b80b915c90886219803a843b196c00582450c2a182451581cb043a1d8c46a822903e1087630481cb0a56124415581910d421ecc3c685790a561a843d886c30016185451584910c2a196c110839f03e2197c10e42458016185451585dd092214ac30a8a3320421ecc3c685790f52383432d821f073641ba114c2d701de089e55780330f120f641cb421d8b1a40ac79d8421204e289a104c32707120872035c06b03761e3c9d341678e3a43e43e287770f160622017c2090ec1006e00d802f02ce029e053844c8427164c12f41b593d206d44a441a984d606a4224420f87a20f641d142078d360bda0fec4a10e0246b42328053016a08020fbc31f25dd07ae133839283bf22941cd8a8a83b73c843d08caa83870df40ed40fd81be12548d386fa80fb0ca403e408181a610c424d828c80cf03f41ad8081089e0f74835806683470fb43488e6c8023014c00841898e063c120bfc69705b102fe24f84870cd102360bf81df0b0501f6114821280cb3cec032926106fd00a60b0866e8017167c005807d0052006401380bf0312091404688c11fbe40ba046c00b00fa06242cf8019005209140d1808d06ee00d463185ec8347167c005807d003200a40c48245017e0354066808d000a0dbc817837707264ba40fe8035263613749829294817f01f400c80290016167c0c4824510020ddc2bb80bf00690626001808d80fa002c30c881280fb01f404680030016186445f40f5894e4c9a046c07d0016186446a407d80fa03d4005820703ee002c03e8189034602340b1c53102c607aa0d1c1890b3e002c03e80b903ee068c04b808d23f2158c10241a3a36e18644a58a29053a28ca0c4c07d03ee167c00580b9031246dc04686190b3e002c8fc81c3012e1c640d141c394660dcc82f838314390626023886d0bc503be19482bc817302e484387bb0652099493540b9897614bc73d81650d3a00d4077818880fb02e41bb807d0016167c30586110c32001400189a9134e250c4d2836f05a62654314899e82e7083c28e89e2827b22ac26780a0817304f40e1813d04a2002c43981910d421eac3b688730c3202e20b4caeb0c2a288a09ec00b0b3e05cc03e8227027a096429987a50db2212c00e802d242617a40b4890f274215b212cc173136a1a2c4d785230d4204f400587b30f1a186412c4173844e04f403e800b04ba030629987a509421b6442581f3051a11fc060856d215e0dec0b9923484bb1864128819101921a843d9878d027a002c12cca292472252a128c5df044d05a625e82c102d247bc36d850c82d312f41608169064e22aa09ec00b027a081a03ac0752721081e30c8990827b01f4113800b0bbe009406481910d421eac3c8813d040e18645128a1f145228b42c383ed0b461c941e0903b144d081e01280c903221a843d9878d0f521dd43d887930eaa1eac10386190b42289450f8a29145a38041f680a5092616dc88a841e840f0094064813d0782072481d84b3040e1dfc128857315e23a14584425195de3a14580424f938208ce30a8990844f002c046422195f21854512421f945a185458d42198c42072a03ec00b03ee000c03e41f7801607da0cec00500060672100c69b07460d2c1a682650c7d07ee27981db849649ba0c6cf691f56040c2324147828e06320ebc2cb08c9065625180ad060e114202ec23300b9063e12780de827706ac0ca41358ac223642d780de80bb01fc02e40d9863e009c4078caa80170dd40c7800b027604d430589bf044e03620c7c375031d0676343868b1415063e00588c1001604d4400859f031e075c0ce85e903b626bc4d991b71386408430587ab137e1db42c986331e76016c4db41db8c82158c31d87191115075e0b2852f0caa17a414783fb06520e8c14c850d0e65063e005818f038726bc4da82151365067600580d8831f002c09a8801027603640c789b50192270c34586a11d461ea482f861d0eea0df435d87810b260fbc7e386ef0a1a05a20c7c6410c761c643348303059211fc230413b8b3e002c2f441358016167c2f640498d3601241a540d98c2e26c2005c0070015011e1308531253a24b42ac82d504a1002e1bc800a806f1d942c140238d2e190431a867308560fbc09d92448017000c00580230bbe184447e40238006002c47580370b3e178c011804704ee187406c8ea311fd03660db81da808f008c001800b0b3e178c184819111d600dc35087ab0eda011c06c88ef233a23c206cc53d03b6159c1b882e6808f1f4c09a40238006) (ReplayFast.packedGroup 6 0x1e4c58d81cb014a0fb43138d9f227216da027caeb022e2b22023c02116ce1a2c35087b10eaa1eac3b680470a6a005400d80170eb6177403e858d0382464c1e083d10066395c0b0804f175e2dc42fe8bb680bf16348c98122809f1a5c947821b0ce5011e0108b67008e1a1c35087b30f5238340af8b0c808f006c2ee868700422d9c35087b3008e2b9c562871d1611011e35087a91c1a46ea010c015003608d400b87d90055006e00d800b03c1006e00b80150036065401080472302005434d826101f1011e0058b15008e0ac43ad404780162c5c58a8b1115e62b0c0058ae5096a0402010c017002a006c2f1818302b5006e0058ac3160e2bcc58a85e300362c5c155875a80371a3c74b4017809e00541bc801b002e005447e88eb0bba08d445980210a3214ec0a680470d2e0dc42aa81d30356407c2ad824d00be055c16680ad1ee60ad406f405f8aaa111c15482b10086128c65680cb0326017c4b48093183e197461040478a3223f43ad85dd0b1a07040e783c1233e23cc89988ee80731e743414021803623f400a85dd11f208d40e883d500d62fd43fc81c10a2e19fc33b802106fa470c47f857b0aaa38e422e402185ba0d2c1a68279022a065c0a4401b802a0de400d8017002a08d4015401b802e177429e8929116623ac03588f5032223f435088ef09221ecc3c681e91139005e00588f6802b002c00b80db003614c40b28015137610a40f3802b018a06ec0ec85eb0ab216b407b80c2802b036c00d8165002e154c298800b008e00e42ac81d9002a07bc07b818b01722b0c57f8b17025214a4010401581de05942988163006a00543e84039802e006c06d81650a6201bc01c806f002e036c00d81650a6200d407787d1008e01fa00ac1e7002901be00b801b01b6011c29881d90232079c05d404b87da071a00dc01b25ee005c048800b003626ec06d806f01ee00942aa86410ab6012c07a80de80df0244005801b1376176c06d8017011a1a5c320806e811b006c048800b1376176c4de89b5135e148c00b84a101b6270c046902105be1ea496889b28123093c00dc01b0bc2002c5158ac30122186c56a40e18c820382048c00b15e6148c34580170036036c2ef8b110d421ea43ba8091018343e45724091804a030200dc1f1002e036c08c801b004a0244025810c812304642ee811d012204360e586090219047600b80db0232006c0128873233e1ea43ba85dd023a185457c8ac9160a493458d411d943e289c512924d1459006e00d81f080ab14cc3c381d504ad006e08c80db002e177408d801b02d221cc8cf87a90eea047457c810d16360154582924d159104768cf87ab0efe185430481cb0b1a020402a8537144e10847e9411b8a6601aa08cc00b162a185451541018d16148c35087a90eea1ec43c983ed2386188c27881c30b71036e00588f71182036c2f088fc81b7185446a406f8f4a15540d4806e818b176c0b2910907b2083c93582650b92150a061d3e1028d02360f9828d01864b7c9708f3f071602341a440c383e60a3433491a708a6030c0b883490dbe02360b0837b225e487203fc1e703b2005201cc1ef26aa062c2ab808c802b00540b2853108de00e403f80330a860eb405540bb81de005429880af27324d540f7846e815f01fc01983d101570a042d640738a5a01ca025c1ef0aaa0dcc34b82b10b1a2abc05584a3015e3a441d1804b0d0604940984097878239b200dc69706f60c9c1c4855502fe006c1a6858d02c209d40ee40918b1a073a037c17f06f501562c6811880a31dd4278401780a2005c4d7405180a2178400b811b1591014600b800b1585006e34b8208802f005c4dc8017043a002c58385e11619005e10e801b002e01444608991138201540e482d70c8201bc0808e6f056d01564c881c90d2e18d40cd81f520560e249b8847f0a961592028c0170053002c4dd401780521784014801b043a23f400b85dd021a03bc16b8097053e16343b18fa30f6a0f9c1138051047616ac13a80c522ba4a7200bc21d021a006c34b805507120c9c1a68155043a4ea42958af90d161a843d487750052005c575911f07da087a02ac21d021a14ac10e8af90d161a843d5876d11fa00a400d82ab0b1a259400b853515d6045c26983c102520e5c14080bb0e2209a4123401791fa005c0f840298036087400588f7162a01542ef82d716221a2401440558016087458a801b0d2e14ac2ef811d16221a843d8879300520e240bf90d50336092c30e80910b6a16245e140298a561a843d9878d0016087458a801b23f2190400586350df611fc10281408037006c4e18055003600a429590210f561db406d89bf0c1e264206dc00b1376230434e858d01b60c9c496922920361a0c17989b30966176c83e83a681b716340b285db0446007401880a680ab093c00dc01b0bc2087459180290036087447e852b00aa0c9c80d837d1d4a187406d810c80ab14ac81087a91c1a00a400d821d11fa177402a821d021b1ebc0e540558b1a0434382929c803700a410e800b162a015400588f70bbe2c442958b1720421ecc3c687a91c1a02e48fc814100360c9c80d837d023d006e077816500360d0403f8139030e07940f6889d0912049a02ac00b0a562c5c81087b30f1a1dec2ba40298a5600a402a82210bb6071435087b10f521e4c7068775138626d44de8f0507da)))) (q (q (ReplayFast.packedGroup 6 0x27fa00ac2710011003e00483750012002c00189a10c2a284a004c01506f200240108559001e002c00b89bb0bb6005c03280090042005400589bb001e02e40b285310b161a6c0399193018a08bc39382db07ea029a010c00b002e26ec00785db002e00244da800f135e00544e080211366146c25a802308b615542ad89b701be024c1d280ad08c2119421083c10365008e00a8371002e01944e0800f0042184c4d88023001626ec2c58015232600940048017001e00544e086131362442416582bf08ca128c00580171376162c3048501137d00962c585ab07a2083c1008407256e02842648e33010e18f40194023802e019400481f3001626ec007858b002a464c043869b004601840128029221200cc165806b0bf610b42b640258b161a6c2d5820f027a02ea011c17b0b02006c823820f03ae4422010c00b0012019400b89bb0b16005429981132322219c02a89b1006207343a4400f8016002403280171376003c298816503ce031c0ec846f028e01f2007c00f002e002401089b3137a26d434889af07da0054011855b036e190418180df137e113c2c481810c3a26c42d987850dcd008e0078009002e26bc4da80211366146c4de869107da002c4dd80151386008c4d783ed0d2226cc28d90f90ef21e4c8d089bf0086025c2424023838e26c2010c00b0012019400b89bb002a14cc43385eb0f4a0dc401082df093e198414883590ada42c403640218bd614cc43380210a6621140f9889b274a218c2bf85a5013900862b680bf058a00aa004c01506f2005400380210012176c0108009004614d400b80c9135e26d44dc8015055226f41f6805d0d2e19041b88025003a00b40188591045e0ca4014925302a2100c0ee87191bf2338c0d3856109263574020803d193100960048017004226d44d780c9004626f402e86970d220fb44d98535118226e400a8025009e26c4246828a809f190413586970ce6013c03485ac809f0fdc0588722804b12d41e0804f1cae00943b5815500a101764d989b902ce270a011c0210012176c0108015011a005c004801500ba190401088c104d601bc4d8802b047e169c011874880df0f54037405d8042005402e808d845e4f1c01540238ea60ae4011406f8fb201a6034872280cf01bc033405d8042005c4dc89af137a005402e89b1091a270c0648e5b137101764e180c911821f641ea888f0a1a06644df86251d45002600a802100120ca41178017001e0994095809113810106194822f015a0b0c06f8263248500960728146801300540038021001e162c34d8065002e005401280a5137226bc0648041001226c4254805d011a14944d9408d803e12a434d89b1137227044d784911fb20ebc2e78dfd137e108c27d89b680131a6c2c591930176442434d80090ce605440c682470ade1c4c1ad91bf08be38ec04540098d36099c2e48009011601840a88727011a091a05dc3d10066058494781468083005c02080b99362184c4e04041802e0084012804080c3058439f4041938203240208091078201842b340a58a6a00960078065002e270401280938c2626c2012c021002a009400b86b707aa13942868199012318244df408d8e26096a007c0170bd500060008be30812003c69f800f18be32ba03fc3ed273d01f639385ac80df15bc0bd826b175101ae1658462809f0f4410783d9009d019e0c386f900124adc1a44065802e2302023c67d0b1e011a02ec02104aa005400b805d047e00aa02ec03307be05843939108809f00cc0b0867325ae0d32023c69d07461d3c01940298b2208bc2d640258cfa46440ea40218052005e00a8007002d006e13680bc802f005c2f08015002e006c184800b11ee2bcc5618021004a2c5c320855b0f4a03842ef80670855009656a8ac30a4623dc81087ab0f521db43ba86e715ca14cc012837105662bfc92685df16210086005801715e6005400d8ac30a461a2c47b85df032a09dc588861d07760fb458b90210f621e4c2dc824b02f1006e00b85e100162bcc583801b15aa1a2c29086a10f661e349158ac28037002c00b8af30d162c1c29086a10f521dd447b801500422c5c2ef837916222b0c1f6872515fe03043208309056e0dc402e801b054d008634585210d421ecc3c687a91c1a062200dc135015a039a00bc04f00d6005400d82350bba005c010802b0fb2013c032875b15922bac59180470782045a023c2350b5a19fc023406590e60194035c1cb0c122be2032d0210f561db43ad8ac915d6395c1e085ad0b0a08640528b1a809f005c00a801b046a00ac3ec802110e606542ee819100fa16340e082b123260f041e880330d4205843d587b10f52073c3b687930eea01ac027806515f101ae3ef8aec80cb21cc0c8804f15ea470c311837d0692092c2da867109a22b7a027ce5715ce2aec9268ae0808f06542d7855b01bd00860238af9008e008429a80150036005c032875b046a00ac2ee804f177e071474b8b7a80cb011c0108b67002a006c00b875b20421ea470687ab0eda1a8c11a802b00fa16340e0919307820f44019806b09a21354259812900ca0dc41bc813a80d717748dd8ba6809f1a5c03e858d0382464c10783d102461a0c0198e330242086c28f4047802a006c11a802b0d16011c010853516ce005400d85dd046a002c02783c1038216b42c2847915d62b2435083c90f62) (ReplayFast.packedGroup 6 0x8c004806f00d617840388235059a03c403a80130eb101d60ca800700e70d7c1bf850e80e301bc0ca85dd046a008c004806b0b5a001c3fc80030d3e0b3400380f10782037c1498555217e12240288a9500b2146c54f8051152a016403f8a9880df002411a87f90b5a008c003853516ce0b3403585dd250e1784703828500de040c257406f80062a8c54f805100b22a6c1f684911bf101ae035802500db10c438d902a80d701ac11a85ad00460b0c3fc804301a60dc407883d123260de4036889504f61d6406e83a3260202bc37181610d2e2ea2036c2350bba001c001828500120374137802d08de054c013406b846a16b43fc80070782145c00185dd00dd008e11a85ad060201ac01180d700da0f043fc85dd0006001c5b3806e804708d43fc85dd049a001c001802280df002454f8051152a068c02c406d85920842035c09b08fe0932034c1a502dd019e00489d080cb000c01b40618012271a02fc009152901760048a9c80b3002454b40578a9e4d2a028c05100ab002454840518012000c4e3404f847a018a024c0091355011e197836c8083094c24b403d8bc200f42d68e9f1f8219a201ecf7504fa19a201dc5e10073002400289aa806f002446140358012177c1bb89aa8053002434f40278012239a012c0090eb100860048a9e8037082c12480032299005e29091e4802707041e885dd0b1a017c0e7400f81a20e3a005c9c513ad0026004800f0026002c00b8898801700240098003000a203c005880b10120c7c010801b02e617cc8238155096606e200dc0130012006c1ba80250455008600980030012002c007801b101615dc0a181088037004c00280090026003c1bb800b00060dd4974880f111a006c43a84ee8037000c1ba836f02860212009c01300360084004401b8012002c42393c9000e0432009c0091002006c009402598c62062009c0091002002c42385dd0012004c011c09b012a21cc0c88831107a20e435087ab0f621db43aa86e7106a425423184890782380442640219002002400dc00b0bc2211a009c00900364f2485180130011006e004800b108d005634591e8801f002400780150042001418f869b01b2411c1b785090035008618f80030012035c06a80cd004e42e41a88017800a203a00ac7d30011004e44382a10c1a22b2007c00900161fa2004c013001e002418f9269002a176c2c59047253e0ea48178039000a01640148032802b003c004801300462264075836f000a07aa009c009002a003c03180130006015c11880470751004e18f8003067208c412080470779003e01080130bb6003a009c00f004200240058003119e001434d831f002604a409f81330286005c26782fb004a00c4132920d069605dc8648207006d009600580090006008400788cf028600141bb8129002e0a8c2a29393006a0dd43804013801e0084004800b0006233c1bb80050d360c7c1b7833906ea01d40d08701002648341a58fef016a0e4c70c86611eea03741039451037a133c236805309ca06d42b781fd1731004e00480030042003c1ba831f0672068434d836f00ea099ca0a801300a61c8c5cc400f801200140108009063e003c82380250053162c18f823106de0282012c00900421a6c0128029063e0a8c79883370073000c884402980120c7c0108025058e003c132858b0d36411c947880300520ddc0018229029500a61bb8876804b00240028009063e003c19c824104620dbc010858b0d360094371893900910096010869b001e002418f83390b160dbc1ba81eb007209cc2a2888514ca0c7c19c824106de0ddc2c583750d3616ac10980250a8a00ea012c31f06721a0c129824106de0ddc1ba827323ba053c01c40238016002400188ce804300241bb802100120cdc004806300290086004801506ea0c7c19c8021004600f4012823104820154001872702aa05cc0ce80030d4205643d587a90eda1dd4014861b13be27dc42a89f0804b0c7c19c824106ea000c01285ea807b002418f80150672169c004831f002a00140108023007a010419c823104820154001837506de145c0ce86a10f561ea43b6877502b200a430d860f13be27dc4f889f907da4934017911f13e6055428a8175069100a6014899880830c7c19c824106de0dd42d5848503c608e4040856c807b08ac00440238042002418f80150672090411883750046174411580250012000c28c81112042231c3d5861b0eda00a64cb899b0dce2672012c84b24260892011c53b00120c7c00a887b067100860128009002a00140108023063e0ce4120823106ea0dbc0018b67055a1c9c0b08fef07ee00a433c8345213617ac2d5803d01da4b2c03d848f268a108494a82031daa022c4bb403d831a1c8c2b782468053002418f833900061c9c0b0827304820dd4156800504620dbc17f90cb08c617ac014834b03ee4adc7de80b480531e843d393590ade4a52012c009002a0014010853500470c7c19c824104620dbc00181d5257a1384033816104e50086004801500460c7c19c800506ea000c01085eb0b5600a4462819f16e614e40fc8025007a0d241be930d11a623244668427119500f63d09294805314e45b981f9068a4a54779816b0c9a22ba012d2df0cce24ba010c31f0672169c001831f00420ce2011c31f00e20ce2010c1db0c5e1e8401c40178016281c5088a1503be)) (q (ReplayFast.packedGroup 6 0x12e00280310d2e0a1c54e40478002184c03f40318022024c8508677000a011c01886350bfe3c1c21884eb009100c6018807e808f004434b8005000201fc024801f008b185450d404383e6063a01ac00500fd004603780350022184c002800a806b001c00280350073001402e4011800e001402e8011000a00d601d807e8023010c34b87590072111c2f78007006a001434a86850d421eac3b6877f00b2134c72b80450022214c702848b081900e633b86ab1e7500d634a8b6680573eac9ef85ac802f17a400085ea802300140114007800e001400e80470012167c0968005007e0194008805f1cf601643ac803506f2008430b83ed00161c9401580228023167c096852b000a01241e3821500b2157c01191350ee21ecc74780210bbe011a003c0170072017c02a821500b2002401c80550052005c02f801d0a4e184403f86190c2e408400587ab0eda016c011905f000e004451a403980120a0a00bc009007e0ddc004803f00ca39ec01487590bde007402c85211742408430e87b30f1a00e4548809f0016051400b802317fa01f200bc52120421ecc3c6809f0f521dd45d0905f05c61a1c3948017249a3a5c1f5875c8073148481087b30f1a1ea43ba87ab0efe2e8482f82e30d0e12cc25e81b909da008c2398f1710a600e42ba40478c2201fa021c0050039010604d8296807b0eec06f86b305d219a201cc0f3011d00ce00280f6802f1a2c00b402fa146046a016c009139100ae00882d080530024175402380122a6200fc235004600aa00ec0091535006e2ee803880331fe4015400180020092005c009152500069e480010942002c00f801b001600042c684a1259a1784737400b8bc2002c2c6800109424b3489080010942163496693c900da006406f401b8b1a0aec96a4019800212842308437090a006401c92808033002c185800107a20f642c684a12792156400c80f7010204da005c0010942160c2c692cd27924d142f0800b003614c43968ab480370004250800b08c210dc2c68ca7268a15b2005c0010b1a002c2d683d10ff2128465380f70cd2160c96693c908b2010c302828d00364a0400882f1005a01ac000858d00161fe402184a1194e03dc2d68459051a4b342c1860500364a04008866905e200b429d85e11ed211bc00492468037006411b84fd06ce4dda005c0010942329c07b85e10b0616349e485ab1cbe12149c982cb00a602cc21a928100324a44040824280030004015823b04820122000c5e10052007400d85e1010e3884653800b2502006c005858d268a176c20285e1003a01c47108087007a329c07f808901ee0b7c019802b0b56000401792cd2792094c2c1836f06661a0c1c9817d230900060e2802b0c3a3c7c28185831f46145c02b8ea30002261c4c7897d0096260a019c5e100c1007600d801d0af6329c07b86690afa4f24019810f02161252019c5e100530dd4024401d803a006c9e4857f003f19a40b88064803b006c2ed85e10b0619843da902b094e002c2c69345279200ec2b6843d01be42c400e85ab005500762c693c90b5a3c7c01480408037006c00f801d06de0dd403d401f86de198c3da80050bb6210c001801f0b1a4f2483385ad075e085c1ef837502ba4b949718533051201e200fc6632055002e005801b8bc2012200cc2371312160a005c01b000600640058f750406160a005c55900060dbc2ed801b047a16349e483a9091e0e442d58019001604144e3401b803216342d6801b0aa6041a00dc58d06de4f24966800306ea160c0ae80fd03e6019200cc53100c900461b78373009200cc1b78371003210dc02380e90036007c90f8010803300cc1b783710bc2007c00c842f0c624ebc2ef827f050245ec026855f0aaa01a410680990d5e006c80c921f0ade0212034c12d0cf60cb41b081ad0d664d4429a8076809b02341b8803306de178400f80190c6209fc2ef93af085e0834048809880330dc42f0801900660dbc00f85df04fe09d400884bd243e06b42a8801b06ca013433082f90e31013603a86ab05f9004600891ad08b900468d6801108c500ce01985e1011500ce02680470066022a023c4370ffa10940df860300d218e424a8719025d006600c909d070100ce02680470eb20dcc19380950712190434b93d9243a435438c82ed1fda06941dd846108ba0f3c05480331d2a0d2a04ac5df06e20dcc03a84a1093a1294333866117fa0e1c0d8871880eb118414680fb1e6d011e026809b085e10cc2a78099012a00741969223008e01d427580968133026c33d836d09d6177c03a80978cd212941c38758812b177c8f893af0d0602361938758809b013421b8433275e0d9c04585df011a1a0c841859c811b013421b842f011602342ef83670122024e34b8758812319dc21784370dbe19a425092f1216a1d62046c09909d5022e1b78048809b0dc41b9836906c6013414684a1093a0dfc2a886790d663daa026c3690aa212f433c8367009902165b384ee81030c9413981ae80cb019401340578b86015a03fc009154501f60678f3a8063184402e83750c2a184451580030309007e018801f049101d624386b125a501c67f98379016d01be0048a950006272a035c27300c5008e011858d0049008e11a87f90046010c01240238bba08d401182cd0012381c03785ad000e1fe4142806b112a3d7429d8e5280d7) (q (ReplayFast.packedGroup 4 0xc0008051001a14a4037400d8d0e1a843d5876d001a011403f400da792004c00681c1078244d4037400580020144002852b00390016002800f000e038c0008051003a0e540144005801e4f24001800504660192002c003001e163400c823503fd000e0248001801e01440018005009e009403180830b1a0904118803700521a1c008806f0a521a843d48e0d02da00cc2ed80010b560dbc1c889c50d4e4b2c247861d0f6a4194068856f0056041448f85350f5a3f1c020872f2565004600280290006003c03182310482020c0ea836f138a000c01b8143000a00a403185ab0e8e138a007c00f0506003c01f8379059d002e00580030059003e02e800300cd003601180090006273a003c007001a001401d801d241e01fc74b8054800f006c00680070071003600a8379001e003401a400f801218540028a1a801b005400880090ab615543ac85590c6a066c6338017001a01cc1b9800e802f156431a84a11e0e00f41868295002d0056018801f0aaa004400280090092017c01180270eb200fc25b90a100ba15642c6805906f6015443982550d16028c00a80430f52045c3ba83c1015617740c3802102aa4a12018c0050012002c01f804700b9007e004801e80231a5c0088379003f00fc002805d003e0122008c011000a00c4025800103e1) (ReplayFast.packedGroup 1 0x90006003c2f087590002001403f8613001500160028003001e001c0178064800f003c0038029001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34777 : (runProg 6 (evenMask 217) (s34777,get4 s34777 0) p34777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h79 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s34777 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4128 u20 20) u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5153 u20 20),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z6814,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z184,(R Z4501 u100 100),Z184,Z184⟩,⟨(R u116 Z1012 116),Z5298,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u71 Z2019 71),Z6978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4799 u12 12) u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,(R Z5392 u26 26),Z1209,Z1209⟩,⟨Z2223,Z7197,Z2223,Z2223⟩,Z3456⟩,⟨⟨Z585,Z5013,Z585,Z585⟩,⟨(R u32 Z1556 32),(R Z5689 u100 100),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2498,Z7464,Z2498,Z2498⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5197 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1871,Z6880,Z1871,Z1871⟩,Z2827⟩,⟨⟨Z268,Z4684,Z268,Z268⟩,⟨Z1072,(R (R Z5323 u26 26) u27 27),Z1072,Z1072⟩,⟨Z2070,Z7049,Z2070,Z2070⟩,(R (R u60 (R (R Z3092 u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4859 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5414 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u60 Z2248 60),Z7267,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3519⟩,⟨⟨Z625,(R Z5067 u20 20),Z625,Z625⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5747,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u54 Z2567 54),Z7557,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4284 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,(R Z5218 u27 27),Z910,Z910⟩,⟨Z1920,Z6903,Z1920,Z1920⟩,Z2860⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4752 u12 12) u20 20) u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R (R Z5356 u26 26) u100 100),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z7078,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨Z481,(R Z4898 u12 12),Z481,Z481⟩,⟨Z1384,(R Z5472 u27 27),Z1384,Z1384⟩,⟨Z2295,Z7303,Z2295,Z2295⟩,Z3620⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5085 u20 20) u26 26),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,Z5802,Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z7697,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4342 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z5258,Z952,Z952⟩,⟨(R (R Z1974 u110 110) u118 118),Z6928,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u116 Z2910 116)⟩,⟨⟨Z334,(R Z4779 u12 12),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5374 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7153,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3388⟩,⟨⟨Z522,(R Z4942 u26 26),Z522,Z522⟩,⟨(R u94 Z1474 94),(R Z5657 u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u111 Z2441 111),Z7394,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3689⟩,⟨⟨(R u7 Z719 7),(R (R Z5128 u20 20) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u100 100),Z6717,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2705 116),Z7775,(R u116 Z2705 116),(R u116 Z2705 116)⟩,(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4156 u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5161 u20 20),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6834,Z1819,Z1819⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R Z191 u100 100),Z4544,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1032,Z5304,Z1032,Z1032⟩,⟨Z2030,Z6987,Z2030,Z2030⟩,(R u60 (R u57 Z3020 57) 60)⟩,⟨⟨(R u71 Z370 71),(R (R Z4812 u12 12) u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,(R Z5398 u26 26),Z1221,Z1221⟩,⟨(R u111 Z2228 111),Z7227,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3471⟩,⟨⟨Z594,Z5043,Z594,Z594⟩,⟨Z1592,(R Z5695 u100 100),Z1592,Z1592⟩,⟨(R u57 Z2518 57),Z7473,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4256 u26 26) u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z891,(R Z5201 u26 26),Z891,Z891⟩,⟨Z1895,Z6887,Z1895,Z1895⟩,Z2839⟩,⟨⟨Z286,Z4699,Z286,Z286⟩,⟨Z1076,(R Z5329 u26 26),Z1076,Z1076⟩,⟨(R Z2077 u100 100),Z7060,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z440,(R Z4869 u12 12),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5424 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u60 Z2256 60),Z7277,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3525⟩,⟨⟨(R Z647 u79 79),(R Z5072 u20 20),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1669 1),Z5757,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2596,Z7614,Z2596,Z2596⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4294 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z5229,Z915,Z915⟩,⟨Z1925,Z6910,Z1925,Z1925⟩,Z2865⟩,⟨⟨(R u7 Z316 7),(R (R Z4758 u12 12) u20 20),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1116 94),(R (R Z5360 u26 26) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2126 121),Z7111,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨Z487,(R Z4915 u20 20),Z487,Z487⟩,⟨(R Z1388 u92 92),(R Z5496 u27 27),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7332,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3644⟩,⟨⟨Z683,(R (R Z5091 u20 20) u27 27),Z683,Z683⟩,⟨Z1727,Z5808,Z1727,Z1727⟩,⟨(R u116 Z2649 116),Z7707,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4351 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z5267,Z964,Z964⟩,⟨(R u7 Z1981 7),Z6938,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z4785 u12 12) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5378 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z7159,Z2189,Z2189⟩,Z3422⟩,⟨⟨(R Z540 u79 79),(R Z4947 u26 26),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u94 Z1481 94),(R Z5665 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7430,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3696⟩,⟨⟨(R u32 Z774 32),(R (R Z5132 u20 20) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1765,Z6732,Z1765,Z1765⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z7790,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩,(R Z4028 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4179 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5172 u20 20),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z6851,Z1825,Z1825⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4564,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R (R (R Z5315 u26 26) u27 27) u100 100),Z1050,Z1050⟩,⟨Z2047,Z7005,Z2047,Z2047⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4839 u12 12) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),(R Z5403 u26 26),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2234 111),Z7243,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3495⟩,⟨⟨(R Z598 u92 92),(R (R Z5057 u20 20) u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5714,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 Z2542 121),Z7485,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4268 u26 26) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z5205 u26 26),Z899,Z899⟩,⟨Z1900,Z6892,Z1900,Z1900⟩,Z2851⟩,⟨⟨Z292,(R Z4734 u12 12),Z292,Z292⟩,⟨(R u54 Z1083 54),(R Z5334 u26 26),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2082 u100 100),Z7064,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u111 Z3257 111)⟩,⟨⟨Z467,(R Z4883 u12 12),Z467,Z467⟩,⟨Z1282,(R (R Z5447 u27 27) u100 100),Z1282,Z1282⟩,⟨Z2275,Z7294,Z2275,Z2275⟩,Z3589⟩,⟨⟨Z652,(R (R Z5077 u20 20) u26 26),Z652,Z652⟩,⟨(R u65 Z1694 65),Z5775,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7638,Z2632,Z2632⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4300 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5248 u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u54 Z1934 54),Z6916,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2873⟩,⟨⟨(R u71 Z321 71),(R (R Z4764 u12 12) u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5365 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7121,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3359⟩,⟨⟨Z491,Z4927,Z491,Z491⟩,⟨(R Z1392 u92 92),(R Z5507 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7348,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R u94 Z690 94),(R (R Z5096 u20 20) u27 27),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1744,Z5853,Z1744,Z1744⟩,⟨Z2656,Z7714,Z2656,Z2656⟩,(R (R Z3986 u12 12) u26 26)⟩⟩,⟨⟨⟨Z141,(R Z4376 u100 100),Z141,Z141⟩,⟨Z997,Z5273,Z997,Z997⟩,⟨(R u7 Z1993 7),Z6942,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4790 u12 12) u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5383 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,Z7177,Z2213,Z2213⟩,Z3428⟩,⟨⟨(R Z545 u79 79),(R Z4952 u27 27),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5671 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2472,Z7440,Z2472,Z2472⟩,Z3713⟩,⟨⟨Z799,(R Z5139 u20 20),Z799,Z799⟩,⟨Z1788,Z6768,Z1788,Z1788⟩,⟨(R u54 Z2723 54),Z7804,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4058 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5189 u20 20),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z6859,Z1833,Z1833⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4603,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,(R (R Z5319 u26 26) u27 27),Z1062,Z1062⟩,⟨Z2055,Z7018,Z2055,Z2055⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z421 65),(R Z4849 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z5408 u26 26),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2243,Z7260,Z2243,Z2243⟩,Z3503⟩,⟨⟨Z609,(R Z5062 u20 20),Z609,Z609⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5739,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2550 121),Z7518,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4276 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,(R Z5211 u27 27),Z905,Z905⟩,⟨Z1909,Z6896,Z1909,Z1909⟩,Z2855⟩,⟨⟨Z297,(R Z4747 u12 12),Z297,Z297⟩,⟨Z1103,(R (R Z5352 u26 26) u100 100),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z7074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨Z477,(R Z4888 u12 12),Z477,Z477⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5464 u27 27),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2291 u124 124),Z7299,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3610⟩,⟨⟨Z663,(R (R Z5081 u20 20) u26 26),Z663,Z663⟩,⟨(R u65 Z1701 65),Z5783,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),Z7669,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4326 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,(R Z5252 u100 100),Z945,Z945⟩,⟨Z1957,Z6924,Z1957,Z1957⟩,Z2877⟩,⟨⟨(R u71 Z328 71),(R (R Z4772 u12 12) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5369 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z7137,Z2166,Z2166⟩,Z3382⟩,⟨⟨(R Z515 u12 12),(R (R Z4937 u26 26) u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5572,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2433 111),Z7377,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R Z5104 u20 20),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z5867,Z1757,Z1757⟩,⟨Z2665,Z7729,Z2665,Z2665⟩,(R (R Z4002 u12 12) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4484 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 Z1003 116),Z5281,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6955,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4794 u12 12) u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5387 u26 26),Z1177,Z1177⟩,⟨Z2219,Z7191,Z2219,Z2219⟩,Z3446⟩,⟨⟨Z577,(R Z4996 u100 100),Z577,Z577⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5677 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7456,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3721⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5144 u20 20),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1802,Z6789,Z1802,Z1802⟩,⟨Z2758,Z7823,Z2758,Z2758⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4130 u20 20) u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5156 u20 20),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),Z6818,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z188,Z4532,Z188,Z188⟩,⟨(R u116 Z1015 116),Z5299,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6981,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4801 u12 12) u27 27) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5393 u26 26),Z1212,Z1212⟩,⟨Z2224,Z7198,Z2224,Z2224⟩,Z3458⟩,⟨⟨Z587,Z5020,Z587,Z587⟩,⟨(R u32 Z1557 32),(R Z5692 u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7467,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4240,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R Z5198 u26 26),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,Z6884,Z1879,Z1879⟩,Z2830⟩,⟨⟨Z269,Z4692,Z269,Z269⟩,⟨Z1073,(R (R Z5324 u26 26) u27 27),Z1073,Z1073⟩,⟨Z2071,Z7053,Z2071,Z2071⟩,Z3211⟩,⟨⟨(R u65 Z430 65),(R Z4861 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5416 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u60 Z2250 60),Z7268,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3521⟩,⟨⟨Z632,(R Z5068 u20 20),Z632,Z632⟩,⟨Z1659,Z5754,Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z7597,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z911,(R Z5219 u27 27),Z911,Z911⟩,⟨Z1921,Z6905,Z1921,Z1921⟩,Z2862⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4753 u12 12) u20 20) u27 27),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 Z1110 94),(R (R Z5357 u26 26) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2121 121),Z7091,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3335⟩,⟨⟨Z482,(R Z4904 u20 20),Z482,Z482⟩,⟨Z1385,(R Z5476 u27 27),Z1385,Z1385⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7309,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3632⟩,⟨⟨Z679,(R (R Z5087 u20 20) u26 26),Z679,Z679⟩,⟨Z1723,Z5803,Z1723,Z1723⟩,⟨(R u116 Z2645 116),Z7698,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4346 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z5262,Z954,Z954⟩,⟨(R (R Z1975 u110 110) u118 118),Z6934,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z335 7),(R Z4780 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5375 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),Z7154,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3390⟩,⟨⟨Z523,(R Z4944 u26 26),Z523,Z523⟩,⟨(R u94 Z1475 94),(R Z5659 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u111 Z2444 111),Z7407,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R (R Z5129 u20 20) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),Z6719,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z7777,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,(R Z4016 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4168 u20 20),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5164 u20 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6835,Z1820,Z1820⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R Z192 u100 100),Z4554,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1044,Z5307,Z1044,Z1044⟩,⟨Z2038,Z6988,Z2038,Z2038⟩,(R u60 (R u57 Z3021 57) 60)⟩,⟨⟨Z386,(R Z4815 u12 12),Z386,Z386⟩,⟨Z1224,(R Z5399 u26 26),Z1224,Z1224⟩,⟨Z2230,Z7237,Z2230,Z2230⟩,Z3488⟩,⟨⟨(R Z595 u92 92),Z5044,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1594,(R Z5702 u100 100),Z1594,Z1594⟩,⟨(R u121 Z2535 121),Z7475,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4258 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z892,(R Z5202 u26 26),Z892,Z892⟩,⟨Z1897,Z6888,Z1897,Z1897⟩,Z2848⟩,⟨⟨Z288,Z4707,Z288,Z288⟩,⟨Z1077,(R Z5330 u26 26),Z1077,Z1077⟩,⟨(R Z2078 u100 100),Z7061,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u111 Z3254 111)⟩,⟨⟨Z447,(R Z4870 u12 12),Z447,Z447⟩,⟨(R u121 Z1277 121),(R Z5425 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u60 Z2259 60),Z7278,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3545⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5073 u20 20) u26 26) u27 27),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1672 1),Z5758,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z7634,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4295 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5231,Z917,Z917⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,Z2866⟩,⟨⟨(R u7 Z317 7),(R (R Z4759 u12 12) u20 20),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1119 94),(R (R Z5362 u26 26) u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2128 121),Z7114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨Z488,(R Z4921 u26 26),Z488,Z488⟩,⟨(R Z1389 u92 92),(R Z5498 u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2332 111),Z7336,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3645⟩,⟨⟨(R u94 Z684 94),(R (R Z5092 u20 20) u27 27),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1729,Z5810,Z1729,Z1729⟩,⟨Z2651,Z7708,Z2651,Z2651⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4356 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z5268,Z966,Z966⟩,⟨(R u7 Z1984 7),Z6939,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4787 u12 12) u26 26) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5379 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z7163,Z2198,Z2198⟩,Z3424⟩,⟨⟨(R Z541 u79 79),(R Z4948 u26 26),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,(R Z5666 u100 100),Z1487,Z1487⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7433,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3707⟩,⟨⟨(R Z780 u12 12),(R (R Z5134 u20 20) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,Z6733,Z1767,Z1767⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z7798,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩,(R Z4036 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4192 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5180 u20 20),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z6852,Z1827,Z1827⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4571,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R (R Z5316 u26 26) u27 27),Z1053,Z1053⟩,⟨Z2048,Z7009,Z2048,Z2048⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4840 u12 12) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,(R Z5404 u26 26),Z1231,Z1231⟩,⟨Z2235,Z7244,Z2235,Z2235⟩,Z3498⟩,⟨⟨Z599,(R (R Z5058 u20 20) u27 27),Z599,Z599⟩,⟨(R (R Z1603 u79 79) u96 96),Z5720,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 Z2544 121),Z7501,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4270 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z902,(R Z5207 u26 26),Z902,Z902⟩,⟨Z1902,Z6893,Z1902,Z1902⟩,Z2852⟩,⟨⟨Z294,(R (R Z4735 u12 12) u26 26),Z294,Z294⟩,⟨Z1088,(R Z5335 u26 26),Z1088,Z1088⟩,⟨Z2083,Z7070,Z2083,Z2083⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z469,(R Z4884 u12 12),Z469,Z469⟩,⟨(R u94 Z1319 94),(R (R Z5448 u27 27) u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2281,Z7295,Z2281,Z2281⟩,Z3591⟩,⟨⟨Z653,(R (R Z5078 u20 20) u26 26),Z653,Z653⟩,⟨(R u65 Z1695 65),Z5776,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z7639,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4310 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5249 u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1937,Z6917,Z1937,Z1937⟩,Z2874⟩,⟨⟨(R u71 Z322 71),(R (R Z4767 u12 12) u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5366 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7123,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z492,Z4931,Z492,Z492⟩,⟨Z1393,(R Z5526 u100 100),Z1393,Z1393⟩,⟨(R u111 Z2428 111),Z7349,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3653⟩,⟨⟨(R u94 Z692 94),(R (R Z5098 u20 20) u27 27),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1746,Z5854,Z1746,Z1746⟩,⟨Z2657,Z7717,Z2657,Z2657⟩,(R (R Z3988 u12 12) u26 26)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4403,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z999,Z5274,Z999,Z999⟩,⟨(R u7 Z1996 7),Z6945,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z4791 u12 12) u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5384 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2214 u47 47),Z7179,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3430⟩,⟨⟨Z573,(R Z4956 u27 27),Z573,Z573⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5673 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7443,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3715⟩,⟨⟨Z802,(R Z5140 u20 20),Z802,Z802⟩,⟨Z1789,Z6785,Z1789,Z1789⟩,⟨(R u54 Z2729 54),Z7808,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4060 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5193 u26 26) u27 27),Z859,Z859⟩,⟨Z1836,Z6864,Z1836,Z1836⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4631,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R (R Z5320 u26 26) u27 27),Z1064,Z1064⟩,⟨Z2058,Z7021,Z2058,Z2058⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z422 65),(R Z4852 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5409 u26 26),Z1235,Z1235⟩,⟨Z2244,Z7261,Z2244,Z2244⟩,Z3505⟩,⟨⟨Z615,(R Z5063 u20 20),Z615,Z615⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5740,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2551 121),Z7531,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4278 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,(R Z5212 u27 27),Z906,Z906⟩,⟨Z1911,Z6897,Z1911,Z1911⟩,Z2856⟩,⟨⟨Z298,(R Z4748 u12 12),Z298,Z298⟩,⟨(R u94 Z1104 94),(R (R Z5353 u26 26) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2112 121),Z7075,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322⟩,⟨⟨Z478,(R Z4890 u12 12),Z478,Z478⟩,⟨Z1378,(R Z5466 u27 27),Z1378,Z1378⟩,⟨(R (R Z2292 u100 100) u124 124),Z7300,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3613⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5082 u20 20) u26 26),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5790,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z7672,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4330 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z947,(R Z5254 u100 100),Z947,Z947⟩,⟨Z1963,Z6925,Z1963,Z1963⟩,Z2878⟩,⟨⟨(R u71 Z329 71),(R Z4773 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5370 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z7141,Z2171,Z2171⟩,Z3384⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4938 u26 26),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5573,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2435 111),Z7378,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3665⟩,⟨⟨(R u7 Z710 7),(R Z5105 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z6713,Z1758,Z1758⟩,⟨(R u116 Z2693 116),Z7769,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4004 u12 12) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4492 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 Z1006 116),Z5282,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2013 71),Z6967,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4795 u12 12) u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5389 u26 26),Z1182,Z1182⟩,⟨(R u111 Z2220 111),Z7193,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3451⟩,⟨⟨Z579,Z5006,Z579,Z579⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5679 u100 100),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u111 Z2485 111),Z7457,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3722⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5148 u20 20),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1805,Z6794,Z1805,Z1805⟩,⟨Z2761,Z7826,Z2761,Z2761⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4136 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5157 u20 20),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),Z6831,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R Z189 u100 100),Z4535,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1017 u92 92),Z5300,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2022 71),Z6984,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018⟩,⟨⟨(R u71 Z368 71),(R (R Z4807 u12 12) u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,(R Z5394 u26 26),Z1215,Z1215⟩,⟨Z2225,Z7203,Z2225,Z2225⟩,Z3469⟩,⟨⟨Z590,Z5021,Z590,Z590⟩,⟨(R Z1579 u27 27),(R Z5693 u100 100),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2507,Z7469,Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5199 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1893,Z6885,Z1893,Z1893⟩,Z2836⟩,⟨⟨Z270,Z4695,Z270,Z270⟩,⟨Z1074,(R (R Z5326 u26 26) u27 27),Z1074,Z1074⟩,⟨Z2072,Z7056,Z2072,Z2072⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4862 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z5419 u27 27) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2253,Z7271,Z2253,Z2253⟩,Z3522⟩,⟨⟨Z644,(R Z5069 u20 20),Z644,Z644⟩,⟨(R u1 Z1663 1),Z5755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z7600,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z913,(R Z5221 u27 27),Z913,Z913⟩,⟨Z1923,Z6906,Z1923,Z1923⟩,Z2863⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4756 u12 12) u20 20) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1113 94),(R (R Z5358 u26 26) u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2123 121),Z7106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨Z484,(R (R Z4905 u20 20) u26 26),Z484,Z484⟩,⟨Z1386,(R Z5493 u27 27),Z1386,Z1386⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7316,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3635⟩,⟨⟨Z680,(R (R Z5088 u20 20) u27 27),Z680,Z680⟩,⟨Z1724,Z5804,Z1724,Z1724⟩,⟨(R u116 Z2646 116),Z7701,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4348 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5264,Z958,Z958⟩,⟨(R (R Z1976 u110 110) u118 118),Z6935,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2914⟩,⟨⟨(R u7 Z336 7),(R Z4781 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5376 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7157,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z529,(R Z4945 u26 26),Z529,Z529⟩,⟨(R u94 Z1476 94),(R Z5660 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7419,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3691⟩,⟨⟨Z758,(R (R Z5130 u20 20) u100 100),Z758,Z758⟩,⟨Z1763,Z6720,Z1763,Z1763⟩,⟨(R (R u116 Z2714 116) u124 124),Z7778,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩,(R Z4020 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4172 u20 20),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5168 u20 20),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4556,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5309,Z1046,Z1046⟩,⟨Z2041,Z6991,Z2041,Z2041⟩,(R u57 Z3029 57)⟩,⟨⟨Z387,(R Z4820 u12 12),Z387,Z387⟩,⟨Z1227,(R Z5400 u26 26),Z1227,Z1227⟩,⟨(R u111 Z2232 111),Z7240,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3489⟩,⟨⟨(R Z596 u92 92),Z5046,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1597,Z5708,Z1597,Z1597⟩,⟨(R u121 Z2538 121),Z7479,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4260 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R Z5203 u26 26),Z894,Z894⟩,⟨Z1898,Z6889,Z1898,Z1898⟩,Z2849⟩,⟨⟨Z289,Z4712,Z289,Z289⟩,⟨Z1079,(R Z5332 u26 26),Z1079,Z1079⟩,⟨(R Z2079 u100 100),Z7062,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3255⟩,⟨⟨Z458,(R Z4872 u12 12),Z458,Z458⟩,⟨(R u121 Z1279 121),(R Z5427 u27 27),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,Z7286,Z2269,Z2269⟩,Z3546⟩,⟨⟨Z650,(R (R Z5074 u20 20) u26 26),Z650,Z650⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7635,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4296 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5232,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u54 Z1930 54),Z6912,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2869⟩,⟨⟨(R u71 Z318 71),(R (R Z4761 u12 12) u20 20),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R Z5363 u26 26),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2131,Z7117,Z2131,Z2131⟩,Z3355⟩,⟨⟨Z489,(R Z4925 u100 100),Z489,Z489⟩,⟨(R Z1390 u92 92),(R Z5502 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 Z2334 111),Z7339,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3647⟩,⟨⟨(R u94 Z686 94),(R (R Z5093 u20 20) u27 27),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1735,Z5815,Z1735,Z1735⟩,⟨Z2652,Z7711,Z2652,Z2652⟩,(R (R Z3978 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4358 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z968,Z5270,Z968,Z968⟩,⟨(R u7 Z1987 7),Z6940,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4788 u12 12) u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5381 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u47 47),Z7169,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3425⟩,⟨⟨Z543,(R Z4949 u26 26),Z543,Z543⟩,⟨(R Z1499 u125 125),(R Z5668 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7436,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3708⟩,⟨⟨Z795,(R (R Z5137 u20 20) u100 100),Z795,Z795⟩,⟨Z1773,Z6744,Z1773,Z1773⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z7799,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩,(R Z4052 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4196 u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5182 u20 20),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z6856,Z1829,Z1829⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4594,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z5317 u26 26) u27 27),Z1054,Z1054⟩,⟨Z2052,Z7012,Z2052,Z2052⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4842 u12 12) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z5405 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2239,Z7247,Z2239,Z2239⟩,Z3500⟩,⟨⟨Z602,(R Z5059 u20 20),Z602,Z602⟩,⟨(R (R Z1604 u79 79) u96 96),Z5722,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 Z2547 121),Z7503,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R Z4272 u26 26),Z35,Z35⟩,⟨Z903,(R Z5208 u27 27),Z903,Z903⟩,⟨Z1903,Z6894,Z1903,Z1903⟩,Z2853⟩,⟨⟨Z295,(R (R Z4736 u12 12) u27 27),Z295,Z295⟩,⟨(R u54 Z1089 54),(R Z5336 u26 26),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2086 57),Z7071,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317⟩,⟨⟨Z470,(R Z4885 u12 12),Z470,Z470⟩,⟨(R u94 Z1320 94),(R (R Z5453 u27 27) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7296,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3593⟩,⟨⟨Z654,(R (R Z5079 u20 20) u26 26),Z654,Z654⟩,⟨(R u65 Z1698 65),Z5780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z7652,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4314 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z943 u27 27),(R Z5250 u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,Z2875⟩,⟨⟨(R u71 Z325 71),(R (R Z4768 u12 12) u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5367 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7124,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z493,Z4933,Z493,Z493⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨(R u111 Z2430 111),Z7362,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3656⟩,⟨⟨(R u94 Z695 94),(R (R Z5099 u20 20) u27 27),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1755,Z5857,Z1755,Z1755⟩,⟨Z2658,Z7723,Z2658,Z2658⟩,(R (R Z3990 u12 12) u27 27)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4408,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 Z1000 116),Z5279,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2007 71),Z6948,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z344 7),(R (R Z4792 u12 12) u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5385 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 Z2216 111),Z7183,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3443⟩,⟨⟨Z574,(R Z4960 u27 27),Z574,Z574⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5674 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7453,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3716⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5142 u20 20),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1790,Z6786,Z1790,Z1790⟩,⟨Z2735,Z7811,Z2735,Z2735⟩,(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5194 u26 26),Z864,Z864⟩,⟨(R Z1839 u52 52),Z6865,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2825⟩,⟨⟨Z247,Z4655,Z247,Z247⟩,⟨Z1067,(R (R Z5321 u26 26) u27 27),Z1067,Z1067⟩,⟨Z2059,Z7027,Z2059,Z2059⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z424 65),(R Z4853 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z5411 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u60 Z2245 60),Z7265,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3506⟩,⟨⟨Z618,(R Z5064 u20 20),Z618,Z618⟩,⟨(R u32 Z1614 32),Z5742,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2556,Z7535,Z2556,Z2556⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4280 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R Z5214 u27 27),Z908,Z908⟩,⟨Z1914,Z6900,Z1914,Z1914⟩,Z2858⟩,⟨⟨(R u7 Z304 7),(R Z4750 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5354 u26 26) u100 100),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z7076,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨Z479,(R Z4891 u12 12),Z479,Z479⟩,⟨Z1379,(R Z5467 u27 27),Z1379,Z1379⟩,⟨(R (R Z2293 u100 100) u124 124),Z7301,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3618⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5083 u20 20) u26 26),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5795,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),Z7673,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3880⟩⟩,⟨⟨⟨Z87,(R Z4334 u27 27),Z87,Z87⟩,⟨Z948,(R Z5255 u100 100),Z948,Z948⟩,⟨(R (R Z1971 u110 110) u118 118),Z6926,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2888⟩,⟨⟨(R u71 Z332 71),(R Z4777 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5372 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z7145,Z2177,Z2177⟩,Z3385⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4940 u26 26) u100 100),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5574,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2438 111),Z7379,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3668⟩,⟨⟨(R u7 Z713 7),(R Z5106 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u100 100),Z6715,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2696 116),Z7771,(R u116 Z2696 116),(R u116 Z2696 116)⟩,(R Z4008 u12 12)⟩⟩,⟨⟨⟨Z179,(R Z4495 u100 100),Z179,Z179⟩,⟨Z1008,Z5286,Z1008,Z1008⟩,⟨(R u71 Z2016 71),Z6971,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4796 u12 12) u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1184 32),(R Z5390 u26 26),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2221 111),Z7194,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3452⟩,⟨⟨Z581,Z5011,Z581,Z581⟩,⟨Z1553,(R Z5681 u100 100),Z1553,Z1553⟩,⟨(R u111 Z2487 111),Z7461,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3733⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5149 u20 20),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1808,Z6795,Z1808,Z1808⟩,⟨Z2764,Z7833,Z2764,Z2764⟩,(R Z4124 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4144 u20 20) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z5159 u20 20),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1817,Z6832,Z1817,Z1817⟩,(R Z2771 u125 125)⟩,⟨⟨(R Z190 u100 100),Z4540,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1023,Z5302,Z1023,Z1023⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6985,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u60 (R u57 Z3019 57) 60)⟩,⟨⟨(R u71 Z369 71),(R (R Z4810 u12 12) u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,(R Z5397 u26 26),Z1220,Z1220⟩,⟨(R u111 Z2226 111),Z7204,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3470⟩,⟨⟨(R Z593 u92 92),Z5028,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1590,(R Z5694 u100 100),Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z7470,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4254 u26 26) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z5200 u26 26),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1894,Z6886,Z1894,Z1894⟩,Z2838⟩,⟨⟨Z271,Z4696,Z271,Z271⟩,⟨Z1075,(R (R Z5328 u26 26) u100 100),Z1075,Z1075⟩,⟨Z2076,Z7059,Z2076,Z2076⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z436,(R Z4864 u12 12),Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5421 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u60 Z2254 60),Z7273,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3524⟩,⟨⟨(R Z646 u79 79),(R Z5070 u20 20),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1666 1),Z5756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z7608,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z914,(R Z5223 u100 100),Z914,Z914⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,Z2864⟩,⟨⟨(R u7 Z315 7),(R (R Z4757 u12 12) u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5359 u26 26) u100 100),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z7107,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨Z486,(R Z4912 u20 20),Z486,Z486⟩,⟨Z1387,(R Z5495 u27 27),Z1387,Z1387⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7328,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3642⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5090 u20 20) u27 27) u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1726,Z5807,Z1726,Z1726⟩,⟨(R u116 Z2647 116),Z7705,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z3911 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4350 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z5265,Z961,Z961⟩,⟨Z1977,Z6937,Z1977,Z1977⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5377 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7158,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3417⟩,⟨⟨Z535,(R Z4946 u26 26),Z535,Z535⟩,⟨(R u94 Z1478 94),(R Z5663 u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7423,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3694⟩,⟨⟨(R u32 Z761 32),(R (R Z5131 u20 20) u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1764 u100 100),Z6727,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7787,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R Z4024 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4176 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5171 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6849,Z1823,Z1823⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4562,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z5313 u26 26) u27 27),Z1049,Z1049⟩,⟨Z2042,Z7001,Z2042,Z2042⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z389 1),(R Z4822 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R Z5402 u26 26),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2233 111),Z7241,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3491⟩,⟨⟨(R Z597 u92 92),Z5050,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5713,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2541 121),Z7482,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4266 u26 26) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5204 u26 26),Z897,Z897⟩,⟨Z1899,Z6890,Z1899,Z1899⟩,Z2850⟩,⟨⟨Z291,(R (R Z4733 u12 12) u20 20),Z291,Z291⟩,⟨Z1082,(R Z5333 u26 26),Z1082,Z1082⟩,⟨(R Z2081 u100 100),Z7063,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u111 Z3256 111)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4879 u12 12),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1280 121),(R (R Z5444 u27 27) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,Z7293,Z2272,Z2272⟩,Z3550⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5076 u20 20) u26 26) u100 100),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1692 65),Z5773,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7636,Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4298 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5247 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6913,Z1931,Z1931⟩,Z2872⟩,⟨⟨(R u71 Z319 71),(R (R Z4762 u12 12) u20 20),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5364 u26 26),Z1129,Z1129⟩,⟨Z2136,Z7120,Z2136,Z2136⟩,Z3357⟩,⟨⟨Z490,Z4926,Z490,Z490⟩,⟨(R Z1391 u92 92),(R Z5503 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u111 Z2336 111),Z7346,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3649⟩,⟨⟨Z689,(R (R Z5094 u20 20) u27 27),Z689,Z689⟩,⟨Z1743,Z5825,Z1743,Z1743⟩,⟨Z2655,Z7713,Z2655,Z2655⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4366 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5271,Z969,Z969⟩,⟨(R u7 Z1990 7),Z6941,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4789 u12 12) u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5382 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u47 47),Z7173,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3427⟩,⟨⟨(R Z544 u79 79),(R Z4951 u26 26),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5669 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2454,Z7437,Z2454,Z2454⟩,Z3710⟩,⟨⟨Z797,(R Z5138 u20 20),Z797,Z797⟩,⟨Z1787,Z6764,Z1787,Z1787⟩,⟨Z2719,Z7802,Z2719,Z2719⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4208 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5186 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6858,Z1831,Z1831⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4596,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R (R Z5318 u26 26) u27 27),Z1056,Z1056⟩,⟨Z2053,Z7017,Z2053,Z2053⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4843 u12 12) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R Z5407 u26 26),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2242,Z7257,Z2242,Z2242⟩,Z3501⟩,⟨⟨Z605,(R (R Z5061 u20 20) u100 100),Z605,Z605⟩,⟨(R Z1605 u79 79),Z5729,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 Z2548 121),Z7508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4274 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,(R (R Z5210 u27 27) u100 100),Z904,Z904⟩,⟨Z1905,Z6895,Z1905,Z1905⟩,Z2854⟩,⟨⟨Z296,(R Z4745 u12 12),Z296,Z296⟩,⟨(R u54 Z1095 54),(R Z5337 u26 26),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2089 57),Z7073,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318⟩,⟨⟨Z476,(R Z4886 u12 12),Z476,Z476⟩,⟨(R u94 Z1331 94),(R Z5461 u27 27),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2290 u100 100),Z7298,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3595⟩,⟨⟨Z657,(R (R Z5080 u20 20) u26 26),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z7668,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4322 u27 27) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z944,(R Z5251 u100 100),Z944,Z944⟩,⟨Z1954,Z6923,Z1954,Z1954⟩,Z2876⟩,⟨⟨(R u71 Z326 71),(R (R Z4769 u12 12) u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5368 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z7127,Z2164,Z2164⟩,Z3375⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4934,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1461,Z5553,Z1461,Z1461⟩,⟨(R u111 Z2432 111),Z7366,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3661⟩,⟨⟨(R Z700 u110 110),(R (R Z5101 u20 20) u27 27),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1756,Z5859,Z1756,Z1756⟩,⟨Z2659,Z7726,Z2659,Z2659⟩,(R Z3996 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4472 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1002,Z5280,Z1002,Z1002⟩,⟨(R u71 Z2010 71),Z6950,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4793 u12 12) u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5386 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2217,Z7184,Z2217,Z2217⟩,Z3445⟩,⟨⟨Z576,(R Z4965 u27 27),Z576,Z576⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5676 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7454,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3719⟩,⟨⟨(R Z806 u79 79),(R Z5143 u20 20),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1791,Z6788,Z1791,Z1791⟩,⟨Z2757,Z7818,Z2757,Z2757⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5196 u26 26) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1842 u52 52),Z6874,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2826⟩,⟨⟨Z267,Z4675,Z267,Z267⟩,⟨Z1070,(R (R Z5322 u26 26) u27 27),Z1070,Z1070⟩,⟨Z2064,Z7042,Z2064,Z2064⟩,(R Z3069 u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z4856 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5412 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,Z7266,Z2247,Z2247⟩,Z3517⟩,⟨⟨Z621,(R Z5065 u20 20),Z621,Z621⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5744,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2560,Z7548,Z2560,Z2560⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4282 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R Z5216 u27 27),Z909,Z909⟩,⟨Z1919,Z6902,Z1919,Z1919⟩,Z2859⟩,⟨⟨(R u7 Z305 7),(R (R Z4751 u12 12) u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),(R (R Z5355 u26 26) u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2117 121),Z7077,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325⟩,⟨⟨Z480,(R Z4893 u12 12),Z480,Z480⟩,⟨Z1381,(R Z5470 u27 27),Z1381,Z1381⟩,⟨(R (R Z2294 u100 100) u124 124),Z7302,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3619⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5084 u20 20) u26 26),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,Z5801,Z1706,Z1706⟩,⟨(R u116 Z2643 116),Z7684,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4338 u27 27),Z88,Z88⟩,⟨Z950,(R Z5257 u100 100),Z950,Z950⟩,⟨(R Z1973 u118 118),Z6927,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4778 u12 12),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1146 7),(R Z5373 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7148,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3386⟩,⟨⟨(R Z519 u27 27),(R Z4941 u26 26),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5576,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2439 111),Z7384,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5127 u20 20) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),Z6716,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2699 116),Z7772,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R Z4010 u12 12)⟩⟩,⟨⟨⟨Z181,(R Z4500 u100 100),Z181,Z181⟩,⟨(R u116 Z1009 116),Z5289,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6976,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z4798 u12 12) u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5391 u26 26),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u111 Z2222 111),Z7195,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3454⟩,⟨⟨Z583,Z5012,Z583,Z583⟩,⟨(R u32 Z1555 32),(R Z5687 u100 100),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2489 111),Z7463,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3735⟩,⟨⟨Z811,(R Z5151 u20 20),Z811,Z811⟩,⟨(R Z1813 u100 100),Z6802,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7836,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4126 u20 20) u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34777 ok34777)
