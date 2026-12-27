import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35924 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8486340029205837201436) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1117018066275565654) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 7305658333195195957270) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 1053936880133685292) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 1117004869317263404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 1103489672254357546) (lf 14027448523) (lf 14027448523)) (node (lf 1712305) (lf 7674728324857902694426) (lf 1712305) (lf 1712305))) (node (node (lf 10134659219) (lf 963886877818667092) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 136352328237110) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748167) (lf 6125057699778824273932) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 7305793448880598712356) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 136351656099864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 1035944475413495892) (lf 12953526449) (lf 12953526449)) (node (lf 6376087639) (lf 7674584206371291693076) (lf 6376087639) (lf 6376087639)) (node (lf 3178821) (lf 7674755358550294872112) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 1335431) (lf 1335431)) (node (lf 3557138469) (lf 136349911416860) (lf 3557138469) (lf 3557138469)) (node (lf 129207314784459) (lf 1103483073171226636) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 7305739397988488773654) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 918834388870463542) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 1035930175722176564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 1103500669115629636) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 7305676353091263610912) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 1035953265466703883) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577405111) (lf 1117010367546572854) (lf 16577405111) (lf 16577405111)) (node (lf 9076770979996205891734) (lf 7969786150348663422988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 7231952430489609371686) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 116553870278680) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 954875276826345544) (lf 14161633475) (lf 14161633475)) (node (lf 6376005665) (lf 7453277320681902964756) (lf 6376005665) (lf 6376005665)) (node (lf 3342667) (lf 7674755362948341383224) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 119856096296984) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 1117021360918183964) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1495237412451287052) (lf 1103490770423824406) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941733) (lf 8781559988681230073878) (lf 1941733) (lf 1941733))) (node (node (lf 1695883) (lf 1035930178205564986) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 126450682888244) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 7969885240535582031904) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044239291973655) (lf 1035913683047514136) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 136352328261814) (lf 981886979388538938) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564376788) (lf 6493929535256949604372) (lf 14564376788) (lf 14564376788)) (node (lf 3277089) (lf 7969903258232626429990) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489084556) (lf 136353803845656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 136353803845704) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 7969930269934786052116) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 8781623065464292442182) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598041) (lf 981870490002604060) (lf 598041) (lf 598041)) (node (lf 58827026571307) (lf 918839888643194924) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117504253868195217548) (lf 1103489671851704356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 8191093043734633545754) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288604689) (lf 119856096297032) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1035947767908483124) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 6125012663782550487052) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 5972893719) (lf 116553870114840) (lf 5972893719) (lf 5972893719)) (node (lf 12953542839) (lf 117660629778504) (lf 12953542839) (lf 12953542839)) (node (lf 122610245066955) (lf 6051252713483388846100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 7969903260431649685546) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 819740897712701468) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512367419458) (lf 1117012568046256204) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15906676933) (lf 7305631311597431685142) (lf 15906676933) (lf 15906676933)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 981890282352754716) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095364) (lf 8634112174264247173210) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 135805189808295) (lf 8191102048734865047574) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95117487743109) (lf 9060286516) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 8634058105779951190060) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1103490772168654896) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 8781559990880253329434) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1035944471856726100) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112755220) (lf 981884780365283382) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804250415303) (lf 6789149493632830849036) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 1035930175722176536) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115221553312) (lf 1053959973434638422) (lf 106115221553312) (lf 106115221553312)) (node (lf 12913148743045081579550) (lf 7231871355800711905300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162439) (lf 7969930285327948841008) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 9060122648) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 8043735265026314502172) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1103496267310956556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 8781478923887937257494) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385035) (lf 1026920779927552054) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 116561118134324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1103512763877933126) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 7305703374689027883040) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 136354877988966) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388631) (lf 1117021362663014454) (lf 12282388631) (lf 12282388631)) (node (lf 5973401685) (lf 7969822179145682452492) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 7969822193439333613606) (lf 3408153) (lf 3408153))) (node (node (lf 1279038238836817932) (lf 16643588120) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 42336097181763) (lf 1035940071326974024) (lf 42336097181763) (lf 42336097181763)) (node (lf 729121) (lf 7305739396888977145876) (lf 729121) (lf 729121)) (node (lf 3539277) (lf 7969930289725995352120) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 16644104216) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 954857684640104492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 1103483074110750746) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 6125039693076896153626) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 125357211574372) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1035940071326974004) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 7969660049559096819724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16711884985) (lf 8781559994178788212768) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782210711) (lf 105564659351576) (lf 118209782210711) (lf 118209782210711)) (node (lf 16644571321) (lf 136351924682810) (lf 16644571321) (lf 16644571321)) (node (lf 16644776148) (lf 7969669061156398088212) (lf 16644776148) (lf 16644776148)) (node (lf 3162411) (lf 8191327237512327004198) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1035953265466703896) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 136354072313928) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442819) (lf 6272586621870053474326) (lf 15772442819) (lf 15772442819)) (lf 3277145))) (node (node (node (lf 221195) (lf 1053928084040663068) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1026926279700283436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1103500666968145956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958095) (lf 8191102050933888303130) (lf 1958095) (lf 1958095))) (node (node (lf 11879456909) (lf 128652189450312) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1053968763756265524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 7305604284502109274124) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 6789194542823244169252) (lf 3318163) (lf 3318163))) (node (node (lf 5972893717) (lf 126450682724376) (lf 5972893717) (lf 5972893717)) (node (lf 12953510047) (lf 128655746220104) (lf 12953510047) (lf 12953510047)) (node (lf 999920078253867162) (lf 6789122476433113088020) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359031) (lf 7674674293757002055728) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 963856087936040988) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1117021364139409484) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 8191075027137100775446) (lf 1892455) (lf 1892455)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 136352328024092) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1117021365750022244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040039) (lf 6789194535126662774806) (lf 2040039) (lf 2040039))) (node (node (lf 112711552868493) (lf 117657073008692) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1117021361991925804) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1103492971728814136) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 7305649331493499338784) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 981902375839809622) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695334) (lf 136351656247350) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976631447) (lf 7969741114352389636108) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326223) (lf 6494019617145101828134) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 116561118134296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 1053962172457893978) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 7969741118750436147220) (lf 14967070927) (lf 14967070927)) (node (lf 3293511) (lf 7674728341350577111096) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 102263909990424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1117009266290098204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 1103483073708097556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690218) (lf 7969876227838769135638) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9961593105864873607178) (lf 102263641669690) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1062946280693858444) (lf 126456722931764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 5534689831825006821388) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 7453313356075991760928) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747780) (lf 774704900767711256) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 981890284366020666) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 7969876222341210996748) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 7453367402570055188518) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 963886874261880856) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 981901273039798344) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7305793440084505690132) (lf 6913040483) (lf 6913040483)) (node (lf 3293521) (lf 7674737355146901635140) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 13221798021) (lf 13221798021)) (node (lf 3825606695) (lf 136350984994860) (lf 3825606695) (lf 3825606695)) (node (lf 130305886871693) (lf 1103489671583268896) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 7305631313796454940698) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 16644571271) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 981901273039798324) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237843) (lf 5903633720499123699724) (lf 121510599237843) (lf 121510599237843)) (node (lf 1941725) (lf 6789149506826970382372) (lf 1941725) (lf 1941725))) (node (node (lf 963870386419851398) (lf 1026915279751708696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 172627285393434) (lf 1117010367815008314) (lf 172627285393434) (lf 172627285393434)) (node (lf 1558297154224275482) (lf 6125012668180596998164) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 7969786166841337839658) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 136354877718552) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1053968763756265544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542276) (lf 7453178242589612261398) (lf 195719848542276) (lf 195719848542276)) (lf 3473755))) (node (node (node (lf 1269899) (lf 837764098019508268) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 918828887084433452) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1103483074916057126) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 6789194537325686030362) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 105565330669622) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 8191048000041778364428) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107210772) (lf 105565330522136) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550856879) (lf 981896881838440524) (lf 12550856879) (lf 12550856879)) (node (lf 14832853205) (lf 7674566191972782178324) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 7305793455477668479024) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893777) (lf 136349911253020) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575865442438) (lf 8486529211176512684116) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400242012121219110) (lf 6789140491931134230550) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 981870486714122268) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1103469879031496716) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 7674638250666331865110) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 16644137012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1026920777309929524) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 1103512762938409016) (lf 5436465225) (lf 5436465225)) (node (lf 2023651) (lf 6789149504627947126816) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1035947767908483083) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639155) (lf 8486457137089800208438) (lf 12416639155) (lf 12416639155)) (node (lf 135804653068439) (lf 7674611223571009454092) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277077) (lf 6789194543922755797030) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539877081226) (lf 126456722931736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 136354744238180) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 7453250299084138692628) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162443) (lf 7674737348549831868472) (lf 3162443) (lf 3162443)))) (node (node (node (lf 303109) (lf 116557292929048) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 1117012564825030684) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1103473178237517846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941739) (lf 8191246163922941165590) (lf 1941739) (lf 1941739))) (node (node (lf 1433745) (lf 963872584167505978) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 116553870278708) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 6124985642184786214924) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 7305793446681575456800) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836371475) (lf 85766739034136) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655833) (lf 136352328269882) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 8781559983183671934988) (lf 5973286937) (lf 5973286937)) (node (lf 3522845) (lf 7674737338654227218470) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 136353669611544) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904068) (lf 136353669611592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913024035) (lf 7674737328758622568468) (lf 6913024035) (lf 6913024035)) (node (lf 3424597) (lf 8781623064364780814404) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 1630343) (lf 1630343)) (node (lf 466981) (lf 1116992774689177644) (lf 466981) (lf 466981)) (node (lf 130306155323533) (lf 1103473179177041956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648378493358686254) (lf 6125057707475405668378) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957261) (lf 116557561364552) (lf 5435957261) (lf 5435957261)) (node (lf 3288702993) (lf 136353669611572) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785941) (lf 7231799293808627335180) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023647) (lf 7674593222366639472676) (lf 2023647) (lf 2023647))) (node (node (lf 48929945346069) (lf 102258474123288) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824091) (lf 1117019163908161594) (lf 12550824091) (lf 12550824091)) (node (lf 122610379350219) (lf 7305604288900155785236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522861) (lf 7453367404769078444074) (lf 3522861) (lf 3522861))) (node (node (lf 1319071) (lf 774704902646890524) (lf 1319071) (lf 1319071)) (node (lf 47833655337027) (lf 1117009269511323724) (lf 47833655337027) (lf 47833655337027)) (node (lf 195719848296484) (lf 6272613643467817746454) (lf 195719848296484) (lf 195719848296484)) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 963864887586111532) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 1026915279751938092) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 1103496269055787046) (lf 7449731147) (lf 7449731147)) (node (lf 1958065) (lf 7674674281662374150170) (lf 1958065) (lf 1958065))) (node (node (lf 1812111379) (lf 1035940073810214988) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 981890284097585206) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7231844329804901122060) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 7453313358275015016484) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 963870381587218456) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532063) (lf 136353133625420) (lf 1532063) (lf 1532063)) (node (lf 14832803997) (lf 6493992585651732906004) (lf 14832803997) (lf 14832803997)) (node (lf 3506491) (lf 7453376415266868084784) (lf 3506491) (lf 3506491))) (node (node (lf 864779649745649808) (lf 1116992773615435804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4899528773) (lf 1117021364676280404) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 7969732112650693017622) (lf 16040911047) (lf 16040911047)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 105563585839132) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 1117019165787209814) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526567) (lf 7453232285785140805654) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 136350985707564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 8486457131592242069548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 1103492970789290026) (lf 14027448519) (lf 14027448519)) (node (lf 130857723101360) (lf 7453376403172240179226) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10403094675) (lf 981901276328181844) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 918834384642572342) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441748119) (lf 7231862344203410636812) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 7674728330355460833316) (lf 3293453) (lf 3293453))) (node (node (lf 87421711769747) (lf 105565598990360) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526433) (lf 1053958873923010644) (lf 12953526433) (lf 12953526433)) (node (lf 6376087631) (lf 7969732111551181389844) (lf 6376087631) (lf 6376087631)) (node (lf 3195205) (lf 7969903263730184568880) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 85770966892568) (lf 1597575) (lf 1597575)) (node (lf 6778363941) (lf 8043699236229295472668) (lf 6778363941) (lf 6778363941)) (node (lf 120410416439491) (lf 1103489670241091596) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245323) (lf 7453313350578433622038) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 253969) (lf 954863185889493046) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 136351924568116) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432081) (lf 1103512763743715396) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 7453250305681208459296) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1035953267949748324) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 1117012566569861174) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 7231952416195958210572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 7305739406784581795878) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 117653516124184) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 963882476215304264) (lf 15235375299) (lf 15235375299)) (node (lf 778273) (lf 7674638249566820237332) (lf 778273) (lf 778273)) (node (lf 3440973) (lf 7969903268128231079992) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630683653) (lf 125353386082328) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 819749693805723692) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920055308) (lf 1103496267982045206) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941709) (lf 7969930271034297679894) (lf 1941709) (lf 1941709))) (node (node (lf 1302663) (lf 1053944576715079738) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 128649974579252) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 7305577262904345001996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 7674755349754201849888) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965458) (lf 1053928081825431576) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 136352328261814) (lf 1026922976333332538) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221012) (lf 6789077440436839301140) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227943) (lf 8191264187117543702566) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 1026940568519524376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1026940568519524424) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 8191327227616722354196) (lf 15772475619) (lf 15772475619)) (node (lf 3408215) (lf 8781587038866296668234) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188989885655154692) (lf 1026906486007955484) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 32438613270563) (lf 954868685662224428) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707800064226900869260) (lf 1103490771363348516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 6789149501329412243482) (lf 16040943791) (lf 16040943791))) (node (node (lf 5436088337) (lf 125353654517832) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 136354072313908) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 6272586616372495335436) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 7453250307880231714852) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 117653515960344) (lf 2214797333) (lf 2214797333)) (node (lf 12953542831) (lf 119859653066824) (lf 12953542831) (lf 12953542831)) (node (lf 122610245066907) (lf 6125039689778361270292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 7231952435987167510576) (lf 3473717) (lf 3473717))) (node (node (lf 1302679) (lf 105563585675292) (lf 1302679) (lf 1302679)) (node (lf 12027736546106405347394) (lf 8486529206778466173004) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15906676901) (lf 7453205264187376533526) (lf 15906676901) (lf 15906676901)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1026926278626541596) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1117019166055645274) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 6494019608349008805910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112709673787525) (lf 9328721972) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 1117012565898772524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1103492971191943216) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 6125057710773940551712) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1053958870366240852) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1026920777310076982) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 7231871351402665394188) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 7674755351953225105444) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 136351924568088) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 136353804714070) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 7305658332095684329492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211591) (lf 8191327243009885143088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 9328558104) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 8412670146501176623132) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 1103503963892465676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 7305793441184017317910) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 1053942377691824182) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 117660629778484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1103496271471706186) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7453277327278972731424) (lf 2007253) (lf 2007253))) (node (node (lf 116558702747794) (lf 136354877718539) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282290327) (lf 105565599105082) (lf 12282290327) (lf 12282290327)) (node (lf 48934106603593) (lf 8191183108030599725068) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 8191183122324250886182) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 954875276826345496) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734143692867) (lf 1053954470104891464) (lf 46734143692867) (lf 46734143692867)) (node (lf 663585) (lf 7453313349478921994260) (lf 663585) (lf 663585)) (node (lf 3178833) (lf 8191327247407931654200) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 16644136984) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 981879282806980652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 1103490770692259866) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 6272613645666841002010) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 125357211607140) (lf 1695903) (lf 1695903)) (node (lf 1433771) (lf 1053954470104891444) (lf 1433771) (lf 1433771)) (node (lf 1531272257522515988) (lf 8191020978444014092300) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 7969930276531855818784) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819742003734659206) (lf 94562832187416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 8486421110491804434490) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8191029990041315360788) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 7231916403891613597738) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1053967664244621336) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 1035953265466703944) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 6789095455934860443670) (lf 15772442787) (lf 15772442787)) (lf 3359067))) (node (node (node (lf 352267) (lf 136349911932956) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1035933478955040812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1103503965503078436) (lf 1695823) (lf 1695823)) (node (lf 1958063) (lf 7453250302382673575962) (lf 1958063) (lf 1958063))) (node (node (lf 14026940557) (lf 16644104264) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 136354877718580) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 7453178237092054122508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 7231916400593078714404) (lf 3350935) (lf 3350935))) (node (node (lf 3825475609) (lf 128649974415384) (lf 3825475609) (lf 3825475609)) (node (lf 1581239) (lf 16644571208) (lf 1581239) (lf 1581239)) (node (lf 999920078253801626) (lf 7231844334202947633172) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408183) (lf 7969822198936891752496) (lf 3408183) (lf 3408183))) (node (node (lf 2214830105) (lf 1026906483658752028) (lf 2214830105) (lf 2214830105)) (node (lf 963883583311200390) (lf 8412679184486756958292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808365639) (lf 6125057705276382412822) (lf 61029808365639) (lf 61029808365639)) (lf 3359079)))) (node (node (node (node (lf 9518817198302440800260) (lf 3252619) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12013854883) (lf 918820090991411228) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1117021365884239974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040037) (lf 7231916392896497319958) (lf 2040037) (lf 2040037))) (node (node (lf 95118293049477) (lf 125353654517812) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 105565330522164) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1103496270263746616) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 7453223284083444187168) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1026938371845161046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968695318) (lf 1117004869988352054) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 118211661586583) (lf 8191102043237306908684) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 6789167522324991524902) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 117660629778456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 136354073149530) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 8191102047635353419796) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 7969876246530466807864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 12886007832) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 8043744272225569259548) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 8191237156723686408214) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 102263910105146) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 128655746220084) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 5682263784414951669772) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 7674674284960909033504) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 85765396856856) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1026926280639807546) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 7674737324360576057356) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 7674728331454972461094) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230805) (lf 1026937269984591896) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 1026937269984591944) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7453367392674450538516) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 7969885260326791331908) (lf 3342673) (lf 3342673)))) (node (node (node (lf 882795696851353733) (lf 837755301926486044) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 401447) (lf 864791195556429868) (lf 401447) (lf 401447)) (node (lf 121510062301381) (lf 1103490771094913056) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493627318350) (lf 7453205266386399789082) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 139277) (lf 16644571275) (lf 139277) (lf 139277)) (node (lf 1958063) (lf 1026937269984591924) (lf 1958063) (lf 1958063)) (node (lf 119311307530437) (lf 6051207673089068548108) (lf 119311307530437) (lf 119311307530437)) (node (lf 16376496348) (lf 7231871364596804927524) (lf 16376496348) (lf 16376496348))) (node (node (lf 7896026205551422750854) (lf 1035922479140667416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 172627285327898) (lf 1117012566838296634) (lf 172627285327898) (lf 172627285327898)) (node (lf 1558297154224209946) (lf 6272586620770541846548) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326251) (lf 7453313361573549899818) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 136355146186776) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 136354877718600) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 195719848542244) (lf 7674539171474529533974) (lf 195719848542244) (lf 195719848542244)) (lf 3490139))) (node (node (node (lf 1400971) (lf 94567328710700) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 954857684640268332) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1103489671985922086) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 7453277323980437848090) (lf 16040911055) (lf 16040911055))) (node (node (lf 936845490254913676) (lf 963882479772155980) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550856883) (lf 918839889314283574) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 6051252709085342334988) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 100060390408216) (lf 1269787) (lf 1269787)) (node (lf 12550856863) (lf 1026932878112227404) (lf 12550856863) (lf 12550856863)) (node (lf 14832853197) (lf 7969714097152671875092) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 7453367408067613327408) (lf 3391803) (lf 3391803))) (node (node (lf 864779649745649808) (lf 864791194482688028) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466157489704943750) (lf 8634103163766457532500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238163494748198) (lf 7231862349700968775702) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026906483658915868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 1103472078054785036) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 7969786155846221561878) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 837769595577647158) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 136351656099892) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 1103490773510832196) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 1035947770391609434) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 1117009268034928694) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 7969759128750899150860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326229) (lf 7305703377987562766374) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 128655746220056) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1053968769527660646) (lf 13624729795) (lf 13624729795)) (node (lf 6376071249) (lf 7674611227969055965204) (lf 6376071249) (lf 6376071249)) (node (lf 3195211) (lf 7969885253729721565240) (lf 3195211) (lf 3195211)))) (node (node (node (lf 565253) (lf 116557561364504) (lf 565253) (lf 565253)) (node (lf 3691307043) (lf 8486529180390187106332) (lf 3691307043) (lf 3691307043)) (node (lf 44535388872717) (lf 1103478675795738646) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 7674755344256643710998) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 117653516124212) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 6272559594774731063308) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 7674728328156437577760) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856673923090) (lf 963856087935844376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3825639449) (lf 918836583665827898) (lf 3825639449) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 5682272796012252938260) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 1026938369496236056) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 981902372551442504) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 7969885233938512265236) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 7674755370644922777670) (lf 3473749) (lf 3473749)))) (node (node (node (lf 139269) (lf 954848892238331932) (lf 139269) (lf 139269)) (node (lf 466993) (lf 864793394579718188) (lf 466993) (lf 466993)) (node (lf 121509793800333) (lf 1103475378200330276) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 6272631660065350516762) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 270353) (lf 117656804573256) (lf 270353) (lf 270353)) (node (lf 1369121227842879504) (lf 981902372551442484) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 7674521151578461880332) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958111) (lf 7969741127546529169444) (lf 1958111) (lf 1958111))) (node (node (lf 2214797335) (lf 12885327896) (lf 2214797335) (lf 2214797335)) (node (lf 12550758555) (lf 1117021362931449914) (lf 12550758555) (lf 12550758555)) (node (lf 122610379350171) (lf 7453178241490100633620) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 7674728333653995716650) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 7822194192156302082076) (lf 14966595743) (lf 14966595743)) (node (lf 47834058006599) (lf 8486466156383682871372) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789637) (lf 6493974572352735019030) (lf 15369789637) (lf 15369789637)) (lf 3440993))) (node (node (node (lf 42334217707533) (lf 981879286095626284) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167055019) (lf 1035922479140896812) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 1103500667102363686) (lf 6375989319) (lf 6375989319)) (node (lf 16040730801) (lf 8191183115727181119514) (lf 16040730801) (lf 16040730801))) (node (node (lf 3422724115) (lf 1053954472319729740) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 1026926280371372086) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 7305631306099873546252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 7674674287159932289060) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 981884780365135896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499311) (lf 963886881375436884) (lf 1499311) (lf 1499311)) (node (lf 14832738461) (lf 6789140490831622602772) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 7674737344151785357360) (lf 3522875) (lf 3522875))) (node (node (lf 105563922088080) (lf 7822257242551085383708) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852103) (lf 8486484176279750525014) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 6494001593950499291158) (lf 16040911015) (lf 16040911015)) (lf 3506539))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 918839887569453084) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 1117021364810498134) (lf 5973286981) (lf 5973286981)) (node (lf 127008828350631) (lf 7674593214670058078230) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 100064618266676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 1117009267363840044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 1103496269324222506) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7674755346455666966554) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1026937272601968724) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 954863182198407222) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881991) (lf 7305649320498383061004) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326221) (lf 7969876235535350530084) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 102259413696536) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953460897) (lf 136353670496340) (lf 12953460897) (lf 12953460897)) (node (lf 6376087583) (lf 6494001592850987663380) (lf 6376087583) (lf 6376087583)) (node (lf 3227973) (lf 8191264192615101841456) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 85771235328024) (lf 1204363) (lf 1204363)) (node (lf 6778429477) (lf 1117004868243521564) (lf 6778429477) (lf 6778429477)) (node (lf 129207314800843) (lf 1103490769752735756) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 7969822184643240591382) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385041) (lf 963870385144250422) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 12885491764) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791199888) (lf 1103496271203270726) (lf 114912791199888) (lf 114912791199888)) (node (lf 1108019663920054450) (lf 7674611234566125731872) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525670533) (lf 136354743804004) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1117018064128081974) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 7453313345080875483148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 7453313359374526644262) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635348) (lf 125351037042712) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 981896874993221704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 729169) (lf 7969786154746709934100) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 8191264197013148352568) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 126452897726488) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 105564659417132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1103500666028621846) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941677) (lf 8191291199919214952470) (lf 1941677) (lf 1941677))) (node (node (lf 1433735) (lf 136351925231674) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 16643588148) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7969903254934091546656) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 136349911056408) (lf 118208171532435) (lf 118208171532435)) (node (lf 16644513974) (lf 1035930175722291258) (lf 16644513974) (lf 16644513974)) (node (lf 136354006221012) (lf 7305586274501646270484) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489035404) (lf 1035947767908483096) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 1035947767908483144) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 5903651740395191353366) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 8191327260602071187536) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 1026906486276390940) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 963875884916981804) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 1103492970386636836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 7453232287984164061210) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 126452897726536) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1053967664244621364) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 6789095450437302304780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227907) (lf 7674611236765148987428) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233365) (lf 119852807651352) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953542815) (lf 125357211287624) (lf 12953542815) (lf 12953542815)) (node (lf 122610245001371) (lf 6272613642368306118676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 7305739412282139934768) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 85766739230748) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504854519879) (lf 1117018065604477004) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15369543845) (lf 7674566193072293806102) (lf 15369543845) (lf 15369543845)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1035933477881298972) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1117021365078933594) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 6789167513528898502678) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 116557561364532) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1117018063456993324) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1103489673193881656) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 6493992592248802672672) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 136353670029396) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1035927976699035702) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 7305658327697637818380) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 8781559996377811468324) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 12885491736) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 1026940574693621850) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 7453232284685629177876) (lf 14967070935) (lf 14967070935)) (node (lf 3227975) (lf 7305793459875714990136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 100064618266648) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 8486457122796149047324) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634058124478226456714) (lf 1103512759985618956) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207851638955) (lf 7453367393773962166294) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 136351656763446) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 119859653066804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1103500669920936016) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7231952427191074488352) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 136354878021734) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577388711) (lf 918839889582719034) (lf 16577388711) (lf 16577388711)) (node (lf 48934106603545) (lf 7305793435686459179020) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 8781478932684030279718) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 1035940071326973976) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 136353132675144) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585318751787155488) (lf 7674674278363839266836) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3211601) (lf 8781623057767711047736) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 11074183301) (lf 11074183301)) (node (lf 3288653861) (lf 1035922479140732972) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 1103472079396962336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 6789122479731647971354) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 126456722931723) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 136353132675124) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 8781316788803793485836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 6272640672762163413028) (lf 2007277) (lf 2007277))) (node (node (lf 963857191810515078) (lf 954857684640038936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 32439015923739) (lf 1117004870256787514) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 5903651739295679725588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7453277332776530870314) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 136354743484440) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 1053967664244621384) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8634112179769926238370) (lf 7231817313704694988822) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391835))) (node (node (node (lf 614411) (lf 136349911965724) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1053947877464555564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1103512761596231716) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 7674611231267590848538) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879587985) (lf 16643588107) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 837769591081353270) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 7674539165976971395084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 5972959257) (lf 16643424280) (lf 5972959257) (lf 5972959257)) (node (lf 1581231) (lf 954875284074168396) (lf 1581231) (lf 1581231)) (node (lf 990912328639266970) (lf 7305631310497920057364) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473719) (lf 8191183127821809025072) (lf 3473719) (lf 3473719))) (node (node (lf 10625473221738958618640) (lf 1035913683047710748) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177349128326) (lf 1117010369559838804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 6272631657866327261206) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 954848888547246108) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1103463281961631756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16644882660) (lf 7305703369191469744150) (lf 16644882660) (lf 16644882660))) (node (node (lf 112711552835717) (lf 128652189450292) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 100060390408244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 1103500668310323256) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 7969732118148251156512) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 136353804247126) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8043735279319965663286) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 6789167508031340363788) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 7231889380094826070054) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539944263818) (lf 119859653066776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 1035953271506518116) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 6494019607249497178132) (lf 14967038159) (lf 14967038159)) (node (lf 3408201) (lf 8781532985775163473976) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106501) (lf 9060286488) (lf 106501) (lf 106501)) (node (lf 1026915284114751620) (lf 1117010365801742364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1103490770289606676) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062978719843958954) (lf 7674737329858134196246) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 918836587893719098) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 16644571188) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 5903624713299868942348) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 7969822190140798730272) (lf 2040055) (lf 2040055))) (node (node (lf 47830836387863) (lf 819740897712504856) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 1035933479894564922) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 7969885229540465754124) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 7969876236634862157862) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 1035944469373550616) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 1035944469373550664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 7674728321559367811092) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 8781541999571487998020) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 85771235688476) (lf 1237127) (lf 1237127)) (node (lf 466983) (lf 819749695013699628) (lf 466983) (lf 466983)) (node (lf 114912724033677) (lf 1103492970118201376) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 7674566195271317061658) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 112159514787912) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1035944469373550644) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 6272568601973985820684) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577847519) (lf 7305658340891777351716) (lf 16577847519) (lf 16577847519))) (node (node (lf 18143619768341) (lf 136350984929304) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 8634103149472806371386) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 6789095454835348815892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 7969822195638356869162) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 774704901304713244) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 136355146186824) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 8191048005539336503318) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539291))) (node (node (node (lf 1663115) (lf 918828891312324652) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 963864884029227052) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1103490771497566246) (lf 5302214727) (lf 5302214727)) (node (lf 1958125) (lf 7305739400187512029210) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 1026932874555457612) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 954868686333313078) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 6272613637970259607564) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 7231952429390097743908) (lf 3227913) (lf 3227913))) (node (node (lf 32437539397651) (lf 918834384642424856) (lf 32437539397651) (lf 32437539397651)) (node (lf 1532087) (lf 1035940077366984780) (lf 1532087) (lf 1532087)) (node (lf 14832853149) (lf 6125057704176870785044) (lf 14832853149) (lf 14832853149)) (node (lf 3440955) (lf 7674728336952530599984) (lf 3440955) (lf 3440955))) (node (node (lf 88521290514576) (lf 819740898920677404) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 1117018066141347924) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007367) (lf 7453223278585886048278) (lf 15504007367) (lf 15504007367)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1035913683047874588) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1103473177566429196) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 8191147084731138834454) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 100064618414134) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 105565598990388) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416017) (lf 1103492972534120516) (lf 5436416017) (lf 5436416017)) (node (lf 2023603) (lf 7453232291282698944544) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1053962168901124186) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639143) (lf 8043744286519220420662) (lf 12416639143) (lf 12416639143)) (node (lf 8191327264458147414166) (lf 7305703363693911605260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 7453277330577507614758) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 16644571160) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 136354878455910) (lf 14161600707) (lf 14161600707)) (node (lf 6376071201) (lf 7231916391796985692180) (lf 6376071201) (lf 6376071201)) (node (lf 3244363) (lf 8191246182614638837816) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 117656804573208) (lf 1409392645) (lf 1409392645)) (node (lf 3691372583) (lf 1117018062383251484) (lf 3691372583) (lf 3691372583)) (node (lf 1495239061920104516) (lf 1103483073842315286) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 7969903249436533407766) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 119852807815220) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 6493920523659648335884) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 7969876233336327274528) (lf 2023639) (lf 2023639))) (node (node (lf 10256777031044749778962) (lf 981870486713761816) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 136902151184567) (lf 954865381221662778) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 5903633724897170210836) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211553) (lf 8191246172719034187814) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 1035945568885194776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 1026938369496236104) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 8191246162823429537812) (lf 15772459235) (lf 15772459235)) (node (lf 3490133) (lf 7969930297422576746566) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204817) (lf 963856091493089308) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 1116994973712465964) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1103478676735262756) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943847) (lf 6493992588950267789338) (lf 16040943847) (lf 16040943847))) (node (node (lf 401425) (lf 117657073008712) (lf 401425) (lf 401425)) (node (lf 11879702701) (lf 1035945568885194804) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 8191029985643268849676) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510730462) (lf 6789167521225479897124) (lf 16510730462) (lf 16510730462))) (node (node (lf 31338296188951) (lf 4832264216) (lf 31338296188951) (lf 31338296188951)) (node (lf 102816351084699) (lf 112163071557704) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 7674539170375017906196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375413) (lf 7969876238833885413418) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 8412490002516081475612) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 1117010369022967884) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789605) (lf 6789122477532624715798) (lf 15369789605) (lf 15369789605)) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 1026915282369413164) (lf 24740957888517) (lf 24740957888517)) (node (lf 129205167022243) (lf 1053936877918814252) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 1103512761730449446) (lf 7449731143) (lf 7449731143)) (node (lf 1941713) (lf 7305793443383040573466) (lf 1941713) (lf 1941713))) (node (node (lf 5570207763) (lf 136353133191244) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 1035933479626129462) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 7674566187574735667212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 8191183121224739258404) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499295) (lf 981901279884951636) (lf 1499295) (lf 1499295)) (node (lf 995415378645057692) (lf 7231862348601457147924) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 105563922071696) (lf 7896044218846057807900) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436416071) (lf 1117012568717344854) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 6789149499130388987926) (lf 16577781959) (lf 16577781959)) (lf 3539307))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 6644129827) (lf 954868684588482588) (lf 6644129827) (lf 6644129827)) (node (lf 5973352521) (lf 1117018066544001114) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 7969741119849947774998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 12886007860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 1117010366875484204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 1103500667370799146) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 7969903251635556663322) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1035944469373550603) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 963870381587365942) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 7969732107153134878732) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 7674737337554715590692) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 1026922976333217816) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 1026938375670366294) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376054863) (lf 6789149498030877360148) (lf 6376054863) (lf 6376054863)) (node (lf 3342661) (lf 8781560002974881234992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 94567328481304) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 7896161312436369653788) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 1103492968776024076) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 8191183113528157863958) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 981884783653765174) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 112163071557684) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1103500669249847366) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 6789194540624220913696) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 1053968763756265483) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388647) (lf 1117019163639726134) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 7674674273965792755724) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7674674288259443916838) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635340) (lf 128649974579224) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 1026932871938015304) (lf 1613893) (lf 1613893)) (node (lf 5973352481) (lf 7231952420594004721684) (lf 5973352481) (lf 5973352481)) (node (lf 3490125) (lf 8781560007372927746104) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 128652189450264) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 94562832252972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301387) (lf 1103472078994309146) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 6051252716781923729434) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 12886007880) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 981896874993221684) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 7674512144379207122956) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 8191264183819008819232) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782145171) (lf 94561490010136) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328261814) (lf 1053944574500208698) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776150) (lf 7453160227091591118868) (lf 16644776150) (lf 16644776150)) (node (lf 3309863) (lf 7969930279830390702118) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 136354072313880) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1053962166686400584) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 6051225692985136201750) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 8781623070961850581072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106507) (lf 1035913683047514123) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 981890283426496556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1103496268921569316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 7969741122048971030554) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 126450682888203) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 136354743484468) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 7231817308207136849932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 7969759141945038684196) (lf 3260675) (lf 3260675))) (node (node (lf 3825410069) (lf 125351036878872) (lf 3825410069) (lf 3825410069)) (node (lf 1581243) (lf 126456722931784) (lf 1581243) (lf 1581243)) (node (lf 999920078253867210) (lf 6493974571253223391252) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522869) (lf 7453313364872084783152) (lf 3522869) (lf 3522869))) (node (node (lf 1826975) (lf 954848888547082268) (lf 1826975) (lf 1826975)) (node (lf 12027736550504854511682) (lf 1117019165116121164) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074083391570215076) (lf 7969714098252183502870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1053947876390813724) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1117019166726733924) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999717) (lf 7453250300183650320406) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479126669) (lf 117656804573236) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1117019162968637484) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1103490772705525816) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 6789140497428692369440) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 136353670062164) (lf 12013756563) (lf 12013756563)) (node (lf 11437233557518980268054) (lf 1053942375476953142) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122609976631495) (lf 7453232280287582666764) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 7969930278730879074340) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 112163071557656) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1035947773948379226) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 7674593213570546450452) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260743) (lf 7453367412465659838520) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 100064886702104) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 8634031075386093895708) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058123378647646346) (lf 1103472078591655956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690250) (lf 7674728322658879438870) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 136351656796214) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 125357211287604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 1103512764549021776) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 7305739403486046912544) (lf 7986798679) (lf 7986798679))) (node (node (lf 954848892909928580) (lf 136355146457194) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577388695) (lf 963875885856505914) (lf 16577388695) (lf 16577388695)) (node (lf 5973401673) (lf 7674728317161321299980) (lf 5973401673) (lf 5973401673)) (node (lf 3244315) (lf 7305793449980110340134) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 136353132675096) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 963886874261880904) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7969822183543728963604) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 8781650079365475319864) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 13221666949) (lf 13221666949)) (node (lf 319525) (lf 1053936877918650412) (lf 319525) (lf 319525)) (node (lf 121509793849485) (lf 1103483074513403936) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076833871) (lf 7231844337501482516506) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7600842271574581133446) (lf 126456723234918) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433767) (lf 963886874261880884) (lf 1433767) (lf 1433767)) (node (lf 1531272257522401300) (lf 5682272791614206427148) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 6494001601647080685604) (lf 2007261) (lf 2007261))) (node (node (lf 963870385950048390) (lf 963864884028997656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 172627285393450) (lf 1117009268303364154) (lf 172627285393450) (lf 172627285393450)) (node (lf 1558297154224275530) (lf 6051225691885624573972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 7674638261661448142890) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 1053968763756265496) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 136354743484488) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7305604289999667413014) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1155211) (lf 819749699509993516) (lf 1155211) (lf 1155211)) (node (lf 96218878664867) (lf 136352328155180) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 1103478676869480486) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 8191120065332397817882) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 16644137032) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1116994974383554614) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 7969687071156861091852) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7453277329477995986980) (lf 3383707) (lf 3383707))) (node (node (lf 5973155865) (lf 837769590141796376) (lf 5973155865) (lf 5973155865)) (node (lf 1581215) (lf 963882483328925772) (lf 1581215) (lf 1581215)) (node (lf 999919527894007962) (lf 7453205263087864905748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 8781478938181588418608) (lf 3522871) (lf 3522871))) (node (node (lf 106113677910173) (lf 1053928081825628188) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035945575395639430) (lf 1117012568583127124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400242012121219142) (lf 6493992586751244533782) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 963856087936204828) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1103466580496564236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7453277321781414592534) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 16644104244) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 954863182198259764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535523156041) (lf 1103503966845255736) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007219) (lf 6494001599448057430048) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 1026940571136852058) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512781245968597014) (lf 8412670160794827784246) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122609976533143) (lf 7453250294686092181516) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 7453250308979743342630) (lf 3227925) (lf 3227925))) (node (node (lf 8043618171440365453450) (lf 125357211287576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 1053967670016032868) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 7231889370199221420052) (lf 14967038111) (lf 14967038111)) (node (lf 3490121) (lf 7453376419664914595896) (lf 3490121) (lf 3490121)))) (node (node (node (lf 172037) (lf 112159246352408) (lf 172037) (lf 172037)) (node (lf 125355869642884) (lf 8486484144393913319452) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921869) (lf 1103496267847827476) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 7969885235038023893014) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 954865384912748602) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 112155286896692) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 8781478929385495396384) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 105563585478680) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 1053947878404079674) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972287513) (lf 7674755338759085572108) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 7453376409769309945894) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 1053958868151468056) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 1053958868151468104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024067) (lf 7969876226739257507860) (lf 6913024067) (lf 6913024067)) (node (lf 3391829) (lf 7969930296323065118788) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 1368199) (lf 1368199)) (node (lf 401445) (lf 8412535047308448284716) (lf 401445) (lf 401445)) (node (lf 121510062301325) (lf 1103496268653133856) (lf 121510062301325) (lf 121510062301325)) (node (lf 1648378493627121710) (lf 7969714100451206758426) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 3288719405) (lf 1053958868151468084) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 6493929530858903093260) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023663) (lf 7453232293481722200100) (lf 2023663) (lf 2023663))) (node (node (lf 1677910037) (lf 100059182432280) (lf 1677910037) (lf 1677910037)) (node (lf 12550824107) (lf 1117018064396517434) (lf 12550824107) (lf 12550824107)) (node (lf 122610379350227) (lf 7231817312605183361044) (lf 122610379350227) (lf 122610379350227)) (node (lf 3457325) (lf 8191183124523274141738) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 864785696924467228) (lf 10805829783) (lf 10805829783)) (node (lf 43435608825923) (lf 8486457149184428113996) (lf 43435608825923) (lf 43435608825923)) (node (lf 1603336999258325028) (lf 6051252714582900473878) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277151))) (node (node (node (lf 1155085) (lf 954857688331354156) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 981879282807144492) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 1103492970520854566) (lf 6375989323) (lf 6375989323)) (node (lf 1958097) (lf 7453313352777456877594) (lf 1958097) (lf 1958097))) (node (node (lf 1543675923) (lf 1035940071326973963) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 963875885588070454) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 6789122472035066576908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 7305739405685070168100) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 954863182198259736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532079) (lf 1053954475876499532) (lf 1532079) (lf 1532079)) (node (lf 14832804045) (lf 6272631656766815633428) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 7969876242132420296752) (lf 3473723) (lf 3473723))) (node (node (lf 105563922088092) (lf 7822239228152575868956) (lf 105563922088092) (lf 105563922088092)) (node (lf 48933166964805) (lf 1117019165652992084) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007335) (lf 7674584207470803320854) (lf 15504007335) (lf 15504007335)) (lf 3441003)))) (node (node (node (node (lf 1204359) (lf 85770966892555) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 1053928081825792028) (lf 3557072931) (lf 3557072931)) (node (lf 129206375243971) (lf 1103475376589717516) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 7231952421693516349462) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980976582794) (lf 100064886849590) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 102259413696564) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 1103496271069052996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 7969741125347505913888) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 136354072715354) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639127) (lf 8486466144289054965814) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002144061571222) (lf 7453277316283856453644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 7969786164642314584102) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 112155286896664) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 136355146891370) (lf 15235342531) (lf 15235342531)) (node (lf 778321) (lf 7305703368091958116372) (lf 778321) (lf 778321)) (node (lf 3293515) (lf 8781541992974418231352) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 117657073008664) (lf 2483134469) (lf 2483134469)) (node (lf 6912663591) (lf 1117019161894895644) (lf 6912663591) (lf 6912663591)) (node (lf 1495239061920104460) (lf 1103489670912180246) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 8191264178321450680342) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 1035930175722176523) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 125351037042740) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 6789068428839538032652) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 7674737335355692335136) (lf 2023607) (lf 2023607))) (node (node (lf 10256777044238889312274) (lf 1026906483658555416) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12886417590) (lf 963872580610621498) (lf 12886417590) (lf 12886417590)) (node (lf 136354006221012) (lf 6124994653782087483412) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244321) (lf 7674755353052736733222) (lf 3244321) (lf 3244321))) (node (node (lf 990879889489084564) (lf 1053959967663112216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 1053959967663112264) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 7674755343157132083220) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 8191291226307494019142) (lf 3539285) (lf 3539285)))) (node (node (node (lf 598033) (lf 981870489734168604) (lf 598033) (lf 598033)) (node (lf 32438747504683) (lf 105564659580972) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 1103483074781839396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958123) (lf 7453223280784909303834) (lf 1958123) (lf 1958123))) (node (node (lf 663569) (lf 119855827861576) (lf 663569) (lf 663569)) (node (lf 12953460911) (lf 136353803845684) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 6051225687487578062860) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 7231889378995314442276) (lf 3162371) (lf 3162371))) (node (node (lf 3825410071) (lf 112155286732824) (lf 3825410071) (lf 3825410071)) (node (lf 102816283967642) (lf 116561118134344) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733373595) (lf 7969687075554907602964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391797) (lf 7674755355251759988778) (lf 3391797) (lf 3391797))) (node (node (lf 1302683) (lf 1116987276057215004) (lf 1302683) (lf 1302683)) (node (lf 47834057990211) (lf 8486484170782192386124) (lf 47834057990211) (lf 47834057990211)) (node (lf 125909316706469) (lf 7231844335302459260950) (lf 125909316706469) (lf 125909316706469)) (lf 3375461))) (node (node (node (lf 42334217674757) (lf 1035922481624170540) (lf 42334217674757) (lf 42334217674757)) (node (lf 6862972516324592599178) (lf 136350985158700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1103483075184492586) (lf 7449862223) (lf 7449862223)) (node (lf 1941681) (lf 7453367395972985421850) (lf 1941681) (lf 1941681))) (node (node (lf 1812127763) (lf 963886877550231636) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1053947878135644214) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 7969714092754625363980) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 8781478931584518651940) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957988797898440714) (lf 1035927976698888216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864793395251757214) (lf 1026937276158738516) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1826911) (lf 7453223277486374420500) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 8412553052910864777244) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 8486529212276024311894) (lf 5973286983) (lf 5973286983)) (node (lf 15503777959) (lf 7231871356900223533078) (lf 15503777959) (lf 15503777959)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p35924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fe039827e850301cc140428380e60a0a7ebc0731fad0a16039828489cf1aac27343ed80b20fb20a5c0550295054602a815082a701540a9409b80de026a04cc06f0131027e037809e829f01540a7414d80aa05322f3c6a90bcd13b635584ec89d31aac27444e58d561392275c6ab09d51b2e35386ca9fab01c47ea419380e2064a0c8c0710321065e038819687df01641f743f180b20fc21f5c05907d53fee1cd8ffa9fa3015c7e8512580d6343c6c6828d01f20684135873102f5448e0eb874580aa1d12890c06901f206740bd511f84a63c5a88ec5c90061446e3b18757900e1d5a396c163033a1cb40f651198c8e1b4a875c0e703e91d3e02a81d702951cb603587410e7a200440c874f0e5a43aa88bc5e5079944560738fe687e701641f9511389de42e636485468e6342e439847a18efa1e82395c8170e55444607b81550275443e03881e1220d44360818030a1ff015c87f510b83ae033a386c4850d0502c638680b0a21303c424180cea20f03c4882c485019d440e84580868e33200438c510187fa127a87fc5fb04891c1e3c486f08dc302c437087068dd701b437590dea1fb41e43c550fb833607ca87cc80b0fd943de1c890d4a1eb03c4879479b90321e6a879c0730582033a216c075085943c617280cea1df05dc41250838162420c09e443180ea10c2876c0570586033a875c26d001a05ea874c5ed0e1d439e219849ea1cb00d4043470f81621c3c871c7d910061962870c6f50e99437e236839121bb0ff41f150db81d60ac2388c711016143662708548a1af056c09e50d58c32105a85dc15b2175206e38380b09017206c405868ea1a7013409350d185120ba2867c7210e5d41de00980b120ee1b8a3a8c7d90ea11eae03987aaa19b01540f2850702991e164098784a197082c15650c9820241ba3c9c77d0f25422e84580b0a18f082c11647098e1202c2862c03701b606740318715023d430e07482e8a1030824840506780aa419a860c0d30106018c85fc6f50dfd42f625685810aa1099e03582668ee7206c3b950bb81b6072c0f6813b0e421cfa85cc8010e9d42de3648348a16b1ecc3be8704a1671d443ec8702a16303a415082e8a12301bc07482a1212128be4a1896b15ae04644f749439286045c08d8a2e928726dc08e8942a15f0b0c12150ad8d920d123e6c81b0f9942ae38780b08f6f206c3db50a985de0c0a853c2ef06a142961778300a0d7039c83547158e2a206437950a3890e033a850c177213141be02a81e320dd426617790988e9709a405890770e951d2640b8748a13f079c067509d840a17b4120474390261d0a37ac8130de9426e0589083028542661809097a0aa0d423b8c81d0ee1425607781fa8dfb206437e50938ba641c634790710fbd42460248098a11f20643a5508d8392067c058808521171c1c40b86fa8dd71e4c05886eb0e211c2e38580b08f1b204c3c65089872213e41f3508780ea421624080ce8eb71d6c058472190261c82841c72110261c2a3adc70d200a04ea374c0b10e1e0b6e16d86e90eb541ae03781b520d51c7640b871ca0db02c483686f0a1030b3c02b831d048541fe4008730a0fb073c09d507b859e0cc283cc8190e591eae10582868dc31b843d5849e8f13205c3c4507790321c220cac071032941d605b82e88e8b04040a547238e4620043a2507390321c52838c81d101108de03982369ff301d47fc47478dd21d1a3fac81b0fe941be18f814a846f0b2c141422f845e006c11b419980e204240cc506d902e1c1a835c047013141a602b82cf0412090a833c1e30295419600e802f04591dbe03881988ddb1bb43b75055a0aa1dc2831c6ab0a7a1b2a830c213042a1a92815c57b2055417e0478468a0bb05dc0d2475f90361d7a82dc6af07ba13ea82cc6b90d4e0cf43655057841e00c23b4c81d0ed1415640e875ca0a712ac2655051826e0c4a827c2ed047e0c42406c80d0d1d41362518682a0971cd43dcc8150f711f2e08786a48ddf1bbc3e5854ea09315441a887d30fba1de2823c7b5208b20743e5504381da0ba2820c6910da540fe2a8903d8d1e1f3c40a880ca07713ec3da87c1903a1f0281cd02d0d4940de18190358e6a1d8640a8760a0670b9c16f80cea06312b42a8502f8cea1b4a816c02b005a1732815c1f1011e0702814c6931fb1409e165827ea04b15dc32383c108bd408e29590218952132280fc20d04160d7a80ec5170a1e044a80dc1d903e9406608281268a470e6c291501780ea12241cd8430a02b04040935013824e00ac1195011816e02ec2cc900f8d7a1482806c48f03ca145c2cc500b8176032c0fa4fff9fde3ffc290500980b20fb436083eaa00f1e3c802c8010e45400e1f690018bea17f43524fff8d7a3fba7fec0c1018e00c2107c20d041e1a927fdc05909120faa7fcc48b08613fde36485489feb124c0674ff38d321a7c28f4ff1890a3fbe0ed859883fb075c0fa41f783fa02dc0fb4fed8c961b4a7f5c6a70d6a1b2a7f4c0c903f1148e03a848908511476291869b0a393f9e0ed81f49fc301d41ca8fe09fcb120c7f1c05907260fb27f0c445090210a27efc48307d53f763258fdb8d2a3f662bd86d29faf084413f47e190361f827eac11103253f4e25a84b700613f4610882c904953f3e2c08fcd895a153a7e4c52f09363f227e5cb8b0a5e2daa7e4c3dd0811) (ReplayFast.packedGroup 6 0x43246d080f9033a45e43ee86df08d60e2c06782d31f0e11fc23e8f851ef2145c1f5517b809200ec7b9845522eb17941e6802f04650d3607f917701b60724034834d00c61bc438e87dd0dbe04f4235838b07bf13bc1ef9174869b01a40e480ff22ee3bbc02480db19160d347c190bb1b4206748bc871d0fba1b7c09e838b09de3f7c1eb8f78a2f31cec0f6434d880a0ffc7b9834d1ef142ee364834506420c2c0cd90ba869b01241a6517782c6056c6d090c91c2d45c606d81c922ee385c8648da1033a093c777804922e245228bbc0690576081407f824f1dde01248b8917300763dcc2f2822f04660a2401782690e9a423c3908709027a11ac23784ef22eb0fac7bc517380c61bc438e87dd0dbe04f4235846f08e60e2c2778f791f0e17e41f951719916100c1fe84071ee63de47c185e50d92185489e85fd09a645be1078232a2db04f48028012a2d706e488f51698906129288fc67d0da5081e103911ea2cf184c11751658efa195a8b1c02f0799081e1298206a2c31a9c369515fa132047a103c2071cc9457627c8142a2b7131c09050cf827a433c0be51598fb2195a8abd0d506fd45561a5837ea2a700ac00c822c8e6305ec398826ca2a30d2c0bd514f8aee1b4a8a6cec308e611c476486db1d8d452e1078234a26b12447f1512b81ba101c895513381ce07ea889c6e70eb943ae1bf86bd21ab0b4c36e50c1870607ea856c38d07c53cde1c191088e5b116404e468f8d7a1b722c1c2d3019d081e8758e9d04b63c9410381630d1d081e12d8f2501c20ad43968d0f0b060a340cf80352192020c70186ff0df603fc3908207100e444c7a0472d84b6095c76b80e118ee0ad40248f3705121cb46c68801045e00ac2f190ad03761b4a856c099025e028407590248e5b0724035819d01f200dc39681ed04c61cfc39d86df0dea1c5c1c5806302420eac2628f311e8717941e74f379e4a3b5c8608f371b1a432470180ff1e863d043648345061642ea7a1c2070de2169c2ce8f3f1e8603ac24290d500c600ec85650d581d61014856c4a508aa3cc279bced721823cda3e3c7c710113cde01b80f91e4a072403590ad1c060c7c0f1906f02a200b4086810b229243547a085070d92142c7a1914b22663cda86ad0d5226a11ac3ee5149806e07248a3c0630ddb1bb437b513598ee0ffc8018f36a1ab00dc3788713228e018a856d0d5006e3c9403186f10e3a081c89a90ad1e81435601b80f91e4a45247a086c922961c7486a8806a2971c4c09084c50a91452601b80f9040e1c4c8a3c533024143060248f2518ee066c0ce83211b19081e38e82072181451622b86d28643204480c81270bba041c35283210d8e0d128a1c1c9224b1c04376c74103d9160e15a80e11a1e0a340cf9139039201ac6c6912501f200f404186ff0df61c5c3958121023e05f425590a50eba1f7482285830a9d1a3e6c6815b09e34324701434d8bca11541c983cc840f03fc38e8749100e09ac13486b309e20d3410383110dda1a3a8a0c0eb08aa027289fc5e5227b0e4c1e75139807e080c859c083216609a2875c2b521d6343c14680d704b644e4792513b824214ac09e51398706343c01a81d900d644e48648e03067e0d240e7830b0d923d040b0907d0e3e401437e86f70162020c04380630336125c0f980ef1e7d44e61c18d0f006a07646c681a101061bfc37d87210e9209ac1a59135226f0dfc05c81faa26b0c2c18f8e0302ae41f2899c47b0fb944c607781f4a1d7095c76b81d921d544be0dc86d2872f0e641cb86a4854f0124153845d013943ae02480e718ee43ac0dc86d3054e190c04e512d88ba1b4a895c473093d44461c180e7221307640fd51038ed21d72880c2a70da543de36982890bc608ba872c12d0af2070286ec5e30da5435e07784a4a1ab13bc2a350c58202434a860c15b20f91cb60e4872ca11b019c881508981aa4232801c0592005404e07291008dd711d4375481d80da435240dc06d21ed206623b9088902f03e4862481580ce4302409c57b203520460269012901f072c888480d80b24422403c1cb21ad201623790dc9007019c8724801809a08b20bdc06902f5021e033808684d301ac134417d80d205f20c0c0690301020e0338082882701b4209441180da104220ac06d08290216033808484db01ac136441780da105a135c06b04d505fe034817e8fff205440647ef902a1fba3e2c8150f891f8e40a87e28dcb204c372471790261c5a3eec81710351b7e40b86de8f33205c3ff477f902e1e623bdc77f0ef51d9e3bf87668eb31dfc3ac47398efe1ce23e9c7dd0fa51f1e3ee87c68f7b1f743de47a78fba1e9a3cbc7dd0f2d1cde3ee87368ff3201c3fc47f1900e1fc23d2c8070f491f9640387e48dcf207437347f3903a1fca3f5c81d0fd51df63be88048f671df43d947878efa1e1a3ecc7d910051f5e40087d68f9320043e4474190021d02371c8190dc51e0e40c87828d1f20443474809901e1a3a373c8090d1d004e37380128dcb1b9400946e38dc6004a36fc6df002544a6165865f224f0d9c143507d81fe41f2890c1c9224142be02b90aea0c71adc831502780e6409a80cc04d20313f7e02c8fde885301d421440a180de028204ec06f0139090e02b8242885701d4215442f80ea10ba125c0570495091e02b8246848b015c122424980ae0922143c073050d)) (q (ReplayFast.packedGroup 6 0x8f469b8e9d02d6058c0ad8f2509e23632749c39f073a1a9269bc23d1a6e3c940af8e03040e34e60eb917e9a6f081c62ac38701da442239ec4570372026a11ec23d01a6037c103873d0d0234da39ec23d01be036c39e8207049e34e462a87311d2534e63408d389e170e5c1e54e8989060fb2396c2a50e593a163ff87cf0a9d125e33486dc847b125c103823d0e79397e16282e889330b14076838505d108f619282c51cd60e041278ee321621a0468b8f5f006a08f46cc804d1d12468c7ac85e5045e08cc144802f102a101c1e784e11ec108f61c082c5049e3b8c8588d17006a1a047af8e6b034208f47078e850e5e41fc37a870100c6126c042423d849e3b8c1c082c52162345c3408f5f1cd606848d18f590bca014407c8e5f00d2073c83e830b047a126414482e9046202dc80f837e9d130e040cd819f1d4603b48bb4e858702078c8b9834b22424524751432584aa3d4a151d0c5009a0404096857903ae448c0a6832509621b4c10782a31001126601a8815010612648454e7f870e464a72fc0350e3e401437e90730dee020c042812100c60a241d6822f0bca3d62398c0e91e89125e39e820700d6081415d82c5092e1cc46758035049e095472f8e7707023c2c72986811d0a39fc03186f10e9209b41a591730cf2374474481cb23093c2e675803501da0ba434082891cfe09a487080628e63125c162824f04aa397c73b83812161125e16282bb040a125c0e381c9049e09543988f0b1d623494076838505d20a2487d90b29e17125c0e481d1015a0aec1028f0b1cca3b1c8b9834b0db609b476491650ea53c2e1c08497038e4522398c73119223be48c08eb09d07123c1f94d399e1632ac8c0473187020b1485891111d25125e15d820500d63a0c1278255092e349477c80350e6202ec07680f11d623e840cf91a321663e3c14480510bca08c40178d39211210cc1e64d3988e611bc7d38f970bf20fb2398c2c500d61cc485580b10ea21d04134828905d20e14758819f03d91cc634086791f4211cc7d34497892e02dc7dd8d39230e00d40cf8731228d3eee1c082c500d642ac38587510fb21c84136834b22e60dfc185907d0cae19e47204731892e03c405d80b707020b1469c9187033e42cc14484991f763f0c07c8e3b0e620d2c8b94fc381fe1cc41a5837f22f20c2c38e880e9f773c2c6df867910023f0c017822f08fa18341f68fbaa30f03c40768ec308e619e4764449787020b1403582e9051209a43a6908f0ea21bd438487031a7200d440190b300c6125c0cd9187033e1a047614d398d0219e469b84731a714656012814a9e1b138c3694e8381d20b1412782551d060e046488f451df13a1e2bd86430da61aa41174e8381d20aec102806b21620ba414486810cf209a478591951e1939fe742840707fa100c7438e831cfe0e4c02885e5079e0f3426e867f08c946960158126a34700d4201843b2343018c8cfd0bf0109467633f86d2a337184c1a4519983ca052a8cbc66f0db9465684784730e11464e0f181faa32318e43694c7798ee0ba28c7c2311b4318e46d0517383c60b141c0831f06fd442e31c8ff58cbe18ca732c1c9039e378a687c10b06bd31de14482688e970154885473d9e2e081c732874b1a1e463474e81c91fea034c01a806903da1cfc39e87410dea1bf4031808518ee45cc058518da312081a8c5c2a30da546260ec917f870a452607681fa9feb066c0cf8e9d01da45fa7c0c2bd0e153cfe06684a498ef125c8a4474b9cca01a478b8c77040e03a479f8e9d0392036c3a58ed71e8b42440248ff48e970b1412c82031e4a0e043a582e89e7f081c0748c77231206e416283851f020ba23a5c2890cf21a047a28f3f057a11cc3a55189840e424476b82591e4a03a48c3c38722ed461623987dca307079c1bf518181d2424402482a103720d3404e517f870a45de0ec81f2a2e70af433c8f44a2931a0479f513985d244de32282aea1ef0d9406750bb858a079c8834ff5854202747c2c6431fb1385e0f38e169f030a943694f79871a0f8278ec661019d0d3632186d2840f081c78e834d04aa3d9a7b9c77d0ca93d360a6802d07d53bbe1cb83ce9d570cbc19486a49c2f0b4c7fa4da18b7a18d268fc7170dfd322e31c86348ddb0e4c28283d7891e0faa1a6c34d040e3c747398f4d1916347c15d82051f023aac0e4819f01aa3e147779177006a42cc14483d71b4243240268e1701fe08bc2f290bb1ee63e0c20286ed00c50f7e395817c87af0aec102819f006a45dc06a81c900d203e48bc871d0dbe1f741ef83d71c2d1bb606a86ec87af11ac1c591771916452483783d7021a042c8018f7887bf11ac1c583df100d3e1614791389f033d347398d1f1f02368410282bb1916093c777804d0642066c0db90f721653e061c181d9040a0aec07c81a11f0205a40ab8f831c2e0c7c0a885071f0a0744398834b226d3e0615d8205034242cc144824f1dde0e0c0ec8c8b1f02385c18f874f02a20d1c0158019021a042c35b8231216f17743524f8181f201a40e78f81216e3e0a7c0c03501a645cc84a8f80a2e7101c8b9513b8dea1c5c390913b00c542ce01a80d3216545f6177834ea2f710ec04251718aee139a7c3c4e11fed0d3603782071e3a39cc7a68205057601a48888eab0392036c8bb91711f0203ac1278eef22f60d3470b805503c6) (q (ReplayFast.packedGroup 6 0x94c1c08d66a46f48dc4188061116548de0128017024e02cc1999195017a01bc0389237212e07d491c923b02ee056c6a6523b80c2238291ccd3b1962067c69e50518d66414284bc2f1105621041818177212d48de0128017024e02f405981f5246d14b6254852d099548de1788333246e0c0c3b287bd229a48d490b883ea46f20ac91ac53503d61b246b94f59876609942078f58a46719043218639124a23f449792318b6609942078620a45f12ac29a811b099648b6181922b8ece1efa872c06f004a005c03890e5037948a6259856ca44f1b440e05195817a46526a8c06f00e239246a881a319c1388e71182aea44b1914156522384ca0d5430e92218ff21dda90fc7e50ba148761119164a43701bc039807119c6392c0d18d52a43316cc2e9521780ea01c490ac4b90b1a15ba7fac07500e63fd2909c7730ed5484603780711c9a33940d18d54a41f01d4038920d897215b285fc03500c642fc401520ba2060c4a904c6b70d9533b60d1819d19d9481e32f868299ff068467f5205859208441225203858647da900c04b013947fe2479002a3fb1dc41a751fb842e086435251f98d4a08641af51f7841209128fac2010dbd47ce2f683e4a3e303fc84151ef885610c42b99110a3db01b423b87dca3d7078c194814aa3d303a414d809ca3cf077c1ad8190a3cb03b40ec80cea3c703b48f0c1db019d477e24883f0a3bb0b0414c91db841609fa8ecc1d9058a0e141bf51c580aa47128ebc4b911cd47562d985d6a3a7014477751d1a36e033c038835ea39f10dc21a8cc0a39b0cfc3654d999b320f828e5ccc902c232c28e4c6370c7a10a28e3c15702d2386a8e2c0590a391a1e24886dc862f03bc0738cc6861f0c3c34383168c0314141cf86dd0c020fb28e1c035086e02128e0c54d082146fe026812ca37b181c12551bb858a0dfa8dcc0df08da420a8adc04322b546de03982cb019d46d680b85230c7a18c238ac405098e1c5403151b3821e0d642c6876e8e2b1c54090445988b2191404e51b180a200c28d7c6c30d4946b6170864b2357024415651a9856a080c1458268a34f142c8c9c1dd0212054a8c6c505230f123c1f850fb891243ea6a5cd491a9614146a2518583be0d6c165837ea3030d6c81342a5854a03a404e51778af6025c0e251658b62174a8a6c4a90a52132a8a3c7eb0fbd44763f085d2a22312e42b4413182060642095c131003204aa882c4b309c943ee1cd83eca1f3088414a50f18ba243863f187f687a718fc36943c9879200741e950cd81d60272859c767060141ae2b884b309cd3e9625984ea9f47062c0e14f178d8a1492675c4b109d124ae25884e6924f0f042f3492184f20d7a48cc5bd0c5d241e2b984210acd23de2ba88e7831615a2466c5c10b7e00c245fc4b30acd219e16e90f0904304740d4455584f218c21a9c2e30d05069e473906b10420194034806d00ce01ac46681a7124e197c36e857f03ce0d9c1b688bf06a61ddc3bc8fa50fa6154c48c85910ab6156481980cf19d603ac34141a792561a9c47381a70da510fe1778354834f24843fd87d300d201b421f89070aaa24642ba857310ce069c47b4921925642cc3098920887f2334835806900da01ac2b885770af2246447b8867034e3c5c31086dd0d121a2c2bf8367209222fa0d3c06900da019c3fe87fb0e721e9c0d385ab087d239e03680671f46190c3fd88f70f4e10fc24d88e6a18b082c14050b380da01ac7b0506b8d6a24aa7d2cfa50d4e24aa78bc06d00d6193432f8f169f4b1fe43698fa380da01ac32086391242249c7b0c5b30c413d1632286d29e2f187c493455589561552771c06f01ce033a764c5730ad93b1e1c983ea9d8743e42f84ea38096026a73fc04d046539de37e878a9ccb076c07791049ca713e440c90070285390638e86fa9c7f068c0414e238d5208ca707c5c30c5d374606b8439008242326d5c03b07f20f8c6ccc70700c535be6b78f7d080a3dc26b7c3f907fe3dda6adc58b1a8f12e42b34c8383ba04240c847318c96119a2b1c5631fa913c60ee814a864b040c0ea81ad03210a8e1c9851707ad08f606c80410876021a103c191032a04442b3405d840e08f402e8f1719060a8c751816302b636647078101049e3b8c02690c50e624392151c32519060e1c278824f1dc60a8c1a48e0f0d9205847b044f19b32055c70780ed1cfd017611e805d047a46342788e5302d6058c0ad8e771ab643246e84c778bda196a278d18d040e08f4278868118ed343e2e5911c98ef0aec102806b058a095468780b7038e078c0f38d4702b6388c7a28c769a8f0b140358dab1d6231de855838118ed343e12a8d0f1a8e35bc8648fa51d6216847d04d6f84aa39946b7815b1c76168471f4d6f858a0aec102806b1b563ac485583810ea209b41a5837f0cf234da6a3c2551a1e351c08090c9219a3ac40b68fa29a8f0aec0358e651a8e42ac3ec8d6f02b61b6c32b8e409adf0aec03590ab0fb21b6c32b8ec89a8f45340ad86db20d5343e6b78d4720de343c8b94dab9d8611c47634d6f9ade059c0b18eb09adf35bc0b58daa9a8f42cc6f181631a8d42ce0ab815b1add422e2e686a498ef1d4463b506b9c7611cc7204fc381da41ac0da8047054a026c0988fbb8aee3d7e35586d29ea701bc0e14f459c7611c471f4e9d819207ea6c6c5790da534de35f86dc89e3) (ReplayFast.packedGroup 6 0xe147b6425f80ba01e434283db105e465412f923520c60f6442e425f8d0a02f4059825f03ea098c340838884c7098c42a885b109a00a400b80270c2621941e782310762161e1118f0284c7215403a806f0052005c24d88570c26190c1e7846284bf01e434283db105e465405e80b3004a005c12f81f50252211c0bb8ce104c50f6606080bd00e224442cc886e84bf1a141ed919500de00a400b921710f2240446e83d911e602041d683cb04bd0f662b983d884bf3364691830d1a15017603c80c1016601d40378029002e01c42bf805d246a485c2b5817510f2217448085730796129447988dd01020eb424d8d2e80bb01e44178685232a02f405980750052009400b807304be161c02e8861122224748318da1120607d4094884111c20f3c48b81eb02320ec46b5405d87b601d4038807300ba02f40598025002e153433a81f50252211c426884f1049211e038806f199e3544908830d243634ea33ac0bd016601c4831885d107e07d40f5889f1c9a0c3472445878d6a02f4059807300e2185c131858720c621e442e883f03ea09940bb81eb1c95161e1ed80bd0166009400b80710b0e21340bb81f50252209c920889f061a35422c3c2650afe02f4059807303ea1b7433b859f0b463a92131c0bd0166009400b887b1222418c0fa812919e9097e670825f0af615e434286b50d9615fc1ed882f232a030403a8029002e01cc01380710c26184411883ed0dba193433c8389036e150429284a704c622044858847123a017444a88930a9a046c6a742638052005c1e882f10b0e19d413189088ceb01d4039826310fe23e47ac892284c70bc435885b504c5161e48b891b0b661ac4131c23f1d85097e35a857f0d4e19d4369417580ea01c42ba856a80f701ec66d843519b101ee21b84391c5d01e603c84ef0d0a030405e86b50d9601ec2cc86dd02ea1a9c2bc902e82eb13bc2a0407d8af60f6203dc06f004a005c03892350aea492203cc4ef018202f403d8599105e1a148ca80b3005201c41ed83eb03ea214443e8137113e01e42c0886080f3074403a806f00ca01cc0bb817510f6161c0f58dd919a2378c6f0825f04c601e403e839120ed227e6e5816b1b8921f62c0884090a301c4428887521de210243ac1371c4e05ac6f4486f82ee214673d8dd5061a39a241dcd2b19ba0c3468943db817e01fe013824280f720bc342919500ea01c491a86b500fe15ac2b6857f094e0f6443786cb07b20304059807500de00a400b8073094a0f2c03d885b11e22364040849b1a3234bc13283af248901ee1ec852710761ed403d87c111aa184482d88f887b301d40378029002e184c1e784610cfa119a03fc573246a00a400b83cb018202cc25286d1105e4654037886f00fe216c47888d90102184c24d8905075e34ba03fc029002e0f2c039802700f6235430988fb11ea08c4132885080f713bc06080b300de0194014801700e6009c03883eb094a0f2c03d88550102184c47182310766088c681407b875a126c7408e2f1eb63ec469781cf01fe097c13183d907b601fc03d907690df13bc06080bf0052005c013887710ea184c308887d07a2090c43f83f310e60ecc11f83dd1e5d20ee41d914c905f1a148ca88af105e229c91a88a310de00a400b8073004e3384455861304ca22a444f88a1879e08c4428c3b104463b7a417c6a7018202f42a588a510a220bc2bc90630da6166435a86758cea1b72417c8a510a221bc45180c1016600a400b882f113e33c42bd88a1094a0f2c24d83ad1c5e057c7c84cf18d4e01bc03881c30da6045444587bb0ff2184c31c8643115222ac91888a0914b02f40598025002e01c40cd8177114a418c451882f03ea04a40f581191a9922962a5886f018202f403a806f002e01cc01380710b3222942c08e6f19e2099414788ab231e398247dcff511f5338631c8ff4999f3394667830d19c14936404924b8f7a1322924c12d0385491e32086d2a48b242c6d08904a48715ec2324d559ad235540cf8cbea483213441380bd016601c40fa81eb1c9948fe2e9923d8fca1d8a91dc06f00e60b8c912520f85da045c1814dc985da0c0a6e3c06f00e215d40e1920f022a453445c4d53822a070a434c7d92155213e03a807300e2213c6d0886904ca37246a981551c95213e4278289002e009c038823510ca089c6a78e4702aa371a91bcd61033e32da90dc1a31b89224e110822311253596111921899eb218448e826519e91a16342834499eb01cc90d8cf5033e06846b24cf5a43601bc0398cbb033a33d2342c685070643926b3c5b304ca1872446c40f0a9d222e29a90528d0b02fc01382430d0a22346b39235004a005c09380b3066602f4445882b106221040bb923703ea354291bc24f2131222e08b8061111522364468d679ace209284bc2f120a1359e0308854911b1a1491a8333111a359c84b8830a46b01d403892298ae248a26b3c025002e049c05f8027048602cc05e81f51acd22364178061113d1a160128017024e20ec342882f10a2228c91a80bd016607d241dd237111a20ac08e883a911b046408b888ca46f2094427811b10b51a163428025002e049c05f8027048602f4059885b03ea20ec6b3c1eb1acd1a160128017024e02fc0138243066648dc4298825109e0bc4181875d0eca1da43de83831ace0bc40ad816d06261a142654d679ac6)))) (q (q (ReplayFast.packedGroup 6 0x211642286b51a25223e00a801f107234640968d030a62223a41cc05700aa381c0ad8e9e905b1ad44858ccf00ae015400a8021105a20e47038613046634ac76d815b1d3e34be1c382571e3d34ae4148057002a00841198843044a3b6a41cc01f002a342c681812d1072346602b805502c205a469f491385da08942d891650d6241c2447c015004208cc02b8055107a223c489822502c237aa416cccf0d6a20b467accf51a27340c685cd0b0a6214e446d4d0b906a14bc41e4d0380b20154258852099eb211441cc8390a6620d2422c5350a72235a416c90b199e211402a8e43067a00540108253049e3e24787838704663b2c307815b105921164858845199e1a9c06380c31a0633d419e805900aa007c00a86b70a4212c40968d491a1618444164d0b80aa058c6f3838704a6471a681c33d018e030c05a805900aa007c00a84a50cfa1844416815702b6340c35b852109623f6c09681f51ae5340e35380c7018633d66788598908b333c4228fc500ae3d2412986811f15211602a8cf51c8a015402b8e0904a61a0470e482d908a20b267ac05919ea13dc7df805700b23cf412986811efd33d602a8ccf00b2147402b8d031e9233d47044d038d6a1b741298679199e015402c851d1f16387467ac16110791c8e391816b02b6058c6a147238e4635a40af8d3c8e47055c0b38ddc82870904391814299e3031c05a84a50ae6447a66ec4df0da5334605a80c7094a204c88f4ccf8d92242a422c23f108928ae22986d293670a6417449238aea1b4a296c11b21521d943de852c923b48ac854491b8c9608c248bc05900aa38840ad8eae9223211441a83dd1079242e4428057002a0084309823312163c9c1278efa92170054010861304661a04484c90500ae3c6412b8ed0920b094c1278ee8910b221c1b5888506720cd44144885905a0cec442488790660cec443490380b2094c7b249018d5e1f1c82d48fb8c2608ca47cc11b229923d637b878f07fa0f84002806291e71a7c351821a91e30774285814c91c715d40e248dd871a0fdc1f048d9825a049c460c57909c922f600e8023005200bc7e984e891773ff41f648b989220fb245bc5c30c6d22d62ff91f69167032c05d81fa915f1134455c395085122a607c81a102f9229e15c80d70e15229683082429147104c32a87d90f3d22862a68180913f074c855489b897622661d186a4912b15942914893836204c2448c5730832356a440c1cf01fe06740aa90ce8ea709a47b9875290d321a432a487f878e01342f3487d90f21a9243dc1030edd21e62468627074610aa43bc7f90c351f463fc87d090eb1fcc3ae487390e621d449f811b145521d608b811d136521ce4b389eb02322b4a438c055029a0094067486f80ae091401380ce90cb0bc40bb903e90c3199442ec6bb0db9216e25888578d8a1a92182c3b1099e1eec3df87e50ece175c345830490ab0ec4429c5b30ba1214625c856721f61492427c3af0ba121360ec91b6908f1a2426548418da207040df8047013920fe2108466907716c42e8843d10631e9c3f3482f8b7a09cc31848278d8a146a412c5b321e2186a3edc5b30f9b1f7c3f9861a8b5b192c04b82ac8b0f012c05043db9e420fe479142619e263c9430c8f2c84bf08742e941758b6601f62e98079a1661fa2032d23b00bb0174462805d10e2226c34280c100ea01bc0328029002e01cc013807107b601e430888c10c26338445e823111660fb44618223047e3b5c76a8d011d9a3964768847507ba09840e780ff067201ee069908280f31a147f5805d0d0a0f6c44d9195018202cc014801700f622e483188b704be22cc03e88b50796129403c407b8a4e017444d9195018202f4037802900e213bc359858702ea01ec45b92350af2166445983eb038638e427083f91c6505d62bf858102ea22ea03dc4a9104a07a4037807109fa1f0c3e287b70f9a1f6c6e384cb099216b445d8115074e12547e781c300f615ec45a482580de01c40de81c1022a15e42ba88b7117612a48a685810f6a1f0427e458789de017444d8685232a030405e80b30b0e48d445d8599106207d42c088748b0f01748ca825f916e214c05e80b300de009400b8071106207d409481192471017641782f100ea01bc039805d1106097c3559235123e098c47e8ce1125e09942078d1701020d3c43687770af21b4c3fc923284c715dc355834c84bf0174487825f0b0e220c417868500ea01bc321826308ca15cc2bd891f10da05dc4128ce1125d2096178807300e20994736859f2091098e32182628ceb226408e886c8b0f01d403884a709563b2448f4263910602fc03a8073004e1a0433b8633125e0994121807304c61834496823f1e26096c788426391de243c4418029002e01cc01388a11249097e8ca8685105e017447e890f018202fc0598029002e009c47783cb094a090c03cc49b075a3ccc717830d1f2101763429195105e0f6c03c805d04be098c014801700fa0f2c06080b3094a009c33a887711b223c424d8613120a08c41d785868ceb1a148ca882f07b601e402e825f04c600a400b807d079619d441388d50c2620941d988e2904f184c41283ad076223d2412c017004e184c11888931dea37cc1868ed28ceb209c030887287b3088c2ec4263818202f4037807300e248d42bc9063038221e42cc883b107e224419b8f57051a) (ReplayFast.packedGroup 6 0x39867ab8f1b00b23dcc7408e61080e3dfe1298f7a9cc301647308e809ee7015c1ff83fd1e8e094c7c44f1b9ee60ffc78d4f7380b2015c7b98c75223d3dce7ab805904a635bc64488389e370fe478d911e9eaf3d5c3408f6d80b23db46dd84071b713db61ff83fd1b813d6e02c8f599eb20ffc1fe8fa89eb33e6c2038f989eaf3b548ce4f49994e101464d4f43994a100c64d4f3da47a176278dced719413c4616a8253199d3b5e01180150d561aa41e74ed5803e0054355812c9da73acc1fe8eae9d773ae41fe8eba9d4b1aa43238fd89cdb39bc1278e6c9d03016402b8f3b1cf7101c79c4e6d9e12101c7834e6999ba152248bc9170a9139262bb891092371a7c34c8520922f137c88f4911803e0054096490d986a20a402b89171236243486c854909be244472483f91cd2093c7994e499052152426f8e4900b239b46a58ebe9cdb20a42a484df1cd31aac88f4e498d5620a488f805900aa392471a491192362434414854909be1aac61a80211cd20fe448888290a92137c3558059223e3c1a734c91b121a20a42a484df0d56436461a8e6d12362434414854909be1aac7344e6da23e3c0a734c0211223437473f490d921a0ffc1fc891b186a20a402b80211cd224a44888e6d18f639be2f28e7e9cdb3edc33b8fb89cd3015c010860d1cfe31ee63d824f04ae3d1c3408f1e98f73b6c78782530d023bca488c3ff07f2031c05a80570bda31ec7a38f351bc61292486c8291cd214cc297890d12222452734cc3500b2015c7de8f3b0d0239861298f7c9c93056c424491b986a246c7244e4b8aee24aa724c05700b2362c6dc8d9f8d02094c6cf491b986a008c00a802107f20ffc7228e1f1b6a370472584dd1c920f34730891b1b01398602b824f1b1d394606180b503f5392602b8d8f0bca3922725c3f91c8a387c6da80571b1e38cc724c24f1b01391601180150d561aa41e78c329c3f031c05a84a50d02015c6f18d8904a636726d3c447223d245e61a80c7016a016448b8dad1b5230c425283f91b4e378e229911e922f245c6f18c350a72387c64a8cd11f51387e41480590a9213843558cd11c71245e41480551bc614e448b83f91c8a15242708e1f02b63ab2722ce2502b63ad271ccf991c6f0fe47c84e33804600547a14e0980b2015c7918681120530d6414805907fa30d42038dc51f36382486c8da89c130ff402c8c3500aa38846a6c1571bc520b60d1882c99d333a472881a119f533a60d1819d19d130d66a68c35080e0ff4414805900aa151c71b8dbb1b7b055c4244d4d986a100c20383fd1052030c05a80591a9a07d40db8547194e3ecc369864300b2015c79d8023002a0f342f2824f1e11353661a840707fa20a402c85470b563b0261ac403080e0ff4414805900aa378c61a8d4b1a9a4364715815b1d71352e06180b5218135163549246986b378c201840707fa20a406180b500b201546a58e1d03ea30d40ab8c411c6e38ac2a484d31c1130d61fe8de300aa101c6a58e1d018602d40fa882900b235146de8c351b7613fc2a48e099c1215e4713c5e10da5352e0b1815b1a95387602c80551bc2055c6b64e098d56030c05a8023002a07d42bc84eb1be71b4c32183cc9bd715cc6814de9884218ba6f1c8291091371e325809708d134be1c884109a3f073c8f84d038186007c7ec819292231af46814843844a429241cc6d3106f008c00a86430bc20f32416c0851a3e0482414c0c3016a20b441c88290d92210c4888d2f03f60ff436486a700b2245c6e288371aa313743694d2f80b2008c00a8dc71b89244641488869087231c414c8390d9234bc41c805900ae00540108d510a7a18443098911108620a411982251dee095476a4ddd88660f426ecc03b00c60edc3c186f29bab16c42e84dcb85c60e226e2c3fd08063e326a8cd2f105a016402b8023002a20d41fe84030c260f3c79782551f19246e48d86d2906f126c32188369a5f0dac6974d4580b234ee1fe84031b6134be41c86c9105a016402a8d2f1a760ff42018d5102ce057c6a284e11c55354602c80551c423e340ab84e11b5134ee41c8d2f0a7a1b2435380c70186015400a8021113a236c09b86131a76389c2cc85710da619fc11989089a5f20b4697861310721b240118015079e354444e823f0c2223926a8c05907fa100c7c68d5102be016402a8e2b07fa34ea6a8c023002a371a697c8390d9220b4353805700aa008c00f80151a5e13bc6e28dcb02ce057c69f8dff02520f2c6a88fd89b97015c01180151e42371e30983ce9b8b037c06180b500b2015c02a84030076227419c8dfd1e46056c0ab846f071a3a646c383e103ea06d43c5819b1a121bf48bd4dab9cee02126a8c023002a17841e74d3b86722272697c5411071344e3d9849e99eb192436948399a7620d43098d5119ea015c00a80211fd608cc68988391a5e3b6a689c24f04a6344c1c38ef29ab7046c2674d519a7633d441a80c3016a07ec00a80211072093c47d8d129a7733d4416805900ae005401083fd1e76093c3098d3a9a9b016402a83fd1c6e056c7604d3b84663c2267ac6b519e934ae27b8dea9a330e346d54ccf80b2015c447ced504ae3c6a422c6b71a0520ce294853311b501e603c9164905b20b44198613105a030c05a81fb0d6a333c00a80210466223c422824f1a2701546fc815b1d29242e12981691af1)) (q (ReplayFast.packedGroup 6 0x34761fc8cef223e0fe4677912d107934361fe8055018e02d402b8023002a129441e8e05079a17941278df699f715ec0e24cef80aa3b5c61f483d80aa0fe41fe8e2e904720f441186c91b7a20ca667c6ab19131a9c2a44c758aee13aa629c4ab0991312e37d839123e930d62b281929457072c0709082922308b42f3490989861a92481c1a3033a33ba41ec83302ae0314481857f09f2471441e49039a9a20ca42fca2b09492166011801508b62162411c0c507fa016402b80150042208c7ad8e3919263c9c12782531df63da471985e509ba462c1184823818a0fe402b8e450046005476b88370d0224242f28a2b0799207e1e583cd09ba389a1d5c44b0da5099e0e984f90279031602c8267018a37147048f98818b099c40f82671066015402c8e2102ae03dc06283ab10463e740e98c8f018602d41c2883703f2066c42f813d09de35440118015079e218e309853e90bf099c02c8833006e0154710815701ee015c791871f20e6048412784c51c663bda411c26700b238247cc857f18690eae02c8267191e03146688f5884cf031406380b500b2099c1d5882310be3df420389111ef5217e41183ab1b5a094c74048398bca08ca411c3ab018a099c667880f9dae008c00a8e330bca13746f943ab818a20cc08a80c3016a01641d5823b0d923fdc0fa85470af220e21d5c05919a21aac7fb8f4884cf0e1c728423b8476101c2028fb084773ecc2018fbc818b20cc02c805704763abc74d83ab1d52031413382a1101d099e02c8c53016a005404c809d0af64672062c05900ae3a6c01b8cfb01a6031413386ff01060a241d4880f849e3a421d4c015004208b2133c0c500b201546f080f700ae3a6c08a8e1d006e1c5c12781211d22131471986811d72100c75f40c580b233ec02a8de101ee00dc0cd8ce9003e030c0c8834b018a02d402c838123ce3a84868805700b23a6c10282bb01a6019c011801504ce1d343a886e50e06093c4018e9108660ea488b8eb8875708ec02b805904a63a6a11dc23b0756016402b8e49101d207e02c805712063c8a1d5ce49075608ec41980591f320e0408a881f018a02d4174864500b2329436486d30af2152240fc059194a031405a8023002a3ef433f840505d21b4c7d891770af20f2a1d5c3ab1066058c41143ab847620cc02c80570336068c1d58f391a66207c848824f1e0d207e02c8057101f3dfc79c43ab803e066c061883308060eac0c981a30476016405a8057002a203c7408d0d1e5e026c22e805900ae217c63a86d2901f20cc061819b003e100c1d58193080e068c02c881f1a5a309469a885f233a203a42fc023002a15cc42cc4dd079520b62b98464903f08ec40f80b5002a026c04c864b0186007c0c9857300b211347a186d2903f02d400a809b0132192c061801f032615cc6dd845e875706740cd8059016a00546258ce91cfa36dc04d423b8476072c02a80590392373c02a80591882031c05a84a50cfa37ac88f423b9066058c06d8037018e030c05a8059003e129433e843310be322441686d30aee15ec2b98453032633a440f885910c60eac11d86ff1b621a04407c2531a3908ee01b805900aa094c11d86811c2908ee39080f7101e08ec372486380b234b473e91431b6120b608a805900aa1aa43678ed71882326c61281c501ee068c41683b110c5322606380b50cfa129402c84570da61a041298c8890bf031c05a84a500b220cc02b8c7510be3434678c457223d217e02a805900ae380407b8c75018e02d425284330cfa058c06d8037034636c441686ff098a1c8489d88071e7613bc29f88290b021b4c678857b10bd333e7888059199e39861278eec9c93168461a4db1834636c270fc06b040a1b8a6d8c0d50109367e01e81a10241337601e80d51059245e34f84ea921b15dc41cc4b109d520ce419805900ae387c6d8840310723c8c6c58f3918ea245a41cc8391c3e20cc70480591c92367a41cc90d1b62100c70f8839106601646dc8f43003e005466e812c921b36c42018e1f1cc2243402c867d1b7139866d884031072016433e8e38921b20cc48686c90afe016402a85491cc2151a736c291010d36c670f8839121a01647c68db100b23ec46a585a11d7536c602c88391c3e3e344198e491b6139a615b90889c3f0ff41fc883900b2015c70f8e391c8b3c8434082531ec5387e419883907f20ff472286431c3e3b543648e689c933b5448bc6c9122d39161fe83f9107220cc48680551c8a387c76a8e490d92151426f8061107a13e488f8e2e9c930ff441c80c7016a01642528e389c8b0ff41fc88391c92387e7228e1f1b693926486857f07fa0fe441c883300b201547248f910d921524730c4d50d7a1492724c0c7016a12926ddced70da536de22d912c907320e476b8833004600547fb84dd1a8a37ca6d6c0c7016a24462528ed7106e28aa41cced7122220e26d4c7bf0ece0c22685cda907fa36b2488c83300b2137468589111b51342e0118015106613741e5857b08a6007c1fe812f1b5923fe351869d0a4920ce4198e61121a15fc8e280c7016a129422988ff1a1601646dd83f91b6d23fe7308833018e02d472484a490673984486857f238a01640108f6d1cde3a044198fbd080639b47d9483380b201544198405080e3ec471a84e309ea23fa737c3ff00ae00841fc83fd1f6e3d1c737824f1e1d) (q (ReplayFast.packedGroup 6 0x16d431087f70ec20cd46e451e584ba38647bf840b06ce2e7c55a8b7923ca047450851e597323d841d987f70ff61ee43d384cf0b4a10f28ebc7e30ba13ec62408fb0a39313040c78568a38b08948b2483b893620ea7b9c481085521f608e8f728abb1a9c35a91610dba0d5c2ae887c908f1ef442351bd893610f28d5c3b320413efe1cd848908553dfe2ba8ed583163dfa6e0c4471c3243c47df807506ee0de41ba91ab0176128424b9077238a1a7435e8ab503f200641af919306823b546e04e19888e15cc36986a9237a38640c69161083201d41bb88d1235547161bc91c50326125c34e835e9f7f0b8c15582ad1f7e113c88084310d2e00b41af91c783be064a8e2c86723560b4c34151bd8ae6106403a86d305c646b434a82ab055a15a404a818d06c6033c0108232a357219c8d580cea34719dc36e4ea1816e3a826f9cdf30a39462e35e86a4a21b10c424084689daf3b5c5054ff780ea1394273839522193a860c980bb005a10c242fc7f70fc6214a223cea110be462c2238ff71709463e065814aa317111c8c7918aa08f0474823518f88163fdc430918f0d5a1af435f9195973e42765c98b9d17162c04255909ca31f09c4878849708620d5c1bc83a107460e5435291d10d9e02442518468a3173fdc55a517b805a45de00e812ca287007411950f1804643c2896c4bb0061445e1a48c5ea1e3031c21850ef8d221b72870c6b70a35415682a917ca1bb1ef43f3485fa19e0b2c143802f0862032c250835310bd433e24682cd219d436635d860aa19f0a1c0178430a1831a7c34c851aa16707740848192a13b3f3c17685b52079424634684caa08f3f3c823914c934714d44d1489b874200b435386b70a4a226c179814a9fef1a9c35a86dd091a10c41d083a31fed423601882fb211312f435250778d6a125a81fd041092d24de08e811b126d404e5058b8d15f62e1c08e83351b923f147e74ff78d6a0d5c3524ff581ca1b826e0c5471f961c8c4c88dc1126d3f163b087ce888f09d4138807505c63efc2188023072a3f147fa844722521a0a7fac469094643da7e2c2e31f7e01d404890f69f7f12847d8c48d0d053a867508097083201d47df8fc50ae63ec27e2c1851f8a3f7616582869faf10fc82a90a49f8b0084105886705613efe2b9818b1f633f742b44f8d8ffe1fdc3104f8b8416179a7c4c3b120453a8675085731eff15a47bec6950da53dce3b38dc89edb08ac2f34f5b83aa033a7abd0e10ba53d263d582b09daf07ac4cb4dc1823a37025f5cbeb0a5e2eca750c35b1dae3a827a1c5330a522d8278dc5330a522aea788c21105920a1a76bc0b9016e0a1c01581909dab040c0974ebb8a6614a45e049a38a6614a44d14ea188323a8275cc1d503f13aa610582329d4301d416591e703be007c0674dc38d521b4a6e0cd731b8216846e14e9b83aa07d2451c4791145180628486009d23014488b4e238d9a388a47ac0df11e9229e03388a690770ebc41d4e8183ce46ca729c1d31ca539b623990128dd7037c37548338c7e20ca6cfc0f91b3d00fe01f8e6c920b095448248a183a2228241fc573107d216e355885a88b303ac22c4e7d88fa47ca737c0d922f539a616291e49c7f00f471f4e6181b2468a40ec4791039206e23a881a9caf0af484e481782c6205a40ac035102938062b88e009a5b01446964c4588da311261ac1e1186936c601e8db09b8f15ec6e3482f8c7e20ba728c1d7029923c608488f09c930b448de4e458aea475a278c10909e11cb6075872c8e7b039c39e480381a6200a48cc63b1231208e2fb8822908b14f4422456383c2158a71cc2c91fad38ce216842b09660e5427548e7885a10ac01783a111ce0a12716c6d10dba1a6c1ad85689c431b4470ec18b1c3315a4351835e9c2b385404e80a1017638042164e15803a011c7d2842e9c27124c16680ce9c130b2c1404e05844e0a52700c18b1a0537fe10482429bef08942e94df3904e448a6f5c2c30491379601580190465377e0808019005a374e1e78e4b0799373e10482469b9b47243184dbd8d460cc26ddc0eb013d36b635e84b90b1a146a6a6c58d222134de026812e99ff0ecc8ea4903920633fc72b4d35957e2ecc08e8a1a9a672fdc1d98be69a5b0a6468ec5e51a1b082c1184d03896615a2677c1e10261336e06c847321193366352839719a3171c0184c4b87263f7a622c38f086a10424eec5f91171223e44782531cc1217e69b837e883f18f42e4841f0c5d216642c89d5044a277242cc221044627aa41ec01d072a236241bc1010636052a419c2790555208e34c86930d3e41841618244903f012c04c480f82be3522126c40108760104237838d0a6223743c587830a6a0ed2062c0c7016a01540628823049a0ffc1fc83fd188a38c4721883710bd093641180c51066031c05a8023002a0fe4677824d094a207c41e424d87f20ff412680c3016a01542bd880f03ea3792407ccef00aa33442298dde849b0fe4677911f07f233bc1fe805500ae20f4702880f233a37dc1268e189067015441180c51066015c01b83f907fa33bc68688591896447c702919d04a63862625c43319de015402b86d10ae6340c6258453088e37fc66c8dcd1c5a1a0403384751cd2384a625c5770866015c02a883d1c0a336c6e9844b1c66019c6d880f91c76312c6fb48599a1a347442c84571079) (ReplayFast.packedGroup 6 0x2e4c4ce8b01171629bc19b8581044e3bf26fbc42f085a0e541d1802d091a1204065840b032643c4322835f0d06097414c85e7173216cc6fb8f60a1e300bc7045047805a007409350418b8e1a92704ce0906bd40de13184469eff190c8a749eb86ce27aa5bdc7610fc60c1c5bd85d69ebf2734750c2ed022e0cdc81b81a89c2b15c425984e520d60e54565c04f079921de320887693d7111c4f58641122127ae22389eb156a2e6470a857114de190c20590410c9a2b2a70ac4471c02284422384b30ae238048e48b990b6627ac55a840b16f229bc040822708820e9c70a84eb03ee267409381eb113633ca5c0c6c10d492dee1d3811509d527ae3228447122315c47af489b8ae212cc3fdc051009a13aa223c9eb088e0d9c5c1455d8c822442223c367088e43c482389eb0aba21843218f7f0862405c2058ea10c9a0de444d8b810b6a186c3fd87d316fa3f3c5bd4ea18c863dfc7504447888e43c6823855d213b41dc216504786ce411a7c5cf8b05010d4e320842d085e120424683531221417e3228352a08f27ac5c2503f885a41dc5cf49eb93d60d9c2ae9017081640fc353907706f210c4216889b0c863f645598b911712411c507503f93d647c2809c3b110aa492c3f34ed587663b52527c4a917f927ae2ae89eb06ce293c223842d20ee404a527c641149d404e4f5836720260dd4430855d081610b424b86ad0d7a4272809c613249d27ae1ba855d202e102c8ca864306ce27ac35386b520ee3f6436e8379086219341d083a30d4a0bac44d903f202616cc30d8df78fee1f8c6fb503f90c2102c5558aaf15622a4c55684a91f9e16cc358903c93d715741ba901713d61af424b8379086200b41d0924893d7493c2ae9195088e0d9c1ba8861081640fc750864d160227ac5ce503f8c863dfa750c431005e190c87880750dba0ddc1bc869d0d220a040678fd91d420d7a6e0c57b20bd111e321855d21e201d46e0844706f240fc43351958aba10b483b8367156a102c1ba84970d7a0d9c356907710c24652929c2430c15494608d84ca9f1717047c552338956475e29983b1099137062bd8dc09c5b01441e74e2187662fa68eb87bb0991111e6e084470b59293e4888f7f086127be05d80cd05d1239e1128ed48e73039c04c455d8aba1b3436886430e7248b48f947398aba190c32086450da21b342058861245a0d9c4738e2113de283c5f48c110e722a424f7ca4f13dd38862ae86450c86239c36883670d9a48b49198a1091cf1b4471088e7091a38b2919c55d0da20d9c3668643245a1904322840b246629bc5cc873916f149260a58524a467190c320864514a22b349248ae6a45b1ad483b86dd085621e41d0856906b21a928f2d22d099d3b5608e91f523a9370e08d8ad7a3ca1f9a4ecc3b310a51f361d985d08abb1f342b98dc30f9a15cc56b836713b24104326855d08162dfc5c18a63159716cc1138aca95af27643e6857320821934430855d0816292456b8ad50b6a186c3fb87e31daa370c5694ed590c2487456a49d98f9a15cc6e189d893d70bb42da86b10c361fdc3ff84a9171527663e685731daa0d9c2ae9233141e15cc820864d1daa0d9c20589eb24a216cc30d87f70fc6495442a89d8a4a33b5450549eb90c2102c4f589d524a227b2919c7cd06ce157420592532466495a92cc7630fca459292bc57322c22e7a919c573208219341ba9161023a2e642d9861b0fee1d845379233160149561139218a083410436e52538ae6458492752518b66186c3fb87e32439493e1b38ab4a48b031446b524185da0c02848c6c306613d5e08d893896ef42441834ae5a45a23e2565cf570c35226635a86dc8f9b15741b388770f9a22645c1836706ea2dfc5318af514cb089c4ebc2ed13ae1d8c502c3350601275e2d99240913315741b388770f9a2aa243bc91124891f362ae889906ce21dc5328a0f11320d9c2058a0b1422275c50285b30d6a089c36e8cff0c9a1f32532c89906ce278a44cc575113240fc473487786ce21842ae840b159621dc5bb8a6d172e2e6c1d98227010216c4220c4411062175a39cc3b301021ce243bc55d159604741b383751f7e102c57288770766475c3b187bb099e1334293868d095236b4183822714c921de2d98b7915e6298435a82ed044e1b74183864d10ee1d8a8ebc7e510a52b961b3855d159604745b98a690102066c7bf842b005e00b400e8235014204bc1108cb695970d9c430840b249e293e5658a4f15ca2ba41d980810b62475a927c40b155e2a9c1d98a450102491a924c0810766491e220883110a549167bf842a9c3b012405048998aea3872410c3a111311ce608e84410f461ea43dc8739099a208425381730ad149063f285d2979718445e54911805e00744884f7f819a02ec7bf5239810211028ebc44123ae1e8a919c22705da0c1a7bfc2e91f6124461d18395122138661e585e691f7012404d455d80ea38647bf855d246645842af835f05f248e483b842b0046007443388fb055548e605b80cb0856007404d88fb055d48ce8f98f7f06ea0d9c55a8a1110c204745808b9d05da1ac411f833524370c448818dc8a42348f418351f58fce1fa43b387bd060e1a3426651e58f7a133a2aece1923ca15748f9c3671709479670c855d23ca47c61b38b9ea3cb47943068f7f08160d9c12e8ab506ea284408e8b9d1602))))) (q (q (q (ReplayFast.packedGroup 6 0xfb296fc50d0a061a9296dc4b92569241612b8904a5a3121c25252a785ee00c294bc485094949e61688244a4e749e495392729e371b1425e82f70d492b3e78d8acf0a5e2ae2921c0972485268e4d19296920b241478c52cb956a0cec4ce52bd82923c5a95dc105020e1a9295bc57b0e614ad62ba8566a553042c2905295811a0702941c4c10ad14a0611f8f26a4ef023415652758cbe18c287bc6a912450d8e1b190f6a4db023417082ac9c5f3cf41804e2b9c5e0ff471552558a42466428d524b831615b2908ca8f044e2baa905c3a524b547e676e8eff0c323be28f9c39307dd186e2d9861aa31f103c5ee48eb818a23aa71dc3b31c750c1608d830490bf097442f4297a5a20a5a774c4a91c4138ee1d88bac9c1312ac2568bec9c03031446348cb8af2139a17cc8cb05f13366531830099a3089c90891d497234a748c74b89a0660e222e2c6c10d4a17146684b7f877613aa5b7c6c119b11546346855095ff15fc93b4af5a4962ad2559c64308d10be61b391f305f22e62465c2f906ce29bc17c837506ce2ad45cf8b01044e0bb490c88cb0fd12aa6822928094cb1dfc37d48f78b2a1b7242fc85f25ad232e3b3924b06012326359924c85f30d9c8f982f906ea4b3c464927b25be2992464d1f305f20dd457d8aaf05da4b3c5b98b97170e23245c6840f172216d43088b9491930be48f98b8711ee2d9496792b50af20dd457d88cb1192062c2598e010ada16447df842b132e38241bb8611003a04dc5ca92a924d923de8f982f9155e0dd457d8b7f11ee2e3495f899695274a0c2214a65971a4adc5bf4a63a47a475203ec6b50d960ccc03e42f994c629941ba91f325be0be4554926b1c120de45498a6d15fe266c5598b8924aa089c17681370d66482c1804a938b662dbc2078af515252e4635984ad25b52bd6117833f24ae089477c4a9392b62a4c5558aa515ea04dc24d88611c762dc6242859896df2bcc5b78aa70d6612b4176911325752aa65b88af914ce2e445568b63044e16cc17683af0bae1fa43b38301066e265217cd1f314c6299435383750af21b4c35a854b031612cc700856d23f216442058fbf0856385435082f906ee1b6c00e9253046a092c364867f15522bd492b822517073ba41298ed095eb2a9441d8ab09553299495e8aa694cb298c2bc909c8ddf1bbc3ef4a6391ee298c9679295259649d42558a6491ef4b3c47b4a65a2ee38845ae4a639706298c1ba8af514ca2aa2970c2ed0d661ffa96fc6b70af212c429e90e109ce013c1e68123072627ac8cc85208f2f1e5c3f352dd8a7a24aa704d193029e00ac17d8e08a5b740f47e75275a4ea2d8a96cc57921c1386e0ab8e1aa5af16cc30e52d5844e0a549689218a3f347e470452d3852a4b463ac87e8a59f1a9c7c252cd844e05d2965c533259314d44c647298ebe1ca2963c23f0be11f1609b86b3095a160485e87c509f94b162458598a5871f4430d52c1805e130a95fc2ed066e48ba95ec37516e22bcc93d82ed16de1acc95d898f0eba04dc19b876906254aee4c78a6115e60cdc95cc22724814ade5b98b6525122e5a95acb7309362d9294acb6900c2266a93ac061132945de2999012a2671ad48e648f7831615d493a929511ee15b470485910b260bec215917722654ace74983f2a52b006c0159294a3e7184c8f952b1875a4792957c1bf03824ab6023812ca55712a49265297a52e2ebc29889a0a553433473281c0a54f14e45dc52a581961292951c64d0afe2262950c10d029d4a7e25d918aa53b122c216529b89761a9294cc40b074e117a94bc52f0a7226c294ac12d24fd28161768221140949d60c5857524e94a4e93f92918096070a947c57f0c36193444c4ae582362b9293ac6a30982382400d9274a3e747cc945c5751a894a1e245842aa50b0eb481152778c9a1b72445c11b1115493e36f8781076d47ce92783751d4a47cc93b8367172549de8a7928b24ee49e42559287081e4a14946c36716d54a1e1768bd515220eb426487bf0ece0884180833713a549de2558b29162249dc943528b86ce2de28f9d14f23e54a26255840f0a664a161d6849b25094a1e1d6849b081e4a16264843d25071e943dd52818956154293fc1bf0386039c04e527d803600bc1e551af8d5216ec8d7527b8b1a391293cc53524e549de2998b10a4eb04b49315273935214cc4dc5271818a20d2444c0c511113aee75d89b90a622fb2937cf2904a63daa936c3dd1c6949ae21692698916123444c52678a8e1392932d26512ba14c455d52658a7214bc4b15263a26607640df52618962462a92fc0b3017a07ec872525d8176166292dc2f905f600c27a9c0711ea546e603691b8a4af0cec19a8970a4ab2bfc19b899aa31f405c216918f0a49492e19a8b00a26706fc89981c2a21b4434233522d85820a028e4c0cd0b3146561ca842aa29f15e46a250f184420c0245dc5c10b7622ea870c4b10a7a139281fc20f0459354e03b8d52a06f191c2f34efd80620be466c4df7872a10ba4f5c4b113d513ee27d87c58f8a1f3a1a1cdf7206e0d0c1b3903e9bef111c2b886ab1bee3bf284ec64322c13bf61b38b9f06870d0c2238efd04c6427277ec343088e1aac2b88df7869a48b24f5c53d21c10d0e1b38ab513d640dc217842d06ea125c35e83670d3a007401784470d5637dc2bc86d30c8a19041a182351732) (ReplayFast.packedGroup 6 0x4eae249848b1c1d2ba625c92fa954308fc178831094d729ac5cd8265166929365268aa104ca2ba29d4c6d105593ec62bc8fb0a74f12c449584e5274b013c80a46ef895616cc1d985d1081e1bba9cdc04f09c940ee81084a920752236256888c9eab013c0934e4d8b863d5254cd39b1532068472653a38892011c86653a18af213aa9cfc65d1c1d4e7636781bea737068c54c5399859e090a727c2cd050d357e24183f099f315dc2764ce799ce06840ce8cf899cf339c0d18e4e99cb33946614d599992357c0cf8d7299ef355c0cf8d6a99cb35b40cf8d58953333dc0ce8ce494af08841118ae69487290c54c822114ad290e1128223148523a630c88e880ff01fc06753978072018a189c16d06254e5601a808281ff03fc09e539381fe05f29c8d1fb04fd4e3e24588aaa71b47ec813538b9c2a15b29c4c39108ea0f8a9c3c03500c54e160868152a70702044aa537d80324df29c0c2f106a14dfe0f28150a6c3014401883bf26c14df601683cca6f700bc01682fd072d05560aa815d197d4de63c38704859308441648242a62f042498b537789120e6c1f953758962147a9b9c395250d1ede31d87b6a6e31914155536f88423b229b6c101029d4dae1688248a6d3078c0a85367823a37229b2c5711a994d8e236849ea6c3014411a535f8d3e15a42b683a3250d4d762ba9160a6631af436e858d2343122c2144fb19fa61392330cfb10cc218ba84fc4a3213d457625e8520a10b014468d4df98b1a4b6a6f0ce650906146a072c1d500e203bc842404581ca127a009c38f008a004a6a5c1b10325340e8308246925317fc7f148f9806e03e40ce80db02fa4cc403148dd88de13dc46e48db88ea0e441f048d781f207240be48c7880a10e48d048b1850609fc10c862e915b042461a4715806e1c5241ac1d322b91ede2de86308f2b15c468147738f6e1e5200ac885002a031446d431382b637e200ac4fd00b201546f08015062620a47f5857f0dba352c4568d4b1052031449485a10ee604dc41a477380aa19dc72143138ee637849af83128ee714c44244313802a37841858055068a389200acde1002a22249388137105215fc2c086b3018a0bb4189876b0ee61edc47c88d711be15c4259856902e6429c4588367118d4d6e43590a89be33724435d22b2299005642488971bc2150c09b830b002a015c02a8345049e37f200ac13710d615e435586d30616015400a8021068a37c42f182329bc30314700836b113924a602c80551bce13e476048d18b861552456c4f509e616746f044fd915a1ad446844af81ee12bc27e49159e8a0be2456c8ad0d6a225a456c6b526b61af402b8055122a4d744948dfd0d7e22b49afc137109124a6494836b115924a611f86bb12514d7635f834490d7212406180b500aa007c00a886b024e07d40f581171a794d6e35a86bf066a22b29acc4b90b1a14929abcf2309f23caa9aac6a10d320cc29a9c2ef0dcd4d468a385f2a69f197c48c45558c7e155293cc60724f123d623788f4a56f05549a74f558c723d52925c097256d433e2ba924a924f18ac86740d78c8e249a01fc0d7007d20fe31e883e9c7f035471f52838aea4a0a882c571220944ee0808e50907b0e8441e490b82b244ea231c24f1215118623186d108c14d3e0e593049b33100c01d8062900f056c47a83fd200a201c00780011b31347e0348d1ea1ab1ad486a534d87ba3e6a9a5c11d21514d2621a8ecaa68f417481a90a88b0719a42c1504b89560464265904b20b94d1616391e2a6870dbc1b680ce9b5f203c6d781571c494d06025804f037938e63188e390c154cfe037807508cd4cf603880750ad94cee0a3852126734bd428f5337828e0cc299acfab09f23e6a999d2a725cd4cc683c86f2a65f12ac266532d896612dc3b746678cba199c1434e9d81723a72995c1d50edd04b6027812c9c33170470c532989760e9294dc6c525354c7615782b105ba0a1a983c663263a1a0a149c26505252dbe2588b6ea1130994976887590ea18727b5c3bf096a13aa7aac65d0c613d4636090889dcf01c4039835e9c33190470c4d219eaa3dac1468d289a3701d49834d079a0e3d44690828f1de5341e683828b0522346a683cd07051a3b9a993d2a710ad4c9605980bf05d14a0e0c4928290af12e442b53238aba10c2990c55d08554c7e2a48826a63b0b041638630a6370b0413f531984ca0d3a952c0b725494c5e0ee814ca0eb032483a4e6f808239ba98ac20b05094c4e19c833b15354c461b08344901f059c407530f817203342528682a61b19042de930b8cf218c2984c1df0edd463e1328fd69f072ff48c78c049e833d041298f82a60f0e540185301872a3ec42144e19803600bc70c4d49a60235cc0ad8d48a60b03dc09e530385c60ac2980c15702c6379a7bbcf3504a63dda97fc3451b954bf630c8268a5f70e8421452f98662078c0a6520b8d461a8490552f7859e091297ac48f07d9060e0c181bf03ae044a95ac4f91a3d3dee20e845e9eeb3dd41fc8f7a9c1315d426081891c123ff6943856c9c1315d495a8569085606247fe4a4f9c12293c5f74185830a15a2979cfb108594bc636192a70d494bbe01b8062914718644514b8381ee072c8414905920a2e0a976c22121494bae19892e9821a1a92973c6c521114b9631a866304fd4a9e17a92a6a283012c8a052e38196)) (q (ReplayFast.packedGroup 6 0x10cc36786a705c60a240cd81c1102a307c60e8c490f5e1d0c12a8c210cf244f41a08c2d184a325e1858e569893168424f8c2b08d607846244c2f8d5631346308c1b193220540cd81a3185e31fe027812e9267309c35486ab054231840258933188f0e549eb4933984e0a8463082e3189a326400986ab18ca311c03180371265311e23686a90d561be43d9849f08660f22613c68105c600ec63f8c270542319c2018c9900c61bd437c87af188e42546324c4785c60a8464c8c670536004c32287b30b4231ac2458c47192e10cc24f84730db631b264bc693261610b2623c54b0aca325c6234c998d4e326264bc1c90d5623e49568c2e984f0b8c3408c7f00760e9c00986cf0d5619142348c971852306c2018299192a388c03186f90f6616846158cab0926425461384290a96159460b81c1039223e469b8c14a12b10d49b14cab8d2630b43188473250e127c21a8c26992f004c35486a705c60a2464b840307f2185433c8c67195e32942f48299190a393415e88a39f7e228c6554c9780761a9c64b8c67047a1bfc37a8063193305ac88b4c9780761aac64a8063102a1bcc0cd81a30dfa34dc11e8c36992b1aac0b191bf186131fe3538c4f86924b2c62748a3871e10e44514c498d520b94322886721e630e603792c3055d24ce0968c2e80271a9c17183490d4e0b8c96589330032007c01282e50026219c61c80df01b6034c6498c4f184212840da809a9873007c012801310ce11ac4998101187a040c62481cf00d203d436786970d560b9416e82e303f6313c0ad812b03820a6c1af8c7f06fe19a41858c99057a1d6a009c0cb1266040461e81031892073c3548de518be03d40168019003e009436786ab0d2a079c7348c970ad204ac62480690d9e1aa4355819b03820a6c04b8c7f07a210a41018c8d1922004c2a6907f02f924ce00f80250d2e1a5417282dd1266044c61c81df019d30e64998c9505c61a9c96583490d52379462f86811926037c07a802d003200ac35582dd079e30e2499cc950d4e0b8c1a486a91bca4b2c62f8c31021224cc0eb90949267312435486ab189e4e740ce8873044a24ca84ac2e305ca07ea64ac2e30d4e4b2c1a48c31004a0b9416e815702c630f462788b30e9530ee0eb9094987311ac35486a705aa19e430a8c3918761bc49cb824f1b320ff463985ff193530ee35386a90c2a11ac348871d0f32093c61d8c951953123c24b4c958bd21a4c3489253061604ec055865898fb1aa43538bcf044a2b1261dc5e9194631f468c85ff195130e62f48c3b0bfe093c61c4af58d4e0d0457a8c9498631a9c1a492cb1861506e1a48c70a16b42d424f54198d521aac1578e231c59505e9029203055d388e017801d1c454f2602593c8a82b1b3c35486ab079201442328395079d504e24a84691846326c7df8803086e3272a08c6ab025607cc1a492cb189e058c618540f801e0f82516c941145a046c4f6540d83c2156c0ca540b81d6115c94b54098d4a0d5c31a5407821e0642a02c1772091500e2258559271d50062588b80a7ff191c9ff4ce384ca01d4037807300e2020468b8ce3081e05dc4614d59920635629ffc57707824cfa9fec2ef245d44de0378073226d4b0e00b80270465153e20792c30a9d4fee147828d1af14fe63258fd8916f01d403988b6a46f02042214e4780de01cc9fc82ac9a9f48dc6a74cf399e6391c0d08d60a7f301bc00b8073004e192411982a8a237030405e92350a7a1662674d2ed22360a4a672cce919c94fde05f80bd00ba0dfa9fac4e1079d4fce3b890a6a1fb206487e88a0a7cb12e42b753c5805e00b417e53c38c8a458248bc5770782245c06b50418d7641027b6c07300ea3682620c649078e3db2419c2791066225e15780e9013521262e0822901ad19d62c6868e86d34814411863085ff225c0b386a712da0bfc08a86cf188207149e180e9273a05cc42486a9139a19d4965833527ca0d841b482c51316033c85387750fc648644e985d90d4e1aa44e686ab13721b3c36683a7076626bc20d845ea787225c353833307124b2a620c6a7278a046c08e8944912f31049e186ab0d4e2b6436686830cea25b408c89f125961a9c44b81f103de160a9e1c6a70d564f0c19d89b8a78719d49e1811b023a1a443538849128a26740f893cb26854f0e35386ab27862fb29f8c3fd18c54fbe4ab93ed92ee047449a53eb883618ba9f4c6ab0a894f9e0288232827b03dc0e9813c98831a9c1c292ca987f0b8c1174c3b9876310461f80df1a314f9635389809dcf1a5c0138073002e01bc7738e2300b9310e2b28fee9877310c3408c3aa7c7319c3408c5ca7c31a2c18053df8d4e1aac93953dd80a208cc9edc02f079d1c1e38388da8ba341c42e853d981220ac23c0c7890f014f5e22683d0a7ab115475153d381b2236c21b8daaa7a31bf404253cf81be36629e6c11d14414f2e2ca8496a7931aa4355913ca78f25b411389cca78b1a9c3558ad91372045c518490f9462046c4f84675822a1b3c35386ab1ea619d448753c395be046c4e053c193a2046c57553bf917214929dec2ef277709941aa52c78d624b1a9dcc08d056136363558d8c93af08944eb53b785da05d29d9c60b27660c9c35253b58a0a3fea9d9c2cf11494ec61d0856108614ebe1ff8f06a2c7006c8b153ad8aee0f042725333a66600c29a2c4932689) (q (ReplayFast.packedGroup 6 0x32ec0358209196e32c415a82cf09f2332c0f381ff0bd2305461880210426331409c8cc701e2095c65e42138176084410985c7005e4104619c5611b9a4ec2010ccb7196213e466581ff004e008406784850916331c6628139872200e486f86eb0f1604e43714c318bf613bc01783f3198613e4451c6db19950ad61088cbb041232dc277802f004e008415e8ccd056a385c66584f91986181c1f9c49107e50ad615e8ccd056a32f42fd88a2985f0ad415e8cbd199a03c424390ec985b1a046634c2b8586480c1248753196d30a6236838f0825309e74983ec828719e465e4009800e00240a14c25999a11f423f84791986332c6628e4d0b1a405a611c10b25d1228e0788cc70172093c65c8c2311460912611c24f197202e46128cc318460912612c0ed196a056c0e5806b01e2331c06883fd100e13e49cb8ccb0de21f7415e8c20984700bc05d83ec91473054236846f08e233146618ccb11464dda610c6db1999180e1678c150056043c30186a525ce1b04125460380560b3c3018244983f185c143415586160c741958cb102aa41f260dc2b7057632f487a8cba98330e6c7ef475384b2093c65f83231971199e1cb91b08ca707940a64625857a1d4a0aed2050592015c18e832b0c4a32fc0ae8cb08c4b1c943ec82c9240a17a4108837303ce3c4466586670c2e333423f865282bb1894361830b1832077c0ec8cb3196a057483e4c19a1e64eac24b4c17861632ec8c28cb29533159480b4a4984ae32da0bfc1c7153232d43a7802d01ea042c0848a4902a232cc65e84ef03a2332c80e850707063cdc6618cc90db602e405d831707f633341bf858d069607dc0cd92630af610a466288db0f161e443c690790fb21ebc0bf8657081e39b254cc1c909e232ca02dc47d0bda01ac15f83e304a61e2c3c8878d197a1d1c72b830b00b62924385405b81b6016c65a8e1f01ea1d3a524c4f11966072462a8cb49083190c420470d819e160c386849693b70fe41fe8fb693ab12c49df494d95323552499cd7d1b2e0a2c6ce49318a12140435248a38a1e1454830474382c205a40b68d3c8dc3319c630843b1835111e223828f0516335a223ccd3051a37ba1e8cb851422047455a4325864a0f444ed811b13a90f4608b811914910c964a68931023a251a0c2c57503090a868e78db482cf059c6df8439198d059e21d84351989008e35482090465004e0118c7d0025008e00986a705c61a0401182591831008e00982e307fa1a9c3548615049e096401185ff0692323a011c6a72835004e35486a70c8a008c1508167092a004c201867912661852009c02305c60c940b3802305420a6471186a925861d0c00982e505ba0b8c14483d10dc210ec35384468dc3037c35386ab217e200c3828349259646fc37043d181be1aa435386ab00a20f4421990bf10061c141a492cb025a1b8661887b302ae127c61e846b0e95059e01182a105321914a0c81668d2b034c85f416782ce0a8414c80230d9e1aa435386450c2a1a0433c85e91c9a24cc6148c8508d232bc1fc82bd114632920b3c02302ce1a04614416785c6004c3a182a10d2a0a240698167217d1a5635386ab06924b2c8df8c311926055c61d8c3c82cf008c1718167064b1a9c1a492cb1841059e219802305420a64711874300261a9c1718289182e059c1928439088f0d249658c8c864b1a9c1a492cb1921059e36786a70d561a54943842f1ee61b84223856903360c9440a8c3702ce30661a48c92982f0a64349864526151b862159287085e032c22381910ad10a8617180c78d4e0d249658c5e80470a8460c8023018e100c9e48c60818f008c60c8c1705420a6c35486ab0c8a031c04980970cf244f43708c60818f008c60c8c1705420a6c32280c7012a012c63086790dc3316c349863118da3efc2398c6508bf0e3c60f40c78046016460c8495182e0a8414d8c5b00d61d0c36786a90d560b9416e8645013610cc33c913d18da117c23982bd09121b840e38ee2804719e401140c3808e04ba011cc190542318c1fe846f182e0a6c62d8c6d0046030c63286190722031c2198c1d983a127a063c6a90d560f22061c04b0d521aac623402385420a6c62d8c6d0c8a1a4c3188c1918c60ff42378495182e01bc3a186a705ca0b741718c61071a307c6328c230046015c06180c718b210ac2f68dc728223462611d0ef0916478a60fc435212a186460ec7ad0f36104a60cc2a105aa4f8a60bc2a105aa037c9f1474385ba0b8c3a180db01a631348588c188e871aa435386450d02309c3a186790c2a305c1508c6118ce4f249f84c178d9e1aa43558289126631846338c6d0792101c1fe843308ca31a463193b50bfe44f46358c59057e306c0198cdb039a3132499c6cf0d260a2414c94150c62327c2348c8119460ff415e8c9b282617fc7df86fb18e632743a4820525f91d0e613868100261aa435582dd05c60a243a18c67193e315c858829900a232546148e231bba42fa3a1cc270d02004c35582e3051224cc617874318a2308c64a88150336068c69b8c328e870a6471186cf0d521a9c35582e30c8a01441e88465189e1aa40288233041207fc01086ab0532388c1e8843300260b8c1448c950e8634dc85f8c1f183a305415d803700c61bc437c87490f6609a42d0849f1892185c61580ad182e3fe42a588f88e871aa43558e2307a2) (ReplayFast.packedGroup 6 0xfb4129805e8007000c663802d07da0fac00f80250066196c07885c721e63092001c02d07da17a41f580a90072037c1008ccb0a0a332440c813f2396101c65e8725200a180c3a386f71972018c0018240903300b41f5820119961414054813f200a472c37b881918a1080606f802d07da17a41f584bd09de02a4658803901ea30540e98471213601a40048cb31972043c100481981ba36644948cc08c0700ac019865b0586180a09fc0a9196203d42778505239604fa32dc2c5015232c401c80f5005a007c0128033182a033c06880ed196a056c0e5875b00d232cc303c10f0222400a301c931199a181c122458983f632d20c0c0df185902a60548181058a32f20c0c0a904a60b3c65c417f8b1202c2054c0a9021a042c0168c1502fe400c661417f804a007c01980a9019e03443018cb9021232cc034803901ea00b40bf8ccd0bda094c23e8cbd1cd203c465a8cc704aa072465f80b121561bac8b9907f0fb233141a581810a96196c30b843082ff1b6c0bf8cca8f43189c40c417f8cee167c66340a98c0632e4084810b02fe02a41298cbd04aa32fc1af9172882b122c662417f81be313466340a988d6180c65c8039015209540bf8cbe815311ac3018cb9021232cc0348039182a02c4855870b0e2241fc3ec878d0f4202a46668415091212046618cc70bda20141c68cc11142185c32a48a181ea00b4015828705020d2c0c0854b085e192c1d54415821232cc034803908d6180c65c80b120fe1c443d080a9199a1c2c3c680f50056331420a828706962284665848f090a330c66385ed21bd10566628ccd08d601a401c87110f4242ac3ec8617123210542a68ccb091e31dc661441588d600b400c8417082a0e3c21983cd198102a623580f500561244249848d1986332c662854d11420e440544819886210ac2b985688c131b543524605803e009401980d101be033c2438cc68c070cac60d42018c0a182435240a9882e0d2c60f4039807202a466640ab8056091201cc20100720acc015864d0156091431c8e0e815700e4159802b0486080415e8cbb0c5a0ae465e8603198600e405780ab014a0acc07a802b182a0c2c17b832b065a0c743528cb1197e130412285e902be346409d8cc1200a3f8469686f7198e32dc1fe93968c07080401c8c150c0633146178819199930be016802b1c92181c31382f7185d206615980390056090c3018cc50912080415e8cbb0c5a00b460a82f725ce0faa301c20100720acc015840b18fa0bdc19588190c06333415e8cbb204e18fc70782448c0700b430383f3097a180c0894c2fa5ce0fca40ccc7d00720cac17b802d004a00cc40c8cc7185e120c65d835b022612f41f54819815631f401c832b19620c2c07a831d197e057c09d90050dee0cb417b840b0056206493c8ccc9033080401c80190056193415e82b9123232ec65e8279103208d461d4c7d80720acc60dc02b0485080601c82b30056090c01c80a9199a0af465d83751e2102a601c82b3005643fa01cccb9057e33344518cb9056e32f40128039003e39a465a8c1b0b42331a01cccb9057e33342468cc50922330c1c8849319960aec65d82b7197a02a415980f5005619bc140828705320d2c1ad8cb719660804450872f00721b9260dc2bf199a00cc2438c1a985f30bc15d8cb88c531b5c31486a48faf1b7434c862e8b131f5c2c44c7391320d1a636c48d0c4e47ba62ac0ab02ff0c7c0bf4c4f80660532615c619197524c6239847d08f2331c6618cc500ea203240cc0df182a3664660839700c60ff42038cc31992208c2ff893107dd1d4e12c8cb682d711bc06f8d1902d6056c65f8cb10a0e0c7c9bf45c7858e428a15ac0db02da018a108c211039a32d40e38033229108461fe80df08fa0af403580b10e2240143c982b5042217b465c8deb061630ac65884f9281e20d2108c06b057a11f415a80df21561d1c388879307fa00cc10883e5196213bc6158cb9192e054215ac0df0e221e4c1fe80330bd208441f28cb109de05340a882f7021a1d4c8d78de5196d071e1c285a11969050e15e92fc80bf17fc65c40338066313c66380df056a330c02f8cb90196101c2018cc919823f8c76386ed0bf213bc2858ccb199a32c462a85c7057e347c0a14033989e331c0198471103100ce01980690287077c65940338066333402f8cb904a6050a019cc4f198e037c15a8cc300be32e40e380cb0b8e0afc38586f5049e36640318cb7198200cc00083930bca0fac89e83cd09de392c8418c6b8a1632c2632ccbd18c319e466642b598c20ad2631c3f51ef1318663084f9103131866278cc703b232d423780e3100d315623d8c551985315e1298cbc98ab11fc23b8ccd198a0e6c4ee4c5184a632e2627c05f1972094c6244c4d81ba31263408cbc988f47ec1434c3d8bfe091261dc039196d017e2e3805e986f1c9c3c983e4986311f4666405f8192017c8fb824902bb32dc12c831d197d017e15a85fb199a17fc661847d02ba017c40cc1e71995057605b80c904860b241048cb704ae32f489c8259197e095c1c08cbc80bf330c27c8ccd0bd2071c06580b70616050439390050f2623d440c821107ce331c662805f07f20e2c005800f0eb6330415c82bd088a32f465d815d0855171e2e381d91969171e0ad82b583c632c2109cc2d1979084627c83e482730c2c12140218422)))) (q (q (ReplayFast.packedGroup 6 0x32e424f91cf1a5a080201cc16b00720b4465c403982d609746618189198e016c66290df0f161e6c0d3803300ae208c161807f007243b431b8361199a01c415e8619103632cc3758179118505ae12e805b198a330c66383fd034e00cc0b58cb9104600e4876863711d233320b5c18921be1e2c84782050cf233340a182c521a1016e0d3803300ea43b465c8cc3049e32dc02d82e3075240ca02dc679199a331c33f8c150da6093c65b81c7197608446658255197e11bc1fe80df031200cca018cc1071a346402d91cb02d616220e3c2c11365069e661818908d6069c3688213048219e43408ccd198e071c65c94170c1a0c5c662848b10b90c5e1fe80df0066437c3c687af212a127c6608433079213742bc8cc903f2169c65a41c7851211ac1278cb7053232ec1088205038d0906171821393de0b4465c8213196e096412042d184aa09061c08cbe8427480c306822e838f189466586190829069e60a919c831330b40d381891972071c16082e9053208061278cb6838f037c0d38679199a062465c85ed198617a487d8cc508f201b415f8cbb040a071c66083931fc60fbc97a89ef19960a240a1859b0ea2332444f8c6a838f11e4201845e834f062465c85e90cf21a0416f8ccd198e17b46618033034e123c0e38cca834f0164067802907d906262f48138830f4184122418185721c2a0aec003189d04fe23783f5215904e66f5920302b9044687d8e89073e19f431740a98b7a179a02fc39313b900e616885fb10dd007e1618243065632c418e8cbf02be007c66182450bd200cc2fd8ccd1262060468c401f858630f2005c63f056100260e691ec8007305401680031986017c659810f02220024235847d08f611d46668ccb198a159421886270c11002602f8cb3015232c401c80f5003e00940198009199604fc0c38189199a080424980cf0016331c18b910f196a32f40ad8a2a80170624666813919720024665801f004a002c65a934518ad002e0c380091996002c09f8003198602a44038cb0831300246658187001604fc02f8cb30006330c0548cb1003e062465e910f198e069c4038cb4834f061c0048ccb003e017c6598189197a443c663813f027232e401c8003198617b401291e3070a0ff424589ef1cfa093c6628791196e1f6414c8c2b0ca9062609c8c50830f04e42e38cb8827f0024665818701be0374663813f1979061e0548cb109de04e465c80091996017c659801f004a061c0e58cb50312094c65e91e3070a22ca0c4c0b9019a3fbc1b681891d71061e09c8cb90b8e069c10081871999069e09c8cb90006330c0048ccb00721c443be81a70db6196466641a78bda30820c3c003198604e465c85ed0c9a0024665805f196600b4035806d034e32ec662848b0aca10c431690d882730b3c02f8cb3022200b400c801f004a00ac60a8243048a17dc97840ab8916310a005c01f004a00cc06880df019e121466340098056002465c82cf0272002465c82cf015232c40e98003198613e402f8cb30222043c01c80f50056305441a87270f2602ac84d806b00da002c65d8cc507ce0d6c2f48f11049618b419686a4815700ac05585e9048900261098253197a000c6618187199a17b416280a91962074c27c803901ea02ac004909a8427094c65e81870afe02a4658830b061a32fc1c08c72830f094c65e80a91962074c0018cc309f2017c659803901ea00cc16386050402426c109830b196a0e14076837f030e07ca100c05f196600b4015806b00da32ec1008cc48427094c65e82c70c0a02a465881d30006330c27c803901ea056c8414201891a18ac143818f0861017e02f8201199a02a465880690006330c01c801f004a00cc16386050426033c07680f1196a331c0ad846f256a228a109c201199a02a465881cf00d2000c661803908d6123424984870e2233146658cc70f260e4427c83fd07c1017e65e805f18a1080602f8cb918ae0b140018cc300be32e42f680a9196203d400f80250066080410980d101be037405580cf198e32f41868485090232fc6658cc50702455487e4213815232c402f8cb90006330c23e81cf007201a487442018006330c23e805f197217b40548cb1039e01a401c80f5061602ac85587110eb61d1c3c98241002201841f140ab8006330c0548cb101ea007c012803301a2037c0678cc7090a12046658e531989017e16780ab00560b3c02f8cbd04860c740aac25b197d017e01590af00d202a465881cf00720b3c02f800319861a04663846f01624014019815522fe32d202fc5e90006330c0548cb101ea007c012802b0066034406f80dd019e331c65e8485090242bc6658cc50616394a001c0a9196200b460a800303a6073c6658cb3091e181a001c0a91962000c1098cb9061a32fc100805f0bd20c2c01c802d0032007c0128033182a171c1298cbd101a0e04663837f01be1aec92d85f50bf21a946668111196601a438745c7858a315a109c5ff00bd080602f85ff0bf232e4666825308e6084a09fc01f004a42ea02fc02d07da000c18580a9196200e407a802b019a02ec235848f0912120c1258ccb198a331c65c81d300da037c1868cbf00be420c79b815b1969017e01684ef07dd000e001848f199602a4658846b03a6120c66380df01ea00e42448cc500da426c27a8cc909de1d6c0af90b9197d000e0018cbd005a) (ReplayFast.packedGroup 6 0x4e9c2904c6d899e48ac40d4c6ba4560c1a632c8510a0e320c8884c638cbe19d2630c69d0d2e1a8c62346878b2a1a1a4b5c10b029d065e0cb856c900b20144b5472583921c9262bc3a318d93156355940098a3076c0fd404588e60112330c6390cc1306e0158c1a989f11d46974c4d886a30a2624c46f18c52dfe2bb8b7e9887034c9c34c3d85c64dc246bc19d11ad30ee31c92749863191498148bf8ae222fa196c1b506590ea60d683a8985f1af49e54c2d8c724e7a0ccc1dd033130ae07593d4921703dc4854321809a0c82612c2f725d5308631c92e4983f191498e4c1b8032382260bc5731ef5305631c9306917716fc45d4b818906435a232cffb189611925b7c0e71d4505e62b281789587013482b40ff839e03fa550c28d272929ee0258395089a0f32524c5651ff128b6166862b2189276e34d8dbc847708ec1ff89da941f37147cc4a07933607ac50747978f2e3f224dac53d0732418a48ac575122926ce3228d8c92d74fe417c49318d660f742d8823f0be524ae2d885b9249d24a63588aa091f325ac0308ac291d3372c0f8934291a3164424b47518c8a0b8c3a89302918716c496348b58d92372a459c6130791228e1d991ab243e1eea2f7c5b10bdd228608e84ce913f4f6c11a486f823a0692434c5d3247a206a31bc5930c6e077c2b54207819e164433782070c6f1b443eb42078ad6159c103869f06ce0dd48c286368b1f163c0c248418da6502c15848398d4e1adc57486a48cc71384331465d809e4fd2223c65d088e335241bc5bb170120d69e28e9290471484080925482e304dc0b8481b85de0c1a40cca471296184c3088a79044a29ec19d811524b20c22167c331059e061a407c2cf0491202e74c815b1bf9201e2d887cc873312c449584e5009e0f3401683990726146c29081e5029620dc42d48058c7a3f62054c63b01511e46178880a8efb11bc24f475f80820ed49bc80848eb7089c3f0875f27c2174a3a9c52923551d4611782330c8a432a3a3cd0f19151ca628393168e4b058c47c47158a0e4dfa388c1170236281a387d0470b9a40b400d81268dd70bbc71745fb8bf64daa0cbc191032e07842b34663809e45ec1e7465d80ee111c6f682911c15196e74983ea8cab0b3c8c1462d81723fa2313cabf156e0ecc55c4625809e3bba30ec291051a3b32304ca2d0c12046408e89688c1326d408b8ad48c0f039c04f460588d215cc2188460814f1e2c37983e1014e018a301c4810851171e07c87148b1311dc8e04491816602f40fc445f820e44b221fc61d24420d3a20ac63f22c10f0e32289108753040c0ea8192865b039c195c047013505c608b833702e21ca46e443239d260fba18bc6110a8d0b4631e8de8840b08941028308858f1aec35a86148583108488542bf9ed2100c7b142bb8576095c1278e9685773a341298e8a856f19144204297852e174a147c63f04f20aba120c5772139084e32e88d08423198c78e4209878631d2102d23d0ba908061128174838f192c15841a789021124216418980ea122c8f0418183020a341478eeb08763bc20c0c18105223d2c21d8f4e83033b7c21d8ee482f30784962415d83c21dba010cdaf004205840b48d4282ab1aa467a413b823a247426741218e2e0482070c57924cd02d60b9843e815f0e9c10e91d4807318fc13c86348067192c921402182de203a00fc12b0e45001e0818d4a800b03840c040038c7a383a000c001000632e415b82bf18c9000e00080af000a0c740018753197d000600f8cbd04a632e400f8cbd0002001c524401f800200e405c803312623182003c209007202e412288b50bf630c46614003807202e410482450d8602d40598003182a0c741938cbf0cce096c660801f1979000601c80b50166000c60a80011972001418e8327065a32fc12d8259197a32dc104813b003e3302002c155196200e406880b9048609248348cb704ae32f407880ed0bfe331c65a8cc30042201a000c155196200e406880bb04a6093c12a8cbd196e32fc07880ed0702331c65a815b0396001c3ee870b0de21e346cc815d19820014000875b210608fc27788051d8e330a003c155196200e40768cb50396056c0358069182e001a0aec03901a202ec05a80b3000630546cc80631982101c1fe85e500a23324661913d0d923f8c7638393068e4a9c5b7413b8412199a003c03901e2331c0aa8cb101a201ac0038cbb027634b48028cc10dee36620aac03902aa03b465a80f1198e05742d38cc882bb00e40aa80ed196a03c4663815d0a0e16846654155997a314465e80030066052c191815482d710cc8b441398a0a016e2fc91de807300e402d8c5080ff014441c405b8072095c12d8cb7210232fa01cccbd0072016c65c85ff0271016e6248cc7197a00e402c803302d6016c239846d199a33141638075019d016e65e8c61197a05ac01c80590066016c6628075058a033a02dccbd0312016c65d82bb1892331c06f807f02d6016c65d820504aa32fc65e803900b2062401980ad058a0e04067867905d201d46668289198a1864312416b80b632ec15d8255197e312466380df197a00e40c4846b091e12242488ccb198a333403f8c5503a632c203fc61900d621a202dc255197e093c65b8cbd0702071a01cc681034e330c0c48033198e037c1fe846f00b6331486f878d0f5e00e465d807321da)) (q (ReplayFast.packedGroup 6 0x1cd448e4c7398e625ca657c61911d62d0c5a0861109562d1454f891306d62bb2475cb5f11d62cac5b18a0318e626324c2c5b105e21ac411f886525463b0a475c6190d4e10549fc8b2b16ca2d8c5528a5f044e0bbc4c685350956046c63592508c332ee400a8b6b082a190c30c8ebb185e23bc9a184a305ce32bc34146199792333430c8b49179e29fc56288eb044e2612666c4150c8615ec3698619179e29fc56282270a9208bc6344619977210545b58ccd17962d2430c8bc8999b005491d8ebb185e4d0c2518ccc8c3328840bb8ac5023a1862707c01524760b8c321865f0d06128c2509342999b417c657c6650c2932462058c2c97974fe40098ddd0b5a082c7ee8ba5802a4fe40098e470b5a1a4c34886430cbe19841398683213e1b7257fcc2d0c292616657881a8c33324482942938526486220acaff130a105430c8bab174a2cec5d08ba717960dac5814bcb895638e47098ccd0d62383a30ccaff130a105430c8bb3176e0dac58288e193ae2ae230ccaff130a105493583c917960dac00a8e1b1c3e2f1c2d986b511c20ecc3538b090c222f142e8823f1baa129c25487df1a062eec3f58f31185e4d0c96380b90c32311c78a4e1f87661bbc70f836b161d387e25585d11c3d2f2e5e18b43179a12ac2078bcb199a0dac5854ccd8b6a388a20ac0150d6a1a9c32f863919c222641b688e51c5e10541718ccd20be15f47328841281639fc6f28cbe930b26145ae429385261fa271dc52d156d38e63088ba89c5f0b2c4588907271926164c28b5e9c470bc435887ff1d0a1fdc947498595fe2d944c28b630dde2da270fc61117a1386e5a086ef168d26161d9865f00462264472825d130a387c3ef8e1b0ee245f455e4e1f876637542ec82251581386e12e87df0fce1dc43de917d0776314a4c2cb41168a12ac6ea87e70f7a133454f811b1309239688588e518752bfe57f8bac9c1f16cc3ff87751c1e18641a74e1385de2ada707c7ff0dce1fdc3ef92d724320974132821d187a29c2011c01510c2079c33286bb0c72170c6168e4d2756148c4838429236e436471c93b3003a0b9401190db0d052bfe5a48b6b179e185435d866510c20dac1b68e0f17922bfc5dc4e0f8c72170c61693ab0a46383c2144aff97aa16cc25583b310a62bfc3ef86ad0d7e1b9c1788b108ba316c417886b10ba1383e017925291d300544744825821641ba377c3b3081e1bbc951882495ff103c1d986ef15fe20926c2c3330a5a2afa6bcc02b2581241e34d92fb1a5a465a3a3c01526de063c48384210c720d6c3a386331c2e128c045882c9a1f02842c380490151332e35190ce997b2ee471d8bce9977176c3524c238d4a276e00a8d0e91d74f345dc4425884a081a472c5c92341237e65e8cba913b163435383830da63fac2b8854091131ad40c29156910f19b442e4885a6560712422c4f9199520a6080814c8b3f308c0a644fd87f23cca062c38d076901e6177807880b317b47d64057a3220be202acd85049e35e200ac88511d6031402b8055002a20a42bf859f13b6218444c8677113a4a044724055908a221c19e80c500b20154414801509fa15fc2929245113a222493884b9257e237a705c5711f49382670d8da49a8305a40b08d409c0305b415d4dfb849e37ea6f4c6491b19379e09b8de69bbb025c0e34dcd8146018a4edc05900ae01544ed8f16925724ac77b4845908a00526e3cef71da224ae2f68efe910f221c70045b78b6e24aa6dfc1f1252936f613e835e9b5f013c948435d8d4a0d749c84d9d84ca47f43ef4d99895a50126cbc2cb18c135f62058fce9aab15e42764d4fa2060c526a5cc9f0a41350e21b880299bf337c6a74cfd99fa06840cf8d7099fb00040ce8cfc99e701c47ad4cdf99e6068c0ce8cde85271d641494d3d89122ba47fd4d3781020002697c1bd05f21dba61bc8a1023a31aa0a0cc37028134b62b0848b25f5336e362852112361a8c66d4cf59fa613aa66dd29b2665335e26084bf006130de23e8c3698ff34dc63f85e699ab116c7514cd3807212342aa4ccd8c7e172c13b86309997312473b823c999301cc7094be383be0d64a034bd797522f5c1d88be28bab16c411285d4998f0d0c45f486f90de3fca662c4b90a3d330e2398ff499834fec00048e391c606f265fc1bd038a15d498448e391c6066265ec53113512b5e1d98ad70f9932ee4e0853917811dce9d58598881314ac8118773081132e62de861483e702ec06581f2996f1234455484f8b62213a65ac65b0c1532ce9d6869f01ad240629784ad0b022402642c5b1190932c6030899c9553089403e473582ee1cd49a5859d15521d72657d22b20a531ce0f5853520950eee1dd895d0a6625821ccc61307310eee29c853515710e6635b84b10a7a43846399063274e0e641dd9338995707840ca4ca3867e418a64fc6bd07261a1c1f64c9d80ee119a64cca03022e263264bc48d08513256016801d025d21be97a891a8e6b05dc399d34b206a21ba181c52325f6148205fc0bf254e0c0a2a8c051227d0c0e362907a834b069439a87330ec241142a8830299274d1c5f7491d923a414a648d3f30f69243e648890f0232045c56c4c919372251408e896c991f1a841674c8da80e40e40c84c8b85de0802642c22510d1320618d852098fb2abc19d899698ef12e42c68d4d0d7a320c28f4c738d6e) (q (ReplayFast.packedGroup 6 0x197c13c88e51131245631c8914995f166405d89ef0e19005600a8cf4993b00546644c87802a33ca63bc01519b531ce00a8cd69587005456140bf802a02fa0c4c0150311117e00a845e8b8b00542e24211802a0842636c015210d199e00a866698cb0054842470d802a1c3262bc01525e1233600a88cc97d300548464bd1802a4d825dbc0151f612ece00a934281cb00540724ba9802a37822c1c0150b052e8e00a920a9743005468d4b89802a4c9a1b1c01506c52c1600a92a695af00545c44ac1802a496a539c0151df9261600a8ff6909b005442648eb802a43ca473c01523c5238600a91b6919300548e8489d802a39a2433c01510cd222600a8ee290d300547324839802a385a404c015217518de00a91068c4f005481940cf802a033a018c0150061174600a8fd28adf197c13c84c08ab7197c2aa82790d421a64885835f02f21b72260c8e50db9109608e811912b910562e4929e830b0ecc4cf4181830210540c284250982156c5d98869157218445da85b1044a0bbc2a0807c8983005435a88d10d4e12e42c6921718c64d0c430836b016e13045d8856f0ae63efc2158525005a052a2adc185084a060420a88691012156c2b983c90c6e232440484150ab615cc4348185084a18440c08529111217443134637802a18442b986d10d6a234432f8ce106d622641b7836d2066092444e83890d9223ac4d183b31eed156e4048185084a060443486370c2220e430c88890ab62c1c5df89d71575156e4708a1d15822c3408e855a91c31abc2d884a911c20bbc112909291c316c45238a95243a0bc48384839830a06043088637101220e4464ca17177e2e8c1d988e7157520e62548637030a109440488690a52222441c8bd117522c342d983b305e22322444c54120b120e62e888088c6f061435391908c4f2b0450e86371751174625488690b621abc2e882ef122649341d98b028ba321a431385d1152920264c281848ab70cd49ad442596be060420a81850d6a234435384250ae6156c25c858d18c619d443084c10ade315c7df842b1072149401691ea8ab72d8420a818503022d9421285730792238400a85730da21ad446886a70cbe338444c85930aae156c2ac910b0c5e4e348db85af10ce1a0c86b80eb16c214a45ae8a030766339c56b4425830210542128b6510d210540c28889101218445b085290952190c3538b6916ce16cc5f483a7167a297c1328223243a1f7c3f487f30eb2188414a840b193920265b288891011238629484a911c22d72260c1df03221304646488996ca21a40c08415040e2d842948b5d14062a9431bc3b3023a08946364181882a061435388690aea4f0c31b8a7317662d7c9678c65079222245d08bb70a8209947f58381223e08dc55c822f03024b5231bc185082a15d49e188690c6e4b3c63283c911122c14639854113463fac63b88eb046e2efc1d982651eb931de29486a71fd623ac1c1911f07663af42d58fb698e74b3c5388a7d14ea12a42948e20960b10540c28637259e22244c2c98510d122262c68b048c6f061420a8b650c6e4b3c2ba86b50d4e202425c858d0cea37e4430888910f23aac428480996ba2d845b48f431dd118de20a8869030a15d45b293c318c60b1c3088b5d154a2d845b38f4307660bbc25486af0b6249320c2cbb9082a06142b98637084a10540c28637040e2dac4348bcf17822f545108ac5095216cc177811d229a1ed437386b306d62c4231bc01516d6061432184150ae63f6c369933d0d22234431b858d1bf24d0c430841d21f6128c0f8808f1b8236b432e81c48c6f10540c2857316d6190c3698c65179621a475d853f179e2f545628a7f04ca089c643931518d110962c688611761081e00a86430cbe338421082c1084a0b1c31b827310ce413410342c78c86197c21082c1059622c20c2cbb9082a2dac0c282c7101212e435e858d10c20dbc5d886cf191a15bc7df85491b592026163880916d50b1e0c28b6b0792105432f863919c2318c2128ebb0a7e0b1c5e28bad197a29fc51080811a612f166dd809f01d21a0a163c01518c6338431c865f20be4a9486b84a501d62e246189081058e1854305d39f0b863fec305418596d610542ba8bc509721af42c6886106d64a0c0c2814b10a12f1620a8b6b18ca20264348bcf06d62f045ea8bc5162212a42d987bd05e21acc4044c65802a15d432f863919c24644348869311a21b7431793430aca0b9c0f8939d1b7e07049d18682884b005406680bb019610925e2cbad0ea62f025d8c6bd18ca31da5d7c1731a992cf62b98fec96770c7c9b44b0589720dbc1b588990d6a15d49418b051bf123ae5d188eb133d2c168b0814b0c463efc2924985977a15044d28d851fd523ae1998e3a91c338845b44869882a2d244348573213921a65a48b2b082a2cf45a18b3b153e08941d985d90fbe1f9c3f587bd0ea62cfc2c6836b15da2264430864d11862d1230cc64b22c1105600a84150c86186447592cf06d601943088bc510d22ec45d98a15160a2ed44c284ad175e30bc9a184a305ce1a0c32f88e1176d21a65e284150c3223ac1b5886919992f166578b3c90d34b3c3088c7314322af45e28225023a16c44344c73a59e31cc2558d35130a2b04709c3350e6b047439a4c73a59e31cc4fa4d3593ca244c50e4ccda59e2f0c55f8a1b1a6a1cd419d89a48e6b) (ReplayFast.packedGroup 6 0x9040c0825f00fa1ad40e1817100ca2344432862709661f14088822f0d5606943088d1b1a06071448241a58d6a21942b884b30d5618443648c8d271505c63e2811104be1ad403e822f00ca070c0c086ab02e2418c30884b107321bbc1998d03050a15dc05b8d1b032a2eac0d282c711da1d5c4778a1302ee33d40408e5b1cb23a8411f8a4c858f2d0c53c8bc314362afc04081771d4106960c0825f0c2214f41ec8b0a82e31f140e1825f0fa6184437481a51a3623bc0b882c6834b06944fa417193ae05c45df47c58222097c0c086b50d56197c31c88990602244448943018c723eea088c07d00ca097c35a81810d5619141718111060212c437780b9188e30f42c2c2ad041e0c5602482328603097c0c0807d078609040e1811124d61aac7a282e30d6a0c046188c3d06da0a1c623801b0056458c268809b029e039c0758cf28603060412f807d038618441e187d30dd20444120926b043a373c6f2814f0b0a069417882c7066a0c043b287371a3605c40f5811720ba2eea163cabb157a257493287c4834b2a5458489731a6a045c0bb81c503d60692088c6450c220b8c1e186b50d56197c44c905f06de044424288410b32379429e84b124a9070e0c086ab0af226cc8c882f903021aac2bc807d2322097c96786b5136a26cc032822f058e12cc46888650386189c0a8811510320a1449c822312960c544eb8a9f15761f444ae431591f22d1c5df89a705de206c19a86b3026e1d746f7876904a60c524a5caed152a25cc58782ef038a4b3249cc1810d56097c35a89b30af201f48c882c709660a14967822f038620644da886502a22d0c58589a5179a2ef467a87d1826e09946f64285a3f60a12163c1811366097c35a92cf045e1aac2bc9191136a0b1c93589b326d2252c49c87d1140a0bb419a875d0ed2275c6ed47d195da2c245838b03161e34d491887d1111924e654a8abb157a257447c8ab7044624e24a5ca55129629dc5238a7514fa29c41128939826e103c6fa42c794f22c2c5e18bcd157e2ef45d38a050b023f14446407d80fa0dd416348ef93ea27944eb8a1e858f097c0c08ca300fa060402b82c68fa72c2c4d28a1b157e05c45de47799d26400a2c2c93914310b1e5788779140501f60c0807d16ca23bc3558571232101f612f8181058e2d943e985850c2214f45958aa516ce297c17785b100f916162c288ef96562a9452f8b69131a0bbc19d81748b0b1ad432f863919c222641be837b195d0b1e5b287d30302097c35a858510ca0b1c5528af113ae2da2163c2c7161916160c0825f19462d944778af116c22d8c552858516cd2c368ab865f0c720dfc05c82c515534a5c3414a1d8cbe285e69888989427291c6458a7c9227197c31c8d4c91df34c443047d38302097c4d98b650c221f4c59548ed953e2bb44eb8b4690cb164c0ef87948fa72a945b38c9919091de65b08aa502e22632374c6e915d91d5e55e8c8b178d1ba659f8b41153e2d142c2c4ad12250f665768b0d152a16c41778aa884bf2dac1b3825e86ab0b9c826425f8b0a288412f8a7f16922f3c5b5818104c62eb456283d906aa2f541b586e916210d5617780810b66099414a85530eaa0d543f9817302ee18845e4840b24511ba61318b490c7224445e480231b0a2f4c5e085b10d62160425688648b0b097c53f8b49179e0604355857904c646445d68bd5158a0f64132917d0aa716cc3ba87770fc61d5c3fc85d71c0a10e4310425f979e2dac0c086ab078626cc1b5826316222d245e48a2105e2154c5e9817706de4e040ca87750eee1de43f187f90fa6097a2a9c0231a45097e4778bc9217a2f0437780d10d7a2eb41718645051223b42d8825f17aa4bcc207861b0c4239cc2a982bd0c9e1614374425f85c6191432f905f0dba097c4204939942628744fa8a1f142e24e42078137047e380a691cf4505c619146914d858cbe1aac35e84b10dba4e344724d238d7619944308d8520be0db4253940b1a4537861328f8c9bb7269c8288bbe80af26cc02b4dd7891e196a02bc6ab0af2015a6c2c17710c215fc824477390c2079c3b94d4d9c5e23920b8c1eb0a6205c23e2c1770f8934d65838581161134c60f38d27a3920dfa5d8c58d176134960eb81509a47311c156431386263a540b08dd699eb08841118abe99e7346c5d58cf302c2056c75e93491d892eae5d38b03156e275c5d54cf399ea33ca68dc9a512ba25cc4eb89a699eb05b46ed82571bad33ce7218e31086a38f2664c6c907111f2e3e58cc9086e10d46914cc99f1e10ec69247cb9a4e3e8421c8f90838b0cec19c8a9483871ad42bc86ab2742070c67981c483874e849be85791ea61aac0f88cf503861f2c995859117651f2e35a86ab11322ecc934866f0ce6332481687ca99eb1ad4679c04b079a0e5c66dc36b2789335e1b593f71765221644281c2999b0dac1a24cc9917e4c2265ac4eb1aaa12c42a343d987b22b125bbc1e30a492d769e2865a94bf089455249158d3e1a8c65a43d9844e29fa0c0c18106ce0f62450c4251ead1bbe6178bb287b30f645af468b81d2027a1ecc18116ca2dac35392c9154a0f645ae88050c22280c5b3811d044a45943f387e90f7a1d9c5bb43d987660f6450188a10f761f9411285d70d1630da1ecc6a7100a0f6448a935c87b32d741d98b630dde314c5b487bb19921f941ec8a5e9993)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221c245836f0b3128a670f86d2944f338c51384ad1451338e25584a914652e9e5d38b210d5e2c9a5d3c6b10d66300a00acba70029309612382c9042a30ea4b8c0f1094922164428ddb25250c36612830d12e10a861508f74997b45345fe42978b620a5a47ecbed17ee0f745dc4423884632f2462c65f1c45220e6fa8c108a53300c2948bf68ce318d4317867123b521b6497886d118a220c47e8ce3123d2afe7df8abe99ef1c548ab4ce799ce33dc0004e358d3230ea29ac53517e938ce8b183970b9938c631886330b9210a2717c1df0329117e018845f0202147a715c833008e0a3a711d1830db935de6608d7692130e5c4844e2180520f3c99f4e1f8ab21b72704d2351c11386e2d885f09bb7012c6ed4bb18ae22ec2489c65f0d7a318c4894e178cbe244e48986dc9c13276c3ab4e07933a07ac5084e0597aa2eb42078bc89bc313847024bd9a1f644d4317424b819a092a4d2d0fb1bc200bc5ec4185934206144d24e05992a33d2701c4f10e2a1e526facb5704ca2a326edcddb110937b66f68eac9bb7027405b876e884f062c2ba84bf084e15b2610d1470ba50e9635183a497b31724610430d941e0c3427e4897912e0aaa211c42317ea0eb41d88be488470ebc1d88bd8832f2c342b88ddb032e108c7194ded87f23aba6f0c3ed117243ec0668818984318e4610862e9bb700b42b88427032d23de35e866f11ed371615482b10c7e311a6dcce930a4130966128a0e9b6b082c8944db38946039c2304d978bca1852694cd970a3d30e661c8a0e99470fe478349ad92ea08fc4d64b919a52328a217cb91005a10ba6b6c3ff19c935ae25c918a928308fc4a04d5799ca0fe467380011ad6067c6ab41719ea205c40184d3b9a7636d41fc8db88543100c1fe8f7082cf059c1508db29ad735ac1fc8d6c98ab170c62a4da18102103c9234d9781961d126c2c02d079d35be32085e69a9b15e42bd83c89a8f10b494e84969a6b0a1c156480da54a2032698d3b30c29306e2718d4491bf19042e085e6861b0c3460d453980a20f320b7c53911bd057e0af8f2902c237f20afc16f02be381a694c407080a3cca691cf2307fa3c9a690cd21049e094c7794d219e3e095c76d4d1b9e1e0ff47844c7b98f6093c2018f0499eb013c1e74cf399e6094c7044cf39b22055c7034cd780fa0f2411d4cc3847601f2657cef707fa3bea651cf3508063d1a429c8531d65227e2f2889e993f0db4386425b87fe39ea12ad26f04aa096c78f4c999e760ff47a34c859eca0fe47b1465b8bfa196a641cd6f04a631de79a83f91e7531ae05c80c903e921166908e251f5634a47cd8fa9108a3e4a12cc25b04b209547674c5187fa3b623edc7db243130e612a84fd89fa100c1fe8f2e89fb13f479c4c33806e00d40004c2582be306e715840307f238d260bc527080a0ffc6b782571e01283e5078dc51c6d14e629c852f1381191e3238fba979f13e47cf43a58d420e925e6d18723be226248bc7eb0f69214e2018eac90934bdc1984409875a10223fac3ad07ba1022218c8cd160a216a00ac91727fe0f042bb86471ed6443402480151092026405d80eb0862409230dc7e10fea214c94c861a8b1f49ec2c744cd8d1213325e3c07300de0aba5e1c5731405163e35e858e977f19140398c389777192487b4bafa26e219c9dc80ce96c716d45b14bab8fe217ca5d4c40f24712e9e1e08e0a96ff191c1de8c1696d308949204b678a9249525b2cff906851c4649b871113212d8e1ee85f296c3049409188cc968f08941118a44927315cc5d748a1884a22844f24183829e054408581829217033448548c781a6231a300c6870c0116ee2dd893886ab190c1aa4b4586ce335a5a1cc9f23e52a860698aa08743122c1d043a38d3e0e8a19bc337241d2d062ba8fa28d0f1af43434b3f81de3142595c02d18352c3e1ab8d9692d70ca44b54b0d896a2dfa585c1b709be04aa41ec02d107926d635b89b4922b0ae4661490b81822ea2463c041118d1e8601b890a8b8f05a42e343a1874230ca1d1c3a30f4120ce31f883290831a6c48a47d381ce0e22098c7d30856032c098884093570ec41d789aa91930de41bb88c88b2b16545d94b0985e24eea583d2a90d492c0e2cb868e831b06340f3856a929719144a58c3c95e3045c9a34aed985e1bbc05b81f115ad163e2c7858d22ad2afe2c784b92506492255ec02d0976495255dc1e703c6147255bc40b27c92a7e1788de0952b252c1554a7d823a479253ccc2b056129de08e92b094eb039c1564a718c963eea52fc0eb0559295607588fa949b103c13280811a2d291e09580008ca704043294a1f8192472250dc3f31d061b7250cc7b71b4219bc21442c3a40a0b0a509d2bb025121462c6857110a1280e2c68d468587091416182aa93eb1aa42de8f1a930b1b1499d4973a50e0d0a4a5c8fb055924e62df886e91df128c25080ce846300bc00e823091db48148fb82aa916312c429248418f2a122c3e9458f8972163a40cc8b10c651f4e2598571032e040c2b647d1a5b6320c9f247c58d561a923abc6ab09661a921b9c37b019d0dc61b88373019d1ba61ec8984862b0aac18a82ac87b34e6c27342c783ce033a142c14718ed097e08083308387309497c41a58952047463584ca83032c14352417189761712088c0970af6070203ec07d06d601f41b3818104be) (ReplayFast.packedGroup 6 0x27bc3304f779a8a08ba490c2f9262900e649086a100712d765ae83ea96f7089c17785b302e64cb49de8b7b0ee93dd64aa826513153dc62888519041d145628a850f041d3dae0248a5508b2248a03fd16300fd33de0f18cf69ed316ec81b4dfb8c2601f23bec3f50ef937be3bf8c4488f71c743c484f908f6503c1334d499af2083a695cdef111e095c1298d2a88c705a423181611a7d1d0e3a18d489bdf223c27b8dfb1bdd38067008d209ec709cc1574f5d829e4a8400c802d1e39195632a88989eb71b747abce3d252d25064a0893485530b246f582a89b0b00646c24f3f817202dc1bf4ef58c260d1a73cc0b91e7d33b611d86c7064517462e884e899cb33b41fe8ce49ceb39e41fe8e7484bf411c0938b0504bd3b7e8c391df0db93ad60b7854703ee381c75a4e839dbe3bd2735d3c712a9070e34d81c29cab3c8c23d8f2a9abb357c1f891df1d0533f651e8b57180e38d444181771cd51fd624d87f499db33f472a8cfd19da357279dcf3b0bcd3a2e3628b051d1600c27a9c6490b8208a42f34f51a08e22f253aca7515293d3e2b986189e6b1b1479a41818d7e1aa42ed81809e971a9c9fc454f8b02153a4c7c98f12a934de5e98c0317ee4a145f3498f935e04ac487809f1a6e25122b0c6a90d7e197c3db86dd12320df41ba938d091615842cc46b98d72263a7a1c4b30d56226c81f4c7d80a200c25f5c53317d51ae61b586b896c3176c5b046b98d72184c63e4f3b80a62332269c4d304893bf64778ab289a735e40c343bd877a0f145824181878e134c1df81808d871b0c77e4f07a3ea17626e1cd6504ca36563ef877122f906ae81a81aa98a7290408e8bf8954b2fdc08e8a3e8d731ae44c7c36b259524de562833b13511c46556833b13291ae64c787110c8a0dac35c8aa500c20dac388898f0c8a256c35cc3330d7218443658527067626344c88999076217543f387bd099e314c49b935d1329266e6e18dd4931f1a9c2e7833300fa418c1b58611131e2aac7a1899a931f0ccc30890630b9e01f4353833b131d292e04880f29337266419d8ab09327089447c47db844a088c52547119b2a0dac35c83330d96149c30889930a823cec030895b13223c1c1d887e723ea1ef43888c53132a37e4631867508161f6c4cd49938666184435390630b9e01f44c9833b15562ac47a1c7971efe2a9a4c9c5cf00fa263e4c989990f2e3dfc4c74f3b954a0cec4c64d9586d62d1a660c00119820a446ca481390261b4a79cc223044a251a79bc17715c53cd617b93369e67167c816814c9e630ab4158820b1d7936be2bc81251b5e4e820e1c69f0d46070a78fc7e122c917be1d885ee8f2f0ebc3cb884e9e3b45c41e684e89e2b12a429590128bdf0f74357902120761eec2bf87f10bde1b72232cffb08ca119a781c5c910dd2f5e78083fd1e0526ae2e78bd7076626aa787d1fb112d3c1e4a4921d13313bf6848810125f117be32685ee9c4309942a993bc8f031e040624b6d86fa23ba42ec3b1075e2db241fc0171c4119ce32f8e370dba079c477463d8c7a15ec7be8efc83df18f46c6883f03de07c431e90290ce520fe1b3805d0c7a40a441f46739c9a2eca2c8c5910ce6217241fc36706de20fc0478e4d168920fe2bd883f19f53bfe77d8ac29dfb1084867483f8382040c096883f0edd38ae7158ca69df700bc8a14ef386de0db45d9870d0d321982726c63d04224faa3a3c65f160646446ed837e840f338432f82070e8e0b42663c42100721d1e34f87468fb719343ed49078d3e241a5daccc72639182e31c8e4d0592182a4d5c3af176906164d58184873318441cc4ee38b9e3b8a711c5b11c452da619a8b689de31aac93043a18d3e0e821d1c48d0745252e171894a90a31af44284553844e154a3b9c6390ee537ce2588df29c570fe46504cd3868a2bb2419c26523f90a3e419828f1c56006400e8e0b19a61a848e3892099a700e466984289dd7372c80580e710993ba633f8d8c9dc70ebc03e4edf87f23bda10ac2150c613b3e9e288209d9b01c403a856a8a4b215c25c85249d17051c1674cc7808e3a2a5d8cbb10b1a331a763cf6d015227d42184ec589524d4a292c3290a493b0e3528907920e18ba5b0c69f16c24e82647c69f191d21c60f28870930b12c41df898508630f1c1df843087d34aec63f41318262382a0b8c17100621a8c1f485249d7b0d847ee4eb986da0a0a759c36d224d3ab61a283889d431af46fa47b78cbe1eda74bc5b522253a5632482b08263411c0984e8d897a2c1a147c83300960a3a583c6bd160d39f631d865f122239f2745c897065602e41434e8393de1a0a73fc4450cee246273ec9190c7639ec34189ef115539ee33b8fe1123139de98d930c9ce71edc48c827f019a22aa446cc01180e30444468be49cd319dc11d4e659af2418272dc5f710b5246e2fa891a9caf177442d421b84361a92729c5730699375e33288611bae436210dc21b0ba139262be8d4486e70df41b94e4394aa4ea270fc65f1c3e442a71ec0b724b9103e4e3840f135d147e7ea90b30a3d182e32f86bb0c1538ee2b991189c6b2f94603840f182115be13c8e350add38e6107908a957f1af46fc858d157d2ebe3228bae9c6f18e49034e238d6208fc9a8921c9beb47ec7ee4ddb8c8a02e416e82cb152a0ab422b868294531aec31f866d14524e7a671c63f273e)) (q (ReplayFast.packedGroup 6 0x398a39dc63d1e520f9479585151e4203c478c82b901d6342405d80b70a0a46341f58b711ff617a41c5854b1e4a11e421c84110ccf438c3cf43e58c7a3ca428a80f11e320ae432680eb1a12019c0778e9901a202dc23f81cd114e1f743c686f50e760f941ed874b0cce361c0d181ec8ccf03bc74c81cd01d63424033847f01e23c6415c863d1e52145479088a70dea02dc326878d07ca0f6c3a58905016631c402686671bfa220427785010a1228ac10780f500620e6c42348819fbe3fec423cf251ba20a248324667817602dc333474b81de02ec05b880b0ccf142c7a643e59d32310c40581631b0e20a4277850b07ca3c8a31ec5151e4203c478c82b901d6342401a806701de3a640688405056a1bc431e8f2b08fe07343ee463d81a203c40758d0901de3a6428a8f21006a101415a89050de61bf437a816d1e3202ec05c8c710bea398c0cf81c9118e2a840428083114e3c947898433051211f469691db1e460d5c1cd90028beb1bcc37e86f10a2a3c840788f19057203ac684803500ce03bc74c80d10bea1f740e58dfd021218f421c8f250aca22b40cc819b15420d6e1ad8f128c7b021c042828d0336479c78945f581e203ac68480ef1d32241437986fd017602cc638847d08f23c8c792839b112a15942198db11c7a43ec8048d870a1e17d495d8ac28a2b03c478c82b901d6342401a806701de3a640688c710a2a3c8c23e863d1e520ffc15a86f10fba07340e481cb1e56398c6fe8905021202cc8cc93170d8a0ca47b886668c7b1454791847d01e23c6415c80eb1a12019c0778e9901a21d2c38486fd120a014401a85e50c7a08c414480871c7e10cc6c384e11f291d2e0778e99039a07240e58f2b0e53398c3948dfc8cbb141c6fe463d879a19742198db11b0d14560788f19057203ac684806701de3a6405d80b318e20e4c625900909de1454376850b0a023cac6fe880b08fe28ac48280f5041e31f228acc4b09de0e4c7f280f11e320ae40758d0900ce03bc74c8c711e5205b431e82a31bfa145423c8f25088a3f84532854b1cc622043068acb1b0d14562778393016628ac48280f50a2a31f231ec0ef1d323ca42ce8f2a8baf3c9c69184031fc63c822a9ce991016058c3a28d868a53460c44c44cf9e7e23821a8c8ef10590cde31e82f8822707cc3168c870e96044a0f7c4ab22ed06ae3508357187506965ce81a506ce2d620d2c1ab034a185451f864906d62c9c57581ef17ee244460581770aa6429a0f7c36b164e06ac0d2861515d60cd432486a90da628fc178811d26ce1d8c3ae87a50ee207bc605857317ce4d6c1a88c0302e616349f28bd308160eb48de41ef835628fc1b58e13164d06ae57581a50c2a19241b58b271b1a2eec5fb8c0b257e27420d2c1a50356098c5f341ab95d60dac59381ef147e2a3c04089d1022e0cdc0f581aa834b2bac5fb81ef147e2a3c1b58b2705da133c60185290349133e0f78aa517ee175c2678c13151e0dac593892d0dde2f4c1aa85330c9a0d9c19a8a0516b21d944238874899f2a3c0f78aa517ee28fc5f3808117a6126c29983ad1526133a2ebc5d7181e1aa40f78aa5147e2a3c31d85bd16822f9c6878081000231fc082810723152d0649689128baf07bc552836b164e0bb449692110bae0c1c5f387630fca486460989138dde197c1aa45d788662fdc5528d33060e47d43b285d7099b1ef4266455393a21dd43b08336834b08840d241ef83de2d0460741ef86d62c9c2a98bf7151e244c6098aeb05da07bc69993c119a12d062a98bf71226304c0f78be70d5219044918c0b25122f4a489c553151e2bac0f7836b164e0d9c1108a050ec61d943f287bd1682303c35489131a6d154e355857923222a3c0f78be715d615e460982f916b20dac59382ed04ca0d3c2a98d45181d07be62d836b125a07ba62dc57b151e304c17c8b5904ca3a946079211069a08dc5e7c22f18b52ae607381fc86731ae419c8978942b3ebc5e78e2893cb146c28e84bd0e9d22864ee8e68884b22844f28425157122864508a15022e26827cac5e5079127e64fc811d16353c1e08e8f069a5734ac6904f81959a08845404339866a0ce44b14ecb866a2b7a532c565234116261c784390b12299404242c7890a0b1a6bbc4e10259153e256854e998333046bb4ebf80364692035c06b1f01326664c83fd07fe3b2a64ccebf080e3b0212dc25b19310f967bc83e51f2a17b47904fc581760d542144a579f8a295c1128a509f8b295c5464fbf84ea0be27dbd055215136fe1b1818b1b7d26d62bc89b49a9f0bb411f8d4f14092f0608b81eb268d2ef67d88bbd0c262f0243ac26510ea42a27d8c5cf00f933a61108ce89f5b183c03e4fab87fa30ca68dcd1b080e4eba7d4c6b90692283a7d2c22b045200c2619cc3300c53e8e35c9256971305345c4814a9f434a842b44f9f81ce23ea7ccc60d21f53e4e03684750e152d1e5a38aaf044229a27c8c50b029d19562fd8654920b09644824cf78d6a33da7c7c05100964c72442c57920d6232c6aa84b711093e367ac807c9d0f26cc1174d0da5863bfa141c2f905052d068b28d330bb12486605823f1645126610589210c723a1c81384990bba351432f83670c5e15d48328603085227bc71b44998416409c8c08e871242459c686801d009a01245a081bd0932180c57f44998c72197c24c86829ef7) (q (ReplayFast.packedGroup 6 0x342401a80c307ca3c9c068823d1a86021c7908f25086622aa106c0e71b0e02dc05c80bb11123424239813f0bae1bd4621815702d237f4794863d08223c8a073c0b7017202ec4448d09006a04fc34e86a30bae0f9479380b318e20414073859f041a2b0c1c58233045a173c2f282891e4210ec11e9379076d167e076890481cf03b431540c38a96167c2d58e63018634240cf81a11d32361c07680e70c57013448240e7827e152c2cf85ab1cc6030c68481a11b0e11cc3ca819b0d421a746388a12818711cc09f854b0b561e54731859f0336039c74c819d1b0e041406145ab8b3e066c5f1813e8b3f0f9479384731e5611c409f80d10b3e34242d58e9901da3c642cd84111e523c8c315863d1bfa1bec9c986951cc51bee01a806720fe1c0405882d701051a560768f19027e175c5f1835d035a20540ab8d868c7b042c2858e508c5711cc2088f231e560f94793859b1e5204fc0e881d31cc637f419491a68beb1684795459f87ca3c9c2398f2b01ce168474c4517839625ac6fe447388e616ac74c447388e604fc350869d016e31c428b8f210bea167c6fe815f02ae361c27085408beb145c79080b3017602e44738f19016e2224684813f0d3a1a8c2eb83e51e4e31c462186f10e9217d421984371e4a0e5453292871cc6185c31588150342361c082804f00622b0c10b8ed123523c4a315c13f017202cc1448291051a3b44789820d00a22b0413f45f58bae310c37986fd006a04fc34e86a301a202e40598c710d2a00fc0428289051a0d74768819b1e26398c1068051229609fc0d08ac1077e32546c345178a2e398c05b80b90176222468483e51e4e10ec03380b311ce3c64239813f0d421a742eb8c710b3e37f40e789150e95145e05b80b90176222468483e51e4e10ec05988e71e3211cc1ae88030df61dfc71e81790a9618aa1aec13f0d421a7435180b918e20a24146835c88e70f9479384ef0bea3c8423993cf0de21e2438e8c491e46145c31e8dfc8c5731147924473827e11cc27785f51e420f94793862b1e4631243c586fd017602dc05c80b3101622244738d09120a10ec440462b8a0a145c0af435d86ba3c4a2fac4ef027e0f9479380b70bea3ca428285071e4637f43bc88f5200a18aa3bcc13f02ae361c0828d768beb04fc29385f502da057c0b48e990652448c6c345f587ca3c9c2fa86578b4e3a6231ec4ef027e03fc7408e628beb13bc09f85d7017602dc05c88891a12310c378871d0bea37f4315c0ff2366398a2fac13f08e70ca40859198827f04fc79484731a12039c3bc8e9888e704fc79485f507ca3c9c05b863d1e4211cc0af8169049a361c7918517105111ce31e8f2108e602cc05d85f501721ec474c88e71e3204fc79485d707ca3c9c62186950de21be41448291051a1dfc3d98ed11e2644ac8628f2d0c2e18ac6268f248c7b11cc05980bb0bea02e43d88e9911ce3c642eb86570c7a1a5232bc0b3017617d405c87b11d32239c09f8f29016e31c40af81691b0e20a408085190a220e5c311cac3120911ce05980bb0bea02e43d88e9911ce3c642eb83e51e4e10cc21b843b1e4a3c841ca9373271e185c3118f2d08e60ae444a8c430de21e6432b4895827e3ca40598c7102be05a46c3804f112a04044ed4623886617d41f28f27086e3c9421d8f2126e6500c3118840912b02dc059804f02022e22420cc710da51ec609f8f290ef30f94382c5a71e4d196e7d883b6827f1de4684865b1e4617d42eb80bb017202cc2d58e9911ce1ec4482813f10823c8209fc21d016602ec05c8e9911ce3c641f28f27006a175c1c688810dfe1c143c687850f66312409f83b7008a1abc70d914722c9220605980bb0172239c78c803501a2200c0428289051a066c78981f706ce476a423cd130df121062f2807c8f6310cc2fa87791a120f9479384371e4a10ec7909373016602ec05c85ab1d32239c71b45ab87ca16ac79347798bea196c073873b0ef23c8407485d700fa1e7e2f289048ef33c8c2eb80d10076018c37886f90dea1ecc1f28f270f12312427780e71d3203a478c846f0bae034484a8f2502f2398c03481c9000a1d2e36d8f2c8e771d2c74c465b8bea02ec63885050cb6461a2fac3e51e4e02ec6388f2b0b363ca42088f230a02016c1f888412001140628485010ef1104605b80b901760f947938f2b0b423a644448d0901da104479285f5086610ec79083951d22241231ec28905220a347688f1300a234722fac4111e4a02dc05c80bb07ca3c9c2d08e99111234240768f1908e217d41448291051a3b447898a2d218a3cb430b82b91cda45643d845f5816e02e405d83e51e4e168474c88891a1211c42eb80d1216a200a208c3e51e4e168474c80ed1e3202dc05c80bb1112342423885d7072210dc2fa8d430dfe1bec3c6877f11b6160420845f587ca3c9c21b85d701a202e41448291051a3b4478990c50c2e30722ebc3e51e4e175c2038f288baf17d41f280bb0c7a17e42eb463d8bea02ec31e873b1e423f8c2fe86dc8e770f942018f268c7b0f9479385f50dda100c79045f587ca348a28ac40507fe3c8402f8f2287cb0f9433b8f2c87cb03ac684803501de3a6406885150c7a3ca41f28f2b0e760f6c2fa80630e97202c0b185070ca6361a2fac73b1e4611f41f28f2b01e23c6415c80eb1a12019c0778e9901a21bc42fa87dd0392) (ReplayFast.packedGroup 6 0x7f630886130d02241477d8e88836706c474c808701063c84638840307b63c9c33e881322d106c60d88035025506c609f80831e42001c0cd81b31e4e06c47308d08836307a404381b1037607f20d9c1e901b606cc0dd819e83fb0adc8b041b38366020c790803b033604fc00380871a12489c0da80850dfe1bd462183db0c2245a487d857b08cd06ce63881b3223d06d6043843308724a9473c8c6d1e4904fe08280350a910416794803524e6482479480351345020e0828082820f1854340879e820b041401a8c71020e04046c2813f036a16ec58341b5827e00d46c2854918e21adc0abc5db257504fe01a81011bfa0414791813f0a823ca209fc4f707fe2ef2082c105010504d613089a6820b00d4027913d0bb6041c082839318e24aec2fe918b07dd020e01a812c808313bc27a83eb091e3caa01ac0351e4604d41c984db01063c9c0fe8f29008237f42038007010e31c42d3859b1d323cac24781db25ea0fac80484ef027e398c07f90050dee310c68481b503e904fe0278071035a040c5398cee826b020c79381fd1e5200d479180411bfa001c7909105279e1bc438e85a7054a3a6427782a6808307f479480831e4e00d47918041018b166c795404185464414806403583fa3ca40418f27098a001c04383fb047a13bc25882cd0202169c2cd8e991e56076c06285191a1207d4020803502ae066c790813f1e4a462409a42cd847a12c40fe83d5201d0a9e07f83a91cc508f60fe8f2901063c9c1fd823d17790a962d3859b1d323cac2478fee80833124020843b0f0108f627984f71e56194c6fe41fd81063c9c11e843303f908f60418f2709c23c8420184c5000e00ec9e786f30f063ec41dc41fd89c23c840038087087634241968047013a372c201898c8107021c04181fd1e4245a42529297090e08f461782919132151a11ecf2b1e463ca41fb84f30b3a2ef46f98e98841b021c24084a483fb138c0cf415f8d0224120abc3ff02531c1c62140838aee067a01fcc4300c6342406e8fc31e31001e04380071d3200fc79380831e52057c0b481d71b0e44ec89186c503f6416493984b11216098c86b4083800e3a64043803f1e4e020c0fa8c7103ae37f40ab8d8716160d349524083833604a4684803501a600fc79386770d023cb478c82b903fa020c16d870283fb0a2414682911e26126476841c38a9215e465a41638256049c08384e48253001c74c812902c5067e638911e82c7001c74c808703ea001c0ec8e98807f001c74c8087203600fc0038e990253021c63881b51b0e055c0b48dfd1e52075c0fd81b903ae1b4c69c81290a1a140c48280490bc644048a5412986d60542086cc710da6012c04382a708ba0a9448240c5808e06d480a403f800e3a648c4803f1e4234240038e99006a03140cd810d1e52057c20381691b0e44ec094813f89de20f41c98f2527a63c8a094c0071d3200fc790810d1e5205a46c3815f2276448c3628101025104d603a8c710c4504a6638879f19ea136c6868904821b00fc7908495000e3a64638810d1bfa075c0948d23072618f428583ef02a2070c8004129920a031401f8f2102523c941ca80510bca08bc1e68ea90b5904a6062819b1a1200d421b846d00b50436062819b007e3c840ab8d8709c2342401a8495021a3c8c691846f0f3e0f24219805a821b154448240c5807e3c840628f2902be05a49d28d86818b021c01f8f21000e3a6448285e51bc2361c0ab81fd1bf9016e06c90b5010900fe201803f000e462474c403f9a123c6401f87851e32342401f843b074e125402d807508c2235201fc43b0dfe1e743d78803007e0114144828d1da23cb4789820b145a0b341408f250c2e30a202dcf19087601041d38067000e3a643c6890504ae04346c3804d027e0314791805b2276144c28588d880b731c46fe815f0252245479689dd00b60e2c25d8509076e173c77f412983a604d47958505177903166c380071d320e3423783e3018a31241db86af098a13bc2d88129227644740d68dfd0fda398c0e789151c3504fe6c3802d01ea04040818dfd1cc6073c48a8f2d13ba3c8c1c6846f07c631241db86af0b6e308470d410d800e3a64638816902ae3ca46fe813f1e4618f42858e51005a043480083ee827f0e3462483b709de173c6f28e5081cf39446fe40d188761d7a003c1e902c605b44058d871e52040406880070a163e440a686c301960fc2003c1e91016078c00381e902da3ca439d80d102c6361c405810118e2053428192df01ce342403780470b8a233495689eb0c29039e7318e551e463cac0e680db033e00d4080814d09de01a40438d7701ce3c847bc85890f161e3409f8f24800f07a40b68f290e76395479581cd02c6361c40580db010e07742789317000e34240f5820c800f01c444981b1000e0dc4448832a841b4c5c2778f23020200d41068f251aee039c79088db087236aa106c067262e13bc0ee8101010e35dc0738f211ef21e2c3c6813f8dfa1c2c73782b318da3c9a073c1011aee3c8401a83db0806142c7fd8f271fbe4c5c79290471cc6066c2c440d183d2202c0f1880b0652154a043c4731e56021c74c83e501871684793408788e63cac09f80bb016e02e444480ed1a123c640738d87041a1cbc0438289051a0d747898e6303a2085c13f81a101f24542043c20d0dfe02dc05c80bb1112)))) (q (q (ReplayFast.packedGroup 6 0x361c0688f210086122c0088e6301f201a40418d091e52001c0438289000a00740248429250e3b442a58617080a1c9474c8189056609cc789820304d21d3437a86e5279e0e3479381211e4500160688f211a5a122c01a8d870022398c07c80831a123ca4003808718e2026c0cd915b0e261cac0028e99037206c42168b2b26be152c0be81cf1bfa3aac3a74005806a361c79480111cc603e4003915b0e2e169c793800503ca0ada0d8cc7107a503460418d09010e31c4900940307a64dca008c0831a1201d404381b11e56122c2b281e1019e00440cd8c35032a00ac00c802d01360264524845104e220e4162882f062900460688f271e52020c68481b11e56122c2b288af1e42100401a8d87098e010c0f0808700ea033c00381b31bfa03dc8ad87130e361d243c4878711ba3c8c2918a9908660ed40088211195606bc32b42118c2e0acc1a5827b04da3c4a0d9c1b11e5615942458075010e069e084819906e24662068c08701063424068811383623caa068c44900ea15940f08a65034e00b400e85c90ede0274108855481073ca401a8d87000e021c03b80831d32068c0d8800f1e5612040688e630aca07847f08c6d1e42131c0898dfd01ee337421981790d7a0c0a089c56509020cac0cc842d04f62392068c083059a3a62041cf2900ea00d46c3800701a6020c79183ff1886034473181a10b8e06cc00782a71e4103460038f2901063c8c1ff8c430dee1f2420580d11e5600d46c3856502263f847f88f2109de131c29d41138816034479585650106076c245800f03363f544568ffe8107102c0688f2b03b6021c2458f2900ea00d40418e630aca0c5c007819b1faa064c0ca810f06c6044a18bc07502f2165459f40838736034c01a8d870342171c1d480831e4106c620580d08243021c2248489094903467948f2501a2166c79340d1810e12042528c711b4d016e202803d898e2682007cf2701b200d46c3803d000e06c4794805b1e4210042638e6f01a21bfc007812080b706c47948f27006a361c01e83171e4a10dc236840700b50c5e0d88f291e4e03140d88f291e4e195c18b808307260ea603a80351b0e00f40038c43020a10cc2918a650a9606cc731431783623ca479380d9006a361c01e8077000e3c8c1fd846f00b610cc21b8f2500ea0e542d38e99062e29949c78e630a9606cc7d543179e4e031479441b19e4e00d46c3803d000e398479081b1188604143788433086e1cac792807501fe3fec79183171e5605e49c78e630a96235c0d98e98862f001c2d0847b1d3207ec6fe41b19e4e001c7308f2101b2348c04186ed1e4a3cac8e186ff0e4204f418b91f2827b00d46c3800709de142c09e8dfc81ff13bc01a8d87000e03fc04193b50a163cac6fe81d3260a401437b8c4281ff03fc793817b888a083207fc0d903623c8c23780351b0e00f41ca84ef000e23d4031871920fe1bc437986f90f121bf43d983e1001e03fc6fe85071e560ea473181d10342367c4548085102a05ec262854b08660a241a58df724fa0f2465b8e72875313bc1ca8f230362036400380351b0e00f403186f90f6611bc378878907c2003c07f8dfd0a0613c46388eab0bb601f207fc00711ea401423780ff04ce398c79590e714c906c624a8d2281070ea4795808309123fec04383b90362129479341b189de021c24a8471036237f424e85a109360edc74c8d09035e3a8a1dccffb09de12242198445089a3c9c68480d908e20edc0d88dfc876f019c01a8d87000e021c07b81d321064c14159871f190e1bf46d88e9881070ea47fd84ef006a361c01b80071cc60edc2198445089a3c9c0d88d0901b237f40d0808301090ede87d85230f2a18341e443a9810e4ed479484071e4e111494b41b3806a361c0d080f90de21bcc39586fd036605f21c5c0351b0e398c0d080071e423984793848121ad06ce01a8d870342021c0e88f2b0916213444e81b283f7075c0438d2506d607ea195ccfb2165035601a8d87034603540038dfd03960cac21991251b610cae6fe832b06bb021c8b4929726ad0cae01a8d87010e4adc38f86fd1b6210cc94b85a31e550a9601a8d8708920cac68486ff0e021bf403380d50e421d041ae8e63054a23c460c8dfd09de4ada1aec0d5006a361c0d18007039207b2152c0351b0e0a940f0856516e213bc28392b71bf90a9679180351b0e001c0438f2b1caa07341528709260a0acc6fe81dd18d90b3601a8d87033a0b34794432b806a361c219844905b736c46844005810e31b400282c51e31001601a8d8701f20724397817d0a96021c63682d31e5a0b2c0028f230736405c8da85c31d1100160e4806908fa0012166c0351b0e169c79382b701b616742e38f2b1e420a8c7f08f230a960ffc39242b7839200d46c380f91bfa036c3d085c70e5e3c840be82a78a963f82152c4ef09f24c5c6fe423d886610dc1e5804b1a1100ee01d82b483fb1a0478c41b39e262a8478c41b19e4e101c691850b1e5106b679682b91e3104fe291851a820b310c069919e8107390407f403f810e001441c8f2c806b00d4003808701063c8408281b11d321504277803f1e4e4f3c37887890e3a3124791850b1bfa03fc73181ad1d3500fe0d98035020a06c474c854109de020c7908087007604fc63881fd1e4600fc37887891ef2236c2358f251b4e129201fc007007d) (ReplayFast.packedGroup 6 0x1c405281ec80e300340048dfd008200d46c380f7000a3c9423b81cd00da001c06d9082808313bc27c804080130014792800d08ee073463880db00f6398c0ee80851e52020c0048f230a960e44859819900e23e4c2c0878d07ce17a4083911f0c263532038c071010e0acc06784871e5a0af41ad40858b3a0032004c00900f6398c06d80051e4a003423b81cd00da020c791809d07ba021485587d90cee1964796409d80f6398c04280051e4a036c0068477039a01b40bf408583ba01c404382b3019e121c79682b903f9020e2858c4a80f7036c01a8d87001e0014792800d039a001c2a688d70e5645e2020cc4b1e45002603d8e6300e201040ee80051e4a003423b80351b0e001c043803701b6018c37887890efe002415980cf090e120c7968f230722236c9c485810ca2105a020c00d006a361c0038dfd006e036c03186f10e3a11ec020407b801a001479280351b0e15343924041a56e3c8c2778c4a801f00d46c3819b034630ac684400d800a3c9401a8d871e56003c794800d08ea11e47918f2d00f600dc15a86f10e3a020c79082a3072637f402092b681073cac00780051e4a003423c8f2d00f63ca401a8d87006e0ad4379878308d6021c263838f076a10e42068d090e4a01bc73181e105a6033a03dc5151e51019e22a91688077101406d906d007500360078f291e56001479280351b0e021c0f38067090a2384789800d1e42010c263838f080a036c01d86f10de61bd43bf8783076a10e4684806f10723cb4035881d0392072c2a58e63034e37f2006cf2b03ce021c033848511c23c4c0078f29000a3c9403680351b0e001c06d800d07fe14547918f2d18960a8c15e84ef170637f2006c0351b0e00dc79581e7010e019c24288e11e26003c79482b50de61bf40068d0903462a840fe400d8de641cc37887490dea036c01a8d87006e079c043848511c23c4c0028f25000e01bc8a08c2b10720b1c404828903363cb413082b31e32050c035826b235200340e4915e80cf003c3828f28801f3cac033800f1a46003c795806707b601a6795803f890a021c2528453033d003e79580351b0e001c043807b006e036c03186f30dfa003c24284a50866115416d400f800e00d46c38f2b006e036c03186f90f661bc437a807b00ce3c8c793800f1a12012c0348dfd0396079c01f40699e5601ec0078d09009601bc7938069177a019c79180051e4a11d41c88007006a361c01b80db00c61bc43c483e30d5e1be43d986f50a4e01b40438c7103ca00fc0e485171cc604248c98839065e3cb41cb85eb006207fc36f80fb01fa1f1c257403f80de0014792847500da021c3ee82b3007e033c78c84931e5a01ac78980a3093d003e01a8d870346003a03dc0db010a001479280671e4611d41c88f2100f601b404380830e120acc04e806f058d02760438069010a121479080051e4a019c7918475072201ec03680830e120acc43880d51a1102160028f2500ce3c8c1c88f2100f61eb479380e32129020e0e481cb0e5101ee3c180351b0e010c0028f25010e01ec7938485094a10cc32d407b8f0610d432d406980ce3c8c0028f25006a361c277850711b601ec6fe4067a31a184428285468023184429f4005802234240338e99006a361c0d1800f000a0a9410640118022083479380671d32020c7908005006a361c042806909de14142838f231bfa11bc1fa8f7900f7401c95b406981a20834793846f01063c841c6807b010a15fc0338e9901c600d46c380430816001c9e78d190de21e243958c490d5e05e4731806901f207240ce881702fa448436f8fcd095a0bbc2dc903c810b019c74c820d0bea3c9a03dc0831e420fd4068406780ce342403d84810892435a03dcf2700f6034400380831e424f3c37c87b30dea037c03d80671a12021c0428dfd1ca202740eb81510032398c03480ab03a23cac1bd8188815711bc0418f2100ea021c38582b3019e1234796806b05723c4c3be8f19014710cc8f4408588de01ec042800701063c849e786f10e3a1bd406f808704ce3cac0bc81891cc60acc03481cf0e15021601a8d8701ea03dc073407b81063c84003807b0de24f3a03dc4ef01063c8400287890e3a31247918505027a3caa033c07b09de01dc0338005006a361c003808701a602140d08e63014612241cd85050a16321c7958dfd056603dc0e9908308fe277479640a389de020c7908005006a361c0038f2307b630cc37887890e3a3de40568e55260a1972042c0d3006a361c0418f210086001c007808507b606d40824085801e01ec01a8d8701063c840218005170214142198f2b010a390409e407b810601ec7fd83da80f700d40418d8700f6398c0d08f210086001c0828433071501ee03380351b0e001c04e8dfd01ee02ac79581d3014603941598ffb1e46395427c807a814702746fe80ab1e5600d46c380f701063c840038f27014603467fd8f2281470fd4237809f84ce13e439387931ef1020e00280351b0e001c0418d0901fe3fec791817b1e4e003c06c81a303423a647318d2318661bc404e8dfd08f602ac795409d82123942041c04b010e113404d9201072a0f2c6f48a7a800b044c00280831a120046228844f1081001624580351b0e004473180f9010634247948007010e03447908005013e02740cd801d22b6171c21487130146152c1ef4005806a)) (q (ReplayFast.packedGroup 6 0x106404f86d30d2e004c0f3835f11c202442518086813f027420c856500ea190c17d81e706be23844338091056215cc6a28de4813b15cc766809d0ae6190c7be8566813b331c1a140878c860ab41588ab304ea3192042cccb06bd020e9b692a1030501ee4878a4680e71ae498940718232045c54b406d8d72071201fc6b9007d01ae35c896d066a2602031c6c91a35017e415806300be1afc1bd867311f225b44ae861312ce42742bb857312c207bc4b240698cee0dec3218b6d0d05017e4b689571056190c30889690d62018c4ae805f0c26203c4b3823f0b62000c19f80670c9a19dc32f85f111f21fb43f0861b10aa15dc4b040678c861a0c1aa84a11765018e02f806312ae25b43088969101e08fc0018381067d018e1b5895a80bf256c35c895712da1844309896912ce017c16f82e30492251c79c822f1c4608fc3408c5112b9017e4b6861312ce18444b485b10d72255c358823f00be0d5432685f10fda1f8490e8947235a02446da81c680bf184435c880f0666184c12c822f259e406c6e5405b8c2621ca022ca3507ba2882021c02700e6005c03a82350c7e18d2020cae9027d00fe92b895a807b0bbc852803b90661d7201bc4f126fe3e8201ac511270900ce4a8822112cd004672c82531cb9003e12486bb114900361f993c52565002662b88a4800f16543474005804a00ac1424003801a0014792806d006a361c00380031e42002427780111e5611dc019840508063ca4793850b1bfa03dc0e9800f0d02420c06e8f1880670044795800900063c8401a8d87001a001c019813d200a1bdc9e792ef00823c9a019c00900063c8401a8d87000e3ca4675803c802300240018f21001a00d46c380070a0a143c79484e900b5002601b803b1e4e003401983eb073a0fc40018f2100123a6401a84051e522e0463a8010806f00ec793800d00660fac00e80091d32001c63880371886342439e911e806f0014792803f00063c841c780351b0e00dc37987830cb500fe01d8f27001a021c0b5403b800a3c940018f21071e001c06f8403086a3ec46ec403380063c8400680051e4a001c241848f1e4e3cac20193cf177a1bc42c08dee800700341c9800309de0fac8f9800d091e2182001c0351b0e00340048e99000a3c94003808700be3cb423c803b1e4e037c01f80030dda142c7958dfd027a03dc0e9871f0e4246e403586fd05660ae47898f19070a0ba4144829b1a863422001c03b1e4e3ca4062803b1e4e3ca42038003007e00341c980091d3200147928035000e021c0ed850f133e07d4465823c800700fc01d8f2701be0014006805f1e5a0e4c01a8d87006e002474c8007010e10cc0198f29080e018c37c87b3008a3c642cd8f2b03b6123c97a88eb000604d2019cf2701be00147928479006a361c00680091d32001c04386ed0a163cac6fe813d01ee074c39091b900d60acc15c8f131e320e1442682e9006607ca01fc03b1e4e003402f839307d62ef4247840705223ca201dc00d010e45a40068c4b0906002474c8035086600fc6fe8083007615440af403f810e00340338d0909060014792805f1e5a11e403480d3006a361c01b800703a60edc9828e630e3e06849e8403b9c96435a006c03b18e200fc1ed8de3001a00ec01f83db0cfa1a046c68f951209010606e81fc807f00d46c38037007600340cd803f000a3c94791839100123a64036800718e204a446d80a71a121e4c83981af0df2398c97780f901ba1b8c08f8f19043e44bc76880490e5900ee6918f2701be0014792803f1e46236c3c986f9007500360048e99001a075c04381f4807f13bc0048e9903f600366fe8f23000a3c9401a8d87000e00dc020800d00e2236a006c041008600d46c38037001a37f407b80051e4a3c8c1c8847500da001c69186771e5a00fc79581d304ce45b438f872703fe1e6c3c9841307ce185c1308651210603740698f191a120a6c9164041808600346fe80051e4a3c8c23a80091d3213bc27c8f2b0082348c1ee8ff10a9619dc0078c4f0cce3cb2020c0351b0e00dc0028f251e4611d400380411e4e037c423806280833c8c0048e99000a3c940038ff10082152c22a8c4f1a121e7437a8c42808700d46c38037001a37f407b80051e4a3c8c1c8847500123a640038f2107b6027c0218f2b09de01ec7938ff10a96313c3ce87850cb501ee0028f25000e4f3c06f86f90f664252020c087252d003601a8d871bfa03dc0028f251e4611d400380870866003479380411e420f6c04f92971e55010e0218f7900e31e3c3c990050df2373498240419bfa003479384331e46010468480d3006a361c07b80051e4a11d40368007010e4a5c1ae8f2b03a6003c8414041801a3c9c0048e9918e245ac615400d8866001479280091d3210dc21a8d091e422dbc0dc810c8013003400480c2807700d46c3800725dd00260048f21000a3c9401a8d870076342421c8db10dfa010201dc00900763c8c1ed807a807700ec00780051e4a003423b81cd00da021c6388071027a401406d80b080f7003c01a8d8700123c84021800d039a0014792800701b63e4c37a806280e33f7c00e8459228a45a2020c00f000a3c940068477039a01b406d87088077003c0028f2500123c840068477039a01b401d8f28801f1a0433b81ac801300340e680351b0e001c00780091bfa010495b87210e7e) (q (ReplayFast.packedGroup 6 0x25e411f80291276017c5de8115023a26c415b82a7054a0ad461581c31a22068c0d08e9f1cce075415141c39fa2373c6f581c31a0e253a15bc3ef23e622f2152cfeb005206ec07a905912f208fc153838305490a9e82c8bbd101e096a152cbbd1276045402f811d1362416415382a518560ad61368cf91cf20922153c93b022a017c08e89b103be0a8a152c1151ad90a8e83581931faa006401686131e3909a63e285db1e3906ee0308bbc81eb2ef403089bc80534164014861101ea2b7458f92cf17b62ef4309811317fd03d601492cf0c2203d435b82a31fd60e0430881bb054e0d9c13441bb8d6e184407a852122ba147425c82a506ce184407a886f1fd6184c0dd822f20b2203c1c08383136a4c2495786d10db63484700862f077607944e489cf1b86254a0ddcfeb07020e0c30989b50d6e184407a81b127860d9c134915d0a3a0ad40dd91bf18610a9625c8d3d234214720dbc4631a4100a62f492cf00521adc07a82a3036e17a407a82a51bf50a9e35391910c261adc82c8abb029612f40859038836f3fac1b382a7036e0e04134d0591fd61b4435b8abb0e8a052c25e851b070609a447141b7854e3fac1b38613136a0f2435b851d22ba0acc1c182b5237e06da15ac6d1197e09a636d940b0d0506de2f49059036e203c36d888f1c0234840e882690bda09b2159c3811fd50a9e2f480f50d6e0a8e97a89dd0db906c64ee8e8920bd03d635b861320b21a9c25d8abd1df60e7c74993c501ea1b440d882f906ae30f20d8d0fb0d4e502207ac6a723224f0c17c40298bd20a9c07a82a7003a41642f4802f048e00a45de91df23e6357c5db905f1722184c4d1822f036103d67f59059259e2ef435382b3232235149e182a3079203d436382f901f10ace82c802f048e15e44d188b3055308ec30986811df63482153c5e9259e2ef41f782a50aea184c7f585e9259e2ef41f782a50af2268c3538d4d04761b1c3408e7909a6320a152c6a7232235149e182a307922b2c07a42a3a23e08ea080c10110de4aea14fcfeb07060e046908de5237e41bc3a142919bca46fa142d059101d09d66af8b9084e708fc19a800284e33ef47e385ed1e8d09b663b840507fe3cba135c2691f820fe47dc4269880a0ffc7da424b87de0fc4017824a84cf046c6d4426189de373c1f782e3190509663f285d4847b26bc5668be115e22d3211cc64505c6372c7988fbb065908d62c180cf058a1a0a10fcd4119e5015602a825704a635d2108c4b1104508363438c2680ff392c03f8cea840b19e416285288407191405c90d505ba19ac55441ff8c8a08ba042c18b010907f635c8b20800f02ec060866f000d07ee176921a83e7009c00b822c83df49a421541ed985e0dca0f2c98b13060794308898883cb07944c3805f044a45943f4876716d20dac4b741e58c26262a0f0c5b116d2089491f41dd8d4e346c03f8cec83b704740e9c22506120814266876483a301f40e7c6131351055e0279047024e055c56541cd8a5617ba07dc0fb12e5001600c80048397338448941c58c7e3d8a0e1cdcf055106d62e18f02833f1a640cf41978966065a0d9c0ef252d00d60f2803482e31b040b841b1847231ea0d7c6c50a4906b635d8dd6834f12ec6dc419f8d26323a0cbc02d032d066e31c89a48333014444f418d8cee3d6a0c4c613126d060e19e906282ff373c7e88c3c82fb13741e4417b985e197c5818ddb10ce19ca0bcc6a90b7a197c761416b86fa219a0b1c36d23b5050e354865f0f6e351448c8da7089638dc8ee80a8827f09942c686750c9a0dbc98c843f0eee16bc3fc8d6b0c3e501c55b413d8b7a18ec00e83c71882286405491db0ce203342144135844e00f2094c6bd0d562754090d3c50829047e19a8ce8822f070c0fb4113875e089479e8b68821b089478f4045808a2882084c3491091041e1b58064820b16d407fc617138e03642568fcf0f9e4b844ce836b130103f618483070d720bb44c040fb810e2d9207cd37b1595039e8a780e681ef0e0c7f540f585f22212073c6ab1c4e149c27684e502c61a7c320887e81cb274c04e80d91eea345a02fc0e500be259a072c61312d9037e86e884e80bf256c2e7805f12be0d9c4b3896d01be0874019895d075e30c4308807712d2038e24d84431062213a06fc96d12ce038c06f896081c7259c4ae83af0bb21f7c3f5876912da25641b5895701c624c44b19063066624a206fc0df01c718444b440df8b621f343ef80df06ce256206fc36b0fd616c44ab86b105e21b9c25484ab12c6259433a864d1185037633b889881a31ae406888f881b7009c00b8e470459036620789d281ab17941d28fa481a716d48448b3881a30cd459440c58aba3fe2061cb1915aa281454140b193f22a6a056cb4917aa29fc56280ab8b6a4222053cf81125501ce2df85e680d701cc0354045946228d45128045081102965108b49158a42845e4409d935e4e0c4a2408b817202dc0458efc810f021c2b98f770139028e3548836813b15cc6a2809c813f093c49540339e7200ca04ec5730c86021c84e86d306ce0dd4965834114ae317a043c6430ae60274043818d1a8a1b4c5df8013013e0ac4155809104e232744778682813f021c32185730da635145df818d013a027c138829f06a1027e0098697177e190c156809110721a0c25088c8810f027432185730aca) (ReplayFast.packedGroup 6 0xccc1b380db058e2ecc190848f0e86017c0f282ef214a1d743b8834f04ba4ea411785e50476073a0a5cfeb0266004427785711c7a1ad482c937f05660d9c342816482671a9c8ce801109de04cc2598a1f096a41640a58dff0486056475f84ec829704cc25a84b702ce4f0c0a54167802213bc1eb905926fe34aa0acc01109de41649bf805507ae34ac407860f06da458c121414b845e434c2f284ec8267139c27280550d4e1ad40ab405580aa017c0998ea500b504ce0088feb00aa017c298813309de41640a5936d02563afc4008cb302b20e1c63582431a410566298831310b2290c0f58de6829700447f5805500be13bc59d80f682673fac02a801109de18642bd8577167604ac02f80f781ee1d0a02dc06100f9015602a92cf0296098c00884ef20b2268c8b382b30c2204cc6c1805b0c1210941ee823f1e12092c76d413384420c9412b8da480ab184c02a801109de3d3c35382631fd61b1c6a48efb1c5a08cc02481331df638b49618c3f00fa39a403340558c962f1c7a792cf0296098c00884ef20b21a9c02a937f0d6a38f40ac82e302cb00446958ca917650566732939880ab0154307815882c30b246f582aa82b300442778feb20b24da45e6880f070234aa02ac01109de3fac82c86a700aa1ad49b4836719c622641c0880f0cde003469540559fd60ccc82c8899070217ec02a887300b628bc11293b68297098c967812a82673fec7ef8460821b184412341018aea39142c58dbe81cf17b47d9407f89624954080852080231844008407187920f3c02581c680531d0c1c381b6802300a482c80e700fe0454142801100e202646758609084a016c11f8b9102da09b204cc5e500a21d4411740718022045402480710bca3bec6e940718022075c142811520b233ac304842500b608fc5c880eb11f6115c8b0405ba7de01c44fb811b13c1004600882e302b2045435b905900b6026496e8ceb19aa02dc0a58101821606c204cc05b050a056469090590c12109404c93ef0a6e01c44fb409982661adc7f58d2106661a9c11f86b115720aec0b2906f00be0c3c25e810b0ed61db4352810d0fe216bc43985f30bb60f54136405b9fd61adc08a81610c12416414281b700be4fb435882ed047e0ccc188876b021a016a008cfeb02b20a1408a9059013234840b48325002206dc08040118666059c00882ba82d333ac725858680231824008832482cf1ce400c874e802313c4099816500be0884008819d126a1ac46a740999fd601dc08a90590d4e0b541c380e90d16026440f8e4b0c1210940b381a319e208ea0b3c1151c960c943a18f6900660a5c43941599fd60e046188285022a1adc82c815902c206dc192810180be04043b18a0527d9056682c8feb0d6e0a140ac8367022a0684837802b005a06c413f8425019a34841f683ff111d056614286b71fd60ccc82c815909e2059c0d081a720de045435b8d2103620c940d4816900bd06c625e802d003209a467541a783ca05a469041a18d46042c9e281a124a9059e412835e82b3045435b8feb066605841928d07088e056402f81a903ca069c175816721e1069e35b86a706ca0d7c0d3886f0d4a12e47ea41a9a5da059e3b181018fca04020b0c4b11a9633aa080c609243a016a03fd059101e039c35b802920b21a9c080816100fe059c0eb81a924aa148408581c283531adc35386a3097a12c40d88feb22c241bc82c86b703761474a058d3b03a244543a1416780fe416435b81bb00aa03a417186130d02207c661407f9fd60e0482c86b703761a9c02a81a903fe01fc28e851b0d46075203fc6b720b206ec55e807f0bca08448a992552332158c0b342118d6e177482c8abd0d4e391c7468fa480ff075c82c822f1bca01fc15691991c5a479c0b341ff8d6e41647f389e483af178c0ff41678e8607440b3894083ab1a9c35b90591fd6070c25e906e8387070c92a41a98376015405b81a9029612f408581c3a16e37920d4c0b700aa148435184b909623f540d881c303a206a44a041c384a6087a0d8c5e523a506a669d80ef1aad058607386b7005241640b0904702560fb497a84b11a5105860b08feb0352070c01681b0838741bc7f541a9a0de454c1c080548347006400e81a1a5c6052a0b0cfeb02c20e0c3a1416d9d12184c77d41619fd6416401481011282039c5a186b706661a9c1b3816082cf339c2028d5882c343ec0b08077106a3a240b384611359058602f81e521521d9439b883525ea33140d48177138a08fc4bd410181ce1adc01486a7034205b47f2839302c204047aa41619fd641646c88d8f080e05820b6cfeb0d6e41640dd8d911b160ffc0b0c1d102da05846b18d3f070e1d3c02a85e51bbd068607386b7005241640d0826d03a206ec6c881a302da05846b18d3f03ae44c20ddc2110255068e35b90591b1236446c78d8b02da09346b18001222a27920d0c1a103a2068c74483ed25ea032c0dd812b0e8a4dd20ddcd911b1e166c6c941a3805a411c6c8816d02c2358c3a78d3e83432e4474490471b1210146c840e7a0b22ef407a81bb12f208fc40780e723e609d2073d059037625e407a823f101e2ef41368feb066606ec02f802920b225e40d08dc90ec61f9407a823f074e17544dd880f1fd62ef40d180e707fe362a073c12b09c6039a0d1c6a71b2204ac36383c102ad068607a90590376))))) (q (q (q (ReplayFast.packedGroup 6 0x9631f80090d42010c00e84b1041205640b282f3025e1ae40128089009600b40ae862f25a21ae418c8a0e82bb1ae48d0860311fe0c6c50740538c62325c31a402580860024097815902ca18fc0e282b1004a014c00b82f30d8a1ae425884dd005a209c2908149063618dc7ac41598c7e2442097c63f1b19010e31f8d8d0085035617b82f302ba4af43b7404380120bd417b863f00862f1c01880d5072605943508ba10c5e0bcc35c819702b207dc0168e07025d059636284b10a7a3204831415980120bd417b804301aa2e84763818315fd04be31f812f0cf629e2097c6ab205e137464c40d580120bd417b863f00862f1c0188b0d1d8e1a8425886ab1c1617449d0853d01aa0ca40b88614825b08f451240d585e6225c17b82f5178e00c435085052652249c3628d308087002435080d51eda010a06ac009025a0354097413b941e1c8c0e8412f85ea08ca096c00905ea0bdc2188232804b1aac1e94009801214f401240098012216c2e485bd0b9618fc675812d028e05249f38bc70062012c15888f710cd04b60da885a804b315465c885a8013216c62a80090a7a32e2004c0250d8a216c2e580090b7a315431f86b909621aac68682c3178e308c09280bf20c643240da40f180be07ac4f140bf83ee0d247038003049e3a3a012c0090d8a216c2de8024805b2f240e88ac516922f0451040258c7e12c43558d0d178e308c0238c3080130dac42d85bd028e0bdc0168019004a00ac25886ab0d8a002429e915d1e3a47fc22f400980320094016814709621aac36280f1069202fc79a85f7001104264878d6881e3051c17b802b0d8a0422077c58d0fa24d62069c12f185e1afc0b280d50276465406980e58b1a4d641ba87d081a730bc09780d5027646540ac81ed0c1a0df41bd86bf0d52034c07880eb01de04b40b485db1e360dd407284311c9238649a082451e160c64482416980a241948a98431079504b62f28e9481a7035409781590c1a0df41bd8c2f0bca034c0aa8baf0afa06044c240d386d604b43208683025e035409d86130c1a069432686b906ea2ad45cf80d314dd04b6097815901aa30bc09d81ed06fa1aa444e80e90bb63c6c2188e49025a34ba09dcc2f18c622ac9a740d58c2605941bd860d028203541b5813a828309148fb88de81ab0dd406a40e5a61237e40c840d582b204bc0b2814101aa07b407886bf01ca051c83786770d521b7428886a502b7177448240e582b204bc0b281410d7e03541b5919b066103563db81ed01de03ac07886410d7e1aa435186a105ee179c30986770cea4c2418c8eab25e60e9406a8ac3037a1c8c072414183da03bc078860d0c820dec27786bf0d521ae490281690b7a0dd44fa8c6302f2197c483930906323aac00186b9061605b41298e711d4e3d947088f6f039217b40ad814082db094c64241699f163d4c1ba8fdc82cb05640f6860d0c8230bc35f86a916860fb47cc802f003a16fc74985e7045a059433b810d0c5e2c3a0b2c1590c1a30bc1f6802f003a19045a185bf0bce08b40aa86bf0d523a4c179837d10ce0dec12284bb03da1ae43418e371c9e4ea4444808d06323aac12f87230006074412982be825f05640f6860d0c820df41bd8c2f11de04bc5a183ed21f600bc00e85bf08c2179c048822c825f0dac1bd815906fa23bc09786a90c2636dc09dcfa916d504be752812f06ea050a097c15906f60df44778641185e05a4309815906f60df4477837502ca30bc35486b9074e0f141e085e50bb60ef478d8857025e064c0b6813b0332189c44e8ce51421066611b890f198104ee52e89df14a22a14939813a82cf0c747ac41658c2605641bd837d11de07b43068641185e1afc35c816501da19cc34181670c9a179474a8375015b02b40d241658c2605641be8c2f14422b140b28221043a29fc0b6c8671d2905a6302846102ce219c2ae416586f60df447781ed02ca03ca0b3c64106f61afc354860508c220842ae82f318c20ab20b2c37b06fa23bc3208c2f0d7e1aa443386790cea1b741ba8cab0286098c06284610332176c66f8f1b18fd0566309836b11a5052e03a806f0f96283c46a410d8d02297a06dc007176501564398223064900a60dc838880231844309800f00aa0f240078055002213bc82c80db021a268c73c8d5f049200a40a5829f045e003c82c801109de268c13081d08297416400884ef00aa036c0868d5f1cf209243408d2a805300442778feb001e268c8bd8efb055200a40e8410da54a054206dcfeb0d8e0044277807d1dbe08ea007cfeb0706184400785790d4e464406d800f021a23046aa812521ca2edc82c880f11e63efc06d800f021a23046aa812521ca2edc82c880f11e6363425a869b002213bc2bc8083046e0a7450d8d2a821b003c08685e11b19043682c814b00aa458c086414b8c22036c0079059002213bc2bc808323e63ba469540db81b6003c2f18d8c81b73a1c007c0db00aa003c028917481ef471c80f400f8c26416400884ef01b6003c4088f5d01ed003e7a8800f03a2228444c4133806607ac42c40db801e00442778feb20b21a9c35a889906ce4da41c085fb1a5632a42fc800c801f015400884ef20b21a9c0998571143e036c0a5880f0bfe003c7d684d71eae08ea06dc1330ae23fac00884ef1c7a287c1c08feb00aa23ec10e86a71fce0044277905926fe) (ReplayFast.packedGroup 6 0xb8c06986ef055a0d143e94029933a19241718d4506d60ab41a28028829327344ce80d713a6017c035817505de05220acc0d713a626740ac816586ce3dd20acc95500be088402f80d713a605a40f28165139a05647b0416582ca05a60b480d713a6017c17c890f025635fc07e87630ff23d8406d89cc82d3035c4e9805f137208740b482f9121e03f43b187650ff21ef4310868924e6132a0b4c22f02cb017c0f280d713a618340d285b50c4205663fe814b8ef645f209ec0d713a60a543aa87f30c4216d4097412588820ebc4d440d780be04944e680d7135e26741b58981022626a2092c125025f18340d241258bd218e44ce865f06d604bc4c040d780be04f406b82251399035e09e821d0c72267402f85bd0152183406b81d117b239fc2a48221182a255417188ed024904f64ce813d02930d9c0f2413d827a2554035805f214a1d8c3f281490ae6108461681a5243a35144e64149933a017c0e5836b0ee630944c0834504e6069209ece0f133904be02f834504e6481410a8246821304ac0fb8e07021104a64aa8f7525a633fa091c8f9159a27c45718aa3149a2942085cbad1792153c5ea405980b23e6a081c123158236f401840db8aba03ea036c5811f9e12b435783dd0a5e13ea021cba50add010632f8c2f18c62c0c718856f099d00e65188c9315b100961b782e30c8a327a00bc06100d9003e02f90a903c9001e003812f0205001e081800500721aac3a386ab000a040c01c8121001e18fc0038301122210a49cf8017027a185200bc6ab000a040c01c8121000e18fc48883010852442c08186ab0c7e1b4c00b80db06022444012800700721af400284b1085200c49cf804109621aac36d8629021604a2020c2e1017224641198dc501d638da00bc017008500e60818301020618fc6c681030426001401c856f1c06214201cc6ab0d7a12c4081828f041e00e42b893650dd2280a01cc10304f218fc35e88f71c620de436d851f008200e20a3c5850555049668d824f04b5003e29e8feb001e001419f4103800a011c29e800f2265011e4d9804681470d140294047800a0d140238a710d7a12c435583671bea014e3228052808f1af400284b1068e07dc05184f104c619140928911020610bc3918046824b191448891c682233cdc55140a38d5612c49b280050d7a3dfc70381f7068e4b2c21780471d620184702405385c629d46e5404fa1960ac2023c347259607dc06c8e071d6100be9658341034a1f2c56682731625009601780248087009c7b68042804b18fc2e5827700a500263e58b78800b028c0888005004a0024258885b024a011c028804d0ff6012467586d1009e0d249aa850710c1011e25886ab008e1b148b78110824b009472d41118c8a2f1c08882af055603a40f6411180121b1425886ab01ab0dd46fa40a3808e001430a40898d8a1aac719885a80df2f5c2018ca2808f009442d806f008e1704002800906923af461e406f804a395a023c02510b616fc2e084b10146192400280090d8a1ae435582cf028e05542bb8579008e3e94161806f047202fa037c02510b6170425880a3000a16fc35586b90d8a0b3c0a381550aee011c7458fa5086215e40a4864919d6142c79d808903ea372c025cb6b1c0e37b2023c649002e02cc0608bc7117612942ef814a800b001432480470a7a0094258885b0146177c5e38984800b4f0c023853d004a002436284b10d561b442bb857920c6216c1cb80050b9a38e400d8f0e800b400448d800520dd011e29e8025001212c496c8ceb20c6216c7a880470e1e432448d404781464324437402581a60094025804705ee0bd41798009096214f40ac88d919d5009602589b30049012e02382f705ea0bcc004806f0095009617a80090962009411992c30ff61b44049c2f505e607b47ee82e5062900961798009008e0bd4258802509d619145da40258d720bcc0048047026200b401282f50da24c745e38093053603a406a894b0691035606a8dcb1c0d03564298ded1cf22032049c6d105ea0bcc00486c509621aac18a8c471c9e4c3a037c5770c964cfc0b2890d0062049c1cd924a8097011c01282f705ea0bcc3508009096215dc325933f02ca243401881272652044420e80d4808f1aac3228f0d0c8a244402382f505ee012c03780310726009425880d5012615e40df40938c8a011c17a82f7009601bc0188393086212c43558c2b1aa21b1435c852106363e32025c00905e60bd460f85e505ea00241798c1f0466011e17a82f3001201440258c1e804b002417982f5004a05940ac853d0d4231043228f8f008e307c026811705c60492023c0470112024c08b8c6b18c2252a0b2c4b10c960254104804d2639056625883d90da215e47c78ceb20322ed2012c645004a36340fb402594e20bd41798009004a19146c68c6b18c208cc44b412585ea0bcc00486c509621aac6c6831518d6311a012c6a10c92009417b84310bce29c46f48f9f0012013e1718f30804b48ec01240438da208cc5e34025a4be1242004c04300120bdc31f80251b1a049a021c00900860c648314043804a013409286b900120bcc027863f008e05641588c31069207dc703868110a600b2012c63f1222009431f80090d4212c402182090a4618bc00e89dc804b002402186a1188212c4104801d0c7e05940ac8053004a0a6457f86610851)) (q (ReplayFast.packedGroup 6 0x13c759403f80a63d2c01f8a08820b3b4c3648c98807f014c120803f16fa03f41d881db1559037611d80d58d92283a046cf4b0d6a023406488670c8a1a9c05c8235059633c415640c990ce23bc52580ce811b219c322862d111223bc339826305623bec716860480a70324046836700a5023604680dd01fa035419f83190c22043407e85cf179a089436481dc8193023407e86b503b204140a480d50e220cfc064810d06ea08940aa87e90ece429459841498252372a086cadb15c21e5c56340f3946628dc3cb8a22811b037400393c3040615f42e78bbf000e30bc04680b706fa1bbc0a4408d8c8a173c5df823510ce2ebc0468e3701e60ab43d581f106ea052206ec0fd0b9e0374952815d00a604320aec0dd01fa173c9528367021b04340a44157988e35e414340dd800e3d5c06e410d821a18441e48d5f02ae0566252929720ed055e05d85990a8239a444c410d86ea191461790d7278612944b8857d01d60ac46f28291197d035632280fd0d6a173c35386111fd6055c3408677113246340f3848516e21294831850709fe043407583c902920ac40cf82cf01aa3bec0ae862e82af03f42e78157016e00fc1be8379040a05247f586110d6a1914353853d13662f345078ea326f614e415840c9819215bc1be88c482af3fac30880fd0d4e055c32f8ce10ade38dc44c820510ce463435c8c2f02ca464426e8a0e82af03f42e7803f02ae0f240b28c2f02b205220b2c0fd0b9e0f243088bcd141d055e07e86110d6a00fc7f586a70a7a26cc7998bcd03ee283c9be81570326342c3918ed31cea067449e41599fd619143538bbf141e024c28040538c8a1ad4353801105c63d1491d82030e1a02ec09488e91b96014c2be913109a238dc6234155a2ca05541d78bde82ab47548b28c0882932df40a48611171d052655680fd132a0ec435a813d0a4e266a09ec011239904c600b830482531b2400840fd81fa01f2092d077168904160f38860820314b401440ff95c6069451c8bfd16a62fbc52786af023a4d4c3da8cbc81fb184c5e440e9901e09ca06cc8f9044a304206bc11d26b64534577887d0f7d02d60d28b2515362bbc1128078815f06944908581012d02764358308812f2c841398ade810b2fec58e827315b501ee35c8b23066a2b8a01fc017007d01be76581fc808f0cd458a402980de273400780d713a6017c0238e6b005201ec2a3906b220a04541d38a6301f901ee00780290ae2280c205807a8053035c4e9806f139a16cc014805f01b203fc03d89c0808f035c4e9806f139a16cc014800f00be0f0c02380ff138101ee06b89d300de27342d98029135e003c4ce884b008e1bbc7358125016e255403789cd01ae274c014800f133a017c03b809d00ae15e40f881e516f60702037c02901ae274c007805f229e01bc1e1860d008e069408289c080df267406b89d302ca017c4ce800f0052255403d806f01ae021404e806b0442345409e931102620362037c6411b7638740508bc5003a27740e8822100dd0216320836d1f1501ee4a28029013a017c4aa89af074e074424d92370f521d6487c80d713a605944ce402984c6003e02f8029121e02144aa800f0f7e1d9c11080fc801f01ec014812b121e003c20589b9133a212c8a689c10dde128c5e189c7265e414c1d385a90b4a36cc6b840858052243c4dc805f010a087407e87650f7a45344e0807b0c96003c205899d10961bbc04884a3105a11844e383a7265d021603d8029121e26e44ce805f109630f46188eeb06ce024419981e50dde4d6c4e0407b810a267403d8955005230f46188ccd1dd5021604286cf00f6255406b89d3135e003c06c805f0052251448789b9133a212c10e8ed501fa27343b2822b04521ef4639914d138205a41b38ea0810b01ec4aa80d713a626bc02f8029128a26e4042821d1daa05544e6408580f625544ce8085015e025c03b8c30815f267406b89d3092a417c6a28c3d0c9a217c4e6409780f6255406b89d3135e26e422187a302aa1f8c4ec89cc810b26bc4dc83ad135101ee4d780290256243c4a2800f01ae0a24040898f00f602e407485871b763874050801b050224cc21a8d811b460a2c6cd4029801e26e406b89d300be00a44aa82f903ca0bbc04289af01b215d46a289cd1cd60ecc710812919a205cc6a940858052035c4e982f91eea15ec11b834d1a8a39ac5e74029801e035c0148ea517760362014c9cd133a003c20589b901ae017c32282e300521f9c3f487a70f7a1d9c04b825d0b5a4dc415689af01b2087403b83b30ea6248c042844303ca125440d82ff2149025e4e680290fce1ef43ef8771133a003c20589b901ae017c4258097135e03643a985751382040490680b503c9025e17186450af6025c6ee8731009e4f9a014c99d05c6003c20589b901ae274c4ec89af0af6025c6ee80af0e61003e4dc80d713a626740ac802904ba003c0a48367139a2f2c7b089af0fee1f8c4ec400f805209744dc80d713a6267402f8945121e05c44e6860d00d606942da86210fee1d849b3800f06c226020b8c02904ba05644dc80d713a6267402f884b1ec21fdc3b087e30f7203f44ec914d043a26bc4e08c3101221bba0a4c0d713a62eec75289c7135e4a244d44029933a0564014821d187900a60ac89b900be0524014890f01fa1d943de914d138205a64ce86491096) (q (ReplayFast.packedGroup 6 0x30bc00683ed0096208c30992cb0c8213842f38b61017d012e00a8c2f0c1a0fb4069802f00fe0054069800d06824b2c015802f09621aa43068d03006a012c38a9067028a43ac17c80be809703cc74e9043120900d6306800d002a034c2588c2f005e1aa41079153009a41945e88ceb27420fb429e811725960d1c025401580b2184c131802f001a19043068d5d002a01747a1818d0d0600d45b5405d8c82003400a86130bce1a7c07092cb06923ad200ac00d04c619043068d5d0c264b2c02c83c71b2e069400a808b219a0174341936b02ce2daa045c60d0c8235746cb81a500ba48145378fcb1a0d01765b58b8b07ba223a02cc02f001a190433c89ef20ea1b744888598805f098c006802b10ee00bc36c88be805f00ac00688770c821aec35e8d5d0d7e1ad41a092cb0d3600bc35d86b5034a1afc35e864d0daa4dac02c809700060f740578f9c805f19046ae83412596069402e85e51b9e454c070809700063874057802f254a3d5c0a98a150bda3e7202ec1a500ba3be47cb8fa70bda095c0018deb1ecd01760d28f831c0a0f7477b824f04ae000c6f58f6480b32ef45ea85b50215003600683c1078e19046c6802b0d52183430985db1b2e016434d86a309660d9c1b68eb910da086c1b5824880b3184c00685db0c1a00a402c8b43077e0f1c3548d4509ba017435f83610d4a041c582405d868a00849b486bd00fd016660d800d8c823634015860d001a2ec488280158c26151a006c01506ce0164006805d0962034c01586690c9a183432086a90c2619dc02685e70b7e014c05683ed068a283a026c04d207d01761b6802b002a19a4991864106ce0034069805d0dde02dc0458d8d19d614f404f81e90c0e435c03583450f9604b204fc00d19d614f41b380d300ba1bbc1738eac801b005433b836d0056005433493230c823e2c1b3810706de022c31380590c1a1aa41b5800d0db636343098ead0c0e0e0c0a8806b02de151c422408b91de409202cc6d7002900d62a38e68802b0d9c320809f1ade1aa41b5805d0c26005402c808b0d3636348a981270069022e8a9836b06da1b7481f836f029e38f438686d309b2022a04fc059002a0dac02e861306da18340a086410d521a7c3508699207e0c8c36e836f1c7a1c341c081a500a6027c0014059802a0dac02e861306da18340a086410d521af46178b030962189c81f80a70bcd00561b5805d0c260db43068141002a0dbc02c8c2f0c4e029e1a2815a80b300ac00a86990dba03141b7801d06d60174309836d0c1a05043208d8d143638f438682c7070240942ee8bc5034a014c3e580a7000500561b5801b00320bf430986411b1a00ac43f8ef1002a053c04586831eae016436e408b870a0e0407940598d3600d62a384e8805716f43db805906ce00ac0b18d6e8057197c02c836706d6190401a8d8d0c264d3c2ae87b70d520f1c1e09331204e00ac10b814f23ce022c98087950db23822045c38507021b4c27180f280b300d402c83c11cf9016601a934f0aba1edc2de8f6d1ade3dec863804d113610a40a18577041209ec045869b05d219ca01ac6130f6e16f4054813b1ade4b2c24c803500b104ee054934f0aba197c3db85bd1eda1aa402c86bd01a62c0c99882cb06fe0f1413e8be881534d3c3db8f6d06ce0524054813b1c6e0b9c377805882933db40a4805990c61edc2de805906ce05746b7820b204d05763098863269e01641b387b70c1a19043548d97027638dc73b83ab1c3104ee2228e7924fa09fa02cc5610cbe184c1a087b70c1a3f449658003269e4ddc0d28ebb00b100d69a7855d1eda183432f87b70b7a190435486bd01a62c0c99886dd059623bc0e592f5118a19cc1a0835720863bc48c586d3024a00d4225813a82ab0dd459741498dde0b9c05c86bd06ce197c631867323b61302092c6a907d103ce39180288193025c0d2406f950e192456f860d034a01bc0798b51019224441ba8bed16422e9c08e810d847e07ea064c1a501920dd41a080971b9e0582079ca870c1a069407980c9171503ce56f82ef00de1aa41e18b3d17da2ef475d8a7717b903362f4880f012d03265fe8adf00a60dac1b38b2116a205dc4949213214d030e110918e81673d4c0548fdc810b24c448b8f8880a7005c02f80530c260cd419d86b912fa3e8c112807d06661a9c19a833b0d7218444bf808520c625e43cb8f7f12e9021635c836712de0bbc199861112fe01947f585270d6a25dc1d881cd186e0ce4576893480a70cd419d86b91301011e030805e807f011c55680b3007e1f6c029808522ca1fa43b380470e224ae457c40b3807e1f6c02991650fd21d9c35c90a5008e0dd45984085807e011c53340678d6a1a9c1068bcc80a718445c7804786de03f4308803f0fb60dac40780b3168a03343348c2f24d20d9c0948085019219fc40c80670fce1fa43de87671f12011c13180c315a209cc58a4047807e0dac0598b450d4e0324094867f0da630bc308880f010a03f43ed8367019a19a4934881900ce1f9c3de8f89024a121402985cf045e00440798d8d02ca011c56840f381fa38bc345857d01e6137c66f40c98252014c1c440b380221b2402980bb01662b5a033d2191812487454440538c2200fc2e7822f06d6203c0948385120900fe35a864500a600fc171923b1c1e019c334866b06de03243868889235a) (ReplayFast.packedGroup 6 0x2fd2064cbf50192184458b8ad301d22fc2064c36b0095016e029805b0b9e01f41d888f91286074a02dc9b70b9e016a061c8670157191493b870c813b1da43b8917d004e2bba042c699013900d62d885b5182100ae35a803515b200ac042808b15cd021635a86bf0d76069435e8adf15360214562402b8d7a1ad456f84a90d7606940158acd0fea2b12015c6b514a21afc35d81a500e61af456f86ad01561f8c3f7921d15ce00ac47c8b63158902ae35a8a510d7e2a6c35d81a50d5a1a6c3ba87cf015623e42da8ab506ce2a8c1788a9f16121b9c20581730fbe3b2490e811115ce3a944f840ab8c861af435a8adf0d32197c168862f1afa2b8a04ec6d70aa9025e1b392ca806b027401a80c50d6a1aec0d286bf163608fc35e86ad01162fe454285b5140a1d8c47e8baa806b027435a86bb034a1afc35e86ad006a0314045809700a603245a88bbd150e30146a7811f018602ac16b82d90c9e018468f40c985da12a40648a5d16b63a5c50240c9895208fc0648a7f15220f742da87910fda17ca064c05325da1d743b48026812f2c8404b8aee818b022c015409780a62ca404585b514b2025c058c75d25d900d604e808b00560be41b386b50069027635a809d17ea02c435a80b586ce2e62058c6b500a61af4600810116ad027604e86b50d7607840d2409d8d6a1aec0d285b1018a1afc35e869116362c84029822511462c4c04e88050169027658d80b10139031635a86bd1d7502fe732824681671a8ca0393c51ff902b61b38613015a06cc30880b306d6203c8ec8383120a417c11740b38db602b630880ad0c260e0c1b590d50492226433b807d20ee02cc61c40ad8706004430890d506d609248ec88990d4e1e7c1e484dd205d02a6054866d116e0e14443836d015902ce0338cdb07d902be2f68002815302bc0548614815f0d9c32f836b113201941b691d9015b21a471b40a9805a00aa053c677013d02960658e4c814707c4815808f10f633ea038ce2d00e1027e1aa8bb281371af46fc921501de501c3008d6a81330dac55f40978d5e3b12046cd6b06b24852045c613005a32c45b5407f8a5e416a034c68100d1016602c800280e708fc54d406f85ca4f62036c16b0d05017600288570af901660d2823f1601013e54a8e4f0036026c02740458a662fba016c02d17761aa459e83c306d60db41b3804518c601ca016d23b06d61924354836d005a001c37780591d4a0d9c936805d269e197c0908fc480b348ec01686ef000e1aa47a282e30c9215f41aa91ad0122013c894402d86ce183402c82e30c923634309836b00da1a0c03583450a8e477c7ac802c80db183402c82e30d523d143248d8d0c2606941b7819506d605fc323836d0512022c6af807f043a1eac52a85bd269e198473d840b21ae372c19980a5011a355c03784df00da2484136408d947201b451a407f986230ac059405980fe0db43548f4505c619242be8e0f00b2114c22b8f5306ce34d202cc6a91e8a15f4707836d05c648ec32486830cd22ecc1b386d700b101fe1b6923b05c61924752836700fe1a0c71b866917660174936407f86da0d9c752836b05c601fc02e85bd0cc2184c86b92fe80ff18341b5817f1abe0b8c61e87b70c2617941a98ebb0a7e3d046418e04808b48ec306836d0d523d14171864907862eec59e807f092a022c02e85bd269e198477988630c26157c86b80eb1d7602344818045034902361b6923b0d522cf403f8f4505c60f0c5dd808b00ba16f433090d71b960ccc3248ef301d630c430680990c26218c12e8d5f06d605fc0d2808d15362b1411f826c811b3edc5778b511be22d3a045c2e31c8630f203fc6a9167a2eec1e1836d06d60b8c71b80738c26028c02ecfdd0f56386202cc1572359012e5af806113210126617808c805f165c5bb402780a6413a010c3410191003e309804b06f6034c35f800d005619043548ebb0c1a0dd411b837d0092009c02680bb005e17742f2915320ca1a941b584c300b2008433c90c30dba0e84302800e80b302ec01584a31ee6003a010c0d30d7e00bc30685e50c8200ac1ba8edf0d720084341402f86d619041be80d306f6003475d860d0092009c02686bf005e00ac1ba823700b21aa402e84d31a4101763548e3a80b3190402680bb06f6034c35f802b0d5219e4340862721861b74017859916fe20b430283a11975009e01381f3048a0dac9928d2080931aa4069860d0d7e0dec351818706fa0dd40068ebb0056190402c804d017601742f29065207e012403986790d02189c36e86050b324c8400740738d7e034c30686a90d46003475d837b030e0c6412a405d8c820df4069800d1d760dd435186a10d52183435f837b030e01640268d6f077a00bc1738d2080b307cc6908107264901361bd86bf019e1c341b589ee809700340698542801f183400a800d0c82184c76f92cb0a7e3aec00784a5046a164c1be81e3068238940d293350199003e00680150c2614fc05b802f22a6003a010c64d1cd202b2007c00f237e05341a48020806b4b2c1a48108805f02e400686130c1a3b7c70c8245034a3aec29f8d210d0219e41388b6b1a36126c7c04015801a1aa435e80d30972163c33a92150cd6077c5f1837f1ad6063c2df861320062d9a006c00d0c26234c3208035002a0efc0394015805e005425886a901a6183468180350c26)))) (q (q (ReplayFast.packedGroup 6 0x16d4480401786da0dac17186450f560ab400b88d102a20f0c0a481450a7e335a00bc9250f56005c51e82e30c8a0ab403b836b164a2d5c573803f02ee3d7a00bc2e306de02aa000c617124a1af461786ef017202dc000836716ae005c051806b01861eac5d74017947a185c000803f02ee00d42bf8016806b2b9c1778617000200fc35e836b0dba2184592864d034a1ac42da90a724461dd454687ff000e12ac5fa4001924a1bbc05b8c2f0d7a000425c858d06ce0dac430811727ca055c8f7401797320d9c5738b9906da30444928b5705de005c32180e1147a05dc04181a5006a02d460086ef05ce0d543269223151a46b40488f48816b12b4081903081072b9c17789250cca027c6cc8c2f1801005e5ab854b173230445f280b5034a218435d929d002e01f49448bf5000e3ae4041401795ce0bbc5cc854b124a300471e8d99004a005c51e40b595ce2d5c177854b006a02d4600888d095a040e357903c816b00d42a58e3515ce2d5c1778b9906da1af4617842d06d62c943588e85094e12ac08e8bf5000e020e00b8e2f19f900060b085750052249400084b301062d5c19b818b05f236bc93f84270205020e070806b0696042c2bc85750056049a035cb99002f02d45ab8883002e300408c86d1139a01ac08d836b164a020c09b82370706383208dc6d115ce046c0b981bf022a3eda08dcae714ae3f5a08ccae7024200fc71a85811f9a052c3ea4017816a220c5ab8ae7124a2bb4199836b22fa2c943ba876114ae4902000cbf5023628f408c81eb000214d45cc836715ce01ac5ab852d0e66005c49c8c0082370384000c53517ea2b9c035811b000202d45ab891d0a5a00fc5cc8c010cea197c04c400197ea2b9c546811b17ca28f4095808103d600043038e1d14ae35820b0c645024105766ce8d6480ab08bc029812b195e015468541559e020ffc782401d847601f200dc05301a9006600d8019003a02c417e84c3007103d660b8d2080bb014c5c5861101ea2aac02e8b87044a07848e2815515ed056e1d78dfa82ab1fa43b390a502a901763098b8a8027004c02e409b8026026a05fc013017d0236009808c82af004c76741538026394a0a8c0131679051e0098146829f004c41a40f9802603e20a6c013205d05260098f6a828b004c5ae41438026061a09fc0131a1904ee00981ae8273004c0d64131802637d2097c0131c7104b60098a288253004c48441278026385a090c0131245047e0098eaa823b004c623411780263232088c0130c49042e00991908213004c9bd410780264e32080c0131ddd03fe0098f4481fb004c83040f380263a4a076c013220103a6009911e81af004c107403980261a9200bc03f002e00e448e904b13e1034e00986d2818f004c1a640b1803600742e6409d8cbe1b7203dc01327f100fe065803e808b14cc264403f808a00fc0634045808a0274603822515c5011604e8c0701fa01ec57180d313662fbc0228131005101ee5c9807b06d62c8a03dc0fd00f62b8c04e8c071516089c92087630f4a1f9417680d717c20ebc24d884f19b210f40d28c911819027604580d3013a031417c409d825e2a2c5a980d717c2247c0698b9301fa453c00780c5008a2fbc5718b23181a0eb417786b104ca16d49558bfd15da0ccc04e80b081c3004c7c240d780263e14069c0d70c26034c01f8b8c81af034c5c94079844e01e2069c36b01c2035c06980ed14722c8c6038bef05da03f402283b101d103b607080d701a62c8c60389d7181a0c0407e811317c1038606b802d001a03840698a3917de04740168a8b123e03143068c0d06ce06945a985b501fe30bc04f807b0c9a21d2070c0d316460bb451c8be101c22fbc07e83ad008a03a603d8a7c81c300b400640d795c6034e01f80c70197018403e40c78c26270a009d3df01961aa435580d7091e004c0698ca107263f8c71680c681a703a4065401381ae01f4201801301a619dc06580e90d561aa436686cf107e123c07040e98d4e1aac282853e8027032c00986cd0d0604e465640d781d201f435486ab0792322406b40e981d2333c65340e98d561aa436686cf107e01f41fe8c89195a19dc065848501c3027c0348af481af38ac20283ff1935031e2ff80c681971a448d180130d9a1a0c33280ca818f031c12b825318b1031e0098c5d049e31ba009c681018e03a436786a90d4e1aac3668013045e038423283c901ae295c37040d781ae1a9c54040e980fa031c35386ab0d0203b4652840701d103b6340807d0d521a9c1fe8013045e295c63340d78d520a2411780d681c31aa4353861501c2319c07685ff049e31e2076c07d018e1a9c3558ca507fe151465640e180fa031c35386ab07fa100c20380e101d3151465340e1818e1a9c35593c90a8a328206bc0d70512031c35486a70d563aec52b8c6881af1a9c06393e881a71aa435386ab0845031e069836b018d034e06382e71dce1bba063c0130d5208bc5a380c6819b03b40fc40cb8d521a9c30a407d9bf62dac1b380cb14fe01f40168b6a81970a24065800f00f9032e562893716920a240658bc9162201f430680c5001a06945ea8bb90b6a1ac439a84ab153e28847528e0481972b1403e928b251a033458882ed144201f40c486a9019629fc5a48b6b018a00345ea8bb9027e035c5de40cd80fa003c065c08b00f9032602580c90252) (q (ReplayFast.packedGroup 6 0x19146318004803b001c0098ce10c8a006407f855b06ce05ec02040138d7e021400c4007800e1ad40144007802600641bb801d01fe022c322806b000e021c131802f0dba0de401488ef004a1a0c018803706ce012201bc3791dbe1664934803706be0a6c2308d85020202c4094403786ae024c1578095174500be0098019000e00743228677006201bc01b40078026006407f80070afa234400e808b0c8a01ac1bc802910ce01f401783c900be026c341405f91a200741bc886706ee033c07f808b0c8a01ac33b80eb0dba4894158855706ae3bec0974007802600641b38645002624440038035031a01f40358bcd01fe022c02f801a8137014c055405f82fa473201ac08b0121004e0458013012100160028034802702d41ba801300bd024e22d93dd055d004e1ba836b01161914035800506fa4f0c5df80930092019c2be80131b5a19d443c809a80bf0dac0fb807d0d72022c0358edf0196079402f82ef191602dc4e480b3137502de1008ed6816b0dac35c808b00d601f4056805b000e3b7c0fb8a0700c200b44e789bf01670f742978eaf0d923b02056c0611395027e5368b9b00f22cda046c8f9011a027c5f940a7a45e0bbc599409f96aa4ff44e5408d813e264c59b90a50ec61f94536921d011a273a04fc225011a079409a8948811b012c133888a80e32ce453781351569019606490211ab626ea027c2e500731afc4688372806f20e436e83790b0500be5e683ed21f60e7c046402583263f540878036803b022c5df401980521ad40178025003a285c03586130072019400c80bf013e01f45e68677014e02e4734402f804a00a435a806b185e04f467b80ad005e13fc36e915703b201c403e86130d9219dc029804f141d01c601486b5004a04f40358c2f015a00bc27f86dd097601f401c8613067e014c04f867700e2283a056c14f07d900be6178029004a1ad4309802f015a19145df8867009201040988146815b00a435a813d00d602f430986c9013e08bc48240a98a1e03d201cc02500521ad401c853d239900e6012801d00521ad401c81d91a4e455a01cc029004a019403586b50c2600e47f5880f19ee027c056872309aa02a448240ad80521ad404f806b101e014c0018feb003a184c482822f015226cc26a84d11c5e2504076894c81533bec6f2812f01ae0bf204fc025040a00a2032c025003a28740144039867e00960148039002214f49b48065004a0dbc31380b5048202b2027c22f00a601f43318723006632ba012c0110d921ad4029806b0a7a2f3403e86130176125c2428025141e08bc26e8663195e00cc39180c7015900e60148011007230bc2a0403980ca00e4027809e814f04241e7404f80d600a435a80c300ca00e4027807d00221b2407086430c26014c2a080ab0dde01540848e2d00dd013e25080a6807300e401480110d92034201cc0290022019417386ef0a8100de8168038803b00a435a813d00521ad400e88d1016e4fdc01b8627237500de014806b0d6a02a40a9804f016615040358029101e1b2400e80b70d6a02a40a9804f01662f3403e8613096615c42b68037022e2cac0688f3f02b2442418680f9240232fa068c0ad071102f607e8246816f01ac01486b50152054c02780b3179a01f400e88d10c2602f405b8865254a2ecc1e48e5f0caa02e615080d504a213f2059c675018603ba027c6b502ae07ba00ec153003a191402780290d6a23440ac897114bd007605980290d6a01ac05c80c3003902ce05480290d6a184c03589b3096615c4432811726be15a405987568187053c45c40b98c8a00a482f868305ba14a200ec0290c260f2403e801b80360072055c0d51cd1013e0a980a900521ad409882371fba09bc05585290db6461479f8645097e07bc2b585750cf2013a055c0111e9e02b445a40a980521ad431c865f013a02a4317855901a502a601486b5013a164c468869f015623840838f3f05ca02a405accc9002102ae01486b51c3e042a051c07b040d02660358c24812301ac30a4073811601ac0d283412596000c039822104e62962041cee11a0a0a34776406b8c2200a2028cab5060e0bb4580402380f62ce45bc8ab5136605840158b8500a2008c062809d034a0004472825d1b2a201a028c9b3170a058401f8b79005a4a2403e403181162efc0438de51df603dc07d8031012a0144230403b86ea0d044824029819600a2016c083165201ac5cf88f9007600b4306800d034a314c35880d10219020e1b58b9e80d703640688001173e23e401d8a41125e016c8f88b5b214a1d8c3ae87e50ee247140d2836b0d7621843328b29270205cc0bb803f0ae212cc2c8856d013e055c943403b973e00ec03589b317f100ee01d8bf900d7038406888f923e22d6c1778029245e2b9401f8099180900ee8f88b5b01a223e4548892f229e000411390a50eba1da4014836b1652425c6698c04806b15f4069402796964294564401786f61afc33940019732005c1b58b2500022a34573802718021af463181cb06ce049a013c2ed00a643c43ae876909de1acc30580270349005e0008a8d15ce30441b38b5705de014c01d90f080030d9c0008e0f0c2a04b4011400198220dac59280ff15ce2d5c17780011802185c03e8035002e30f412e8f111fba04c45878219094e04e40d285b525c21dd41a7403580561aec2b881a5007e) (ReplayFast.packedGroup 6 0x475c03f857b00964b74597400d808e01f2004cb470d7208bc141800922ca1f7c3f487f30eb2003454e8a4511f209940ae8d6705263b7414a82eb05aa0c7403b861d00ce17b4041400d968e45943f487670d7201f4852806103c900265998aaf14d200f45cb4007800a0dd435c8613000601ac5a38ab1119e2e5459a80070dd618e41d3815b06fa2dd402680691b81001e5588b95166a322c5cd40058c2608bc03e800300d6006440780e106ce0be402b81ab168e197c1e4806700a6002c57e8ab116ea044c5ca400380d6000c0028019000e0024043807d0022006c0068613101e08bc5ca8b4714162bec534849b010208fc76c8dbb1a01003603e8053000a00640048007000601ac0d286150682031400680db00560ddc4688249002a008476f853f1d764d3200dc011000a00640048087000e004e5bc861316e5004600280190012021c003806b00222a9c5ba81e115e5004603e80050006001c035801313c629140088ab08027044c57e8a53002227ca004c06b000e002403e80611331002600480030c2608bc0358005101e1ad400380130cf2473436489048027014c00486130006001c5a380090d6a1b740358005000e004c8c691cc802700240018613045e01ac002880f000e0cfc6e3400b9d061b24135815504da17b42028f088013001400c8377000e01ac00580910012050400d400b80161b6c048806b034a001c0028019001217944078097168601cc6e3400b800e001400c800300d6004c0058641001a00242ed85e5101e025c015812500e60f446bd400b80260e9c01f8003000e000400e802d156a284453782271e0e2e146d0800a803b01ac0d28007000a006400186390cbe027404c87d70d7a007a009c06b034a001c00280190006004c36e869b0d7a00ac006801d0c7202643eb801fa6ee295c04b8341045e371a00ec06b034a000c0068001007e001c002802d003a295c90c87e90ece014408a8c751dc62de200ecdd5156a284453787e70fd2089c3d3876700a2045463a8ba916f1004e33c806b000a00640038013000217ec004801b812e0162009c06b000a006400380030b9e203c117803a8017098c5bc4009800e001477a4007800a0d9c00c4005800e053403e80050006003c35c806b06d60dd400488f9013e02b2004c003001e00141ba836b0d720024117800b168e07dc4cb8ed71d1e1b2418f8312801701ac00186b9001e001403e836b06ea001c06385b3168e174c3f48767045e03a411b800b004e126c5358ee48017000c03e836b000e031c0058aa7148a278c008c3af0102038a005c3750d721afc1b58003001e001403e800700121b742bf91c504021f7c34687c122ee01fc025839900b9002601680710001001e3688003001e0dec35f86b900d601f40038edf001208bc30a86c900161b741be80110026054c2ab83c90286057c06a40138b3238f4060804c80231b442b8911b1c7a0132005c0030d7e0024035800f0c2a001c76f807d0d7219dc2a084dd01a9002635f806b000e3b7c001800f001219dc03e8615002207dc117801b1931002600386d1000a000c007837b0d7e0dac36e80090aee15c47ab8e3d05d21a0a004c07d1346002c004805a801704ac0fb8ed710e635ca004c04b1e2a0172003c6bf00d630bc00383ed01e6002418c8feb0051002603586bf0006003c0038c2f07da03cc118918d0dba19e418c83271209001e003800b007e0dd4004801304c6007428386db0006001411b800f0d7201ac1b580290d9208bc04681f7003e00cc8fc401d8026002400186bf001e01f401486cb003a08bc18f831d0d02114c0548520803b000c00786b906d608bc0fb8105003704cc68d4013800e002c2be8009000601ac002800f06ea1b4436d8bc500261a84387808919d614f4014401386d60014001800f046e1ae442d82eb0632418c016800102464b345374009800e002c03e86bf0012004c2be84b1023e22c2009c26300521afc36e867706d6000c00786b9045e07dc08280550266018a004c6bf0dba19dc1b58007001601f40028003001e1ae4035869f0d4202c48608f17063e0024131931f02020352004c57d014205f429e800880171afc072400780d643ec003858d0cea157c1d1813a800f01ac87d8075000a000c00786bf1a8e01a4225807d0d72037430a400580060dec35f86b900d618e432f8ce106ea027440c810b280615640938069005201f40cd80dc800719140698007003a0dac1ba837b002602740f38ce10cbe022c322806b281a000c0518673083e05ec13180691c7a16640668a1b0836029431985af0d42097414d846100fa04446728a27141a002c0028acf13d22abc2f789e6801727f44ff81cd13f50016177917d0eea1ffc357805c8007001c00e837500260274a06837b0d72338432f808b0c8a01ac002801b11a2244402780390aae01b486b80eb1abe01f41e4800b043a47dc30a8de5027e355c0018a0113da28ec4d586ea80070f2403e86b900061b2418f826d0e8609ac4d1893f030a039a001c16d0005006e0028007003a0dac1bd86b9002602740f3865f19c219140358e3d0b321c340fc848f06d2006c0d28e0706923adc0578eae8037001c009809d11ca00741ba837b0c8a33840f380051c7a1c348ee8599091e0dac0fc82c70d72022c03e801b020a05f476b80f1044a346a002c01d000e))) (q (ReplayFast.packedGroup 3 0x1d9c4218b35100e2cb2003c003000a26cc0258645024200fc309807b00fa2abc009928900a62e5c02180a7132d001603e86b50c26000c035822f000a1ae41bd837506d62d1c003837d001218e432f8ce1013a20640cd804d001a2ccc55790a50eba1d943b887bd22fa097461d83a10b92050c0058dc7074e0c7c364901110de0b0470a8beb00c9003600686b500d6000c309800506f60dd41b580070012027431c865f1032102c2bf837d19c201340cd8b470d7208bc03e883b0022296c5309099002e15ec047806902e6410c23481bd195e3e1c68d40118eb648743e187e70fd21ef43b390f1214a0c243468b2d022a) (q (ReplayFast.packedGroup 2 0x29bc007807900010016002800786ce0dac00c4005800a19140018121007e26cc03d807d00d6012c003885d0016010c00c86b90011002e255800b095648cc8bb87bb04b22e6a005d17711f100260018005136601ec03e800710ba1914090803f009612ac035800915622a9c06f80448013475c3dd87bf0fca) (ReplayFast.packedGroup 1 0x300d600140d28007156a002400582f906ea031458081e10001002e00280348013001400380030046006435c8005000e2ce455a806b034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35924 : (runProg 6 (evenMask 217) (s35924,get4 s35924 0) p35924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h20 h48 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35924 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4974,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z5805 u60 60),Z1829,Z1829⟩,⟨Z2651,Z7220,Z2651,Z2651⟩⟩,⟨⟨Z267,Z4240,Z267,Z267⟩,⟨Z1072,(R Z5266 u60 60),Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6462,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7372,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4556,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5441 u32 32) u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2217,Z6946,Z2217,Z2217⟩,⟨Z3376,Z7539,Z3376,Z3376⟩⟩,⟨⟨Z625,(R (R Z4811 u60 60) u76 76),Z625,Z625⟩,⟨(R u95 Z1637 95),(R Z5612 u32 32),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u48 Z2402 48),Z7090,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3632,Z7718,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z875 20),(R (R Z5000 u60 60) u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1905,Z6062,Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z7250,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4328,Z298,Z298⟩,⟨Z1114,(R Z5335 u90 90),Z1114,Z1114⟩,⟨(R u120 Z2059 120),Z6614,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2962 121),Z7427,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,Z4675,Z462,Z462⟩,⟨(R u95 Z1374 95),(R Z5479 u60 60),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2239,Z6988,Z2239,Z2239⟩,⟨Z3425,Z7589,Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R Z4839 u76 76) u100 100),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5653 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2463 48),Z7122,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3670,Z7754,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4020 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u3 3),(R Z5052 u60 60),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6206,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7282,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4404,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6893,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z7470,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4746 u76 76),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5524 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7042,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3472,Z7619,Z3472,Z3472⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4874 u60 60) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,(R (R Z5678 u60 60) u100 100),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z7163,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7829,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4092,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1027,(R Z5236 u32 32),Z1027,Z1027⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R u120 Z2854 120),Z7317,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4484 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5392 u90 90),Z1222,Z1222⟩,⟨Z2177,Z6919,Z2177,Z2177⟩,⟨Z3318,Z7505,Z3318,Z3318⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4789 u76 76) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 Z1580 95),(R (R Z5589 u32 32) u100 100),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2332,Z7068,Z2332,Z2332⟩,⟨Z3566,Z7674,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R Z4937 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u3 3),(R Z5730 u60 60),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 Z2598 116),Z7195,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4983 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u52 52),Z5828,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2659,Z7224,Z2659,Z2659⟩⟩,⟨⟨Z285,(R (R Z4266 u90 90) u100 100),Z285,Z285⟩,⟨Z1076,Z5288,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6506,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7387,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4572,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5446 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2223,Z6961,Z2223,Z2223⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4821 u76 76),Z632,Z632⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5621 u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2427 u63 63),Z7099,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3642,Z7723,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z5013,Z897,Z897⟩,⟨Z1919,Z6082,Z1919,Z1919⟩,⟨Z2758,Z7256,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z309 7),Z4348,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R (R Z5342 u32 32) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z6650,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7437,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4702 u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1379 95),(R Z5504 u60 60),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u48 Z2243 48),Z6997,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3433,Z7593,Z3433,Z3433⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4847 u60 60) u76 76) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1713,(R Z5658 u100 100),Z1713,Z1713⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7130,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3679,Z7759,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u60 60) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5198 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,Z6254,Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z7294,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4446 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5368 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6897,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7478,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z538,(R (R Z4771 u32 32) u76 76),Z538,Z538⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5530 u60 60) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7049,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3517,Z7627,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z4889 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u100 100),(R (R Z5685 u60 60) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2550 121),Z7176,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4108,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5241 u32 32),Z1046,Z1046⟩,⟨Z1976,Z6386,Z1976,Z1976⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7329,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4500 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5408 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z6925,Z2186,Z2186⟩,⟨Z3326,Z7512,Z3326,Z3326⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4794 u76 76) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u95 Z1585 95),(R (R Z5594 u32 32) u100 100),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R Z2344 u125 125),Z7072,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3572,Z7692,Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z4943 u90 90),Z758,Z758⟩,⟨Z1805,(R Z5748 u60 60),Z1805,Z1805⟩,⟨Z2613,Z7199,Z2613,Z2613⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4989 u32 32) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5858 u60 60),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7238,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z289,(R Z4280 u90 90),Z289,Z289⟩,⟨Z1088,(R Z5308 u60 60),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6546,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z7404,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4592,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u31 31),(R (R Z5452 u60 60) u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2228,Z6967,Z2228,Z2228⟩,⟨Z3390,Z7567,Z3390,Z3390⟩⟩,⟨⟨Z646,(R (R Z4828 u32 32) u76 76),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5628 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),Z7103,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3649,Z7743,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5019 u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R Z2767 u125 125),Z7268,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4374 u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5347 u32 32) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z6884,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z7447,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4734 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,(R Z5513 u32 32),Z1391,Z1391⟩,⟨(R u48 Z2249 48),Z7012,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3446,Z7606,Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z4859 u76 76),Z683,Z683⟩,⟨Z1726,(R Z5664 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7145,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3694,Z7798,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z975 20),(R (R Z5206 u60 60) u90 90),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1960,Z6318,Z1960,Z1960⟩,⟨Z2838,Z7300,Z2838,Z2838⟩⟩,⟨⟨Z334,(R (R Z4462 u32 32) u60 60),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5374 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2163,Z6902,Z2163,Z2163⟩,⟨(R u126 Z3207 126),Z7491,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4778 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5557 u60 60),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7055,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4896 u60 60) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5698 u100 100),Z1763,Z1763⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7182,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4200,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5247 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z6410,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2866 127),Z7343,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4516,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5431 u32 32) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,Z6929,Z2193,Z2193⟩,⟨Z3351,Z7517,Z3351,Z3351⟩⟩,⟨⟨Z569,(R (R Z4800 u32 32) u76 76),Z569,Z569⟩,⟨(R u95 Z1590 95),(R Z5600 u32 32),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u126 Z2380 126),Z7077,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,Z7705,Z3589,Z3589⟩⟩,⟨⟨Z798,(R (R Z4950 u60 60) u90 90),Z798,Z798⟩,⟨(R Z1816 u100 100),Z5774,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2635 u52 52),Z7205,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4994 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z6042,Z1899,Z1899⟩,⟨Z2735,Z7243,Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R Z4308 u60 60) u90 90),Z294,Z294⟩,⟨Z1103,(R Z5321 u90 90),Z1103,Z1103⟩,⟨(R u48 Z2035 48),Z6566,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2955 121),Z7413,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,Z4631,Z453,Z453⟩,⟨(R u95 Z1368 95),Z5468,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2234,Z6977,Z2234,Z2234⟩,⟨Z3417,Z7578,Z3417,Z3417⟩⟩,⟨⟨Z651,(R (R Z4833 u32 32) u76 76),Z651,Z651⟩,⟨(R u65 Z1695 65),(R (R Z5641 u32 32) u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u112 112),Z7112,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3661,Z7749,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4010 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R Z5034 u60 60),Z917,Z917⟩,⟨Z1931,Z6182,Z1931,Z1931⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7275,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4388,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5353 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6888,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z7461,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z506,(R (R Z4739 u76 76) u100 100),Z506,Z506⟩,⟨(R u20 Z1402 20),(R (R Z5519 u32 32) u60 60),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2260 48),Z7026,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3458,Z7613,Z3458,Z3458⟩⟩,⟨⟨Z693,(R (R Z4866 u60 60) u76 76),Z693,Z693⟩,⟨Z1738,(R (R Z5670 u60 60) u100 100),Z1738,Z1738⟩,⟨(R u57 Z2522 57),Z7153,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3710,Z7814,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 (R u4 Z984 4) 20),(R Z5220 u60 60),(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨Z1966,Z6350,Z1966,Z1966⟩,⟨(R (R Z2850 u56 56) u63 63),Z7307,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4476 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1194 20),(R (R Z5380 u60 60) u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2169,Z6909,Z2169,Z2169⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7496,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z550,(R (R Z4785 u76 76) u90 90),Z550,Z550⟩,⟨(R u95 Z1485 95),(R Z5579 u60 60),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2323,Z7061,Z2323,Z2323⟩,⟨Z3534,Z7661,Z3534,Z3534⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4925 u100 100),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1767,(R Z5715 u60 60),Z1767,Z1767⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7190,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨Z261,Z4220,Z261,Z261⟩,⟨Z1058,(R Z5252 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z6430,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7357,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4536,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5435 u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6938,Z2207,Z2207⟩,⟨Z3359,Z7525,Z3359,Z3359⟩⟩,⟨⟨Z615,(R Z4804 u76 76),Z615,Z615⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5606 u32 32) u60 60),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u126 Z2393 126),Z7084,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3595,Z7712,Z3595,Z3595⟩⟩,⟨⟨(R Z808 u112 112),(R Z4964 u60 60),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u4 Z1822 4),(R Z5784 u60 60),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2645 116),Z7211,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4979 u32 32) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1831 4),(R Z5809 u60 60),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2652,Z7221,Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z4248 u60 60),Z268,Z268⟩,⟨Z1073,Z5272,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6470,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7377,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4560,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5443 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2219,Z6951,Z2219,Z2219⟩,⟨Z3378,Z7541,Z3378,Z3378⟩⟩,⟨⟨Z626,(R (R Z4813 u32 32) u76 76),Z626,Z626⟩,⟨(R u95 Z1638 95),(R Z5613 u32 32),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u48 Z2403 48),Z7091,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3633,Z7719,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z877 20),Z5004,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1908,Z6070,Z1908,Z1908⟩,⟨Z2748,Z7251,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z304 7),Z4332,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,(R (R Z5338 u60 60) u90 90),Z1115,Z1115⟩,⟨(R u120 Z2072 120),Z6626,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2963 121),Z7428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4676,Z473,Z473⟩,⟨Z1375,(R Z5486 u60 60),Z1375,Z1375⟩,⟨Z2240,Z6993,Z2240,Z2240⟩,⟨Z3427,Z7590,Z3427,Z3427⟩⟩,⟨⟨Z663,(R (R Z4840 u76 76) u100 100),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5654 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7123,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3674,Z7755,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z5193 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6214,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7283,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4408,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5359 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,Z6894,Z2131,Z2131⟩,⟨(R u121 Z3059 121),Z7474,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4747 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5526 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7043,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3501,Z7620,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R Z4877 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z5681 u100 100),Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z7167,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3718,Z7836,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4098,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1028,(R Z5237 u32 32),Z1028,Z1028⟩,⟨Z1973,Z6374,Z1973,Z1973⟩,⟨(R u120 Z2855 120),Z7322,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4492 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),(R (R Z5395 u60 60) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6920,Z2180,Z2180⟩,⟨Z3319,Z7506,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4790 u76 76) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 Z1581 95),(R (R Z5590 u32 32) u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2334,Z7069,Z2334,Z2334⟩,⟨Z3568,Z7689,Z3568,Z3568⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4939 u32 32) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1788 u3 3),Z5738,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2599 116),Z7196,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4985 u32 32),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5830 u60 60),Z1871,Z1871⟩,⟨Z2665,Z7227,Z2665,Z2665⟩⟩,⟨⟨Z286,(R (R Z4268 u90 90) u100 100),Z286,Z286⟩,⟨Z1077,(R Z5290 u60 60),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6510,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z7398,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4576,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5448 u100 100),Z1341,Z1341⟩,⟨Z2224,Z6963,Z2224,Z2224⟩,⟨Z3385,Z7552,Z3385,Z3385⟩⟩,⟨⟨Z635,(R (R Z4824 u60 60) u76 76),Z635,Z635⟩,⟨Z1659,(R (R Z5623 u32 32) u60 60),Z1659,Z1659⟩,⟨Z2438,Z7100,Z2438,Z2438⟩,⟨Z3644,Z7727,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3988 u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5015,Z909,Z909⟩,⟨Z1920,Z6090,Z1920,Z1920⟩,⟨Z2761,Z7265,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4356,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R (R Z5343 u32 32) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7438,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4703 u60 60),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1384 95),(R (R Z5509 u32 32) u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2244,Z6998,Z2244,Z2244⟩,⟨Z3441,Z7594,Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4849 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1714,(R Z5659 u100 100),Z1714,Z1714⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7131,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3689,Z7763,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4044 u60 60) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5200 u90 90),Z969,Z969⟩,⟨Z1955,Z6266,Z1955,Z1955⟩,⟨(R u126 Z2818 126),Z7295,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4448 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5369 u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6898,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7479,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4772 u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨Z2295,Z7050,Z2295,Z2295⟩,⟨Z3519,Z7635,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4890 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),(R Z5693 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z7178,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4114 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5242 u32 32),Z1047,Z1047⟩,⟨Z1977,Z6390,Z1977,Z1977⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7337,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4506 u60 60) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5410 u60 60) u90 90),Z1235,Z1235⟩,⟨Z2187,Z6926,Z2187,Z2187⟩,⟨Z3328,Z7514,Z3328,Z3328⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4795 u76 76) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R (R Z5596 u32 32) u60 60) u100 100),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2345 u125 125),Z7074,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3574,Z7693,Z3574,Z3574⟩⟩,⟨⟨(R u48 Z771 48),(R Z4946 u90 90),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1813 u100 100),Z5755,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2625,Z7202,Z2625,Z2625⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3854,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z851 65),(R Z4991 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5864 u60 60),Z1894,Z1894⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7240,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z290,(R Z4292 u90 90),Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5314 u32 32) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6550,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z7405,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4598,Z436,Z436⟩,⟨(R Z1364 u31 31),(R Z5462 u60 60),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2230,Z6968,Z2230,Z2230⟩,⟨Z3412,Z7568,Z3412,Z3412⟩⟩,⟨⟨Z647,(R (R Z4829 u32 32) u76 76),Z647,Z647⟩,⟨(R u65 Z1689 65),(R (R Z5630 u32 32) u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),Z7104,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3651,Z7744,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3998 u32 32) u76 76),Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),Z5021,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R Z2769 u125 125),Z7269,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4376 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5348 u32 32) u90 90),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6885,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z7448,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R (R Z4735 u76 76) u90 90),Z493,Z493⟩,⟨Z1394,(R Z5515 u32 32),Z1394,Z1394⟩,⟨(R u48 Z2253 48),Z7017,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3451,Z7607,Z3451,Z3451⟩⟩,⟨⟨Z685,(R Z4862 u76 76),Z685,Z685⟩,⟨Z1729,(R Z5666 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7146,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z7799,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4068,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z5209 u32 32),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1961,Z6322,Z1961,Z1961⟩,⟨(R (R Z2846 u56 56) u63 63),Z7301,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4464 u32 32) u60 60),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5376 u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2164,Z6903,Z2164,Z2164⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7493,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z545,(R Z4779 u76 76),Z545,Z545⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5564 u60 60),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7056,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3525,Z7646,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4899 u60 60) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),(R (R Z5700 u60 60) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7183,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5248 u100 100),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2868 127),Z7347,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z386 u68 68),Z4520,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1274 121),(R Z5432 u32 32),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6932,Z2194,Z2194⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4801 u76 76) u100 100),Z599,Z599⟩,⟨(R u95 Z1591 95),(R Z5602 u32 32),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u126 Z2382 126),Z7078,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,Z7706,Z3591,Z3591⟩⟩,⟨⟨(R Z805 u76 76),(R Z4953 u32 32),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1817,Z5775,Z1817,Z1817⟩,⟨(R Z2637 u52 52),Z7207,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z4996 u100 100),Z859,Z859⟩,⟨Z1900,Z6046,Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),Z7244,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨Z1105,(R (R Z5325 u60 60) u90 90),Z1105,Z1105⟩,⟨(R u48 Z2041 48),Z6602,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,Z4632,Z456,Z456⟩,⟨Z1370,(R Z5471 u60 60),Z1370,Z1370⟩,⟨Z2236,Z6978,Z2236,Z2236⟩,⟨Z3420,Z7581,Z3420,Z3420⟩⟩,⟨⟨Z652,(R (R Z4834 u32 32) u76 76),Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5643 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2459 48),Z7113,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3663,Z7750,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4012 u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z919 20),Z5042,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z7278,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5354 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6889,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7463,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4742 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u20 Z1408 20),(R Z5521 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2266 u60 60),Z7037,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩,⟨⟨Z696,(R Z4870 u76 76),Z696,Z696⟩,⟨Z1743,(R Z5672 u100 100),Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z7154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7818,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z153 4) 20),Z4084,(R u20 (R u4 Z153 4) 20),(R u20 (R u4 Z153 4) 20)⟩,⟨(R u20 (R u4 Z987 4) 20),(R Z5222 u32 32),(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨Z1968,Z6354,Z1968,Z1968⟩,⟨(R Z2851 u63 63),Z7308,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4478 u100 100),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5382 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2171,Z6912,Z2171,Z2171⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7497,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4786 u32 32) u76 76) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1487 95),(R Z5582 u60 60),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2325,Z7062,Z2325,Z2325⟩,⟨Z3550,Z7662,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),Z4927,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1770,Z5720,Z1770,Z1770⟩,⟨(R u116 Z2589 116),Z7191,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3760⟩⟩,⟨⟨⟨Z263,Z4224,Z263,Z263⟩,⟨Z1064,(R Z5253 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z6434,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2914 120),Z7359,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4540,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R Z5437 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6939,Z2210,Z2210⟩,⟨Z3372,Z7526,Z3372,Z3372⟩⟩,⟨⟨Z620,(R Z4805 u76 76),Z620,Z620⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5608 u32 32),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u126 Z2394 126),Z7085,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3596,Z7713,Z3596,Z3596⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4969,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1823,Z5791,Z1823,Z1823⟩,⟨(R u116 Z2646 116),Z7216,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4980 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1833 4),(R Z5812 u60 60),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2655,Z7222,Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4254 u90 90),Z269,Z269⟩,⟨Z1074,(R Z5275 u60 60),Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6474,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z7383,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4568,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),(R Z5444 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2220,Z6952,Z2220,Z2220⟩,⟨Z3380,Z7542,Z3380,Z3380⟩⟩,⟨⟨Z629,(R (R Z4814 u76 76) u100 100),Z629,Z629⟩,⟨(R u95 Z1640 95),(R (R Z5615 u32 32) u60 60),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u48 Z2405 48),Z7096,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3635,Z7720,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z879 20),(R Z5010 u60 60),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1911,Z6074,Z1911,Z1911⟩,⟨Z2755,Z7253,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z305 7),Z4336,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,(R (R (R Z5340 u32 32) u90 90) u100 100),Z1118,Z1118⟩,⟨(R (R Z2078 u100 100) u112 112),Z6634,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7429,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z484,(R Z4688 u60 60),Z484,Z484⟩,⟨Z1377,(R Z5497 u60 60),Z1377,Z1377⟩,⟨Z2241,Z6995,Z2241,Z2241⟩,⟨Z3428,Z7591,Z3428,Z3428⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4843 u76 76) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,(R Z5655 u100 100),Z1706,Z1706⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7124,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3675,Z7756,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z5195 u32 32) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,Z6218,Z1951,Z1951⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7284,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4416 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5361 u60 60) u90 90) u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2136,Z6895,Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z7475,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z532,(R (R Z4749 u60 60) u76 76),Z532,Z532⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5527 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7046,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩,⟨⟨(R Z704 u94 94),(R Z4878 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,(R Z5682 u100 100),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z7173,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7843,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1032,(R Z5238 u32 32),Z1032,Z1032⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7326,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4494 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),(R Z5404 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z6922,Z2183,Z2183⟩,⟨Z3321,Z7507,Z3321,Z3321⟩⟩,⟨⟨Z559,(R (R Z4791 u76 76) u90 90),Z559,Z559⟩,⟨(R u95 Z1582 95),(R (R Z5592 u32 32) u100 100),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2336,Z7070,Z2336,Z2336⟩,⟨Z3569,Z7690,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4940 u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u3 3),(R Z5741 u60 60),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2602 116),Z7197,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4986 u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z5833 u60 60),Z1873,Z1873⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7228,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z287,(R Z4276 u90 90),Z287,Z287⟩,⟨Z1079,(R Z5301 u60 60),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6538,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5449 u100 100),Z1349,Z1349⟩,⟨Z2225,Z6964,Z2225,Z2225⟩,⟨Z3386,Z7556,Z3386,Z3386⟩⟩,⟨⟨Z641,(R (R (R Z4826 u32 32) u76 76) u100 100),Z641,Z641⟩,⟨(R u1 Z1663 1),(R Z5626 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2439 127),Z7101,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3645,Z7741,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5016,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1921,Z6098,Z1921,Z1921⟩,⟨Z2764,Z7266,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z5344 u32 32) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z6674,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7445,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4704 u60 60),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1385 95),(R Z5510 u32 32),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2246,Z7009,Z2246,Z2246⟩,⟨Z3443,Z7596,Z3443,Z3443⟩⟩,⟨⟨Z679,(R Z4854 u76 76),Z679,Z679⟩,⟨Z1723,(R (R Z5661 u60 60) u100 100),Z1723,Z1723⟩,⟨(R u48 (R Z2476 u46 46) 48),Z7132,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,⟨Z3690,Z7765,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z971 20),(R Z5203 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨Z2825,Z7297,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4451 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5371 u60 60) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6900,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7489,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4774 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1464,(R Z5540 u60 60),Z1464,Z1464⟩,⟨Z2310,Z7053,Z2310,Z2310⟩,⟨Z3521,Z7637,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4892 u60 60) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),(R Z5694 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2556,Z7180,Z2556,Z2556⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4116 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5243 u32 32),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),Z7338,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4507 u60 60) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5419 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z6927,Z2188,Z2188⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4797 u60 60) u76 76) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5598 u32 32),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2346 u125 125),Z7075,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3577,Z7694,Z3577,Z3577⟩⟩,⟨⟨(R Z779 u32 32),(R Z4947 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1814 u100 100),(R Z5759 u60 60),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z7203,Z2632,Z2632⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4992 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z6030,Z1895,Z1895⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7241,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z292,(R Z4300 u90 90),Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5315 u90 90) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z7407,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4614 u60 60),Z440,Z440⟩,⟨Z1365,Z5465,Z1365,Z1365⟩,⟨Z2232,Z6972,Z2232,Z2232⟩,⟨Z3413,Z7570,Z3413,Z3413⟩⟩,⟨⟨Z649,(R (R Z4830 u32 32) u76 76),Z649,Z649⟩,⟨(R u65 Z1692 65),(R Z5638 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2444 127),Z7107,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3653,Z7747,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4002 u76 76) u100 100),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z915 u90 90),(R Z5027 u60 60),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨(R Z2770 u125 125),Z7273,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4380,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5350 u32 32) u60 60) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7449,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z500,(R Z4736 u76 76),Z500,Z500⟩,⟨(R u20 Z1396 20),(R Z5516 u32 32),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u48 Z2255 48),Z7018,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,Z7608,Z3454,Z3454⟩⟩,⟨⟨Z689,(R Z4863 u76 76),Z689,Z689⟩,⟨Z1734,(R Z5667 u100 100),Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z7147,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z7802,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4076 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 (R u4 Z978 4) 20),(R Z5210 u100 100),(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z1963,Z6326,Z1963,Z1963⟩,⟨(R Z2848 u56 56),Z7302,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4472 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5377 u90 90),Z1182,Z1182⟩,⟨Z2166,Z6905,Z2166,Z2166⟩,⟨(R u127 Z3254 127),Z7494,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z547,(R (R Z4782 u60 60) u76 76),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z5573,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7058,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3527,Z7648,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z733 71),(R Z4921 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R (R Z5703 u60 60) u100 100),Z1765,Z1765⟩,⟨(R (R Z2584 u52 52) u58 58),Z7185,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4212,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5249 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z6422,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7355,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z387,Z4532,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5433 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,⟨Z3353,Z7523,Z3353,Z3353⟩⟩,⟨⟨Z605,(R Z4802 u76 76),Z605,Z605⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5603 u32 32),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u126 Z2384 126),Z7082,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3593,Z7707,Z3593,Z3593⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4954 u100 100),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1819,(R Z5777 u60 60),Z1819,Z1819⟩,⟨(R u116 Z2642 116),Z7209,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z4997 u100 100),Z864,Z864⟩,⟨Z1902,Z6050,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z7245,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4322 u100 100),Z296,Z296⟩,⟨Z1106,(R (R Z5327 u32 32) u90 90),Z1106,Z1106⟩,⟨(R u48 Z2048 48),Z6606,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2957 121),Z7417,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨(R u95 Z1372 95),Z5473,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2237,Z6985,Z2237,Z2237⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R (R Z4836 u32 32) u60 60) u76 76),Z653,Z653⟩,⟨(R u65 Z1700 65),(R (R Z5645 u32 32) u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2461 48),Z7120,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3665,Z7751,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4014 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z922 20),(R Z5045 u60 60),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6194,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7279,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z6890,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7464,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4743 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1427,(R Z5522 u100 100),Z1427,Z1427⟩,⟨Z2271,Z7038,Z2271,Z2271⟩,⟨Z3470,Z7615,Z3470,Z3470⟩⟩,⟨⟨(R Z699 u94 94),(R Z4871 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,(R Z5674 u100 100),Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z7155,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3713,Z7823,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z4088,(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1023,(R Z5233 u60 60),Z1023,Z1023⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R u120 Z2852 120),Z7309,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4480 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u120 Z1212 120),(R Z5385 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,Z6914,Z2173,Z2173⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7502,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z552,(R (R (R Z4787 u76 76) u90 90) u100 100),Z552,Z552⟩,⟨Z1490,(R (R Z5587 u32 32) u100 100),Z1490,Z1490⟩,⟨Z2326,Z7063,Z2326,Z2326⟩,⟨Z3563,Z7663,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),Z4931,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5723 u60 60),Z1773,Z1773⟩,⟨(R u116 Z2590 116),Z7192,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3763⟩⟩,⟨⟨⟨Z264,Z4232,Z264,Z264⟩,⟨Z1067,(R Z5254 u100 100),Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z6446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7370,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4548 u60 60),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1282 u90 90),(R Z5438 u32 32),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,Z6941,Z2212,Z2212⟩,⟨Z3373,Z7528,Z3373,Z3373⟩⟩,⟨⟨Z621,(R Z4807 u76 76),Z621,Z621⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5609 u32 32),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2396 u112 112),Z7087,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3613,Z7714,Z3613,Z3613⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4970,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u4 Z1825 4),(R Z5794 u60 60),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2647 116),Z7217,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z830 1),(R Z4981 u32 32),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u4 Z1836 4),(R Z5826 u60 60),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,Z7223,Z2658,Z2658⟩⟩,⟨⟨Z270,(R (R Z4262 u32 32) u90 90),Z270,Z270⟩,⟨Z1075,(R Z5283 u60 60),Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6478,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z7384,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4571,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5445 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2222,Z6955,Z2222,Z2222⟩,⟨Z3382,Z7547,Z3382,Z3382⟩⟩,⟨⟨Z631,(R Z4820 u76 76),Z631,Z631⟩,⟨Z1649,(R Z5619 u32 32),Z1649,Z1649⟩,⟨(R u48 Z2406 48),Z7097,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3641,Z7722,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z5012,Z882,Z882⟩,⟨Z1914,Z6078,Z1914,Z1914⟩,⟨Z2757,Z7254,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),Z4340,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5341 u32 32) u90 90),Z1121,Z1121⟩,⟨Z2083,Z6638,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7434,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4695,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1378 95),(R Z5501 u60 60),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2242,Z6996,Z2242,Z2242⟩,⟨Z3430,Z7592,Z3430,Z3430⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4845 u76 76) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R Z5657 u100 100),Z1712,Z1712⟩,⟨(R u48 Z2472 48),Z7129,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3677,Z7758,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4036 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z5196 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1952,Z6238,Z1952,Z1952⟩,⟨(R u126 Z2815 126),Z7293,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4422 u32 32) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5365 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6896,Z2151,Z2151⟩,⟨(R u116 Z3106 116),Z7476,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z535,(R (R Z4768 u76 76) u90 90),Z535,Z535⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5528 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7047,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3505,Z7623,Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z4881 u60 60) u76 76),Z705,Z705⟩,⟨Z1758,(R Z5683 u100 100),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z7174,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7845,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4103,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5239 u32 32),Z1044,Z1044⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨(R u120 Z2858 120),Z7328,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4495 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),(R (R Z5406 u60 60) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,Z6924,Z2185,Z2185⟩,⟨Z3323,Z7508,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4793 u76 76) u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5593 u32 32) u100 100),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2342 u125 125),Z7071,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3570,Z7691,Z3570,Z3570⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4942 u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1791 u3 3),(R Z5745 u60 60),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2611,Z7198,Z2611,Z2611⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4987 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5855 u60 60),Z1879,Z1879⟩,⟨(R u116 Z2694 116),Z7232,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z288,(R Z4278 u90 90),Z288,Z288⟩,⟨Z1082,(R Z5305 u60 60),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6542,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7401,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4584 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u31 31),(R Z5450 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2226,Z6965,Z2226,Z2226⟩,⟨Z3388,Z7557,Z3388,Z3388⟩⟩,⟨⟨Z644,(R (R Z4827 u32 32) u76 76),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5627 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z7102,Z2440,Z2440⟩,⟨Z3647,Z7742,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3992 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5017,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1922,Z6114,Z1922,Z1922⟩,⟨(R Z2766 u125 125),Z7267,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4364 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R (R Z5346 u32 32) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),Z6686,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z7446,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4716 u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1386 95),(R Z5512 u32 32),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u48 Z2247 48),Z7011,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3445,Z7605,Z3445,Z3445⟩⟩,⟨⟨Z680,(R (R Z4857 u60 60) u76 76),Z680,Z680⟩,⟨Z1724,(R Z5663 u100 100),Z1724,Z1724⟩,⟨Z2507,Z7133,Z2507,Z2507⟩,⟨Z3691,Z7767,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z5204 u90 90),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1959,Z6310,Z1959,Z1959⟩,⟨Z2837,Z7299,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z333 71),(R Z4452 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5373 u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6901,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7490,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4775 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5549 u60 60),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7054,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,Z7638,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R Z4894 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R (R Z5696 u60 60) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z7181,Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4196,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,(R (R Z5245 u32 32) u60 60),Z1050,Z1050⟩,⟨(R u7 Z1984 7),Z6406,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2865 127),Z7340,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4508 u60 60) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R Z5429 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6928,Z2189,Z2189⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z566 4),(R Z4799 u76 76),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5599 u32 32),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2347 u125 125),Z7076,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,Z7696,Z3579,Z3579⟩⟩,⟨⟨Z787,(R Z4948 u90 90),Z787,Z787⟩,⟨(R Z1815 u100 100),(R Z5766 u60 60),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2634 u52 52),Z7204,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4993 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z6038,Z1897,Z1897⟩,⟨Z2719,Z7242,Z2719,Z2719⟩⟩,⟨⟨Z293,(R (R Z4306 u60 60) u90 90),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5317 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2031,Z6558,Z2031,Z2031⟩,⟨(R u121 Z2953 121),Z7412,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,Z4628,Z452,Z452⟩,⟨(R Z1366 u31 31),Z5467,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,⟨Z3415,Z7572,Z3415,Z3415⟩⟩,⟨⟨Z650,(R (R Z4832 u32 32) u76 76),Z650,Z650⟩,⟨(R u65 Z1694 65),(R Z5639 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2446 127),Z7110,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3658,Z7748,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4006 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z916 u84 84) u90 90),Z5031,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,Z6150,Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z7274,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4384,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z7452,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z503,(R (R Z4738 u32 32) u76 76),Z503,Z503⟩,⟨Z1397,(R Z5517 u32 32),Z1397,Z1397⟩,⟨Z2257,Z7022,Z2257,Z2257⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩,⟨⟨Z691,(R Z4864 u76 76),Z691,Z691⟩,⟨Z1735,(R Z5668 u100 100),Z1735,Z1735⟩,⟨(R u57 Z2521 57),Z7148,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3708,Z7808,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 (R u4 Z982 4) 20),Z5216,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1965,Z6330,Z1965,Z1965⟩,⟨(R (R Z2849 u56 56) u63 63),Z7303,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1183 20),(R Z5378 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2167,Z6906,Z2167,Z2167⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7495,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4784 u76 76) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u95 Z1484 95),(R Z5575 u60 60),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2322,Z7060,Z2322,Z2322⟩,⟨Z3531,Z7649,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R Z4924 u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1766,Z5712,Z1766,Z1766⟩,⟨(R (R Z2585 u54 54) u58 58),Z7188,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨Z247,Z4216,Z247,Z247⟩,⟨Z1056,(R Z5250 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z6426,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7356,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4535,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5434 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6936,Z2198,Z2198⟩,⟨Z3355,Z7524,Z3355,Z3355⟩⟩,⟨⟨Z609,(R Z4803 u76 76),Z609,Z609⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5604 u32 32),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u126 Z2391 126),Z7083,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3594,Z7708,Z3594,Z3594⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4956,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1820,(R Z5781 u60 60),Z1820,Z1820⟩,⟨(R u116 Z2643 116),Z7210,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z866 20),(R Z4998 u100 100),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1903,Z6054,Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z7249,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R Z4324 u100 100),Z297,Z297⟩,⟨Z1108,(R (R Z5328 u90 90) u100 100),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z6610,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2961 121),Z7419,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,(R Z4644 u60 60),Z461,Z461⟩,⟨(R u95 Z1373 95),Z5476,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2238,Z6986,Z2238,Z2238⟩,⟨Z3424,Z7584,Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z4838 u76 76) u100 100),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z5648 u32 32) u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7121,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3668,Z7753,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4016 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R Z5049 u60 60),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6202,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7280,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4403,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5357 u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6891,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7469,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z517 u3 3),(R Z4745 u76 76),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5523 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7040,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3471,Z7618,Z3471,Z3471⟩⟩,⟨⟨(R Z701 u94 94),(R Z4872 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,(R Z5676 u100 100),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z7158,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7824,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z4090,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1025,(R (R Z5235 u32 32) u100 100),Z1025,Z1025⟩,⟨Z1971,Z6362,Z1971,Z1971⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7314,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4482 u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5388 u60 60) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,Z6918,Z2175,Z2175⟩,⟨Z3317,Z7504,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4788 u76 76) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5588 u32 32) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2330,Z7064,Z2330,Z2330⟩,⟨Z3564,Z7673,Z3564,Z3564⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4935 u60 60),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1776,Z5727,Z1776,Z1776⟩,⟨Z2596,Z7194,Z2596,Z2596⟩,Z3775⟩⟩,⟨⟨⟨Z266,Z4236,Z266,Z266⟩,⟨Z1070,(R (R Z5256 u60 60) u100 100),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6454,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7371,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4554,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5439 u32 32),Z1302,Z1302⟩,⟨Z2216,Z6942,Z2216,Z2216⟩,⟨Z3375,Z7530,Z3375,Z3375⟩⟩,⟨⟨Z624,(R Z4808 u76 76),Z624,Z624⟩,⟨(R u95 Z1600 95),(R Z5611 u32 32),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2401,Z7089,Z2401,Z2401⟩,⟨Z3620,Z7715,Z3620,Z3620⟩⟩,⟨⟨Z811,Z4973,Z811,Z811⟩,⟨(R u4 Z1827 4),Z5802,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2649 116),Z7219,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35924 ok35924)
